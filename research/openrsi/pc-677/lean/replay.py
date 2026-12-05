#!/usr/bin/env python3
"""Replay the sealed local module graph against the pinned Lean/Lake libraries."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
from tarfile import open as open_tar
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHFIN_COMMIT = "0804cdc4445fe192803833057feed2542edd59e1"
LOCK_HASH = "eff496a5dcd9b9273b5408be5db5d36d2a0054e445ea84674e0df59301ead574"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def verified_modules(read_member, archive, prefix, strict, build):
    manifest = read_member(prefix + "SHA256SUMS").decode()
    modules = {}
    for line in manifest.splitlines():
        checksum, relative = line.split(maxsplit=1)
        member = prefix + relative.removeprefix("./")
        data = read_member(member)
        if hashlib.sha256(data).hexdigest() != checksum:
            raise SystemExit("Checksum mismatch: " + member)
        if member.endswith(".lean"):
            file = build / archive / member
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(data)
            if file.stem in modules:
                raise SystemExit("Duplicate module: " + file.stem)
            modules[file.stem] = (file, strict)
    return modules


def read_core(build):
    archive = "positive-rate-core.tar.xz"
    with open_tar(ROOT / archive, "r:xz") as sealed:
        def read_member(name):
            with sealed.extractfile(name) as member:
                return member.read()

        return verified_modules(read_member, archive, "PC677-Verified-Materials/", False, build)


def dependency_order(modules):
    ordered, complete, stack = [], set(), set()

    def visit(name):
        if name in complete:
            return
        if name in stack:
            raise SystemExit("Circular local import: " + name)
        stack.add(name)
        file, strict = modules[name]
        for dependency in re.findall(r"^(?:public )?import\s+([\w.]+)", file.read_text(), re.M):
            if dependency in modules:
                visit(dependency)
            elif dependency.startswith("PC677"):
                raise SystemExit("Missing local import: " + dependency)
        stack.remove(name)
        complete.add(name)
        ordered.append((file, strict))

    for name in modules:
        visit(name)
    return ordered


def replay(args, ordered, build):
    import os

    lean = args.lean.resolve()
    mathfin = args.mathfin.resolve()
    if subprocess.check_output([lean, "--githash"], text=True).strip() != LEAN_COMMIT:
        raise SystemExit("Unexpected Lean pin.")
    if subprocess.check_output(["git", "-C", mathfin, "rev-parse", "HEAD"], text=True).strip() != MATHFIN_COMMIT:
        raise SystemExit("Unexpected MathFin pin.")
    if hashlib.sha256((mathfin / "lake-manifest.json").read_bytes()).hexdigest() != LOCK_HASH:
        raise SystemExit("Unexpected MathFin lockfile.")
    out = build / "oleans"
    out.mkdir()
    lake = mathfin / ".lake"
    libraries = [lake / "build/lib/lean", *sorted(lake.glob("packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(path) for path in [out, *libraries]))
    for file, strict in ordered:
        flags = ["-DwarningAsError=true", "-DautoImplicit=false"] if strict else ["-DwarningAsError=true"]
        print(file.stem, flush=True)
        subprocess.run([lean, "--root=" + str(file.parent), *flags,
                        "-o", out / (file.stem + ".olean"), file], env=env, check=True)
    roots = {
        "PC677.Modern.PC677_depthTwoTiming_certifies_microscopicRate",
        "PC677.Modern.PC677_depthTwoTiming_certifies_oddMicroscopicRate_anySheetNames",
        "PC677.Modern.exists_exactDepthTwoTimingWitness_halfRate",
        "PC677.Modern.exists_exactDepthTwoTimingWitness_odd_halfRate",
        "PC677.Modern.criticalArc_normalized_nullrow_eq",
        "PC677.Modern.criticalArc_projection_pairing_pos",
    }
    verifier = build / "Verification.lean"
    imports = [f"import {file.stem}" for file, _ in ordered]
    verifier.write_text("\n".join(imports + [f"#print axioms {name}" for name in sorted(roots)]) + "\n")
    report = subprocess.check_output([lean, "--root=" + str(build), "-DwarningAsError=true",
                                      "-DautoImplicit=false", verifier], env=env, text=True)
    print(report, end="")
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report)
    if {name for name, _ in entries} != roots:
        raise SystemExit("Fresh import did not report all root declarations.")
    if any({a.strip() for a in axioms.split(",") if a.strip()} - STANDARD for _, axioms in entries):
        raise SystemExit("Unexpected transitive axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", nargs="?", type=Path)
    parser.add_argument("mathfin", nargs="?", type=Path)
    parser.add_argument("--check-sources", action="store_true")
    args = parser.parse_args()
    if not args.check_sources and (args.lean is None or args.mathfin is None):
        parser.error("Pass both the pinned Lean binary and the built MathFin checkout.")
    with tempfile.TemporaryDirectory(prefix="pc677-replay-") as directory:
        build = Path(directory)
        core = read_core(build)
        archive = "positive-rate-odd.zip"
        with ZipFile(ROOT / archive) as sealed:
            extension = verified_modules(sealed.read, archive, "", True, build)
        if len(core) != 329 or len(extension) != 128 or core.keys() & extension.keys():
            raise SystemExit("Unexpected archive module inventory.")
        algebra = ROOT / "PC677CriticalArcActivity.lean"
        ordered = dependency_order(core | extension | {algebra.stem: (algebra, True)})
        print(f"Verified archive checksums and ordered {len(ordered)} local modules.")
        if not args.check_sources:
            replay(args, ordered, build)


if __name__ == "__main__":
    main()
