#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

test "$(cat lean-toolchain)" = leanprover/lean4:v4.19.0
lean_version=$(lean --version)
[[ "$lean_version" == "Lean (version 4.19.0,"* ]]
printf '%s\n' "$lean_version"
lake --version
python3 --version

printf '\n%s\n' '+ lake --no-cache build'
lake --no-cache build

printf '\n%s\n' '+ lake --no-cache build +ATUF_PC714'
lake --no-cache build +ATUF_PC714

printf '\n%s\n' 'Dependency checkouts'
python3 -I - <<'PY'
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
mathlib, = (package for package in manifest["packages"] if package["name"] == "mathlib")
assert mathlib["inputRev"] == "v4.19.0"
assert mathlib["rev"] == "c44e0c8ee63ca166450922a373c7409c5d26b00b"
print("package\tpinned SHA\tcheckout SHA", flush=True)
for package in manifest["packages"]:
    assert package["type"] == "git"
    checkout = Path(manifest["packagesDir"]) / package["name"]
    command = ["git", "-C", str(checkout)]
    actual = subprocess.check_output([*command, "rev-parse", "HEAD"], text=True).strip()
    assert actual == package["rev"], (package["name"], actual, package["rev"])
    subprocess.run([*command, "diff", "--exit-code", "HEAD", "--"], check=True)
    print(f"{package['name']}\t{package['rev']}\t{actual}", flush=True)
PY

report=$(mktemp)
trap 'rm -f -- "$report"' EXIT
printf '\n%s\n' '+ lake env lean --stdin'
lake env lean --stdin <<'LEAN' | tee "$report"
import ATUF_PC714

#print ATUF.PC714.periodic_layered_covariance_split
#print axioms ATUF.PC714.torusAverage_eq_three_dimensional
#print axioms ATUF.PC714.correlation_sineMode
#print axioms ATUF.PC714.hasDerivWithinAt_correlation_zero
#print axioms ATUF.PC714.periodic_initial_means
#print axioms ATUF.PC714.periodic_initial_covariance
#print axioms ATUF.PC714.periodic_initial_trace_variation
#print axioms ATUF.PC714.periodic_layered_covariance_split
LEAN

python3 -I - "$report" <<'PY'
from pathlib import Path
import re
import sys

expected = {
    "torusAverage_eq_three_dimensional",
    "correlation_sineMode",
    "hasDerivWithinAt_correlation_zero",
    "periodic_initial_means",
    "periodic_initial_covariance",
    "periodic_initial_trace_variation",
    "periodic_layered_covariance_split",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'ATUF\.PC714\.([^']+)' depends on axioms: \[([^\]]*)\]", text)
assert len(reports) == len(expected)
assert {name for name, _ in reports} == expected
for name, report in reports:
    axioms = {item.strip() for item in report.split(",") if item.strip()}
    assert axioms <= allowed, (name, axioms - allowed)
print("All seven declarations use only the audited standard axioms.")
PY
