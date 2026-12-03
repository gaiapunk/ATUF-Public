# ATUF Explorer Lean releases

These downloads mirror the published ATUF Explorer Lean hub and the empirical evidence checkpoint. Each archive retains its original files, instructions, and checksum. [Explorer downloads](https://atuf-explorer.toughlute16.chatgpt.site/lean.html#downloads) · [Explorer empirical evidence](https://atuf-explorer.toughlute16.chatgpt.site/evidence.html#empirical-evidence)

| Package | Contents | Download | SHA-256 |
| --- | --- | --- | --- |
| Complete | Master archive with both workspaces and the verification runner | [ZIP](ATUF-Lean-Master.zip?raw=true) | [Checksum](ATUF-Lean-Master.sha256) |
| Theory | Lean 4.19.0 theory proofs and historical snapshots | [ZIP](ATUF-Lean-Theory.zip?raw=true) | [Checksum](ATUF-Lean-Theory.sha256) |
| Empirical | Lean 4.37.0-rc1 model lemmas, Voyager benchmarks, and winding checks | [ZIP](ATUF-Lean-Empirical.zip?raw=true) | [Checksum](ATUF-Lean-Empirical.sha256) |
| Public source | The 34-module Theory release with 193 axiom reports | [ZIP](ATUF-MIT-Public-Source.zip?raw=true) | [Checksum](ATUF-MIT-Public-Source.sha256) |
| Physics evidence | Physical tests and supporting proof evidence | [ZIP](ATUF-Physics-Lean-Evidence.zip?raw=true) | [Checksum](ATUF-Physics-Lean-Evidence.sha256) |
| Projective readout | Lean source, verification transcript, and derivation | [ZIP](ATUF-Projective-Readout.zip?raw=true) | [Checksum](ATUF-Projective-Readout.sha256) |
| Fractal extension | Finite-model Lean sources and compiler evidence | [ZIP](ATUF-Fractal-Extension.zip?raw=true) | [Checksum](ATUF-Fractal-Extension.sha256) |
| Historical archive | Earlier Lean proof sources and their verification material | [ZIP](ATUF-Lean-Archive.zip?raw=true) | [Checksum](ATUF-Lean-Archive.sha256) |

Run `shasum -a 256 -c ATUF-Lean-Master.sha256` beside the downloaded Master ZIP. Extract it, then run `python3 verify.py complete` from its top-level directory. Use `theory` or `empirical` with the corresponding standalone package. First-time setup needs Python, Git, elan, network access, and several gigabytes of free disk space.

## Verification records

- Theory compiler transcripts from the [34-module release](ATUF-Lean-Compiler.txt), the [31-module release](ATUF-Lean-Portable-Build.txt), and the [24-module source build](ATUF-Lean-Fresh-Build.txt).
- [Historical archive compiler transcript](ATUF-Archived-Lean-Compiler.txt).
- [Empirical evidence checkpoint](ATUF-Empirical-Evidence-Checkpoint.txt) · [Checksum](ATUF-Empirical-Evidence-Checkpoint.sha256).

The browsable `lean-empirical/` directory reproduces the Empirical workspace inside Master. It includes the assumptions of the weak-field model, calculations from published Voyager 1 measurements, and a separate mathematical certificate for the winding model. A calibrated prediction connecting the winding model to spacecraft measurements remains open. [Empirical workspace](../../lean-empirical/) · [Voyager benchmarks](../../lean-empirical/VOYAGER_BENCHMARKS.md)
