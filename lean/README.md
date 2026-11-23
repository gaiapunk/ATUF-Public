# ATUF formal verification
34 modules, 193 embedded axiom reports. The previous build covered 31 modules and 162 reports. The three additional modules contribute 31 theorem declarations. The supplied transcript distinguishes fresh builds and Lake cache replay. Archival Sevenfold modules are a separate earlier run.
  
Install elan, extract this folder, and run `sh verify-lean.sh` with Git and network access for the first dependency installation. Inspect the exact assumptions in ATUFResponse.lean, ATUFSpectral.lean and ATUFCutoff.lean. Validate the archive contents with `shasum -a 256 -c SHA256SUMS.txt`.
