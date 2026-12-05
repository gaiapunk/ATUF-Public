# Release verification log

- The sealed handoff archive and the original source manifests were verified.
- The two public replay archives preserve all 329 core and 128 extension Lean
  modules byte for byte. They include their release manifests and the archived
  compiler receipts. Workspace paths in the core receipt were replaced with
  relative paths.
- The active-gap algebra module and the accompanying archived receipt are
  included separately. The full release passes the 458-module source and
  import-order check.
- The archived Lean 4.36.0 compiler results are historical replay evidence.
  The present release check used source verification. The pinned compiler
  replay instructions and the scope of the analytic extensions are in
  [verification.md](verification.md).
