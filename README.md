# Quantum Gravity and the Threefold Geometric Union

The Algebraic–Thermodynamic Unification Framework (ATUF) explores whether reciprocal arithmetic geometry can connect geometric balance, thermodynamic response, and quantum information. The proposed connection to quantum gravity is a research direction, not a proof of a complete theory.

In the finite reciprocal model, the response is

```text
W_R(χ) = Σ_j log[1 + c_j(χ − 1)² / (χ(1 + c_j)²)],  χ > 0, c_j > 0.
```

The response is unchanged under `χ ↦ 1/χ`, with its minimum at the balance point `χ = 1` for a nonempty set of terms. The Lean files formalize specific mathematical results and their hypotheses. They do not establish that the finite model describes a physical gravitational system.

## Explorer

- [Overview](https://atuf-explorer.toughlute16.chatgpt.site/)
- [Equations](https://atuf-explorer.toughlute16.chatgpt.site/equations.html)
- [Concepts](https://atuf-explorer.toughlute16.chatgpt.site/concepts.html)
- [Research Labs](https://atuf-explorer.toughlute16.chatgpt.site/research-labs.html)
- [Geometry](https://atuf-explorer.toughlute16.chatgpt.site/geometry.html)
- [Evidence](https://atuf-explorer.toughlute16.chatgpt.site/evidence.html)
- [Lean verification](https://atuf-explorer.toughlute16.chatgpt.site/lean.html)
- [Sources](https://atuf-explorer.toughlute16.chatgpt.site/sources.html)

## ATUF theory thread record

[Research record for ATUF 1–5](research/ATUF-Theory-Threads.md) · Source coverage, bounded arithmetic checks, and links to the released proofs.

## Riemann hypothesis research

[RH status and proof attribution](research/Riemann-Hypothesis-Status.md) records the external Lean result and where ATUF’s independent arithmetic research stands.

## Reproduce the formal checks

Open the [verification instructions](lean/README.md) and run from the `lean/` directory: `sh verify-lean.sh` with `elan`, Git, and network access for the initial dependency installation. The bundle includes 34 Lean modules, the pinned toolchain and dependencies, and build and axiom-audit records that distinguish fresh compilation from replay.

The Explorer release mirror includes the complete Master archive, its separate Theory and Empirical packages, historical proofs, and compiler records. The browsable Empirical workspace includes the Voyager weak-field model, Voyager benchmark calculations, and the square-torus winding certificate. [Explorer release mirror](lean-releases/explorer/) · [Empirical sources](lean-empirical/)

## OpenRSI proof submissions

The [public OpenRSI archive](research/openrsi/) lists the submissions, proof sources, and verification records.

## License

The ATUF source and accompanying documentation in this repository are licensed under the [MIT License](LICENSE). Third-party dependencies such as Lean and Mathlib are not included; they retain their own licenses.
