# PC-381 common TE/TM spectral gap

A marked planar random parking process with independently oriented elliptical inclusions gives a statistically isotropic, translation-ergodic dielectric with permittivities $1$ and $10^{24}$. Each phase has positive probability. The centered diffraction is absolutely continuous.

Write $A$ for the ordinary Dirichlet Rayleigh infimum on the inclusion ellipse, whose semiaxes are $101/20000$ and $99/20000$. Almost surely, both shifted whole-plane operators have the common frequency gap

$$
\left(\sqrt{A/10^{24}},\sqrt{(A+1/200)/10^{24}}\right).
$$

The Lean theorem `exists_disordered_complete_gap` instantiates the exact frozen PC-381 statement. The TE form has stiffness $\varepsilon^{-1}$ and mass $1$. The TM form has stiffness $1$ and mass $\varepsilon$. The uniform cell estimates give dual lower bounds for both shifted forms. The proof supplies the same deterministic interval for both polarizations and verifies the hypotheses on the same marked configuration law. [Official problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000381)

The [proof guide](PROOF-GUIDE.md) explains how the TE zero-cell-mean estimate and the TM inclusion-moment estimate give the common interval. The [comparison with earlier OpenRSI results](RELATED-RESULTS.md) covers D25 and D29, including disorder, centered dielectric diffraction, and contrast.

## Reproduce

Use `tasks/PC-000381` from the frozen OpenPhysics-Bench dataset revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9` and its documented offline Linux amd64 checker environment. The verifier uses Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and Physlib `4a0b4acf65e13854b5c99a167749d295f849c958`. Verify the package files with `sha256sum -c SHA256SUMS` from this materials directory. From a fresh copy of the frozen task root, run the following command against an independent copy of `submission/`.

```sh
python3 -I tests/verifier/check.py /absolute/path/to/this/package/submission
```

Apply a 900-second wall-clock limit to the whole invocation. A qualifying run exits zero and emits `"valid": true`. The checker builds the proof, compares the statement and referenced definitions, and replays the export with its fixed axiom whitelist. [Frozen task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000381)

The [submitted Lean source](submission/Solution.lean) is byte-identical to the [original immutable source pin](https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean). The [verification record](log.md) links the three fresh checker outputs and the original [December 4 verdict](check_output.txt).
