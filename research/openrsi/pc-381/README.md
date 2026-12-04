# PC-381 common TE/TM spectral gap

A marked planar random parking process with independently oriented elliptical inclusions gives a statistically isotropic, translation-ergodic dielectric with permittivities $1$ and $10^{24}$. Each phase has positive probability. The centered diffraction is absolutely continuous.

Write $A$ for the ordinary Dirichlet Rayleigh infimum on the inclusion ellipse, whose semiaxes are $101/20000$ and $99/20000$. Almost surely, both shifted whole-plane operators have the common frequency gap

$$
\left(\sqrt{A/10^{24}},\sqrt{(A+1/200)/10^{24}}\right).
$$

The Lean theorem `exists_disordered_complete_gap` instantiates the exact frozen PC-381 statement. The TE form has stiffness $\varepsilon^{-1}$ and mass $1$. The TM form has stiffness $1$ and mass $\varepsilon$. The uniform cell estimates give dual lower bounds for both shifted forms. The proof supplies the same deterministic interval for both polarizations and verifies the hypotheses on the same marked configuration law. [Official problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000381)

## Reproduce

Use the checker and toolchain from the pinned OpenPhysics-Bench task. Its Lean version is 4.35.0 and its Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the unpacked task directory with its Lean environment available, run

```sh
python3 -I tests/verifier/check.py /absolute/path/to/this/package/submission
```

The input is [submission/Solution.lean](submission/Solution.lean). The [checker verdict](check_output.txt), [verification record](log.md), and [checksums](SHA256SUMS) pin the exact replay. [Frozen task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000381)
