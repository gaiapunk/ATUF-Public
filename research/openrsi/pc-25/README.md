# OpenRSI PC-25

For every steady state in the frozen class of regular static spherical isotropic Einstein–Vlasov solutions and every positive areal radius $r$, the enclosed mass $m(r)$ satisfies

$$
\frac{2m(r)}{r}<\frac12.
$$

The Lean entry point is [`isotropic_compactness_lt_half`](submission/Solution.lean). It uses the frozen definition of `IsIsotropicSteadyState` and the official physical-momentum definitions of density, pressure, enclosed mass and compactness. Its hypotheses are one frozen steady state and $r>0$. [Physics Commons (OpenRSI-Physics), PC-25](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000025) · [Pinned Lean task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000025)

## Proof

1. Write $y=\log E_0-\mu$ and change variables from momentum magnitude $p$ to $q=e^{-y}\sqrt{1+p^2}$. The Jacobian identities give the normalized density and pressure from the original integrals. The cutoff and the assumed density integrability give a finite nonnegative density integral at the center.
2. The mass integral and lapse equation give the radial differential identities. Positive total mass supplies a point of positive density, and the center and asymptotic conditions give the inner and outer boundary data.
3. The signs and derivative inequalities of the normalized moments give a center estimate and propagate a rational upper bound on compactness throughout the matter region. The cutoff gives an exterior vacuum. Continuity at the matter boundary and constant exterior mass extend the bound to every positive radius.

The proof uses the conventions in Gerhard Rein’s review. OpenRSI D38 reports a related Lean-checked $0.49963$ bound in its benchmark setting. [Rein’s review](https://arxiv.org/html/2305.02098v1#S3) · [D38](https://openrsi.foundation/openrsi-physics/#D38)

The [written proof](proof.md) gives the moment inequality, the center estimate and the rational invariant-region argument.

## Verification

See [the replay instructions and environment](log.md), [official checker output](check_output.txt), [separate Lean replay](verification-lean.txt), and [file checksums](SHA256SUMS).
