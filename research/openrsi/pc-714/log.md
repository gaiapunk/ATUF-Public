# PC-714 work log

## Argument and checks

1. Reduce the incompressible Navier–Stokes equations for the layered velocity to a heat equation and a linear advection–diffusion equation. The analytic proof constructs the smooth solutions by the heat semigroup and a Duhamel fixed point in each Sobolev space.
2. Use normalized torus integration and real sine-mode orthogonality to compute every covariance entry and differentiate the trace. A separate rational Fourier convolution verifies all entries for both signs and gives the two values at the vertical half-period.
3. Average over independent translations and orthogonal transformations on the lifted fields. The analytic proof justifies differentiation under this average. The SymPy replay checks the resulting spherical integral, the small-separation coefficients, the translation and velocity reversal, and the initial enstrophy derivative difference.
4. Formalize the normalized integral, layered initial equations, differentiation under the integral, all initial covariance entries and both right time derivatives of the trace. The initial Lean build left continuity-guarded sums in the average and correlation unexpanded. Explicit linearity rewrites with continuity discharged before the finite-mode arithmetic resolved those goals.

## Cloud reproduction

The [complete transcript](check_output.txt) starts at 2026-12-02T21:49:08Z. The four supplied modules started without local build outputs. The pinned dependency build outputs were available at the start. Lake's default build compiled all four modules and the explicit theorem-module target then succeeded. All nine dependency checkouts matched the committed manifest. The seven audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. Both standalone arithmetic programs passed.

The Lean theorem conditions on layered fields with the specified initial equations and regularity. Smooth existence and the ensemble extension are established in the [analytic proof](research/OpenRSI-PC-714.md). These tools verify this package's claims. PC-714 has no OpenRSI checker, and its controlled high-Reynolds-number closure or first-principles Reynolds-stress target remains open. [Official problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-714)
