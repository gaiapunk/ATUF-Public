# PC-416 Monitored quantum-current response

Evan Schöpke (Schoepke) · ATUF / Quantum Geometry · gaiapunk

The OpenRSI submission was filed on December 4, 2026 at 11:02:20 AM PST (`2026-12-04T19:02:20Z`). It is open for expert review. The proof covers finite-dimensional fixed-Hamiltonian dynamics with adjoint-paired jumps and fixed passive mixing for deterministic linear counts and fixed-phase quadratures. The derivation accounts for singular jumps, preparation variance, optical vacuum noise, and the detector correction. [OpenRSI PC-416 submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/210) · [Public proof packet and pinned replay](https://github.com/gaiapunk/pc416-proof-materials/releases/tag/pc416)

The release ZIP SHA-256 is `4655e96c61c67beb76a6bf3f6891cc6243b571dc3ad2e65fe62c221ae87a5e33`. The pinned Lean 4.19.0 suite audited 369 declarations with warnings treated as errors. The separate singular-emitter replay audited 190. See the materials release for the ZIP and source-license file.

## Readout completeness across mathematical and physical models

The examples below concern exact identifiability or quantitative detection in a specified family. Establishing any proposed connection beyond that family requires a separate theorem.

## Exact observation test

Let an observation map M assign a reading to each admissible source s and let T be the target property. A decoder on the realized readings exists exactly when T is constant on each fiber of M. When two admissible sources have the same reading but targets separated by d in a metric, every decoder has error at least d/2 on one of them. The proof is the triangle inequality through the single predicted value. For noisy or nearly matching readings, a Lipschitz decoder requires an additional term for the distance between the estimated values.

An elementary example takes source pairs (a,b), records only a, and asks for b. The sources (0,0) and (0,1) have the same observation with a target difference of one. A second measurement of b resolves the pair. The same logic applies to physically admissible source families once the observer, preparation, and target are defined explicitly.

## Finite score loss

A parameter-independent measurement takes a complete-data score to its conditional mean given the measured outcome. The missing Fisher information is the expected conditional variance of that score. Equality requires constant score on the positively weighted part of each output fiber. Exact recovery of a label and an improvement in expected discrimination are separate properties. Apply the finite identity using unnormalized probability masses before dividing on positive support. [Louis](https://doi.org/10.1111/j.2517-6161.1982.tb01203.x)

## How to use the test

- In SAT, specify which clause and variable data the readout receives. Compare its fibers under the original verifier and count construction, decoding, and witness-replay costs. [Clay P versus NP](https://www.claymath.org/millennium/p-vs-np/)
- In viscous flow, name the continuation quantity and the unresolved spatial or temporal modes. Identical low-mode outputs give a useful adversarial test for a claimed upper bound. [Clay Navier–Stokes](https://www.claymath.org/millennium/navier-stokes-equation/) · [OpenRSI covariance control](https://github.com/OpenRSI-Foundation/physics-commons/issues/84)
- In spectral reconstruction, state whether each reading includes eigenvalue multiplicities and weights. A finite number of trace moments defines a different observation from the full resolvent. [Suzuki, local Weil explicit formula](https://arxiv.org/abs/2611.33001)
- For quantum gravity, define which measurements act on the physical state space and the family of models their response distinguishes. A limit argument must prove that the measured observables and their calibration survive the change of regulator. [OpenRSI PC-4](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000004) · [Donoghue](https://arxiv.org/abs/gr-qc/9405057)

Existing OpenRSI reviews show how the physical perturbation and detector constrain response-precision statements for monitored quantum currents. [Issue 31](https://github.com/OpenRSI-Foundation/physics-commons/issues/31) · [Issue 76](https://github.com/OpenRSI-Foundation/physics-commons/issues/76)

