# A finite-coupling refutation of PC-652

The ratio of update-normalized systematic and random Ising mixing times is unbounded. For each proposed constant, the proof supplies an odd complete bipartite graph with finite positive equal edge couplings. The fixed scan updates all vertices of one part and then all vertices of the other part. Worst-start total variation uses the threshold 1/4.

The witness uses the count process on the two parts. The ordered scan becomes two successive product-conditional block updates, and the zero-field count law has a cut of stationary mass one half. A bound on stationary flow across this cut gives a sweep-time lower bound. A monotone coupling for random single-site updates bounds worst-start total variation by the probability that the count chain from all minus has yet to hit all plus. The random chain's commute-time estimate uses a central square of four count states and two grounding paths. Together these estimates give a strict counterexample at a finite coupling for every proposed constant.

The question is Levin and Peres, *Markov Chains and Mixing Times*, second edition, Chapter 26, Question 3(i), also recorded as AIM Problem 267. Mike N (mnewlin) found the odd complete bipartite counterexample and reported its asymptotic ratio. The present formal proof verifies a finite-coupling witness and identifies both worst-start mixing times in the full spin model. [AIM Problem 267](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/problems/267-ising-systematic-scan.md) · [Mike N's prior report](https://github.com/OpenRSI-Foundation/physics-commons/issues/36)

## Formal interface

`pc652Comparison` states the uniform finite-graph comparison. `not_ising_systematic_scan_mixing_comparison` proves its negation. The proof uses the same threshold, least-time convention, graph and coupling quantifiers as PC-652. A separate Lean replay with the authorized frozen definition proves by `rfl` that `pc652Comparison` is definitionally the frozen proposition, then transfers the negative result. [OpenRSI PC-652](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000652) · [Pinned official task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000652)

The stock checker registers the affirmative theorem. Its run on this exact file compiled the source and returned `valid: false` when the exporter requested the affirmative theorem. Expert review is requested for the negation. [Stock checker output](check_output.txt)

## Pinned Lean replay

Install the pinned Lean toolchain with elan. From this package directory, resolve the pinned Mathlib dependency and build the proof with warnings treated as errors.

```sh
lake exe cache get
lake env lean -j1 -DwarningAsError=true submission/Solution.lean
sha256sum -c SHA256SUMS
```

Lean's axiom audit appears at the end of the source. For the exact raw OpenRSI checker invocation, pins, and a record of the separate frozen-statement verification, see the [work log](log.md).
