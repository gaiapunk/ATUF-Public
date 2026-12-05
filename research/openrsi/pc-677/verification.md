# Lean verification and replay

The strict positive-rate theorem under label-swap reversal is
`PC677.Modern.PC677_depthTwoTiming_certifies_oddMicroscopicRate_anySheetNames`.
It works in either sheet naming, with \(v\ge0\) by orientation, pointwise positive continuous periodic rates under the canonical proposal-rate envelope, the invariant kernel law and the canonical two-sided future-window laws. Its full marked intensity includes all three clocks and absolute counts. It gives \(D=D_0\), a common signed drift of magnitude \(|v|\), an every-window KL lower bound and the rate bound. The witness root is `PC677.Modern.exists_exactDepthTwoTimingWitness_odd_halfRate`. The even-reversal roots in the core are `PC677.Modern.PC677_depthTwoTiming_certifies_microscopicRate` and `PC677.Modern.exists_exactDepthTwoTimingWitness_halfRate`.

The two source archives contain all 329 core modules and 128 extension modules. Fresh extension replay against the exact verified core reproduced all 421 audited declarations. The original extension receipt is included in the extension archive. The two newer algebra checks verify common normalized left null rows and positive pairing of critical projections for nonnegative rates. These also passed fresh strict replay. The entire rate-zero extension, including the inactive-gap corollary, is presented as an analytic stochastic proof. [Core source archive](lean/positive-rate-core.tar.xz) · [Odd extension source archive](lean/positive-rate-odd.zip) · [New algebra](lean/PC677CriticalArcActivity.lean) · [New replay](lean/Arc-Activity-Strict-Replay.log)

- Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- MathFin `0804cdc4445fe192803833057feed2542edd59e1` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and BrownianMotion `5c2a915460b5616089741b52c1d7fe9ed1b37b23`. [Pinned lockfile](https://github.com/formal-applied-math/formal-mathfin/blob/0804cdc4445fe192803833057feed2542edd59e1/lake-manifest.json)
- The clean build treats warnings as errors. The audited roots depend only on `propext`, `Classical.choice` and `Quot.sound`.

Build the pinned MathFin Lake workspace without changing its lock. Then run the combined replay below, where the first path points to the declared Lean executable and the second to the pinned MathFin checkout with built dependencies.

    python3 lean/replay.py /path/to/lean /path/to/MathFin

Run `python3 lean/replay.py --check-sources` for the checksum and local dependency-order check without compiler dependencies.

The fresh strict replay in this review used the archived extension script with the previously verified core. The combined replay driver was exercised in source-check mode, validating all 458 local modules and their dependency order.
