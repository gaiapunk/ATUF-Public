# Verification record

## December 8, 2026 UTC

The unchanged direct V1 checker accepted the original `Solution.lean` in three independent runs. Each run exited zero, returned `valid: true`, level A, milestone L4, and score 1, and finished strictly below 900 seconds. Each used a fresh copy of the frozen task and submission, with the same read-only dependencies and normal host page caching. Process sampling and profiling were disabled.

| Run | Verifier wall time | Margin to 900 s | Peak RSS | Raw checker streams |
| --- | ---: | ---: | ---: | --- |
| 1 | 835.615 s | 64.385 s | 9.93 GiB | [stdout](verification/run-01.stdout.log) · [stderr](verification/run-01.stderr.log) |
| 2 | 823.092 s | 76.908 s | 10.77 GiB | [stdout](verification/run-02.stdout.log) · [stderr](verification/run-02.stderr.log) |
| 3 | 861.017 s | 38.983 s | 9.84 GiB | [stdout](verification/run-03.stdout.log) · [stderr](verification/run-03.stderr.log) |

Median wall time was **835.615 s**. The maximum was **861.017 s**, with **38.983 s** to spare. Peak RSS is the maximum reported by `wait4` for the verifier, which includes resource usage from processes it reaped. RSS values are peaks, not a sum across concurrent processes. The timing records include unrounded measurements, CPU time, exit status, and the checksums of all three outputs. [Timing records](verification/timing.json)

The verifier ran from the copied task root with `python3 -I tests/verifier/check.py /absolute/path/to/submission`. The deadline covers the entire direct verifier, including compilation, proof export, comparison of the statement and referenced definitions, and kernel replay. The successful checker prints a JSON verdict. Its captured comparator output is internal to the checker. The separate Harbor wrapper has its own timing limits.

The offline Linux amd64 worker used an AMD EPYC 9V74 with five CPUs visible, a four-CPU cgroup quota, and a 16 GiB memory cap. The sandbox readiness probe reported four Lean threads, and the coordinator saw five CPUs with no user thread or Lake job override. The worker used UID isolation, disabled networking, and a read-only Lean dependency volume. Pre- and post-run checks matched all 19 frozen task files and the exact proof. The verifier kept its permitted axiom list of `propext`, `Quot.sound`, and `Classical.choice`. [Environment and version pins](verification/environment.json) · [Runtime readiness output](verification/readiness.log)

The proof source has SHA-256 `840e830ff8a556b6af4fb616d6c3c1dd48b14c50f5f3048b17182e4c13817333`. The original proof passed the gate, so no performance edit was needed. These are submitter-side frozen-checker results. OpenRSI’s three earlier intake attempts on the same source reached the 900-second limit, and OpenRSI requested a revision. [Original source pin](https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean) · [Third intake timeout](https://github.com/OpenRSI-Foundation/physics-commons/issues/184#issuecomment-7432993473) · [Revision request](https://github.com/OpenRSI-Foundation/physics-commons/issues/184#issuecomment-7502176073)

The Mac startup probe stopped before launching Lean because `/opt/lean-env` was absent. An intermediate Docker process-list probe also failed before starting the second benchmark. A between-run process check inside the worker confirmed that the preceding checker had exited. These setup events yielded no checker verdict or runtime measurement.

## December 4, 2026 UTC

The original offline direct checker run accepted the same standalone proof at level A, milestone L4, and score 1 and reported 793 seconds. The separate historical Harbor wrapper replay reached its 420-second checker cutoff. [Original direct checker output](check_output.txt)
