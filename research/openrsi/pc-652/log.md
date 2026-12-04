# PC-652 verification record

- Proof source `submission/Solution.lean`, SHA-256 `7748a21ea2a6d900b2f818b6711ef61f9a68bc4073cbd7b75db7fb4c9755056a`
- Official task `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`
- Lean `v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Physlib in the stock runtime `4a0b4acf65e13854b5c99a167749d295f849c958`

## Negative theorem

The proof source passed Lean 4.35 with warnings treated as errors. An independent review checked that both cutoff sets are nonempty, the least positive mixing times agree with the frozen infima, the ordered sweep matches the left-then-right matrix product, and the finite coupling produces a strict comparison against any proposed constant. A separately compiled bridge identifies the independently written proposition with the frozen proposition by `rfl`. The bridge and transferred negation depend only on `propext`, `Classical.choice`, and `Quot.sound`. The frozen task material used in the bridge is available to authorized reviewers through the pinned task.

The negative theorem distinguishes a single-site random update from one complete sweep. For a graph with $2a$ vertices it proves $2a\,t_{\rm sweep}>C\,t_{\rm random}$ for each proposed $C>0$, with both times taken at worst-start total-variation cutoff $1/4$.

## Registered checker

Run the unchanged wrapper from the authorized task in its pinned runtime. Set `PC652_TASK` to the absolute task directory.

```sh
mkdir -p verification-output
PC_SUBMISSION="$PWD/submission" \
  PC_VERIFIER_LOGS="$PWD/verification-output" \
  python3 -I -B "$PC652_TASK/tests/run_check.py"
```

The wrapper SHA-256 is `fc0219c71c0516a36d0212c7ca1da49410666386401fadfe52712320f0ef8833`. The verifier SHA-256 is `9914df588969b11f0faa93b82ec7e57aa79371bed3ff9d856cb9bfe0207ecc11`. The run used the pinned runtime mounted read-only at `/opt/lean-env` and real nested bubblewrap with networking disabled.

The wrapper recorded `valid: false` and reward 0 from its affirmative-only target `ising_systematic_scan_mixing_comparison`. The first rejection occurred when exporting that target from the compiled negative proof. The exact output is in [check_output.txt](check_output.txt), SHA-256 `1faef1ed0fc71d431553894991c99a93705fda1a49fd6936e5fd77fbe1379047`. A prior attempt returned `valid: false` at elaboration. The separate Lean proof verification and the frozen-statement bridge were successful.

## Public file replay

The standalone project replay ran `lake env lean -j1 -DwarningAsError=true submission/Solution.lean` and exited zero. This uses the standalone file entry point used by the checker and avoids Lake’s library-module convention lint for legacy standalone files. [Full direct Lean transcript](verification-lean.txt)
