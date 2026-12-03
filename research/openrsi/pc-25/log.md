# PC-25 verification

## Candidate and environment pins

- `submission/Solution.lean`, SHA-256 `61d7390fcdf5c2c17dd7a241a5dd42ad5dd8ea2d5e0bb528f17a5c2cfb972b7f`
- OpenPhysics Bench task `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`
- Lean `v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Physlib `4a0b4acf65e13854b5c99a167749d295f849c958`

Both frozen `Challenge.lean` copies have SHA-256 `d3631751b8960e6e5af417eb069a7d837643b2224eeb105101b4208230a94c7b`. A private diagnostic port was checked byte for byte against the frozen model and theorem statement. The release candidate states the same mathematical definitions independently and preserves the author’s proof and the exact entry statement. An independent review checked the momentum substitution, central moment finiteness, and use of the original radial hypotheses.

## Replay

Use the runtime constructed from the [pinned task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000025), with the offline Lean environment mounted at `/opt/lean-env` as in the task. Set `PC25_TASK` to the absolute path of the downloaded task. From this proof-package directory, run the task's registered wrapper.

```sh
mkdir -p verification-output
PC_SUBMISSION="$PWD/submission" \
  PC_VERIFIER_LOGS="$PWD/verification-output" \
  python3 -I -B "$PC25_TASK/tests/run_check.py"
```

The checker wrapper SHA-256 is `7c47629c1c2d112cf8aeda501e377e96bee9ece3caec64b6a4ecf93e4d862f8e`. The verifier `tests/verifier/check.py` SHA-256 is `b20dc8af32f2b3be1c9468281088205b619b0a46724b138b6488b2483e2e354e`. A dependency preflight reported 9,050 up-to-date targets. The official run used real nested bubblewrap with networking disabled and a read-only pinned Lean runtime.

The separate direct replay ran `lake env lean -DwarningAsError=true -o Solution.olean Solution.lean` in a fresh project with the same pins. It exited with status zero. The theorem and six supporting declarations report only `propext`, `Classical.choice`, and `Quot.sound`. The full output and invocation are in [verification-lean.txt](verification-lean.txt), SHA-256 `a3ee548a910099093d9a68947cb4ef6fdb2c602b66211693c9853750a583fbbb`.

The first registered run returned `valid: false` during Lean 4.35 elaboration. The second completed Lean compilation and returned `valid: false` during comparison of the `compactness` constant. Both are earlier verification attempts.

## Official result

The unchanged registered checker compared the exact release candidate to the frozen problem, checked its allowed axioms, and replayed the proof from the Lean export. It returned `valid: true`, level A, milestone L4, score 1, with one accepted theorem in 309 seconds. [Raw checker output](check_output.txt), SHA-256 `f8b0da3d9cd228289ccd481bb6bbc24cd0619701e760f4d9390eb092ff8b67bc`.

Moving the model declarations ahead of the proof library resolved the earlier constant comparison failure. A private test of that arrangement passed, and the exact release file then passed its own independent check.
