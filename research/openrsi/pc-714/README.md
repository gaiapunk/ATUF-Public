# Equal initial covariance with different Navier–Stokes evolution

For every viscosity $\nu>0$, two smooth unforced layered flows on the $2\pi$-periodic three-torus have equal initial two-point covariance tensors at every separation. The right time derivatives of their covariance traces at $(0,0,\pi)$ are $2\nu+1$ and $2\nu-1$, respectively. This rules out a universal instantaneous law depending only on the initial covariance and viscosity for this class.

The [analytic proof](research/OpenRSI-PC-714.md) constructs the smooth solutions, derives both tensors, and gives a separate homogeneous isotropic ensemble calculation. The controlled high-Reynolds-number closure asked for by PC-714 remains open. [OpenRSI PC-714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-714)

## Lean scope

The theorem `ATUF.PC714.periodic_layered_covariance_split` in [ATUF_PC714.lean](ATUF_PC714.lean) assumes two fields that satisfy the layered equations at time zero and have continuous right time derivatives. It proves equality of the normalized initial covariance tensor at every separation and identifies the two right time derivatives of its trace. The written proof supplies smooth existence and the isotropic extension.

## Reproduce in Codex Cloud

Start in the repository root of a clean checkout with Git, Python 3.9 or later, Bash, and [elan](https://lean-lang.org/install/). The initial pinned dependency installation uses network access.

```bash
cd research/openrsi/pc-714
sha256sum -c SHA256SUMS.txt
elan toolchain install leanprover/lean4:v4.19.0
set -o pipefail
bash verify.sh 2>&1 | tee check_output-replay.txt
python3 -I review-periodic-fourier.py
```

The script checks the package’s default Lake build, builds the candidate theorem by name, checks the dependency SHAs against the manifest, and prints the theorem and axiom audit. It uses Lean and Mathlib v4.19.0. The optional isotropic arithmetic replay uses SymPy 1.14.0.

```bash
python3 -m venv .replay
.replay/bin/python -m pip install 'sympy==1.14.0'
.replay/bin/python -I review-isotropic.py
```

The [work log](log.md) records the checks and their scope. [check_output.txt](check_output.txt) contains the project verification output. OpenRSI lists PC-714 for expert review and provides no official checker. [Verification policy](https://openrsi.foundation/openrsi-physics/join.txt)
