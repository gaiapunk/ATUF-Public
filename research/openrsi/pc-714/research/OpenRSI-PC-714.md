# Equal initial covariance with different Navier–Stokes evolution

## Periodic result

Let $\mathbb T^3=(\mathbb R/2\pi\mathbb Z)^3$ and fix $\nu>0$. Write $\langle\cdot\rangle$ for normalized spatial integration on this torus. For each $s\in\{1,-1\}$, there is a smooth unforced incompressible Navier–Stokes solution with initial data

$$
u_s(0,x,y,z)=(\sin z,\ \sin x+s\sin(x+z),\ 0).
$$

Its mean velocity is zero, so its spatially averaged two-point covariance is $C_s(t,h)=\langle u_s(t,\xi)\otimes u_s(t,\xi+h)\rangle$, with the first index at $\xi$ and the second at $\xi+h$. For every separation $h=(h_x,h_y,h_z)$,

$$
C_s(0,h)=\tfrac12\operatorname{diag}\bigl(\cos h_z,\ \cos h_x+\cos(h_x+h_z),\ 0\bigr).
$$

The right time derivatives at $t=0$ of the traces at $h=(0,0,\pi)$ are $2\nu+1$ for $s=1$ and $2\nu-1$ for $s=-1$. Consequently there is no universal map from $(\nu,C(0,\cdot))$ to $\partial_t C(0,\cdot)$ on this class. A common prediction for the trace derivative at the stated separation has absolute error at least one on one of the two solutions, by the triangle inequality.

### Layered equations and smoothness

Use the convention $\partial_t u+(u\cdot\nabla)u=-\nabla p+\nu\Delta u$ with $\nabla\cdot u=0$. For $u=(A(t,z),B(t,x,z),0)$, the divergence is zero and the convective term is $(0,A\partial_xB,0)$. The pressure can be constant. The equations reduce to

$$
A_t=\nu A_{zz},\qquad B_t=\nu(B_{xx}+B_{zz})-A B_x.
$$

Set $A=e^{-\nu t}\sin z$ and write $B=\operatorname{Im}(e^{ix}q(t,z))$. It suffices to solve

$$
q_t=\nu(q_{zz}-q)-iAq,\qquad q(0,z)=1+s e^{iz}.
$$

For every nonnegative integer $m$, $H^m(\mathbb T;\mathbb C)$ carries the strongly continuous contraction semigroup $S(t)=e^{\nu t(\partial_z^2-1)}$, defined by Fourier multipliers $e^{-\nu(k^2+1)t}$. Multiplication by $A(t,\cdot)$ is a bounded operator on $H^m$, uniformly for $t\ge0$, by the product rule and the explicit bounds on the spatial derivatives of $A$. On a short interval $[a,a+\delta]$ the Duhamel map

$$
q(t)\longmapsto S(t-a)q(a)-i\int_a^t S(t-\tau)A(\tau)q(\tau)\,d\tau
$$

has Lipschitz constant at most $\delta\sup_{\tau\ge0}\|A(\tau)\cdot\|_{H^m\to H^m}$ on $C([a,a+\delta],H^m)$. Choosing $\delta$ so this constant is less than one and iterating gives a global mild solution in every $H^m$. Uniqueness in $H^0$ identifies these solutions. The Fourier description gives the generator $\nu(\partial_z^2-1)$ on $H^{m+2}$ as a subspace of $H^m$. The solution and integrand are continuous in $H^{m+2}$, so differentiating the Duhamel formula in $H^m$ gives the equation, with a right derivative at zero. Iterating the equation gives all time derivatives in every $H^m$. Sobolev embedding yields a smooth periodic solution up to the initial time. This construction gives each smooth Navier–Stokes flow directly. The $z$-mean of $A$ and the $x$-mean of $B$ vanish at each time.

### Covariance and its initial derivative

Only the $(x,z)$ variables enter these velocities, so normalized integration over $y$ contributes a factor of one. For integer wavevectors $k,l\in\mathbb Z^2$ with $k+l\ne0$, the product-to-sum formula and the vanishing average of each nonconstant exponential give

$$
\left\langle \sin(k\cdot\xi)\sin(l\cdot(\xi+h))\right\rangle
=\tfrac12\,\mathbf 1_{k=l}\cos(l\cdot h).
$$

All wavevectors used below lie in $\{(0,1),(1,0),(1,1),(1,-1),(1,2)\}$, so the condition holds between any two of them. The $(0,1)$ mode appears in the first component and the $(1,0),(1,1)$ modes in the second. Off-diagonal entries therefore vanish initially, and the two second-component diagonal contributions have weights $1$ and $s^2=1$. This gives the displayed full tensor.

The smooth integrand and its time derivative are uniformly bounded on a compact time interval times the torus. Hence differentiation at $t=0$ may pass through the spatial average. At time zero the first component has $A_t=-\nu\sin z$. The second component has

$$
\begin{aligned}
B_t={}&(-\nu+s/2)\sin x+(-2\nu s-1/2)\sin(x+z)\\
&+\tfrac12\sin(x-z)-\tfrac{s}{2}\sin(x+2z).
\end{aligned}
$$

In this formula the diffusion contributes $-\nu\sin x-2\nu s\sin(x+z)$. The other terms come from $-\sin z\cos x=\tfrac12\sin(x-z)-\tfrac12\sin(x+z)$ and $-s\sin z\cos(x+z)=\tfrac{s}{2}\sin x-\tfrac{s}{2}\sin(x+2z)$.

The two new wavevectors are orthogonal to all of the initial modes. The differentiated product includes one contribution from each ordering of an initial mode and its time derivative. For a matching mode their sum is the product of the two amplitudes times the cosine of the displacement phase. Thus

$$
\partial_t\operatorname{tr} C_s(0,h)=
-\nu\cos h_z-\nu\cos h_x-2\nu\cos(h_x+h_z)
+\tfrac{s}{2}\bigl(\cos h_x-\cos(h_x+h_z)\bigr).
$$

At $h=(0,0,\pi)$, the three cosine values are $-1,1,-1$, respectively. The off-diagonal time derivatives also vanish by the separation of the first-component wavevector from the second-component wavevectors. The derivative difference tensor at arbitrary separation is therefore

$$
\partial_t(C_+-C_-)(0,h)=e_y\otimes e_y\bigl(\cos h_x-\cos(h_x+h_z)\bigr).
$$

## Homogeneous isotropic extension

View the periodic solutions as smooth lifts to $\mathbb R^3$. Let $Q$ have normalized Haar law on $O(3)$ and let $a$ have uniform law on $\mathbb T^3$, independently. Set

$$
U_s(t,X)=Q\,u_s(t,Q^\top X+a).
$$

Each realization solves the same unforced equations with constant pressure by orthogonal and translation invariance. Translation by $b$ changes $a$ to $a+Q^\top b$ modulo the torus, preserving the conditional law given $Q$. Applying a deterministic orthogonal transformation to the field and its coordinates left-multiplies $Q$, preserving Haar law. Thus the joint field law is spatially homogeneous and isotropic, including reflections. It has zero mean and finite mean energy density. The realizations are bounded periodic lifts in rotated coordinates, and the ensembles evolve in time.

The ensemble has a translation-invariant random orientation. The spatial trace correlation of one initial realization can be obtained by averaging over expanding cubes. The average of each nonconstant Fourier exponential tends to zero, leaving the three initial cosine modes with rotated wavevectors. The only spectral line of wavevector length $\sqrt{2}$ is the unoriented line through $Q(e_x+e_z)$. This line is recoverable from the correlation of one realization and is unchanged by translations. Its unit direction $n_*$ satisfies $|n_*\cdot e_z|>1/2$ with probability $1/2$. This nontrivial translation-invariant event proves that the ensemble is nonergodic under translations.

Its covariance is $\mathbb E_Q[Q C_s(t,Q^\top h)Q^\top]$. The initial tensors agree by the periodic identity. The periodic solutions and their first time derivatives are bounded uniformly on compact time intervals, and orthogonal transformations preserve vector norms. Dominated convergence applied to the time difference quotients justifies differentiation under both averages at zero.

Let $e$ be a unit vector and $r\ge0$. For longitudinal covariance $L_s(t,r)=e^\top \mathbb E[U_s(t,X)\otimes U_s(t,X+re)]e$, the derivative difference is

$$
\partial_t(L_+-L_-)(0,r)
=\mathbb E\bigl[n_y^2(\cos(rn_x)-\cos(r(n_x+n_z)))\bigr],
\qquad n=Q^\top e.
$$

The vector $n$ is uniform on the unit sphere. For either of the wavevectors $e_x$ and $e_x+e_z$, $\mu=n\cdot k/|k|$ is uniform on $[-1,1]$, and the conditional average of $n_y^2$ is $(1-\mu^2)/2$ because $k\perp e_y$. It follows that the difference is $F(r)-F(\sqrt2 r)$, where

$$
F(a)=\tfrac14\int_{-1}^1(1-\mu^2)\cos(a\mu)\,d\mu
=\frac{\sin a-a\cos a}{a^3}\quad(a\ne0),\qquad F(0)=\tfrac13.
$$

Expanding the cosine under the integral gives $F(a)=\tfrac13-a^2/30+a^4/840+O(a^6)$, hence the split is $r^2/30-r^4/280+O(r^6)$. For $0<r\le\pi/\sqrt2$, the corresponding integrand difference is strictly positive on $0<|\mu|<1$ by monotonicity of cosine on $[0,\pi]$, so the gap is strictly positive on this interval.

## Relation to prior work and the official target

The initial fields satisfy $u_-(0,X)=-u_+(0,X+(\pi,0,\pi))$. The phase choice realizes the established velocity-reversal mechanism. Quadratic statistics survive reversal, while the cubic contribution to their initial derivative changes sign. The Kármán–Howarth equation already exhibits the role of third-order correlations in homogeneous isotropic turbulence. Reversal and the associated energy-transfer response have been studied in direct numerical simulations, including isotropic settings. [Kármán and Howarth (1938)](https://doi.org/10.1098/rspa.1938.0013) · [Fang et al.](https://arxiv.org/abs/1112.0659) · [Liu et al. (2021)](https://doi.org/10.1007/s10483-021-2767-7)

Kang, Protas, and Bustamante express the three-dimensional spectral energy flux as a sum of cubic Fourier products and make its triad-phase dependence explicit in §3.2.2, Eqs. (25) and (29). Biferale, Buzzicotti, and Linkmann give the two-dimensional, three-component equations with a passive out-of-plane velocity in Eq. (2) and its Fourier triad equation in Appendix B, Eq. (B4). Here the in-plane flow is the shear $A(t,z)e_x$ and the passive component is $B(t,x,z)e_y$. The contribution is the explicit periodic three-mode covariance calculation, the longitudinal derivative formula $F(r)-F(\sqrt{2}r)$ for the homogeneous isotropic ensemble that is nonergodic under translations, and the conditional Lean theorem stated below. Priority for these particular formulas is unclaimed. [Kang, Protas, and Bustamante (2021)](https://arxiv.org/html/2105.09425v1#S3.SS2.SSS2) · [Biferale, Buzzicotti, and Linkmann (2017)](https://arxiv.org/pdf/1706.02371#page=15)

One signed observation separates the two initial states even after a translation. With Fourier convention $\widehat f(k)=\langle f(\xi)e^{-ik\cdot\xi}\rangle$, the product $\widehat A(0,1)\widehat B(1,0)\overline{\widehat B(1,1)}$ is $-is/8$. The translation phases cancel because $(0,1)+(1,0)=(1,1)$. This cubic observation retains the sign that the initial covariance loses.

OpenRSI PC-714 calls for a controlled high-Reynolds-number reduction from Navier–Stokes yielding second-order correlations, spectra, and interscale energy transfer, or a first-principles determination of Reynolds stresses. The pair rules out a single instantaneous covariance-only closure valid over the periodic class, with a worst-case trace error bound independent of viscosity. The ensemble proof gives a corresponding obstruction at every fixed $0<r\le\pi/\sqrt2$ in the specified spatially homogeneous isotropic class on $\mathbb R^3$, with finite mean energy density. A controlled reduction in a developed turbulent regime or a qualifying Reynolds-stress derivation remains open. The catalog specifies expert review and provides no official checker. [OpenRSI PC-714](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000714) · [Pinned catalog entry](https://github.com/OpenRSI-Foundation/physics-commons/blob/bab20ef36737ebf87b3208d31dbca4178964b66c/problems/index.csv#L574) · [Zambrano and Duraisamy](https://doi.org/10.1017/jfm.2026.11485) · [De Lellis and Székelyhidi](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/RSTA_CamilloLaszlo.pdf)

## Formal statement and replay

`ATUF.PC714.periodic_layered_covariance_split` assumes $\nu>0$ and two layered fields with the specified initial data for $s=+1$ and $s=-1$. Their pointwise right derivatives at zero satisfy the layered heat equation for $A$ and the advection–diffusion equation for $B$. Each component and its time derivative are jointly continuous on $t\ge 0$, with the specified pointwise time derivative taken within $[0,\infty)$. Under these hypotheses, Lean proves equality of the full normalized initial covariance tensor at every separation and computes the right time derivatives of its trace at $(0,0,\pi)$. The analytic argument constructs the smooth layered Navier–Stokes solutions and gives the homogeneous isotropic extension. [Lean theorem](../ATUF_PC714.lean)

From the root of a clean repository checkout, have Git, Python 3.9 or later, Bash, and elan available. The initial pinned dependency installation uses network access. The standalone README gives the steps for checking the package hashes, installing Lean 4.19.0, and capturing the verification transcript. [Standalone README](../README.md) · [elan installation](https://lean-lang.org/install/)

```bash
cd research/openrsi/pc-714
sha256sum -c SHA256SUMS.txt
elan toolchain install leanprover/lean4:v4.19.0
set -o pipefail
bash verify.sh 2>&1 | tee check_output-replay.txt
python3 -I review-periodic-fourier.py
```

The script runs the default Lake build and the named `ATUF_PC714` build, checks the pinned Mathlib v4.19.0 and transitive dependency revisions against the manifest, and prints the theorem and axiom audit. The optional isotropic arithmetic replay uses SymPy 1.14.0.
