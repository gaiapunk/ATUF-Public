# Isotropic Einstein–Vlasov compactness at most 0.498647

Let a nontrivial regular static spherical Einstein–Vlasov equilibrium have unit particle mass and a nonnegative energy distribution $f=\phi(E)$ vanishing above $0<E_0<1$. For the usual areal radial coordinate the solution satisfies
$$
\frac{2m(r)}r \le \frac{498647}{10^6}<\frac12\qquad(r>0).
$$
The argument below handles measurable energy distributions with finite central density, including unbounded profiles for which a pointwise differentiation assumption at the center would need justification. The metric and mass must satisfy the static spherical field equations, locally absolutely continuously away from the center, with finite central lapse. The finite central density and finite central lapse hold for the regular classical equilibria in PC-25. Asymptotic flatness and the compact spatial support used in that statement are consistent with the proof.

## Reducing the full equilibrium

Write the static metric as $-e^{2\mu(r)}dt^2+(1-2m(r)/r)^{-1}dr^2+r^2d\omega^2$ and use a local orthonormal frame for particle velocities. The conserved energy is $E=e^{\mu(r)}\sqrt{1+|v|^2}$. With $y=\log E_0-\mu$, $c=e^{-y}$, $q=E/E_0$, and $\Phi(q)=\phi(E_0q)$, the density and isotropic pressure are
$$
\rho(y)=4\pi e^{4y}\int_0^1\Phi(q)q^2(q^2-c^2)_+^{1/2}\,dq,
\qquad
p(y)=\frac{4\pi}{3}e^{4y}\int_0^1\Phi(q)(q^2-c^2)_+^{3/2}\,dq .
$$
These formulas follow by angular integration of
$f\sqrt{1+|v|^2}$ and $f|v|^2/(3\sqrt{1+|v|^2})$, respectively, and the radial substitution $|v|=\sqrt{q^2-c^2}/c$. On a regular static areal chart the Einstein equations are
$$
m'=4\pi r^2\rho(y),\qquad
-y'=\mu'=\frac{m/r^2+4\pi r p(y)}{1-2m/r},\qquad m(0)=0.
$$

In particular $y$ is nonincreasing. The density kernel is nondecreasing in $y$ pointwise, so $\rho$ is nonincreasing with radius and its central value $\rho_c$ is positive. Both center moments are finite by regularity, and $p_c>0$ because the nonnegative ordinary density has positive mass where $q>e^{-y_c}$. This positivity criterion also gives $p>0$ whenever $\rho>0$. The profiles are continuous for $y\le y_c$ by dominated convergence with the center density kernel. The matter radii form an initial interval, possibly with the endpoint included as a support point of zero density. Thus the proof also covers a nominal cutoff $E_0$ strictly above the essential cutoff of $\phi$.

## Moment inequality with measurable $\phi$

For each $q>0$, the density kernel $e^{4y}q^2(q^2-e^{-2y})_+^{1/2}$ is absolutely continuous on bounded intervals and has nonnegative derivative. At its threshold this follows by the integrability of $s^{-1/2}$. Its integral against nonnegative $\Phi$ is therefore absolutely continuous on every bounded interval below and including $y_c$, by writing the kernel increments as derivative integrals, applying Tonelli, and using finiteness at $y_c$. This also justifies differentiation a.e. in $y$. The same reasoning gives $p_y=\rho+p$ a.e., although the barrier uses only the density derivative.

Put $C=4\pi e^{4y}$ and let $d\nu=\Phi(q)\sqrt{q^2-c^2}\,\mathbf1_{q>c}\,dq$. On the matter interval the derivative identity is
$$
\rho=C\int q^2\,d\nu,\qquad
3p=C\int (q^2-c^2)\,d\nu,\qquad
\rho_y-3\rho=C\int \frac{q^4}{q^2-c^2}\,d\nu.
$$
Cauchy–Schwarz gives $\rho_y\ge 3\rho+\rho^2/(3p)$ wherever $p>0$ and the derivative exists. These identities apply a.e. in $r>0$ inside matter because $-y'(r)>0$ is bounded away from zero on compact positive-radius intervals there, as $m>0$. The radial moment profiles are locally absolutely continuous. Where $\rho=0$ the mass is constant.

## The two-dimensional comparison

Set $x=2m/r>0$, $a=4\pi r^2\rho$, $b=4\pi r^2p$, $w=a/x$, and $v=3/2-w$. Dots denote derivatives in $\log r$. The mean density $\overline\rho(r)=3r^{-3}\int_0^r\rho(s)s^2ds$ bounds the pointwise density from above, so $w=(3/2)\rho/\overline\rho\in[0,3/2]$ and $v\in[0,3/2]$. The equations and moment inequality give, inside matter,
$$
\dot x=x(2w-1),\qquad
\dot a\le 2a-\left(3a+\frac{a^2}{3b}\right)\frac{x/2+b}{1-x}.
$$
Expanding the coefficient and applying $U+V\ge2\sqrt{UV}$ to $3b$ and $ax/(6b)$ gives
$$
\left(3+\frac a{3b}\right)(x/2+b)
\ge 3x/2+a/3+\sqrt{2ax}=x\left(3/2+w/3+\sqrt{2w}\right).
$$
Thus, for $v<1$ (a subregion of matter), set $F(v)=2-v/3+\sqrt{3-2v}$ to obtain
$$
\dot x=2x(1-v),\qquad
\dot v\ge (3/2-v)\left[\frac{xF(v)}{1-x}-2v\right].
$$
For $v\ge1$, including the vacuum where $w=0$, $\dot x\le0$.

## Entering the invariant region at the center

Let $L=3\rho_c+\rho_c^2/(3p_c)$ and $D=4\pi(\rho_c/3+p_c)$. Since $\rho,p$ are continuous at the center and $x\to0$, the static equation gives $-y'(r)/r\to D$. For every $\varepsilon>0$ sufficiently small, throughout a sufficiently small center interval where $p>0$ the matter inequality is $\rho_y\ge L-\varepsilon$ almost everywhere and $-y'(r)\ge(D-\varepsilon)r$. Integrating twice yields, for $0<s<r$ within that interval,
$$
\rho(s)-\rho(r)\ge\tfrac12(L-\varepsilon)(D-\varepsilon)(r^2-s^2),\qquad
\overline\rho(r)-\rho(r)\ge\tfrac15(L-\varepsilon)(D-\varepsilon)r^2 .
$$
Because $v=\tfrac32(\overline\rho-\rho)/\overline\rho$ and $x=(8\pi/3)\overline\rho r^2$, with $\beta=p_c/\rho_c>0$ this gives
$$
\liminf_{r\downarrow0}\frac{v}{x}\ge
\frac9{80\pi}\frac{LD}{\rho_c^2}
=\frac3{20}(1+3\beta)(3+(3\beta)^{-1})
\ge \frac3{10}(2+\sqrt3).
$$
The last step applies the arithmetic-geometric mean inequality to $9\beta$ and $1/(3\beta)$.

## Rational invariant graph

Define
$$
10^6g(v)=895489v-504013v^2+248698v^3-430316v^4
 +1119493v^5-1860723v^6+1569695v^7-539676v^8 .
$$
The exact rational certificate in the Lean proof establishes that $g'>0$ on $[0,1]$, that $g(1)=498647/10^6$, and that
$$
P(v)=g'(v)(3/2-v)\big[g(v)F(v)-2v(1-g(v))\big]
    -2g(v)(1-v)(1-g(v))\ge0\qquad(0\le v\le1).
$$
In fact $P(v)/v>0$, interpreted by continuity at zero. The numerical ODE and polynomial fitting were used to find coefficients. The verification uses rational arithmetic throughout.

The shorter certificate uses
$$
s(v)=\frac{1731622-591976v-38728v^2-100928v^3}{10^6}
$$
as a lower bound for $\sqrt{3-2v}$. The exact calculation proves $s(v)>0$ and $3-2v-s(v)^2>0$ on $[0,1]$, the latter by inspecting rational Bernstein coefficients on each half. Monotonicity of $g$ and $g(0)=0$ ensure the replacement can only decrease $P$. After dividing by $v$, the substituted expression is a rational polynomial with positive Bernstein coefficients on $[0,1/2]$, $[1/2,3/4]$, and $[3/4,1]$. For a power polynomial $\sum_k a_k v^k$ on the unit interval, the script uses the Bernstein coefficients $b_i=\sum_{k\le i}a_k {i\choose k}/{n\choose k}$ and subdivides by exact de Casteljau bisection. The Lean certificate verifies the equivalent three expanded identities, the respective positive lower bounds, and the real square-root inequality.

Also $g'(0)\tfrac3{10}(2+\sqrt3)>1$, already verified by the rational lower bound $\sqrt3>1.732$. The center estimate and $v\to0$ now give $x<g(v)$ for all sufficiently small positive $r$.

To extend this comparison, let $z=x-g(\min(v,1))$. For $v<1$ and $x<1$,
$$
\dot z\le H(x,v)=
2x(1-v)-g'(v)(3/2-v)\left[\frac{xF(v)}{1-x}-2v\right],
$$
and $H(g(v),v)=-P(v)/(1-g(v))\le0$. At points with $z>0$ and $0\le v<1$, the function $x/(1-x)$ is increasing, while $g'(v)(3/2-v)F(v)\ge0$. Hence
$$
\dot z\le H(x,v)\le H(g(v),v)+2(x-g(v))(1-v)\le 2z.
$$
For $v\ge1$, the derivative of the capped graph is zero a.e. and $\dot x\le0$. The capped graph and $z$ are locally absolutely continuous, so $\dot z_+\le 2 z_+$ almost everywhere, and Grönwall propagates $z_+=0$ from the center. The resulting bound $x\le g(1)<1/2$ applies throughout the static chart. If one stops the chart at a first putative $x=1$, continuity and the same strict bound exclude this endpoint. In a vacuum exterior $x=2M/r$ decreases. This proves the claimed inequality at every positive radius.

## The formal statement and physical hypotheses

Represent the energy profile by the measure \(d\eta=4\pi\Phi(q)\mathbf 1_{0<q\le1}\,dq\), with the nonnegative measurable function \(\Phi(q)=\phi(E_0q)\). The energy substitution in the first section exactly gives the density and pressure kernels in Lean. Finite physical density at the regular center gives the finite upper kernel moment. This controls all lower potentials, even when the energy profile is unbounded. The scaled cutoff gives the measure support hypothesis, and a nontrivial matter distribution has positive density at some positive radius. The regular areal chart gives continuous \(m,y\), \(m(0)=0\), and \(2m/r<1\) from the positive radial metric coefficient. The static spherical equations above give the two radial derivatives on \(r>0\). Time normalized at infinity gives \(y\to\log E_0<0\). [Rein §2.3](https://arxiv.org/html/2305.02098v1#S2.SS3) · [Rein §3](https://arxiv.org/html/2305.02098v1#S3)

The Lean proof in [`submission/Solution.lean`](submission/Solution.lean) establishes the rational bound from the normalized radial hypotheses. It uses the integrated mass equation, the punctured radial primitives, and the center estimates to propagate the barrier through the matter interval. The cutoff and asymptotic lapse give the exterior vacuum. The physical-momentum adapter derives those hypotheses from the frozen state. Its entry point `isotropic_compactness_lt_half` states the official strict half-bound for every positive radius.

## Prior work and verification

Gerhard Rein’s review gives the field equations and poses the half-compactness bound. OpenRSI D38 reports a related $0.49963$ bound for its continuous-profile class. The present proof uses a rational barrier and establishes the official PC-25 statement. [Rein §8](https://arxiv.org/html/2305.02098v1#S8) · [D38](https://openrsi.foundation/openrsi-physics/#D38) · [D38 benchmark](https://openrsi.foundation/openrsi-physics/#task-frontier-einstein-vlasov-buchdahl) · [PC-25](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000025)

See the [verification report](log.md) for the pins and replay commands.
