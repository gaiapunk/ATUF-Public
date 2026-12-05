# Rapid calibration and stationary entrance flux

Write \(I\) for the absolute intensity, \(D\) for the common constant diffusivity, and \(b_h\) for the two constant drifts. Assume bounded continuous periodic nonnegative switching rates and positive stationary mass in each sheet. This supplies the positive densities used below. Elliptic regularity needs continuous classical stationary densities with two derivatives; smooth coefficients in the original derivation give smooth densities. The occupation adjoint is independent of the physical sheet involution. The rapid comparison uses no positive rate lower bound.

## 1. The observed transforms

A successful passage runs from the last contact with its starting site to the first contact with a different site. A depth-two mark records three colors \(c_0,c_1,c_2\), passage durations \(p_1,p_2\), and the residence gap \(R\) between them. Write \(I_1(\lambda)\) for the integral of \(e^{-\lambda p_1}\) against the depth-two frequency measure. Each first passage has exactly one successor, so this is the transform of the unnormalized single-passage intensity. Define
\[
\begin{split}
I_{\mathrm{ret}}(\lambda)&=\int {\bf1}_{c_0=c_2} e^{-\lambda(p_1+R+p_2)}\,dI,\\
I_{\mathrm{str}}(\lambda)&=\int {\bf1}_{c_0\ne c_2} e^{-\lambda(p_1+R+p_2)}\,dI,
\end{split}
\]
where \(I\) is the stationary marked frequency measure, in events per unit time. The different-neighbor condition makes the first indicator a backtrack and the second a continuation in the original direction. In particular these tests require neither absolute site labels nor oriented steps in the observed record.

The counts have finite intensity. After any first arrival at a distinct milestone, the next different-site hit needs visible displacement \(a\) in the lifted coordinate. For small \(\delta>0\), bounded drift and the Brownian maximal inequality give a uniform bound strictly below one on its probability of occurring by \(\delta\). For some \(s>0\) this gives a uniform conditional bound \(q<1\) on the transform at \(s\) of the interarrival time. The strong Markov property then bounds the probability of \(n\) further arrivals by time \(T\) by \(e^{sT}q^n\). On a finite circle the diffusive process reaches a next distinct site almost surely, and the stationary measure counts pairs with no end-of-window restriction.

The stationary mean measure on time and marks factors as Lebesgue time times the mark intensity. Shifting an anchor by any finite translation-covariant offset, using the joint stationary measure with that offset included as a mark, preserves the mark intensity. In particular one may use first arrival at the middle site as anchor. The first hit of a different site from that middle site takes exactly \(R+p_2\). It includes every failed excursion from the middle site up to the successful departure.

## 2. Physical-time entrance flux

Write \(\rho_h(x)\) for the stationary densities with respect to physical length and counting measure on the two states, normalized by \(\sum_h\int_0^L\rho_h(x)\,dx=1\). They are strictly positive and solve the classical stationary equations. One way to see this is to use the weak stationary elliptic system, then one-dimensional elliptic regularity and continuity of the rates. A state of positive stationary mass has a uniform positive density lower bound at any fixed positive time from the paths with no switch, using the circle heat kernel with drift and the survival lower bound from bounded rates. Both states have positive stationary mass by hypothesis.

Fix a starting site \(x_i\), orientation \(s\in\{-1,1\}\), and coordinate \(r=s(X-x_i)\) on the lift. In these coordinates the first leg succeeds by exiting \((0,a)\) at \(a\). Fix a bounded payoff \(g(h)\in[0,1]\) at this exit and discount the first passage by \(\zeta>0\). Let \(u_\zeta(r,h)\) be the corresponding killed transform with boundary values \(0,g\). The stationary intensity \(F(\zeta;g)\) of this oriented first passage with the payoff is
\[
F(\zeta;g)=D\sum_h\rho_h(x_i)\,\partial_r u_\zeta(0,h). \tag{1}
\]

To prove (1), let \(V_\zeta\) be the backward conditional transform of exiting at 0, with boundary values \(1,0\). The backward conditional process uses the stationary adjoint in the measure \(\rho_h(x_i+sr)\,dr\). It can be used for this occupation argument independently of physical parity. Differentiating the intensity in \(\zeta\) inserts the duration \(p_1\), which distributes weight over the interior of the first passage. Conditioned on the microscopic state at an interior time, past and future are independent. Membership in this oriented passage means the backward exit is at 0 and the forward exit is at \(a\). Integrating over stationary interior positions gives
\[
-\partial_\zeta F(\zeta;g)=
\int_0^a \sum_h \rho_h(x_i+sr)V_\zeta(r,h)u_\zeta(r,h)\,dr. \tag{2}
\]
The intensity is finite and \(p_1e^{-\zeta p_1}\) is locally bounded in \(\zeta>0\), which justifies differentiation.

For two discounts, put \(U=u_{\zeta_1}-u_{\zeta_2}\). Its two boundary values vanish and \((\mathcal L-\zeta_2)U=(\zeta_1-\zeta_2)u_{\zeta_1}\) in the oriented coordinate. Integrating against \(\rho V_{\zeta_2}\) leaves the boundary term \(-D\sum_h\rho_h(x_i)\partial_rU(0,h)\). The switching terms cancel by adjointness. The drift term and the derivative of \(\rho V_{\zeta_2}\) produce zero boundary terms because \(U=0\). Dividing by \(\zeta_1-\zeta_2\) and passing to equality of the two discounts gives the derivative in (2) for the right side of (1). The intensity vanishes at infinite discount since \(p_1>0\). The derivative flux also vanishes there, by the driftless comparison below with \(g\le 1\). This fixes the integration constant.

For the two-leg transforms, take \(g(h)\) to be the future transform of the first exit of \((0,2a)\) starting at \(a,h\), with boundary endpoint 0 or \(2a\) as appropriate. This is a killed Dirichlet transform for the full intervening duration \(R+p_2\). The strong Markov property uses the actual hidden state at arrival. Equation (1) holds by varying the first discount with \(g\) fixed and setting both discounts equal afterwards.

## 3. Rapid passages recover two moments of the drift magnitude

Let \(K_\ell(q)=\sqrt q/\sinh(\ell\sqrt q)\) for \(q>0\). For any of the three passage tests, the driftless reference transform starting at \(r\in(0,a)\) has the form
\[
B_{\ell}(\lambda,r)=\frac{\sinh(r\sqrt{\lambda/D})}{\sinh(\ell\sqrt{\lambda/D})}.
\]
For a single passage \(\ell=a\), by the killed equation \(D u''=\lambda u\). For a two-leg passage, the second-leg transform to either specified boundary is \(\sinh(a\sqrt{\lambda/D})/\sinh(2a\sqrt{\lambda/D})\). Multiplication of the first and second factors gives \(\ell=2a\). The entrance derivative of \(B_\ell\) is \(K_\ell(\lambda/D)\). The final displacement coordinate \(d\) is \(a\) for the single passage, 0 for a backtrack, and \(2a\) for a continuation.

Use this driftless Brownian visible process as the change-of-measure reference and keep the same hidden jump mechanism. Conditional on the reference visible path, the hidden chain has rates \(k_h(x_i+sX_t)\) and is driven by independent Poisson marks. Here \(X_t\) in the path integrals denotes the oriented lift starting at \(r\). If \(N_t\) counts switches, its conditional law is dominated by a Poisson variable with parameter \(t\max_h\|k_h\|_\infty\). For \(\phi_h=sb_h/(2D)\), the drift likelihood is
\[
Z_T=\exp\!\left(\int_0^T\phi_{H_{t-}}\,dX_t
             -D\int_0^T\phi_{H_t}^2\,dt\right).
\]
The change of measure on bounded horizons preserves the jump intensities, since the density is a continuous stochastic exponential and has zero covariation with the compensated jump martingales. Stopping first on bounded horizons and then taking their increasing union gives the weighted exit transform. The reference stopping times are determined by the visible path, and the successful parts lie in a bounded strip.

Integration by parts rewrites the stochastic integral as an endpoint term minus the sum of \(X_t\) times the jumps of \(\phi_H\). On no switch it is exactly \(\phi_h(d-r)\). On \(N_T\ge1\) its absolute value is bounded by \(C(1+N_T)\). Poisson domination bounds the contribution of that event by \(CTe^{CT}\). The no-switch probability differs from one by at most \(CT\), and the no-switch drift-square factor differs from one by at most \(CT\). Consequently, uniformly in the successful visible paths and starting states,
\[
\left|\mathbb E[Z_T\mid X_{[0,T]}, H_0=h]-e^{\phi_h(d-r)}\right|
\le C T e^{CT}.
\tag{3}
\]
For the flux in (1), \(0\le u_{\zeta,g}\le u_{\zeta,1}\) for a payoff \(g\in[0,1]\). The first-leg estimate with payoff one gives \(u_{\zeta,1}(r,h)\le C B_a(\zeta-C,r)\) at sufficiently large \(\zeta\). Hence the boundary derivative in (1) tends to zero as \(\zeta\to\infty\).

For any of the three tests, multiply (3) by the time discount and integrate. The error is bounded by \(C[-\partial_\mu B_\ell(\mu,r)]_{\mu=\lambda-C}\). Dividing by \(r\) and taking \(r\downarrow0\) evaluates that bound as \(C[-\partial_\mu K_\ell(\mu/D)]_{\mu=\lambda-C}\), using the explicit formula for \(B_\ell\). For fixed shift \(C\),
\[
\frac{K_\ell((\lambda-C)/D)}{K_\ell(\lambda/D)}\longrightarrow1,
\qquad
-\partial_\lambda\log K_\ell(\lambda/D)=O(\lambda^{-1/2}).
\]
Thus each boundary derivative divided by \(K_\ell(\lambda/D)\) tends to \(e^{\phi_h d}\). This comparison takes the spatial entrance limit at fixed sufficiently large \(\lambda\) before sending \(\lambda\) to infinity.

The summed one-passage transform has logarithmic slope
\[
\lim_{\lambda\to\infty}\lambda^{-1/2}\log I_1(\lambda)=-a/\sqrt D,
\]
because its leading coefficient is finite and strictly positive. Exact matching identifies \(D=D_0\). Set \(\theta_h=ab_h/(2D_0)\), \(\theta_0=av/(2D_0)\), and \(W=\sum_{i,h}\rho_h(x_i)\). Summing (1) in sites and both orientations now yields
\[
\begin{array}{c|c}
\text{observable and normalization} & \text{large-discount limit}\\ \hline
I_{\mathrm{ret}}/(2D_0 K_{2a}(\lambda/D_0)) & W\\
I_1/(2D_0 K_a(\lambda/D_0)) & \sum_{i,h}\rho_h(x_i)\cosh\theta_h\\
I_{\mathrm{str}}/(2D_0 K_{2a}(\lambda/D_0)) & \sum_{i,h}\rho_h(x_i)\cosh(2\theta_h).
\end{array}
\]
The target gives \(1/a\), \(\cosh\theta_0/a\), and \(\cosh(2\theta_0)/a\), respectively. In particular the absolute return intensity calibrates \(W=1/a\) in these limits. Set \(w_h=\sum_i\rho_h(x_i)/W>0\) and \(C_h=\cosh\theta_h\). Equality of the remaining limits gives
\[
\sum_h w_h C_h=\cosh\theta_0,\qquad
\sum_h w_h C_h^2=\cosh^2\theta_0,
\]
using \(\cosh(2u)=2\cosh^2u-1\). The variance is zero. Hence \(C_h=\cosh\theta_0\) for each state, and strict increase of \(\cosh\) on the nonnegative half-line gives \(b_h^2=v^2\). The sign remains unidentifiable from these three statistics.
