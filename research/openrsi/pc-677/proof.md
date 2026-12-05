# Sharp dissipation from depth-two timing on a switching Brownian circle

## Theorem

Fix a circle of length \(L=Ma\), with \(M\ge3\), \(a>0\), and milestones \(x_i=ia\bmod L\). The two neighbors of every milestone have different colors. This includes the six-color Euler sensor of OpenRSI issue #13. The reference is stationary circle Brownian motion of drift \(v\) and diffusivity \(D_0>0\).

A stationary competitor has two occupied sheets and generator
\[
(\mathcal L f)_h=D f_h''+b_h f_h'+k_h(x)(f_{\bar h}-f_h).
\]
The diffusivity \(D>0\) is common and constant, the sheet drifts \(b_h\) are constant, and the switching rates \(k_h\) are continuous, nonnegative, and periodic. Fix a sheet involution \(\chi\), either identity or swap. Physical time reversal keeps the position coordinate and reverses its time order. At interior times the reversed sheet is \(\chi(H_{(T-t)-})\), with endpoints chosen for a right-continuous path. Let \(P_T\) be the stationary microscopic window law, \(\mathcal R_\chi P_T\) its physical reverse, and define the microscopic entropy rate in nats per unit physical time by \(\liminf_{T\to\infty}T^{-1}\mathrm{KL}(P_T\Vert\mathcal R_\chi P_T)\).

Assume exact equality of the full absolute depth-two marked intensity. Each mark is \((c_0,c_1,c_2,p_1,R,p_2)\). A successful travel time \(p_j\) starts at the last contact with its departure site and ends at the first hit of a different site. The intervening residence \(R\) runs from arrival at the middle site to the last contact there before the second travel. Absolute intensity includes the total count per unit physical time.

Then \(D=D_0\) and \(b_h^2=v^2\) on both sheets. If every physical gap has positive integrated \(k_++k_-\), the two drifts have a common sign for \(v\ne0\), and
\[
\mathrm{KL}(P_T\Vert\mathcal R_\chi P_T)\ge T v^2/D_0,\qquad
\sigma\ge v^2/D_0 .
\]
The exact witness attains equality at every horizon \(T>0\). The same result holds in a separate subclass allowing inactive gaps, under the spectral separation condition in §5.

## 1. Actual passage intensity and rapid calibration

The fixed-time no-switch kernel dominates a positive multiple of the constant-drift circle heat kernel on each occupied sheet. Stationarity therefore gives strictly positive densities \(\rho_h\). The weak stationary equations and one-dimensional regularity give continuous classical densities. Bounded rates permit the usual marked-Poisson construction and the joint strong Markov property.

Count depth-two words at the first arrival at the middle site. Uniform small-time displacement bounds give finite expected counts on compact windows. Another translation-covariant anchor gives the same absolute intensity by stationary time–mark factorization. For a fixed terminal payoff \(g\) and discount \(q>0\), let \(u_q\) solve the oriented killed equation on a gap with boundary data \(0,g\). The stationary entrance intensity is \(D\,\rho(x_i)^\top u_q'(0)\). To see this, differentiating the intensity in \(q\) inserts its successful duration. Stationary occupation at an interior point factors into a backward departure transform and the forward transform \(u_q\). Green's identity for the stationary adjoint gives the same derivative for the proposed boundary flux. Both expressions vanish at infinite discount, which fixes the constant. [Entrance-flux calculation](analytic/rapid-calibration.md)

At the actual middle arrival the second time \(R+p_2\) is a first exit from a strip of length \(2a\) started at its center. The colors separate backtrack and straight through \(c_0=c_2\) and \(c_0\ne c_2\). For the one-leg, return and straight transforms use the common discount \(q\). With \(K_\ell(q)=\sqrt{q/D}/\sinh(\ell\sqrt{q/D})\), their logarithmic and leading asymptotics follow by comparison with the driftless killed transform. On a bounded successful path the drift likelihood on the no-switch event is the endpoint phase times a factor \(1+O(t)\). Conditional switch counts under the driftless comparison are dominated by a Poisson variable with mean \(t\max_h\|k_h\|_\infty\). Integration by parts bounds the drift likelihood increment by \(C(1+N)\) with \(N\) switches. The conditional correction is \(O(t e^{Ct})\). Differentiating the explicit driftless transform bounds the normalized entrance error by \(O(q^{-1/2})\). The argument needs bounded rates and includes zeros. [Stopped likelihood and entrance limit](analytic/rapid-calibration.md)

The one-leg slope of \(\log I_1(q)\) on the \(\sqrt q\) scale equals \(-a/\sqrt D\), identifying \(D=D_0\). Put \(W_h=\sum_i\rho_h(x_i)\) and \(\theta_h=ab_h/(2D_0)\). The return, one-leg and straight intensity limits after division by \(2D_0K_\ell(q)\), with \(\ell=2a,a,2a\), are
\[
\sum_h W_h,\qquad
\sum_h W_h\cosh\theta_h,\qquad
\sum_h W_h\cosh(2\theta_h).
\]
The absolute return fixes \(\sum W_h=1/a\). The other two limits and \(\cosh(2u)=2\cosh^2u-1\) give zero weighted variance of \(\cosh\theta_h\). Both weights are positive, so both drift magnitudes equal \(|v|\). This also handles \(v=0\).

## 2. The last-contact residence and three independent clocks

For a fixed middle site, let \(N_s(q)\) be the inward derivative at the center of the return profile on half-gap \(s\), with center matrix \(I\) and outer matrix \(0\). Let \(U_s(\lambda)\) be the derivative of the successful exit profile with the boundary matrices interchanged. For discounts \(q,\lambda>0\), the actual continuation matrix for \(e^{-qR-\lambda p_2}\) to side \(s\) is
\[
J(q)^{-1}U_s(\lambda),\qquad J(q)=-N_-(q)-N_+(q).
\]
First stop at the exit of a small band \((-\epsilon,\epsilon)\). Next stop at the center or at the outer wall of the chosen half-gap. A center return runs the residence clock up to that stop, then restarts in the actual sheet. An outer exit charges the travel clock from the band exit. The expected first band time and its switch probability are \(O(\epsilon^2)\), and the two side matrices tend to \(I/2\). Dividing the stopped renewal equation by \(\epsilon/2\) gives the derivative balance at the center. In the successful trial the band exit tends to the actual last center contact. A null vector of \(J(q)\) would glue the two return profiles into a zero-boundary killed solution, which is zero by the maximum principle. These steps justify the formula without restarting a process at a last exit. [Full stopped renewal](analytic/residence.md)

Combining the continuation with the stationary entrance flux gives a product of the first-gap transfer, \(J(q)^{-1}\), and the final-gap transfer in three independent discounts \(q_1,q,q_2\). Each product uses the actual arrival sheet and keeps the entrance factor \(D\). The record selects the aggregate straight product or its restriction to any ordered color triple.

## 3. Independent high-frequency bands

Assume the drifts are opposite, label them \(+|v|,-|v|\), and set \(\beta=|v|/(2D)\), \(c=v^2/(4D)\). In a common center gauge \(E(x)=\mathrm{diag}(e^{\beta x},e^{-\beta x})\), the equation for \(Eu\) is \(Dz''-(q+c)z+A(x)z=0\), where
\[
A(x)=\begin{pmatrix}-k_+(x)&k_+(x)e^{2\beta x}\\
k_-(x)e^{-2\beta x}&-k_-(x)\end{pmatrix}.
\]
Write \(B\) for the mean of \(A\) on a gap. The mean on the central strip is \(B_R=(B_1+B_2)/2\) using that same gauge on both sides.

For a travel slot take \(q=-D(n\pi/a)^2-c+\eta\). The sine Volterra equation, with \(\omega=n\pi/a\), gives \(Y(x)=\sin(\omega x)I/\omega+O(\omega^{-2})\) for the fundamental started at \(Y(0)=0,\ Y'(0)=I\). At the far wall the free term vanishes. One iteration evaluates the normalized limit
\[
(-1)^{n+1}\omega^2Y(a)\to \frac a{2D}(\eta I-B)
\]
by averaging \(\sin^2(\omega x)\). For the residence slot take \(\omega=n\pi/(2a)\) along odd \(n\). At the midpoint each half has unit-magnitude sine and zero cosine. The logarithmic derivative \(Y'(a)Y(a)^{-1}\) tends to \(a(\eta I-B)/(2D)\) for that half. The physical gauge derivatives cancel when adding the two halves, so \(J\to(a/D)(\eta I-B_R)\). Inverse limits hold locally uniformly off the limiting spectra. The Volterra estimates use bounded matrices, with no positive lower bound on rates. [High-band estimates](analytic/high-bands.md)

Entire dependence of the fundamental matrices and meromorphic inversion continue the measured identity from independently positive discounts, one variable at a time. Passing to the three bands gives
\[
\sum_e D\,u_e^\top(\eta_1 I-B_{e,1})^{-1}
(\eta_R I-B_{e,R})^{-1}(\eta_2 I-B_{e,2})^{-1}w_e
=\frac{C_*}{\eta_1\eta_R\eta_2}.
\]
The start density row \(u_e^\top\) and terminal column \(w_e\) include their boundary gauge factors and are strictly positive. For the aggregate, the scalar reference coefficient is \(C_*=(2D/a)\cosh(a|v|/D)>0\). Each ordered color triple satisfies the same identity with its reference coefficient. [Three-clock factorization](analytic/active-gaps.md)

## 4. Positive total switching on each gap

Every arc and center matrix has a simple real largest eigenvalue and a nonnegative nonzero projection there. This includes a one-way triangular matrix. Freezing the other two shifts at sufficiently large positive real values makes the largest pole in each slot visible with a positive residue. The reference therefore forces all these largest roots to be at most zero. Call a matrix critical when the largest root is zero.

A fully critical straight path has critical matrices on both gaps and their central mean. In the common center gauge the left and right gap matrices have the form
\[
B_s=\begin{pmatrix}-p_s&p_s d_s\\m_s/d_s&-m_s\end{pmatrix},
\qquad p_s,m_s\ge0,\quad p_s+m_s>0,\quad 0<d_L<1<d_R.
\]
Here \(p_s,m_s\) are rate averages. The center determinant is zero, and its numerator
\[
\det(B_L+B_R)=(d_R-d_L)(p_Lm_R/d_R-p_Rm_L/d_L)
\]
forces the nonnegative rows \((m_L,p_Ld_L)\) and \((m_R,p_Rd_R)\) to be proportional. Their line annihilates both gaps and their mean.

The joint zero residue shows that some straight path is fully critical. In the first-slot zero residue, a fully critical path contributes exactly \(C_e/(\eta_R\eta_2)\) with \(C_e>0\), since its first projection has rank one and lands on the common null line. These \(C_e\) exhaust \(C_*\) by the joint residue. Any other path with critical first gap would now give a strictly positive term in a sum equal to zero, by nonnegative Metzler resolvents with positive diagonal at positive shifts. Thus every successor of a critical gap is critical, and propagation makes every gap and intervening center critical.

The common null-row support forces every gap to be bidirectional in integrated rate or every gap to be one-way in the same direction. The latter violates integrated stationary flux balance on the source sheet. In the bidirectional case use the plus factors \(d_i\) in each clockwise departure gauge and \(g=e^{2\beta a}>1\). At center \(x_i\) the factors are \(d_{i-1}/g,d_i\). The common left line gives \((p_i/m_i)d_i=g^{-1}(p_{i-1}/m_{i-1})d_{i-1}\). Multiplication around the circle is impossible. This excludes opposite drifts. [One-way and cyclic details](analytic/active-gaps.md) · [Algebra replay](lean/Arc-Activity-Strict-Replay.log)

## 5. Inactive gaps with separated nonzero poles

Suppose adjacent colors differ and at least one gap is active. Within each ordered color pair impose disjoint nonzero spectra for different oriented active gaps, in their departure gauges. Zero eigenvalues may coincide.

In a fixed color pair, one-leg timing and a backtrack with independently ultrafast second elapsed time test the first row resolvent on \(P_e\mathbf1\) and \(\mathbf1\). Here \(P_e\) is the first gap's terminal gauge. The normalized second exit from the strip center tends to the reflected phase \(P_e^{-1}\mathbf1\) by the same stopped likelihood estimate as in §1. Separation isolates the nonzero principal parts of each active gap, and the two terminal columns span the sheet space in the opposite-drift case. Therefore each active gap has a zero root and its departure density lies in the left zero line. Positive density on both sheets excludes one-way active gaps. Comparing the two orientations gives
\[
r(x_{i+1})=g r(x_i),\qquad r=\rho_+/\rho_-,\quad g=e^{2\beta a}.
\]

At the last gap of a maximal clockwise inactive run use the straight path whose next gap is active. The three common-center matrices are \(0,B/2,B\). At the nonzero final-slot pole \(\lambda\) of \(B\), the ordered triple and separation isolate this path. Its residue numerator is \(\rho(x_i)^\top P\Pi_\lambda P\mathbf1\), with \(P=\mathrm{diag}(e^{\beta a},e^{-\beta a})\). This must vanish. The terminal column has minus-to-plus ratio \(1/g\), different from the right zero eigenvector's \(1/d\) where \(1<d<g\). Hence \(\rho(x_i)^\top P\) is in the same left zero line as \(\rho(x_{i+1})^\top\). This gives the relation across the last inactive gap.

On the run, source-free stationarity gives \(\rho_\pm(x)=A_\pm+B_\pm e^{\pm2\beta x}\) in a clockwise coordinate. The function \(e^{-2\beta x}r(x)\) is fractional linear in \(e^{2\beta x}\), with positive denominator. Equality at the two endpoints of the last gap makes it constant throughout the run. The same relation now holds on every gap, contradicting periodicity. [Inert-gap proof and two tested columns](analytic/inert-gaps.md)

## 6. Entropy and attainment

A common signed drift \(b\) makes the visible process autonomous Brownian motion with uniform stationary position. Its finite-window likelihood ratio against visible chronological reversal has logarithm \(b\,\Delta\widetilde X/D_0\), with the displacement taken in a continuous lift. The mean is \(T b^2/D_0\). Visible projection commutes with both declared physical reversals, so relative entropy decreases under this projection and gives the required lower bound.

For attainment take drift \(v\) on both sheets and a fair independent symmetric rate. Both sheet involutions preserve the hidden reversal law, so all entropy is visible. The same stationary visible path and physical clock match every mark and its absolute frequency. To meet the spectral separation condition as well, take smooth positive symmetric rates \(k_+=k_-=k(x)\) with pairwise distinct gap integrals. Conditional on the autonomous visible path, the fair initial sheet flips under the deterministic rate schedule \(k(X_t)\). Its reversal uses the reversed schedule and is invariant under label swap. The entropy is again the visible entropy. The nonzero gap eigenvalue is \(-2a^{-1}\int k(x)\,dx\), so distinct positive gap integrals give separation.

If all gaps are inactive, the conserved fair pair at opposite drift signs gives the same six-color depth-two record with zero entropy under sheet-swap reversal. This is the conserved odd-sector control from issue #13. Inactive gaps with coincident nonzero poles remain open in general. [Issue #13 proof](https://github.com/gawakkyu0603-bit/physics/blob/e2f26dc10f2882fa399024342483e5925bfb6e58/OpenRSI-Physics/physics-commons-pc677/proof.md#L12-L48)
