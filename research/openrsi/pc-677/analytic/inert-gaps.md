# Inert gaps under arc spectral separation

Analytic continuation of PC-677. The two-state odd
dissipation bound extends across completely inactive gaps
when nonzero arc eigenvalues separate the physical arcs of
each ordered color pair. Inactive gaps may occur in runs of
arbitrary length. A residue for a straight path identifies
the sign odds across one end gap in each inactive run;
source-free stationarity propagates the same odds relation
across the run.

## Setting and spectral assumption

Use the two-sheet, common-constant-diffusivity, constant-sheet-
drift model with nonnegative continuous periodic rates and
positive stationary sheet densities. The physical circle has
equally spaced point milestones, distinct adjacent colors,
and different colors at the two neighbors of each site.
The full absolute physical-time depth-two intensity matches the
Brownian reference \((D_0,v)\), with \(v\ne0\). As in the
[arc-activity proof](active-gaps.md),
the rapid timing calibration gives \(D=D_0\) and \(b_h^2=v^2\).

Assume at least one physical gap is active, meaning that one
of its two rates has positive integral. Call the other gaps
inert. By continuity and nonnegativity, both rates vanish
on every inert gap. For an oriented active gap \(e\),
let \(B_e\) be its averaged rate matrix in the drift gauge
based at the departure, and let \(P_e\) be the diagonal
drift phase at the arrival in that gauge. In the opposite
drift branch under consideration, \(P_e\) has diagonal
entries \(e^{\theta},e^{-\theta}\) in the clockwise orientation,
where \(\theta=a|v|/(2D)>0\), and the reciprocal entries in the
counterclockwise orientation.

The spectral separation condition is the following. Within
each ordered departure/arrival color pair, two different
oriented active gaps have disjoint nonzero spectra of \(B_e\).
Zeros can coincide across arbitrarily many gaps. Inert gaps
have \(B_e=0\), so have no nonzero eigenvalues and require
no separation. This condition can, in particular, distinguish
an active physical gap even when its colors repeat.

## The two first-leg tests on active gaps

Fix an ordered pair of colors. The one-leg timing test and
the ultrafast-return test, extracted by taking the independently
discounted second elapsed time to the short-time limit, give
the high-band rational identities with respective terminal
columns \(P_e\mathbf1\) and \(\mathbf1\):
\[
\sum_{e}\rho(x_e)^\top(\eta I-B_e)^{-1}P_e\mathbf1
=C_1/\eta,\qquad
\sum_{e}\rho(x_e)^\top(\eta I-B_e)^{-1}\mathbf1
=C_0/\eta.
\tag{1}
\]
The sum is over the oriented physical gaps in that ordered
pair. The ultrafast terminal phase from the backward return
cancels the entrance gauge phase. This derivation uses bounded
rates and no-switch positivity, so applies also to inert gaps.
[Two normalized clocks](two-clock-limits.md#two-high-band-tests-in-each-ordered-color-group)

For any active gap, all principal parts at its nonzero
eigenvalues in each of the two terms must vanish individually
by spectral separation. Both terminal columns span the
two-dimensional sheet space because the two signs are opposite.
Thus its full row resolvent has no nonzero pole. At infinity
the row resolvent is \(O(1/\eta)\) with leading coefficient
\(\rho(x_e)^\top\ne0\). Hence it has a pole at zero. For an
active gap, zero is simple if present: a nonzero one-way
matrix has a simple zero, while a bidirectional matrix has
negative trace and simple eigenvalues, and any zero with
nonpositive spectral abscissa is its simple Perron eigenvalue.
Nonpositivity of each active gap's spectral abscissa follows
directly from the largest-residue argument for (1), as in the
arc-activity proof; inert gaps merely add positive zero poles.
Therefore the full row resolvent is exactly
\(\rho(x_e)^\top/\eta\), which implies
\(\rho(x_e)^\top B_e=0\).

A one-way active gap has left zero eigenrow supported only
on its absorbing label, contradicting the departing positive
stationary density on both sheets. Every active gap is
therefore bidirectional. On a clockwise active gap with
endpoints \(x_i,x_{i+1}\), the two available orientations give
\[
\rho(x_i)^\top B_i=0,\qquad
\rho(x_{i+1})^\top P^{-1} B_i=0,\qquad
P=\operatorname{diag}(e^\theta,e^{-\theta}),
\]
because the reflected average is \(P^{-1}B_iP\). Positivity
and simplicity of the left null row give
\[
r(x_{i+1})=g\,r(x_i),\qquad
r(x)=\rho_+(x)/\rho_-(x),\qquad g=e^{2\theta}.
\tag{2}
\]

## A straight-path residue at the end of an inert run

Go clockwise through a maximal nonempty run of inert gaps.
At its last gap \(e_1:i\to j\), the clockwise next gap
\(e_2:j\to k\) is active, since the circle contains some active
gap. Take the independently discounted high-band straight
identity restricted to the observed ordered triple
\((c_i,c_j,c_k)\). For the path in question, use the common
gauge centered at \(x_j\). Its first matrix is zero, its
second is the active \(B=B_{e_2}\), and its full-strip
matrix is \(B/2\). Let \(\lambda<0\) be the nonzero eigenvalue
of \(B\) and \(\Pi_\lambda\) its eigenprojection.

Take the residue at \(\eta_2=\lambda\). The scalar reference
has no pole there. Every other path in the same triple has
an oriented second gap in the same ordered endpoint-color
group. Each such oriented second gap determines its first
gap uniquely because the path is straight. The spectral
separation condition therefore excludes all other terms
from this residue. For the selected path the residue is
\[
\frac{u^\top\Pi_\lambda w}
     {\eta_1(\eta_{\mathrm R}-\lambda/2)},\qquad
u^\top=\rho(x_i)^\top P,\qquad w=P\mathbf1 .
\tag{3}
\]
Here the first start is one gap to the left of the gauge
center and the second endpoint one gap to its right. The
commutation of \(B/2\) and \(\Pi_\lambda\) gives the displayed
residue. Thus \(u^\top\Pi_\lambda w=0\).

Write
\(
B=\left(\begin{smallmatrix}-p&pd\\m/d&-m\end{smallmatrix}\right)
\)
in this left-endpoint gauge. Bidirectionality gives \(p,m>0\),
and \(1<d<g\) because it is the average of the strictly
increasing interior plus rate gauge factor against a positive
rate integral. The right zero eigenvector has component ratio
\(1/d\), while \(w\) has component ratio \(1/g\).
Hence \(\Pi_\lambda w\ne0\). A two-dimensional simple
spectral decomposition now makes the row \(u^\top\) a left
null row of \(B\): it annihilates the nonzero-eigenvalue
line. The departure row \(\rho(x_j)^\top\) was already shown
to be a left null row of \(B\). As both rows are positive
and the left kernel is one-dimensional, they are proportional.
This proves (2) across the last inert gap as well.

## Propagation through source-free stationarity

Use a clockwise real coordinate \(x\) along the inert run,
and put \(\kappa=|v|/D\). There are no switches in its
interior. The constant-drift stationary equations give
\[
\rho_+(x)=A_++B_+e^{\kappa x},\qquad
\rho_-(x)=A_-+B_-e^{-\kappa x}.
\]
These expressions hold across internal inert milestones
because the rates vanish on the whole run and the densities
solve the same regular stationary equations. It follows that
\[
e^{-\kappa x}r(x)
=\frac{A_++B_+e^{\kappa x}}{B_-+A_-e^{\kappa x}} .
\tag{4}
\]
The denominator is strictly positive throughout the run.
The fractional linear expression on the right, as a
function of \(e^{\kappa x}\), takes equal values at the two
endpoints of the last gap by (2) and \(g=e^{\kappa a}\).
Cross multiplication at these two distinct arguments
implies \(B_+B_--A_+A_-=0\), so the expression is constant
on the entire run. Thus (2) holds across every inert gap.

Every clockwise physical arc now has the same strict odds
twist \(g>1\). Multiplying around the circle contradicts
periodicity and positivity of the density odds. This excludes
the opposite-drift branch under spectral separation, even
when inert runs separate the active arcs. A common signed
drift gives the autonomous visible Brownian motion and the
physical rate lower bound \(v^2/D_0\) by path data processing
for any sheet parity. Sharpness follows already from the
one-sheet Brownian witness. If spectral separation is imposed
on all candidates, including common-drift candidates, a
two-sheet witness is also available: take independent
visible position dynamics and symmetric rates depending on
position whose positive arc integrals are pairwise distinct.
The resulting stationary sheet probabilities are \(1/2\)
and this hidden modulation contributes no entropy under
identity or swap parity. To see this for the coupled path,
condition on the visible trajectory. The symmetric two-state
chain with the resulting deterministic time-dependent rate,
started uniformly, is reversed by reversing the rate
schedule. Its conditional law is also invariant under label
swap. The full window likelihood ratio is therefore just
the visible one. Distinct positive arc averages can be
chosen smoothly by perturbing a positive constant with
separate interior bumps.

With no active gap, the two conserved opposite-drift
sectors remain the known exact zero-rate odd witness.
The general case of inert gaps and indistinguishable
nonzero arc poles remains open in this argument. The
derivation is analytic.
