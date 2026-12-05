# Finite-sheet spectral visibility excludes opposite drifts

PC-677 continuation. This result gives the sharp physical
entropy of the repeated-color depth-two Brownian match in a
finite-sheet subclass with a spectral visibility condition. The
rates can vary with position, be nonsymmetric, and have no common
invariant probability vector. The stationary sheet densities may
vary arbitrarily subject to stationarity. The condition can
separate two coincident nonzero modes using two distinct clock
tests. It asks that modes individually detectable by these tests
can also be separated after aggregating arcs of the same color group.

## Model and arc matrices

Use the regular finite-sheet model with bounded, continuous, strictly
positive pairwise jump rates \(k_{hk}(x)\), constant sheet drifts
\(b_h\), and one common constant diffusivity \(D\). The circle has
equally spaced milestones at gap \(a\). Adjacent colors differ and
the two neighbors of each site have distinct colors, so equality of
the first and last colors selects a true backtrack. The stationary
sheet densities \(\rho_h(x)\) are strictly positive. The physical
parity fixes position and acts by any sheet involution.

Let the exact full absolute timed match be to a scalar Brownian
reference of drift \(v\ne0\) and diffusivity \(D_0\). The three rapid
transforms determine \(D=D_0\), \(b_h^2=v^2\) on every sheet, and the
correct absolute milestone weight. These statements hold in each
fixed finite dimension. [Rapid timing calibration](rapid-calibration.md)

Orient a physical arc \(e\) from its departure \(x_e\) to its arrival
and write \(y\in[0,a]\) for oriented length. Let \(\phi_{e,h}\)
be its oriented drift \(b_h^{\rm or}/(2D)\) and define
\[
E_e(y)=\operatorname{diag}(e^{\phi_{e,h}y}),\qquad
P_e=E_e(a),\qquad
B_e=\frac1a\int_0^a E_e(y)Q_e(y)E_e(y)^{-1}\,dy .
\]
Here \(Q_e(y)\) is the rate matrix at the corresponding physical
point, with diagonal equal to minus its outgoing rate. The gauge
\(z=E_eu\) changes the killed equation to
\[
D z''-(q+c)z+E_eQ_eE_e^{-1}z=0,\qquad c=v^2/(4D).
\]
In particular \(B_e\) is irreducible Metzler and has a simple real
Perron eigenvalue, with strictly positive left and right eigenvectors.
For a physical arc \(i\) let \(B_i,P\) denote the clockwise
quantities, with \(P=\operatorname{diag}(e^{a b_h/(2D)})\).
The reverse orientation has matrix \(P^{-1}B_iP\) and phase
matrix \(P^{-1}\), by substituting \(a-y\) in the gauge.

## Two high-band tests in each ordered color group

Let \(G\) be a nonempty class of oriented physical arcs with
one fixed departure color and one fixed arrival color. The data
give the single successful-travel transform for this ordered
pair and the backtrack transform with first and second elapsed
times discounted independently. In the latter transform send
the discount on \(R+p_2\) to \(+\infty\), using the scalar
normalization \(S_{\kappa_Q}(2a)/S_{\kappa_Q}(a)\), where
\(S_\kappa(y)=\sinh(\kappa y)/\kappa\) and
\(\kappa_Q=\sqrt{(Q+c)/D}\). The resulting first-leg terminal
column on arc \(e\) is \(P_e^{-1}\mathbf 1\). The single-leg
test has terminal column \(\mathbf 1\).

Indeed the backtrack specifies the original physical endpoint
because the two choices at the middle site have distinct colors.
After the first true arrival, \(R+p_2\) is a first-distinct-hit
time. Its independently discounted exit payoff for this chosen
endpoint is the solution on the length-\(2a\) Dirichlet strip
evaluated at its center. The large positive discount normalized
Volterra estimate gives its reflected phase \(P_e^{-1}\mathbf1\).
Taking this limit at each fixed first discount preserves the
first entrance functional, which depends linearly and continuously
on the terminal column. The bound uses the finite-matrix coefficient
norm and applies in every fixed dimension.
[Independent ultrafast-return limit](../proof.md#5-inactive-gaps-with-separated-nonzero-poles)

For the remaining first discount use
\(q=-D(n\pi/a)^2-c+\eta\) and let \(n\to\infty\).
In the gauged transfer, the free sine term vanishes at \(a\),
and the first corrected endpoint matrix after the common
normalization tends to \(\eta I-B_e\). This follows by one
Dirichlet Volterra iteration and Riemann–Lebesgue averaging in a
finite-matrix norm. The normalized derivative transfer tends to
\((\eta I-B_e)^{-1}P_e\) on compact sets avoiding the limiting
spectrum. The first-leg transform of either terminal column is
meromorphic in the first discount, so equality at positive
discounts gives equality of these limits. The same calculation
with \(B_e=0\) gives the scalar reference.
[High-band Dirichlet transfer](high-bands.md)

Let
\[
B_G=\bigoplus_{e\in G} B_e,\qquad
u_G=(\rho(x_e)^\top)_{e\in G},\qquad
V_G=\big(P_e\mathbf 1\big)_{e\in G},\qquad
W_G=(\mathbf1)_{e\in G},
\]
with \(u_G\) a block row and \(V_G,W_G\) block columns.
The two limits are the rational identities
\[
u_G(\eta I-B_G)^{-1}V_G=C_G^{(1)}/\eta,\qquad
u_G(\eta I-B_G)^{-1}W_G=C_G^{(0)}/\eta ,
\tag{1}
\]
where both constants are positive. The backtrack limit yields
\(W_G\) because the terminal phase \(P_e^{-1}\mathbf 1\)
is multiplied by \(P_e\) when entering the gauge.

In the first identity, the largest Perron eigenvalue in the group
produces a nonzero pole with positive residue. It cannot be a
nonprincipal eigenvalue of another block because that block's
Perron eigenvalue would then be strictly larger. Thus it is zero,
and every \(B_e\) has spectral abscissa at most zero. In particular
zero is semisimple in \(B_G\), since every block with Perron zero
has simple zero and all other blocks are invertible. Expanding
(1) near \(\eta=\infty\) gives
\[
u_G B_G^m V_G=u_G B_G^m W_G=0
\qquad(m\ge1).
\tag{2}
\]

## Visibility condition and the cyclic obstruction

For an oriented arc let
\[
K_e=\operatorname{span}_{\mathbb C}
  \{B_e^m P_e\mathbf1,\ B_e^m\mathbf1:m\ge1\}.
\]
This invariant subspace contains the effects of applying positive
powers of the arc matrix to its two terminal tests. It can be
strictly smaller than \(\operatorname{im}B_e\).
The color-group condition is
\[
K_G:=\operatorname{span}_{\mathbb C}\{B_G^m V_G,\ B_G^m W_G:m\ge1\}
=\bigoplus_{e\in G}K_e .
\tag{3}
\]
The inclusion from left to right always holds. The powers up to
the respective matrix dimensions suffice by Cayley–Hamilton.

In particular (3) holds when the spectra of the restrictions
\(B_e|_{K_e}\) are pairwise disjoint in each ordered group,
omitting empty subspaces. The restrictions have no zero eigenvalue
because zero is semisimple in every \(B_e\) and \(K_e\) is in
its image. For the sufficient test, their minimal polynomials
are pairwise coprime. The Chinese remainder identity gives for
each \(e\) a polynomial in \(B_G\) acting as identity on \(K_e\)
and vanishing on every other \(K_{e'}\). Applying it to the
generators of \(K_G\) separates each block, which proves (3).
Thus collisions between modes invisible to both local clocks
are immaterial.

Condition (3) also allows some shared local modes. Its exact rank
test is on \(K=\bigoplus_e K_e\): there must be no nonzero left
eigenfunctional of \(B_G|_K\) annihilating both \(B_G V_G\) and
\(B_G W_G\). If \(K_G\) were proper in \(K\), a left eigenfunctional
of the nonzero quotient \(K/K_G\) would furnish one. Conversely,
a left eigenfunctional which annihilates these columns annihilates
every generator of \(K_G\). For two blocks sharing a simple
eigenvalue of their local restrictions, linear independence of
their two pairs of terminal contractions suffices at that
eigenvalue. This test uses the restrictions and hence applies
also when other hidden modes are absent from both clocks.

From (2) and (3), each \(u_e=\rho(x_e)^\top\) annihilates \(K_e\).
For each individual arc the two rational functions in (1)
therefore have only the pole at zero: their expansions at infinity
are \(u_eP_e\mathbf1/\eta\) and \(u_e\mathbf1/\eta\), respectively.
The residues are strictly positive, so \(B_e\) has Perron
eigenvalue zero. Its Perron projection has the form
\(\Pi_e=r_e\ell_e/(\ell_e r_e)\) with a positive column \(r_e\)
and positive row \(\ell_e\). Taking the residue in each of
these **individual** rational identities shows
\[
u_e s=u_e\Pi_e s
      =\frac{u_e r_e}{\ell_e r_e}\,\ell_e s
  \quad\text{for }s\in\operatorname{span}\{\mathbf1,P_e\mathbf1\}.
\tag{4}
\]

Suppose both signs are present. The span in (4) is then precisely
the span of the two sign indicator columns. Thus the density
totals at the departure, separately for each drift sign, are
proportional to the corresponding \(\ell_e\) totals. For physical
clockwise arc \(i\) with endpoints \(x_i,x_{i+1}\), the reverse
Perron left row is \(\ell_i P\) by gauge similarity. Put
\(d_\pm(x)=\sum_{h:b_h=\pm|v|}\rho_h(x)\) and
\(\theta=a|v|/(2D)>0\). Comparing the two orientations in (4)
gives
\[
\frac{d_+(x_{i+1})}{d_-(x_{i+1})}
=e^{2\theta}\frac{d_+(x_i)}{d_-(x_i)}.
\tag{5}
\]
Every density total in these ratios is positive. Iteration around
the circle contradicts periodicity. This argument only requires
the two drift-sign totals rather than identification of individual
sheet densities.

## Consequence for physical entropy and scope

The calibrated candidate has one common signed drift of
magnitude \(|v|\). Its stationary visible path is therefore
autonomous Brownian motion on the circle, even when hidden
switching depends on position. As physical reversal fixes
position, projecting full-window relative entropy to that
visible path gives the rate \(v^2/D_0\) as a lower bound for
every sheet parity. Equivalently, the visible increment in a
continuous lift has forward mean \(b_hT\) and its likelihood
ratio against visible time reversal has log equal to this
increment times \(b_h/D_0\). The common-drift Brownian
reference with independent, uniform, symmetric positive-rate
switching attains the reference rate for every label
involution. Its hidden path law is invariant under physical
reversal. This witness satisfies (3): \(B_e=Q_e\) is conservative,
\(P_e\) is scalar, and all the subspaces \(K_e\) are zero.

In particular every hypothetical exact matching mixed-sign
model must, in at least one ordered color group, have two
different arcs with a common nonzero eigenvalue detectable on
each local subspace, and the aggregate clock columns must fail
to distinguish some corresponding left eigenfunctional.
The result imposes this spectral constraint without flatness,
detailed balance of the jump rates, or a density floor. It
leaves the general case with such exact spectral coincidences
unresolved. The proof is analytic.
