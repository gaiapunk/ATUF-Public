# Sharp odd rate when each physical gap has some switching

PC-677 continuation. The exact two-state odd-parity
dissipation bound extends to nonnegative, position-dependent
switching rates if every physical gap has positive integrated
switching in at least one direction. One of the two rates may
vanish on whole gaps, and the direction with positive rate may
vary from gap to gap. This extension needs neither individual
arc irreducibility nor flat stationary sheet densities.

## Model and timing data

Use the Brownian circle sensor with equally spaced physical sites
\(x_i\), gap \(a>0\), and two distinct neighboring colors at each
site. Only the two successful travel durations, the intervening
residence duration, and their colors are observed in each
depth-two mark. Their intensity is absolute in physical time.
The reference is scalar Brownian motion with homogeneous
diffusivity \(D_0>0\) and drift \(v\ne0\).

The candidate has two sheets with constant visible drifts \(b_h\),
one common constant visible diffusivity \(D>0\), and bounded
continuous periodic rates \(k_h(x)\ge0\) to change to the other
sheet. Its stationary length densities \(\rho_h(x)\) are
strictly positive on both sheets. Assume that, on every open
physical arc \(I_i\),
\[
\int_{I_i} (k_+(x)+k_-(x))\,dx>0 .
\tag{1}
\]
The physical reversal fixes the visible position and may exchange
the sheets. The case of one occupied sheet reduces to the
scalar constant-drift model.

Exact equality of the full physical-time marked depth-two
intensity implies \(D=D_0\) and \(b_h^2=v^2\) on each occupied
sheet. The entrance-flux, no-switch and normalized Volterra
arguments for these rapid transforms use boundedness of the
rate matrices and positive stationary density, with no lower
rate bound. The no-switch part leaves strictly positive arrival
and exit weights on each sheet. [Rapid calibration with nonnegative rates](rapid-calibration.md)

We rule out opposite signs. In that case name the sheets \(+\)
and \(-\) by their visible drifts \(+|v|,-|v|\). Put
\(\beta=|v|/(2D)\), \(c=v^2/(4D)\), and \(g=e^{2\beta a}>1\).
For a lift of a physical arc, use the standard diagonal drift
gauge \(E(x)=\operatorname{diag}(e^{\beta(x-x_*)},
e^{-\beta(x-x_*)})\), where \(x_*\) is the gauge origin.
The matrix coefficient after extracting the common \(c\) shift
is
\[
A(x)=
\begin{pmatrix}
-k_+(x)&k_+(x)e^{2\beta(x-x_*)}\\
k_-(x)e^{-2\beta(x-x_*)}&-k_-(x)
\end{pmatrix}.
\tag{2}
\]
Each averaged arc matrix has at least one nonzero off-diagonal
entry by (1). It is either irreducible Metzler or a nonzero
one-way triangular matrix. In both cases its eigenvalue with
largest real part is real and simple, and the corresponding
eigenprojection is a nonnegative nonzero matrix. For the
triangular case, the eigenvalues are zero and the negative
outgoing rate average. For example
\(\left(\begin{smallmatrix}-p&pd\\0&0\end{smallmatrix}\right)\)
has zero projection
\(\left(\begin{smallmatrix}0&d\\0&1\end{smallmatrix}\right)\).
Two neighboring arc averages expressed in the same center
gauge have the same alternatives for their arithmetic mean.
Reversing an arc or moving its gauge origin changes the average
by a positive diagonal similarity after changing the spatial
integration coordinate; this preserves the alternatives.

## Observed high-band rational identities

For a travel discount use \(q=-D(n\pi/a)^2-c+\eta\) and
for a residence discount use \(q_{\mathrm R}
=-D(n\pi/(2a))^2-c+\eta_{\mathrm R}\) with odd \(n\).
After extracting the common scalar frequency factors, the
high-band successful-travel transfer tends to
\((\eta I-B)^{-1}\), where \(B\) is the corresponding arc
average in the chosen gauge. The analogous center residence
Green matrix tends to the resolvent of the full two-gap
average. The uniform Volterra estimate and the
Riemann–Lebesgue step use bounded matrix norms and do not
require a positive off-diagonal lower bound. The convergence
is locally uniform off the finite limiting spectra. The
physical transform identities at positive discounts extend
meromorphically in the discount variables. Thus the normalized
high-band limits give identities of rational functions.
[Travel and center Green high bands](high-bands.md)

The aggregate one-leg identity is a positive outside-row and
outside-column pairing with each arc resolvent, summed over
arcs. Its reference has just a simple pole at \(\eta=0\)
with positive residue. To test full-strip averages, fix
positive initial and final travel discounts and vary only the
independent residence discount. The transformed absolute
backtrack intensity gives the analogous sum over all full
strips with strictly positive outside rows and columns. Strict
positivity here follows from the stationary densities and the
no-switch entrance and exit contribution. Again the reference
high-band limit has only the positive pole at zero. In either
sum, the largest Perron eigenvalue among the matrices cannot
also be a subprincipal eigenvalue: for each matrix the
subprincipal eigenvalue is strictly smaller than its own
Perron value. At that largest value, the nonnegative nonzero
Perron projections pair strictly positively with the outside
vectors, so the residue cannot cancel. This proves that all
arc and full-strip Perron eigenvalues are nonpositive, and
that the respective maxima are zero.

For each straight physical path \(e:i\to j\to k\), both arc
averages \(B_{e,1},B_{e,2}\) are expressed in the gauge
centered at the middle site \(x_j\); the full-strip average
is \(B_{e,\mathrm R}=(B_{e,1}+B_{e,2})/2\).
The actual stationary entrance flux and last-departure residence
factorization with three independent discounts give
\[
\sum_{e} u_e^\top(\eta_1 I-B_{e,1})^{-1}
  (\eta_{\mathrm R} I-B_{e,\mathrm R})^{-1}
  (\eta_2 I-B_{e,2})^{-1}w_e
=\frac{C_*}{\eta_1\eta_{\mathrm R}\eta_2},
\qquad C_*>0 .
\tag{3}
\]
Here \(u_e,w_e\) are strictly positive: they are the entrance
stationary density and terminal constant payoff, with their
respective positive boundary gauge factors. All oriented
straight paths are included, which the sensor selects by
comparing the first and last colors. The physical identity
and the scalar normalizations of (3) are the same as in the
strictly positive two-rate case.
[Three-discount physical identity](../proof.md#3-independent-high-frequency-bands)

## Critical paths, including one-way matrices

Call a matrix critical when its Perron eigenvalue is zero.
Suppose both arc matrices at a center are critical, and express
them in the clockwise gauge based at the center, in spatial
order \(s=L,R\). They have the form
\[
B_s=
\begin{pmatrix}
-p_s&p_s d_s\\
m_s/d_s&-m_s
\end{pmatrix},
\qquad p_s,m_s\ge0,\quad p_s+m_s>0,\quad d_L<1<d_R .
\tag{4}
\]
Here \(p_s,m_s\) are unweighted rate averages. If both are
positive, the zero determinant gives reciprocal off-diagonal
gauge factors, as in (4). If only one is positive, choose
\(d_s\) to be its exponential-average factor for the plus
rate or the reciprocal factor for the minus rate. In all
cases positivity of the integral of that rate on the open
gap and the strict pointwise gauge separation put \(d_s\)
on the indicated side of one.

The full-strip average is critical if and only if its
determinant is zero, since the trace is negative. Its
determinant before the common factor from averaging is
\[
\det(B_L+B_R)
=(d_R-d_L)
    \left(\frac{p_Lm_R}{d_R}-\frac{p_Rm_L}{d_L}\right).
\tag{5}
\]
If this vanishes, the two products \(p_Lm_R\) and \(p_Rm_L\)
are either both positive or both zero. In the first case,
both arcs are bidirectional and (5) gives
\(m_L/(p_Ld_L)=m_R/(p_Rd_R)\), the equality of their
positive left null row ratios. In the second case, (4)
forces both arcs to be one-way in the same direction. They
then share the left null row concentrated on the absorbing
sheet. Thus a fully critical path, in either travel order,
always has a common nonnegative nonzero left null row of its
two arc matrices and its full-strip average.

## Propagation through the repeated colors

Take the joint residue of (3) at \((0,0,0)\). Terms lacking
a critical matrix in any variable give zero, so there is
at least one fully critical straight path. Now take only
the residue at \(\eta_1=0\). This retains exactly the paths
with a critical first arc. On a fully critical path the first
Perron projection puts its row in the common left null row
span proved above, with strictly positive pairing against
the terminal vector. Its entire term after this first
residue is therefore \(C_e/(\eta_{\mathrm R}\eta_2)\) with
\(C_e>0\).

A remaining path with a critical first arc and either later
matrix noncritical contributes zero to the joint remaining
residue at \((\eta_{\mathrm R},\eta_2)=(0,0)\). Hence the
fully critical coefficients sum to \(C_*\), and removing their
entire rational terms leaves the sum of those remaining
paths identically zero.

Every such remaining path would give a strictly positive term
at positive real \(\eta_{\mathrm R},\eta_2\). In fact, for a
Metzler matrix \(B\) with nonpositive spectral abscissa and
\(\eta>0\), the resolvent equals
\(\int_0^\infty e^{-\eta t}e^{tB}\,dt\). Its entries are
nonnegative, and all diagonal entries are positive by
shifting \(B\) by a multiple of the identity and using the
matrix exponential series. The first Perron projection is
nonnegative and nonzero, so its product with the strictly
positive outer row is a nonnegative nonzero row. The remaining
two resolvents and the positive outer column preserve a
strictly positive scalar pairing. This rules out every
remaining path.

Thus a straight path following any critical first arc
has both later matrices critical. Continue clockwise from
one critical physical arc to make every arc and every
full-strip average critical. The classification following
(5) then gives either two positive integrated directions
on every arc or the same one-way direction on every arc.

## Cyclic contradiction and entropy

If both integrated rates are positive on each arc, use the
left-endpoint gauge on clockwise arc \(i\). Put
\(u_i=\int_{I_i} k_+(x)e^{2\beta(x-x_i)}\,dx/
\int_{I_i}k_+(x)\,dx\), so \(1<u_i<g\), and let \(p_i,m_i\)
be that arc's two positive unweighted averages. At center
\(x_i\) the left-to-right gauge factors are \(u_{i-1}/g\)
and \(u_i\). Thus (5), with zero determinant, gives
\[
\frac{p_i}{m_i}u_i=g^{-1}\frac{p_{i-1}}{m_{i-1}}u_{i-1}.
\]
Multiplying around the circle is impossible since \(g>1\).
In the remaining case with one common one-way direction,
integrating the stationary balance on the source sheet
would give \(\int_0^L \rho_h(x) k_h(x)\,dx=0\): the
diffusion and drift derivatives integrate to zero, with
no incoming jumps from the other sheet. This contradicts
strict positivity of the source density and positive
integrated switching. Opposite drifts are excluded in
both cases.

The surviving common signed drift gives the autonomous
visible Brownian path law with drift magnitude \(|v|\).
Physical reversal fixes the visible path coordinate and
reverses its direction in time. Path data processing
gives microscopic entropy rate at least \(v^2/D_0\), the
Brownian forward-to-reverse rate. Independent symmetric
positive constant switching on the two sheets, with a
common visible drift \(v\), gives the exact observed
law and attains that value under either identity or swap
parity. The \(v=0\) sharp value is zero by the same witness.

An entirely inactive physical arc is outside (1). Its
zero averaged matrix has a two-dimensional nullspace.
If it is the first arc of a fully critical path, the
first pole need not place the entrance row in the common
left null span of the remaining nonzero matrices. The
positive-residue subtraction above therefore does not
extend directly to that case.

The normalized critical null-row calculation and the strict
pairing of a nonnegative, nonzero projection with positive
outside vectors are checked in Lean 4.36. The physical-time
entrance identity, high-band limits, and spectral propagation
are proved analytically here. [Lean algebra](../lean/PC677CriticalArcActivity.lean) · [Strict replay](../lean/Arc-Activity-Strict-Replay.log)
