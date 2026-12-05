# High spectral bands for antiparallel switching

Private analytical continuation for expert review. Consider the two-sheet
diffusion with constant diffusivity \(D>0\), drifts \(+v,-v\) with \(v>0\),
and continuous positive periodic switching rates \(k_+,k_-\). The
milestones \(x_i\) are equally spaced by \(a\). Assume exact matching to
the homogeneous scalar drift reference in the original physical-time
depth-two marked law. The diffusivity and absolute drift have already
been identified in the original proof. [Core proof](rapid-calibration.md)

Write \(\beta=v/(2D)\), \(c=v^2/(4D)\), and \(t=e^{\beta a}\).
In a clockwise strip coordinate \(x\), with its gauge based at \(x_*\),
put \(E(x)=\operatorname{diag}(e^{\beta(x-x_*)},e^{-\beta(x-x_*)})\).
The change \(z=Eu\) reduces the \(q\)-discounted killed equation to
\[
D z''-(q+c)z+A(x)z=0,\qquad
A_{hh}=-k_h(x),\qquad A_{h,-h}=k_h(x)e^{2h\beta(x-x_*)}.
\]
The strip's averaged matrix is denoted by \(\bar A=\ell^{-1}\int_0^\ell A\),
where \(\ell\) is the strip length. Because its off-diagonal entries
are strictly positive, its eigenvalues \(\mu_+>\mu_-\) are real and
simple. The eigenprojection of \(\mu_+\) is the outer product of
positive right and left eigenvectors, divided by their positive pairing.

## A common Volterra estimate

Set \(\omega_n=n\pi/\ell\) and use the complex spectral coordinate
\(q=-D\omega_n^2-c+\eta\). Let \(Y_n\) be the matrix solution with
\(Y_n(0)=0,\ Y_n'(0)=I\). For \(\eta\) in any fixed compact set,
\[
Y_n(x)=\frac{\sin(\omega_n x)}{\omega_n}I
 +\frac1{D\omega_n}\int_0^x
   \sin(\omega_n(x-y))(\eta I-A(y))Y_n(y)\,dy .
\tag{1}
\]
Taking the supremum in a submultiplicative matrix norm first gives
\(\|Y_n\|_\infty=O(\omega_n^{-1})\), and then the difference from the free
term in (1) is \(O(\omega_n^{-2})\). All bounds are uniform on the compact
set of \(\eta\). Differentiating (1) removes the outer factor
\(\omega_n^{-1}\) and replaces the sine kernel by cosine. The integrands
are continuous on the finite strip.

The bounded-coefficient Volterra series converges uniformly on compact
sets in \(q\), so the matrices \(Y(q,x)\) are entire in \(q\). A
Dirichlet transfer obtained by inverting an endpoint matrix is
meromorphic. The determinant is not identically zero, since the killed
Dirichlet problem has a unique solution for positive real discounts.

## One-leg transfer and residue constraints

Use \(\ell=a\) and base the gauge at the left endpoint of physical arc
\(i\). At \(x=a\), the free term of (1) vanishes and
\(\sin(\omega_n(a-y))=(-1)^{n+1}\sin(\omega_n y)\). It follows that
\[
Y_n(a)=\frac{(-1)^{n+1}}{D\omega_n^2}
 \int_0^a\sin^2(\omega_n y)(\eta I-A(y))\,dy
 +O(\omega_n^{-3}).
\]
The Riemann–Lebesgue lemma gives
\[
(-1)^{n+1}\omega_n^2Y_n(a)\ \longrightarrow\
 \frac{a}{2D}(\eta I-\bar A_i).
\tag{2}
\]
For complex \(\eta\) outside the limiting spectrum the corresponding
inverse converges after the reciprocal scaling, locally uniformly.

Write \(P_+=\operatorname{diag}(t,t^{-1})\) and \(P_-=P_+^{-1}\).
The clockwise entrance transfer is \(Y_n(a)^{-1}P_+\), because the zero
departure value leaves \(u'(0)=z'(0)\), and the physical terminal data
are multiplied by \(P_+\) in the gauge. For the counterclockwise
orientation, maintain fixed hidden sheet names and reflect the spatial
coordinate. Its average is \(\bar A_i^{\rm rev}=P_-\bar A_iP_+\) and its
terminal multiplier is \(P_-\). These formulas follow by substituting
\(a-x\) in the off-diagonal exponential.

A single-leg physical-time frequency transform is \(D\) times the
departure density row paired with the entrance transfer applied to
\(\mathbf1\). A specified ordered pair of endpoint colors is the sum of
this expression over its physical arcs and orientations. Exact matching
on positive real \(q\) continues to an identity of those meromorphic
functions. Apply (2) to both sides, with the common factor
\((-1)^{n+1}2D^2\omega_n^2/a\) removed. The limiting rational identity for
each color group is
\[
\sum_{e\ {\rm in\ group}}
 \rho(\mathrm{departure}(e))^\top
   (\eta I-\bar A_e)^{-1}P_e\mathbf1
  = \frac{C_{\rm group}}{\eta}, \qquad C_{\rm group}>0
\tag{3}
\]
for every nonempty group. The right side follows from the scalar
constant-drift gauge \(A=0\) and its positive endpoint multiplier.
Taking the limit away from the finitely many limiting spectra suffices
to establish the rational identity. It is unnecessary to locate the
individual poles of the finite-\(n\) matrix functions.

In any group a largest eigenvalue of its participating matrices is a
Perron eigenvalue, and cannot also be a subleading eigenvalue within the
group. Its residues in (3) are strictly positive. Therefore every
group's largest eigenvalue is zero. Any nonzero Perron eigenvalue
present in a group must coincide with a subleading eigenvalue of another
arc in that group to cancel its positive residue. The subleading
residues do not in general have a common sign.

If no Perron eigenvalue coincides with any subleading one, every
clockwise arc has \(\mu_+=0\). A further consequence follows when
subleading eigenvalues are distinct between arcs of the same unordered
color pair. Then (3) gives each physical arc's individual subleading
residue as zero in each of its two ordered color groups. The clockwise
right null vector of \(\bar A_i\) has component ratio
\(r_-/r_+\in(t^{-2},1)\). This follows by integrating the strictly
increasing off-diagonal multiplier on the positive rate and using the
first equation of \(\bar A_i r=0\). Thus \(P_+\mathbf1\) is not a right
null vector. In the reversed orientation the corresponding ratio lies
in \((1,t^2)\), so \(P_-\mathbf1\) is not a right null vector either.
Vanishing of the subleading residues then forces the two seed densities
to be left null vectors of their respective averaged matrices. The
similarity gives
\[
\frac{\rho_+(x_{i+1})}{\rho_-(x_{i+1})}
 =t^2\frac{\rho_+(x_i)}{\rho_-(x_i)}.
\]
Multiplying around a periodic circle contradicts \(t>1\).

## Center Green matrix and positivity in every residence strip

For the residence strip of length \(\ell=2a\) about \(x_j\), choose the
gauge based at its midpoint \(a\) and take odd \(n\). Set
\(s_n=\sin(\omega_n a)\in\{-1,1\}\), so that \(\cos(\omega_n a)=0\).
In the left half-strip, (1) and its derivative give
\[
\begin{aligned}
Y_n(a)&=\frac{s_n}{\omega_n}I+O(\omega_n^{-2}),\\
Y_n'(a)&=\frac{s_n}{D\omega_n}\int_0^a
   \sin^2(\omega_n y)(\eta I-A(y))\,dy+O(\omega_n^{-2}).
\end{aligned}
\]
In the derivative formula we used
\(\cos(\omega_n(a-y))=s_n\sin(\omega_n y)\). The product
\(Y_n'(a)Y_n(a)^{-1}\) is the negative inward derivative map at the
midpoint from the left for the gauged solution with zero outer value.
Its value equals \(D^{-1}\int_0^a\sin^2(\omega_n y)(\eta I-A(y))\,dy+
O(\omega_n^{-1})\). The right half has the same formula with the spatial
coordinate reflected. Since
\(\sin^2(\omega_n(2a-y))=\sin^2(\omega_n y)\), these two integrals add.
The two gauge derivative terms at the midpoint cancel upon summing the
physical inward derivative maps.

Let \(N_j^-,N_j^+\) denote those physical inward derivative maps. The
central Green matrix \(R_j=[-N_j^--N_j^+]^{-1}\) is normalized for
derivative jump, equivalently \(D\) times the center kernel of the
physical killed resolvent. Indeed, for a prescribed center value the
two homogeneous half-solutions glue continuously, and the negative
sum of inward derivatives is the point-source coefficient after the
equation is divided by \(D\). The preceding estimates give
\[
R_j(-D\omega_n^2-c+\eta)\ \longrightarrow\
\frac{2D}{\ell}(\eta I-\bar A_j^{\rm cen})^{-1}
\tag{4}
\]
locally uniformly away from the two eigenvalues of the center-strip
average.

Fix positive discounts for both successful travel durations and
vary the independent residence discount. The full mark measure
determines the transform of these exact backtracks. By the
last-departure residence identity its center dependence is through
\(\ell_e R_j w_e\), with positive entrance row \(\ell_e\) and positive
successful exit column \(w_e\) for each backtrack. The positive stationary
density and the possibility of a no-switch crossing suffice for these
signs. The factor \(D\) in the normalization of \(R_j\) is common to the
two models. [Residence representation](residence.md)

Sum over all oriented backtracks before applying (4). The right side
for the scalar reference has only a simple pole at \(\eta=0\), with
positive residue. The largest eigenvalue over all \(\bar A_j^{\rm cen}\)
must be a Perron eigenvalue at every contributing center with this
eigenvalue. Each such contribution has positive residue and at least
one backtrack is included at each center. Thus the largest eigenvalue
is zero. In particular every center-strip Perron eigenvalue is
nonpositive, without any hypothesis on subleading degeneracies.

## Cyclic obstruction when all arc Perron shifts vanish

Set \(g=t^2>1\) and, on each physical arc \(i\) with coordinate \(x\in[0,a]\),
put
\[
p_i=\int k_+,\quad m_i=\int k_-,\qquad
u_i=\frac{\int k_+(x)e^{2\beta x}\,dx}{p_i},\quad
w_i=\frac{\int k_-(x)e^{-2\beta x}\,dx}{m_i}.
\]
Then \(1<u_i<g\), \(g^{-1}<w_i<1\), and the arc Perron eigenvalue is
zero precisely when \(u_iw_i=1\). If all arc Perron eigenvalues are
zero, the off-diagonal multipliers in the center strip about \(x_i\)
are \(A_\ell=u_{i-1}/g<A_r=u_i\) on the plus sheet and their
reciprocals on the minus sheet. Nonpositivity of its Perron eigenvalue
is equivalent to a nonnegative determinant. Explicitly it requires
\[
(p_{i-1}+p_i)(m_{i-1}+m_i)
\ \ge\
(p_{i-1}A_\ell+p_iA_r)(m_{i-1}/A_\ell+m_i/A_r).
\]
Subtract the unmixed products and divide by \(A_r-A_\ell>0\). This
gives \((p_i/m_i)A_r\le(p_{i-1}/m_{i-1})A_\ell\). Hence
\[
\frac{p_i}{m_i}u_i\le\frac1g\frac{p_{i-1}}{m_{i-1}}u_{i-1},
\]
which is impossible when multiplied around the circle. A fortiori an
exact match is impossible when all arc averages have the same Perron
eigenvalue, or when no nonzero arc Perron pole can be canceled by a
subleading pole in its color group.

For general rates, these results force at least one strictly negative
arc Perron shift and a coincident subleading shift in each ordered
color group containing that arc. They do not eliminate such
coincidences. The analysis has not been checked in Lean.
