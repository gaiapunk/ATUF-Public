# PC-381 proof guide

Fix a marked parking realization whose centers are 1-separated and 2-covering. Write $V_p$ for the strict Voronoi cell and $E_p$ for its rotated ellipse. Let $\eta=10^{24}$ and let $A$ be the ordinary Dirichlet Rayleigh infimum of that ellipse. For a region $U$, write $M_U(u)=\int_U |u|^2$ and $G_U(u)=\int_U|\nabla u|^2$. Fix a spectral parameter $\lambda\in(A/\eta,b)$, where $b=(A+1/200)/\eta$. [`certificateTEGroundLevel`][ground]

**TE.** Each cell has an ellipse-supported trial with cell average one and TE Rayleigh quotient bounded by a common $a_{\rm TE}<\lambda$. The trial comes from the Dirichlet infimum, using $A<\eta\lambda$. Subtract the cell average times this trial to obtain a remainder $w$ with $\int_{V_p}w=0$. A controlled extension of the exterior data reduces the estimate to a supported Dirichlet remainder with its cell average removed. The resulting bound is
$$
(A+1/200)M_{V_p}(w)\le G_{E_p}(w)+\eta G_{V_p\setminus E_p}(w).
$$
Dividing by $\eta$ gives the lower bound $b$ in TE's unweighted mass. [`exists_uniform_TE_mean_trials`][te-low], [`certificate_voronoi_physical_extension`][te-fill], [`certificate_TE_native_cell_high`][te-high]

**TM.** Each cell has two supported trials whose inclusion values are $1$ and the exact cosine dipole profile $g_p=\texttt{physicalCosine99Read}$, obtained from the disk dipole by the inverse ellipse chart. Their span has weighted TM Rayleigh quotient bounded by a common $a_{\rm TM}<A/\eta$. The trial coefficients recover the exact inclusion moments, so the remainder $w$ satisfies $\int_{E_p}w=0$ and $\int_{E_p}w g_p=0$. The harmonic extension preserves the pulled-back inclusion values and hence both moments. The constrained estimate gives $N M_{E_p}(w)\le G_{V_p}(w)$ for $N>A+100$. The cell estimate $M_{V_p\setminus E_p}(w)\le C(G_{V_p}(w)+M_{E_p}(w))$ with $C=11000000$ then controls the exterior part of the TM mass. At the stated contrast the effective scaled bound $N/(1+C/\eta+CN/\eta)$ exceeds $A+1/200$. Thus TM has the same lower bound $b$ for its full mass $\eta M_{E_p}+M_{V_p\setminus E_p}$. [`cellTrace_zero_reads`][tm-moments], [`actual_TM_high_cell`][tm-high], [`certificate_TM_native_cell_high_of_proxy`][tm-weighted], [`certificate_TM_whole_resolvent_packed`][tm-low]

**Whole-plane resolvent.** Disjoint supports and a square-summability bound on the recovered coefficients make the sum of trial components a bounded projection $P$ on $H^1$. The cells cover the plane up to null boundaries. Their mass and energy sums give the whole-plane forms, so $x=Pu$ has Rayleigh quotient at most $a<\lambda$ and $y=u-Pu$ has quotient at least $b>\lambda$ whenever these vectors are nonzero. For either polarization let $F_\lambda=q-\lambda m$ be its shifted form, where $m$ is its mass pairing. Symmetry cancels the mixed terms in the following identity and bound.
$$
F_\lambda(u,(I-2P)u)=-F_\lambda(x,x)+F_\lambda(y,y)
   \ \ge\ c_\lambda(\|x\|_{H^1}^2+\|y\|_{H^1}^2)
$$
for some $c_\lambda>0$, by equivalence of the form and $H^1$ norms. Since $I-2P$ is a bounded involution, coercivity gives a bounded inverse from the dual of $H^1$ to $H^1$. The associated shifted operator has a bounded inverse on the corresponding $L^2$ space, and the estimate extends to its complexification. It holds for both forms on the same full-measure set throughout the interval. The common frequency interval is $(\sqrt{A/\eta},\sqrt{b})$. [`cellProjection_trace`][projection], [`splitForm_coercive`][coercivity], [`cellBracketing_associated_gap_of_norm_le`][inverse], [`goodMarkedLaw_ae_native_dual_gap`][law]

**Frozen target.** The registered theorem `exists_disordered_complete_gap` asserts admissibility and the real Schwartz-test dual lower bounds for both shifted forms. The proof transfers the operator result to those exact tests by density. Expert review evaluates the fidelity of the registered formulation to the physical question. [Frozen `Challenge.lean`][challenge], [`frozen_gap_of_native_dual`][frozen], [`exists_disordered_complete_gap`][final], [raw pinned Lean source][raw]

[ground]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L12554
[te-low]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L15760
[te-fill]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L14145
[te-high]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L14922
[tm-moments]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L28828
[tm-high]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L28599
[tm-weighted]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L24891
[tm-low]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L28883
[projection]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L15229
[coercivity]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L627
[inverse]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L1096
[law]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L33971
[challenge]: https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/blob/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000381/tests/verifier/lean/Challenge.lean#L62
[frozen]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L29672
[final]: https://github.com/gaiapunk/ATUF-Public/blob/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean#L34013
[raw]: https://raw.githubusercontent.com/gaiapunk/ATUF-Public/448022e893b9f46049e87dd5262cdf3e5fe7d3df/research/openrsi/pc-381/submission/Solution.lean
