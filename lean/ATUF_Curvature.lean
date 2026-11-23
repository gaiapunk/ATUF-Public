import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# ATUF: sharp static spherical curvature ceiling

Research direction: ATUF Research. Mathematical and Lean drafting:
ChatGPT (OpenAI). This module proves the algebraic core of the curvature
ceiling independently of RH and independently of the Einstein equations.
It does not prove the geometric identity or construct a spacetime solution.
The pinned project records the compiler and axiom audit.

For a static spherical lapse `f`, the geometric identification to verify is

* `a = ell^2 * 2*G*m/r^3`;
* `b = rho/rho0` with `rho0 = 3/(8*pi*G*ell^2)`;
* `d = -r*rho'/rho0`;
* `ell^2 * f'/r = a - 3*b`;
* `ell^2 * f'' = 3*d - 2*a`;
* `ell^2 * (1-f)/r^2 = a`.

The dimensionless curvature is then `(3*d-2*a)^2 + 4*(a-3*b)^2 + 4*a^2`.
The inequalities `0 ≤ b ≤ a ≤ 1` and `0 ≤ d ≤ 1` are explicit assumptions.
Unlike the earlier two-case estimate, the proof below uses a single global
polynomial majorant with a nonnegative gap and characterizes exact equality.
-/

namespace ATUF.Curvature

noncomputable def normalizedK (a b d : ℝ) : ℝ :=
  (3*d - 2*a)^2 + 4*(a - 3*b)^2 + 4*a^2

/-- A simpler global polynomial majorant, using `a² ≤ a`, `b² ≤ a*b`,
`a*b ≤ b`, and `d² ≤ d`. All four inequalities follow from the indicated
unit simplex constraints; no spectral assumptions are needed. -/
theorem polynomial_majorant (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    normalizedK a b d ≤ 12*a + 12*b + d*(9 - 12*a) := by
  have haa := mul_nonneg ha (sub_nonneg.mpr ha1)
  have hbb := mul_nonneg hb (sub_nonneg.mpr hba)
  have hab := mul_nonneg hb (sub_nonneg.mpr ha1)
  have hdd := mul_nonneg hd (sub_nonneg.mpr hd1)
  unfold normalizedK
  nlinarith only [haa, hbb, hab, hdd]

/-- Quantitative deficit below the curvature ceiling. Each of the three
terms on the right is nonnegative under the hypotheses. -/
theorem curvature_deficit (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    12*(1-b) + 12*(1-d)*(1-a) + 3*d ≤ 24 - normalizedK a b d := by
  have h := polynomial_majorant a b d ha ha1 hb hba hd hd1
  nlinarith only [h]

/-- A useful stability refinement: proximity to the ceiling forces both the
normalized local density to approach one and the normalized slope to zero. -/
theorem curvature_stability (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    12*(1-b) + 3*d ≤ 24 - normalizedK a b d := by
  have h := curvature_deficit a b d ha ha1 hb hba hd hd1
  have hprod := mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr ha1)
  nlinarith only [h, hprod]

/-- The sharp universal dimensionless bound for the specified algebraic model. -/
theorem normalized_curvature_bound (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    normalizedK a b d ≤ 24 := by
  have h := curvature_stability a b d ha ha1 hb hba hd hd1
  have hb1 : b ≤ 1 := hba.trans ha1
  linarith only [h, hb1, hd]

theorem central_value : normalizedK 1 1 0 = 24 := by
  norm_num [normalizedK]

/-- Equality is unique on the entire admissible simplex: the central
configuration `(1,1,0)` saturates the bound. -/
theorem equality_iff (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    normalizedK a b d = 24 ↔ a = 1 ∧ b = 1 ∧ d = 0 := by
  constructor
  · intro heq
    have h := curvature_stability a b d ha ha1 hb hba hd hd1
    have hb1 : b ≤ 1 := hba.trans ha1
    have hbeq : b = 1 := by linarith only [h, heq, hb1, hd]
    have hdeq : d = 0 := by linarith only [h, heq, hb1, hd]
    have haeq : a = 1 := by linarith only [hbeq, ha1, hba]
    exact ⟨haeq, hbeq, hdeq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact central_value

/-- Dimensionful ceiling, conditional on the metric-to-curvature identity. -/
theorem dimensionful_curvature_bound (ell K a b d : ℝ)
    (hell : 0 < ell)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hK : K * ell^4 = normalizedK a b d) :
    K ≤ 24 / ell^4 := by
  apply (le_div_iff₀ (pow_pos hell 4)).2
  rw [hK]
  exact normalized_curvature_bound a b d ha ha1 hb hba hd hd1

/-- Strictness at every radius whose local density is below the central
density, regardless of the other admissible curvature variables. -/
theorem strictly_below_ceiling (a b d : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (hb1 : b < 1)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    normalizedK a b d < 24 := by
  have h := curvature_stability a b d ha ha1 hb hba hd hd1
  linarith only [h, hb1, hd]

/-- Exact dimensionful equality provided the central geometry has the
stated regular limit. This lemma only transports the normalization. -/
theorem central_dimensionful_value (ell K : ℝ) (hell : 0 < ell)
    (hK : K * ell^4 = normalizedK 1 1 0) : K = 24 / ell^4 := by
  apply (eq_div_iff (ne_of_gt (pow_pos hell 4))).2
  rw [hK, central_value]

#print axioms polynomial_majorant
#print axioms curvature_deficit
#print axioms curvature_stability
#print axioms normalized_curvature_bound
#print axioms equality_iff
#print axioms dimensionful_curvature_bound
#print axioms strictly_below_ceiling
#print axioms central_dimensionful_value

end ATUF.Curvature
