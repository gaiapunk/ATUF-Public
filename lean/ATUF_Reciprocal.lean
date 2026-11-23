import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# ATUF: reciprocal geometric scale selection

Phase 891 continuation (2026-11-21).
Research direction: ATUF Research.
Lean drafting: ChatGPT (OpenAI).

These are algebraic statements in real numbers, independent of RH.
The arithmetic interpretation is obtained by setting each coefficient to
`1 / γ^2` and taking each multiplicity to be a natural number.
The finite products are formalized here; infinite-product convergence,
identification with the completed zeta function under RH, and a dynamical
derivation of the variational prescription remain separate obligations.

Status: source draft; no Lean toolchain was found in this workspace.
-/

namespace ATUF.Reciprocal

/-- The normalized paired spectral factor, with signed reciprocal scale. -/
noncomputable def ratio (a x : ℝ) : ℝ :=
  ((1 + a*x) * (1 + a*x⁻¹)) / (1+a)^2

theorem ratio_inverse (a x : ℝ) :
    ratio a x⁻¹ = ratio a x := by
  simp only [ratio, inv_inv]
  ring

theorem ratio_one (a : ℝ) (ha : 0 ≤ a) :
    ratio a 1 = 1 := by
  have hn : 1 + a ≠ 0 := by linarith
  simp only [ratio, mul_one, inv_one]
  field_simp [hn]
  ring

/-- The positive defect is an exact square, not an approximation. -/
theorem ratio_defect (a x : ℝ) (ha : 0 ≤ a) (hx : 0 < x) :
    ratio a x = 1 + a*(x-1)^2 / (x*(1+a)^2) := by
  have hn : 1 + a ≠ 0 := by linarith
  unfold ratio
  field_simp [hn, ne_of_gt hx]
  ring

theorem ratio_ge_one (a x : ℝ) (ha : 0 ≤ a) (hx : 0 < x) :
    1 ≤ ratio a x := by
  rw [ratio_defect a x ha hx]
  have hd : 0 ≤ a*(x-1)^2 / (x*(1+a)^2) := by positivity
  linarith

theorem ratio_gt_one (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hx1 : x ≠ 1) : 1 < ratio a x := by
  rw [ratio_defect a x ha.le hx]
  have hne : x-1 ≠ 0 := sub_ne_zero.mpr hx1
  have hs : 0 < (x-1)^2 := by
    exact sq_pos_of_ne_zero hne
  have hd : 0 < a*(x-1)^2 / (x*(1+a)^2) := by
    apply div_pos (mul_pos ha hs)
    positivity
  linarith

private theorem multiply_ge_one (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ x*y := by
  calc
    1 = (1:ℝ)*1 := by ring
    _ ≤ x*y := mul_le_mul hx hy (by norm_num) (by linarith)

private theorem power_ge_one (x : ℝ) (h : 1 ≤ x) (n : ℕ) : 1 ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact multiply_ge_one _ _ ih h

private theorem power_gt_one (x : ℝ) (h : 1 < x) (n : ℕ) (hn : 0 < n) :
    1 < x^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    have hp := power_ge_one x h.le n
    calc
      1 < x := h
      _ = 1*x := by ring
      _ ≤ x^n*x := mul_le_mul_of_nonneg_right hp (by linarith)

/-- The finite spectral product; multiplicity is encoded by exponentiation. -/
noncomputable def finiteRatio {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ s, ratio (a i) x ^ m i

private theorem product_ge_one {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ w i) : 1 ≤ ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hi' : 1 ≤ w i := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, 1 ≤ w j := by
      intro j hj
      exact h j (Finset.mem_insert_of_mem hj)
    exact multiply_ge_one _ _ hi' (ih hs)

theorem finiteRatio_ge_one {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : 0 < x) :
    1 ≤ finiteRatio s a m x := by
  unfold finiteRatio
  apply product_ge_one
  intro i hi
  exact power_ge_one _ (ratio_ge_one _ _ (ha i hi) hx) _

theorem finiteRatio_one {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    finiteRatio s a m 1 = 1 := by
  unfold finiteRatio
  calc
    (∏ i ∈ s, ratio (a i) 1 ^ m i) = ∏ i ∈ s, (1:ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ratio_one _ (ha i hi), one_pow]
    _ = 1 := by simp

theorem finiteRatio_inverse {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ) :
    finiteRatio s a m x⁻¹ = finiteRatio s a m x := by
  simp only [finiteRatio, ratio_inverse]

/-- A single active spectral factor gives strict resistance away from unity.
The other factors need only have nonnegative coefficients. -/
theorem finiteRatio_gt_one {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : 0 < x) (hx1 : x ≠ 1)
    (i : ι) (hi : i ∈ s) (hai : 0 < a i) (hmi : 0 < m i) :
    1 < finiteRatio s a m x := by
  classical
  have hactive : 1 < ratio (a i) x ^ m i :=
    power_gt_one _ (ratio_gt_one _ _ hai hx hx1) _ hmi
  have hrest : 1 ≤ ∏ j ∈ s.erase i, ratio (a j) x ^ m j := by
    apply product_ge_one
    intro j hj
    exact power_ge_one _ (ratio_ge_one _ _ (ha j (Finset.mem_of_mem_erase hj)) hx) _
  calc
    1 < ratio (a i) x ^ m i := hactive
    _ = (ratio (a i) x ^ m i)*1 := by ring
    _ ≤ (ratio (a i) x ^ m i)*(∏ j ∈ s.erase i, ratio (a j) x ^ m j) :=
      mul_le_mul_of_nonneg_left hrest (by linarith)
    _ = finiteRatio s a m x := by
      unfold finiteRatio
      exact Finset.mul_prod_erase s (fun j => ratio (a j) x ^ m j) hi

/-- The finite logarithmic reciprocal potential. -/
noncomputable def finitePotential {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ) : ℝ :=
  Real.log (finiteRatio s a m x)

theorem finitePotential_min_iff {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (x : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : 0 < x)
    (i : ι) (hi : i ∈ s) (hai : 0 < a i) (hmi : 0 < m i) :
    0 ≤ finitePotential s a m x ∧ (finitePotential s a m x = 0 ↔ x = 1) := by
  constructor
  · exact Real.log_nonneg (finiteRatio_ge_one _ _ _ _ ha hx)
  · constructor
    · intro heq
      by_contra hne
      have hpos : 0 < finitePotential s a m x :=
        Real.log_pos (finiteRatio_gt_one _ _ _ _ ha hx hne i hi hai hmi)
      linarith
    · intro heq
      subst x
      simp [finitePotential, finiteRatio_one _ _ _ ha]

/-- Dimensionless central compactness variable used in the proposed
reciprocal scale selection, not an independently established field equation. -/
noncomputable def coreChi (G M C ell a : ℝ) : ℝ :=
  8*Real.pi*C*G*M*ell^2 / (3*a^3)

theorem coreChi_pos (G M C ell a : ℝ)
    (hG : 0 < G) (hM : 0 < M) (hC : 0 < C)
    (hell : 0 < ell) (ha : 0 < a) : 0 < coreChi G M C ell a := by
  have hp := Real.pi_pos
  unfold coreChi
  positivity

theorem core_scale_iff (G M C ell a : ℝ) (ha : 0 < a) :
    coreChi G M C ell a = 1 ↔
      a^3 = (8*Real.pi*C/3)*G*M*ell^2 := by
  have hd : 3*a^3 ≠ 0 := ne_of_gt (by positivity)
  unfold coreChi
  rw [div_eq_iff hd]
  constructor
  · intro h
    calc
      a^3 = (1*(3*a^3))/3 := by ring
      _ = (8*Real.pi*C/3)*G*M*ell^2 := by rw [← h]; ring
  · intro h
    calc
      8*Real.pi*C*G*M*ell^2 = 3*((8*Real.pi*C/3)*G*M*ell^2) := by ring
      _ = 1*(3*a^3) := by rw [← h]; ring

theorem positive_cube_injective (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a^3 = b^3) : a = b := by
  have hf : (a-b)*(a^2+a*b+b^2) = 0 := by
    calc
      _ = a^3-b^3 := by ring
      _ = 0 := by rw [h]; ring
  have hp : 0 < a^2+a*b+b^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hp))

/-- Consequently the selected core scale is unique among positive solutions,
if a solution to the variational prescription exists. -/
theorem core_scale_unique (G M C ell a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hca : coreChi G M C ell a = 1)
    (hcb : coreChi G M C ell b = 1) : a = b := by
  apply positive_cube_injective a b ha hb
  rw [(core_scale_iff G M C ell a ha).mp hca,
    (core_scale_iff G M C ell b hb).mp hcb]

/-- The selected central density is independent of mass and spectral
normalization.  This is the algebraic source of the static curvature ceiling. -/
theorem central_density (G M C ell a : ℝ)
    (hG : 0 < G) (hell : 0 < ell) (ha : 0 < a)
    (hchi : coreChi G M C ell a = 1) :
    M*C/a^3 = 3/(8*Real.pi*G*ell^2) := by
  have hpi := Real.pi_pos
  have hd : 8*Real.pi*G*ell^2 ≠ 0 := ne_of_gt (by positivity)
  have ha3 : a^3 ≠ 0 := ne_of_gt (by positivity)
  apply (div_eq_div_iff ha3 hd).2
  rw [(core_scale_iff G M C ell a ha).mp hchi]
  ring

#print axioms ratio_defect
#print axioms finiteRatio_gt_one
#print axioms finitePotential_min_iff
#print axioms core_scale_unique
#print axioms central_density

end ATUF.Reciprocal
