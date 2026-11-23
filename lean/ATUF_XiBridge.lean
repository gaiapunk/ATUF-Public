import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ATUF.XiBridge

noncomputable def spectralProduct (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∏' n, (1 + a n * y)

noncomputable def reciprocalKernel (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∏' n, ((1 + a n * x) * (1 + a n * x⁻¹) / (1 + a n) ^ 2)

noncomputable def normalizedWeight (c : ℝ) : ℝ :=
  c / (1 + c)^2

theorem spectralProduct_multipliable {a : ℕ → ℝ} (ha : Summable a) (y : ℝ) :
    Multipliable (fun n => 1 + a n * y) :=
  Real.multipliable_one_add_of_summable (ha.mul_right y)

theorem spectralProduct_pos {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 ≤ y) :
    0 < spectralProduct a y := by
  have h (n : ℕ) : 0 < 1 + a n * y :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (hn n) hy))
  have hlog := Real.summable_log_one_add_of_summable (ha.mul_right y)
  unfold spectralProduct
  rw [← Real.rexp_tsum_eq_tprod h hlog]
  exact Real.exp_pos _

/-- The reciprocal product is an exactly normalized product of the two
ordinary determinant values. Nonnegative summable weights suffice. -/
theorem reciprocalKernel_eq {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ n, 0 ≤ a n) (x : ℝ) :
    reciprocalKernel a x =
      spectralProduct a x * spectralProduct a x⁻¹ / (spectralProduct a 1)^2 := by
  have hposProd := (spectralProduct_multipliable ha x).hasProd
  have hnegProd := (spectralProduct_multipliable ha x⁻¹).hasProd
  have h₁ := (spectralProduct_multipliable ha 1).hasProd
  have hₙ := hposProd.mul hnegProd
  have hd := h₁.mul h₁
  have hpos : 0 < spectralProduct a (1 : ℝ) := spectralProduct_pos ha hn zero_le_one
  have hden : spectralProduct a 1 * spectralProduct a 1 ≠ 0 :=
    mul_ne_zero hpos.ne' hpos.ne'
  have hlim := Filter.Tendsto.div hₙ hd hden
  change Filter.Tendsto (fun s : Finset ℕ =>
    (∏ n ∈ s, (1 + a n * x) * (1 + a n * x⁻¹)) /
    (∏ n ∈ s, (1 + a n * 1) * (1 + a n * 1))) _ _ at hlim
  have hprod :
      HasProd (fun n => (1 + a n * x) * (1 + a n * x⁻¹) / (1 + a n)^2)
        (spectralProduct a x * spectralProduct a x⁻¹ / (spectralProduct a 1)^2) := by
    change Filter.Tendsto _ Filter.atTop _
    simpa only [spectralProduct, Finset.prod_div_distrib, mul_one, pow_two]
      using hlim
  exact hprod.tprod_eq

/-- The paired kernel uses the normalized weights in the reciprocal variable. -/
theorem reciprocalKernel_eq_normalizedProduct {a : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 0 < x) :
    reciprocalKernel a x =
      spectralProduct (fun n => normalizedWeight (a n)) (x + x⁻¹ - 2) := by
  unfold reciprocalKernel spectralProduct
  apply tprod_congr
  intro n
  have hden : (1 + a n) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (hn n))).ne'
  unfold normalizedWeight
  field_simp [hx.ne', hden]
  ring

private theorem normalizedWeight_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ normalizedWeight c :=
  div_nonneg hc (sq_nonneg _)

private theorem normalizedWeight_le {c : ℝ} (hc : 0 ≤ c) :
    normalizedWeight c ≤ c := by
  have hden : 0 < (1 + c)^2 :=
    pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hc)) 2
  apply (div_le_iff₀ hden).2
  have hsq : 1 ≤ (1 + c)^2 := by nlinarith [sq_nonneg c]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hc

private theorem normalizedWeight_lt {c : ℝ} (hc : 0 < c) :
    normalizedWeight c < c := by
  have hden : 0 < (1 + c)^2 :=
    pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hc.le)) 2
  apply (div_lt_iff₀ hden).2
  have hsq : 1 < (1 + c)^2 := by nlinarith [sq_nonneg c]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hsq hc

/-- With at least one positive weight the normalized and original spectral
products differ at every strictly positive argument. -/
theorem normalizedProduct_lt_spectralProduct {a : ℕ → ℝ}
    (ha : Summable a) (hn : ∀ n, 0 ≤ a n) {j : ℕ} (hj : 0 < a j)
    {t : ℝ} (ht : 0 < t) :
    spectralProduct (fun n => normalizedWeight (a n)) t < spectralProduct a t := by
  let b (n : ℕ) := normalizedWeight (a n)
  have hb0 (n : ℕ) : 0 ≤ b n := normalizedWeight_nonneg (hn n)
  have hba (n : ℕ) : b n ≤ a n := normalizedWeight_le (hn n)
  have hb : Summable b := Summable.of_nonneg_of_le hb0 hba ha
  have hbpos (n : ℕ) : 0 < 1 + b n * t :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (hb0 n) ht.le))
  have hapos (n : ℕ) : 0 < 1 + a n * t :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (hn n) ht.le))
  have hblog := Real.summable_log_one_add_of_summable (hb.mul_right t)
  have halog := Real.summable_log_one_add_of_summable (ha.mul_right t)
  have hlog (n : ℕ) : Real.log (1 + b n * t) ≤ Real.log (1 + a n * t) :=
    Real.log_le_log (hbpos n) (add_le_add_left (mul_le_mul_of_nonneg_right (hba n) ht.le) 1)
  have hlogj : Real.log (1 + b j * t) < Real.log (1 + a j * t) :=
    Real.log_lt_log (hbpos j)
      (add_lt_add_left (mul_lt_mul_of_pos_right (normalizedWeight_lt hj) ht) 1)
  change spectralProduct b t < spectralProduct a t
  unfold spectralProduct
  rw [← Real.rexp_tsum_eq_tprod hbpos hblog, ← Real.rexp_tsum_eq_tprod hapos halog]
  exact Real.exp_lt_exp.mpr (Summable.tsum_lt_tsum hlog hlogj hblog halog)

/-- The centered genus-one factors cancel their exponential parts in pairs. -/
theorem canonicalFactors_pair (z : ℂ) :
    ((1 - z) * Complex.exp z) * ((1 + z) * Complex.exp (-z)) = 1 - z^2 := by
  rw [show (1 - z) * Complex.exp z * ((1 + z) * Complex.exp (-z)) =
    ((1-z)*(1+z)) * (Complex.exp z * Complex.exp (-z)) by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  ring

/-- The centered paired Hadamard identification is an explicit hypothesis.
For the completed xi function under RH it comes from pairing
the zeros 1/2 ± iγ, with aₙ = γₙ⁻². -/
theorem reciprocalKernel_eq_xiQuotient_of_paired {a : ℕ → ℝ}
    (ha : Summable a) (hn : ∀ n, 0 ≤ a n)
    (xi : ℝ → ℝ) (hxi0 : xi (1 / 2) ≠ 0)
    (hpaired : ∀ u : ℝ, xi (1 / 2 + u) / xi (1 / 2) = spectralProduct a (u ^ 2))
    {x : ℝ} (hx : 0 < x) :
    reciprocalKernel a x =
      xi (1 / 2 + √x) * xi (1 / 2 + √(x⁻¹)) / (xi (3 / 2))^2 := by
  have hp := hpaired (√x)
  have hm := hpaired (√(x⁻¹))
  have h1 := hpaired 1
  rw [Real.sq_sqrt hx.le] at hp
  rw [Real.sq_sqrt (inv_pos.mpr hx).le] at hm
  rw [one_pow, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h1
  have hxipos : 0 < spectralProduct a (1 : ℝ) := spectralProduct_pos ha hn zero_le_one
  have hxid : xi (3 / 2) ≠ 0 := by
    intro h
    rw [h, zero_div] at h1
    exact hxipos.ne' h1.symm
  rw [reciprocalKernel_eq ha hn, ← hp, ← hm, ← h1]
  field_simp [hxi0, hxid]
  ring

#print axioms spectralProduct_multipliable
#print axioms spectralProduct_pos
#print axioms reciprocalKernel_eq
#print axioms reciprocalKernel_eq_normalizedProduct
#print axioms normalizedProduct_lt_spectralProduct
#print axioms canonicalFactors_pair
#print axioms reciprocalKernel_eq_xiQuotient_of_paired

end ATUF.XiBridge
