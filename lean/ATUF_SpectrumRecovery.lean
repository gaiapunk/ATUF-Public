import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ATUF.SpectrumWeight

noncomputable def normalizedWeight (c : ℝ) : ℝ := c / (1 + c)^2

theorem normalizedWeight_strictMonoOn :
    StrictMonoOn normalizedWeight (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha0 := ha.1
  have hb0 := hb.1
  have hb1 := hb.2
  have ha1 : a < 1 := lt_of_lt_of_le hab hb1
  have hab1 : a * b < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ha0.le hb1) ha1
  have hpos : 0 < (b - a) * (1 - a * b) :=
    mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab1)
  unfold normalizedWeight
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hpos]

theorem normalizedWeight_inverse (c : ℝ) (hc : 0 < c) :
    normalizedWeight c⁻¹ = normalizedWeight c := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hc1 : 1 + c ≠ 0 := by positivity
  have hci1 : 1 + c⁻¹ ≠ 0 := by positivity
  unfold normalizedWeight
  field_simp [hc0, hc1, hci1]
  ring

open Polynomial

abbrev Weight := Set.Ioc (0 : ℝ) 1

private theorem weight_pos (c : Weight) : 0 < normalizedWeight c.1 := by
  unfold normalizedWeight
  have := c.2.1
  positivity

noncomputable def factor (c : Weight) : ℝ[X] :=
  C (normalizedWeight c.1) * X + 1

noncomputable def product (s : Multiset Weight) : ℝ[X] :=
  (s.map factor).prod

private noncomputable def root (c : Weight) : ℝ :=
  -(normalizedWeight c.1)⁻¹

private theorem roots_factor (c : Weight) : (factor c).roots = {root c} := by
  let a := Units.mk0 (normalizedWeight c.1) (ne_of_gt (weight_pos c))
  simpa [factor, root, a] using
    (Polynomial.roots_C_mul_X_add_C_of_IsUnit (1 : ℝ) a)

private theorem factor_ne_zero (c : Weight) : factor c ≠ 0 := by
  intro h
  have hh := congrArg (Polynomial.eval (0 : ℝ)) h
  simp [factor] at hh

private theorem product_roots (s : Multiset Weight) :
    (product s).roots = s.map root := by
  classical
  unfold product
  rw [Polynomial.roots_multiset_prod, Multiset.bind_map]
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih => simp [roots_factor, ih]
  · simp [factor_ne_zero]

theorem product_injective : Function.Injective product := by
  intro s t h
  have hRoot : Function.Injective root := by
    intro x y hxy
    apply Subtype.ext
    apply normalizedWeight_strictMonoOn.injOn x.2 y.2
    have hInv : (normalizedWeight x.1)⁻¹ = (normalizedWeight y.1)⁻¹ :=
      neg_injective hxy
    exact inv_injective hInv
  apply Multiset.map_injective hRoot
  simpa only [product_roots] using congrArg Polynomial.roots h

theorem eval_product (s : Multiset Weight) (x : ℝ) :
    (product s).eval x = (s.map fun c => 1 + normalizedWeight c.1 * x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [product]
  | cons c s ih =>
      simp only [product, Multiset.map_cons, Multiset.prod_cons, eval_mul]
      rw [show (s.map factor).prod.eval x = _ from ih]
      simp [factor, add_comm]

/-- Agreement of the response products at infinitely many scales recovers the
positive normalized spectrum, including multiplicities. -/
theorem spectrum_eq_of_infinite_eval_eq (s t : Multiset Weight)
    (h : Set.Infinite {x : ℝ | (product s).eval x = (product t).eval x}) :
    s = t :=
  product_injective (Polynomial.eq_of_infinite_eval_eq _ _ h)

#print axioms normalizedWeight_strictMonoOn
#print axioms normalizedWeight_inverse
#print axioms product_injective
#print axioms eval_product
#print axioms spectrum_eq_of_infinite_eval_eq

end ATUF.SpectrumWeight
