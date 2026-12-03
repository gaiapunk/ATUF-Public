import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem heat_tail_pointwise (β q Q : ℝ) (hb : 1 ≤ β) (hq : Q ≤ q) :
    Real.exp (-β*q) ≤ Real.exp (-(β-1)*Q) * Real.exp (-q) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hq)]

-- A summable reference heat weight controls a tail uniformly in β.
theorem heat_tail_sum {ι : Type*} (a q : ι → ℝ) (β Q : ℝ)
    (hb : 1 ≤ β) (ha : ∀ i, 0 ≤ a i) (hq : ∀ i, Q ≤ q i)
    (hs : Summable (fun i => a i * Real.exp (-q i))) :
    (∑' i, a i * Real.exp (-β*q i)) ≤
      Real.exp (-(β-1)*Q) * ∑' i, a i * Real.exp (-q i) := by
  let c := Real.exp (-(β-1)*Q)
  have upper : Summable (fun i => c * (a i * Real.exp (-q i))) := hs.mul_left c
  have le_bound (i : ι) : a i * Real.exp (-β*q i) ≤ c * (a i * Real.exp (-q i)) := by
    calc
      _ ≤ a i * (c * Real.exp (-q i)) :=
        mul_le_mul_of_nonneg_left (heat_tail_pointwise β (q i) Q hb (hq i)) (ha i)
      _ = _ := by ring
  have lower : Summable (fun i => a i * Real.exp (-β*q i)) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) le_bound upper
  calc
    _ ≤ ∑' i, c * (a i * Real.exp (-q i)) := lower.tsum_le_tsum le_bound upper
    _ = _ := tsum_mul_left

-- A shell sequence bounded by a decaying exponential is summable.
theorem summable_shell_envelope (a : ℕ → ℝ) (C t : ℝ) (ht : 0 < t)
    (ha : ∀ n, 0 ≤ a n) (h : ∀ n, a n ≤ C * Real.exp (-t)^n) :
    Summable a := by
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-t)).le hr
  exact Summable.of_nonneg_of_le ha h (hs.mul_left C)

end ATUF.Winding
#print axioms ATUF.Winding.heat_tail_pointwise
#print axioms ATUF.Winding.heat_tail_sum
#print axioms ATUF.Winding.summable_shell_envelope
