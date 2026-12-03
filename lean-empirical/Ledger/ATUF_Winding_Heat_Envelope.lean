import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem polynomial_gaussian_envelope (k : ℕ) (q : ℝ) (hk : 0 < k) (hq : 0 ≤ q) :
    (q + 1)^k * Real.exp (-q) ≤ (2*(k : ℝ))^k * Real.exp (-q/2) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let c : ℝ := 2*(k : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hce : 1 ≤ c := by
    have hkn : (1 : ℕ) ≤ k := by omega
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    dsimp [c]
    linarith
  have hbase : q + 1 ≤ c * Real.exp (q/c) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q/c)) hc.le
    have hid : c * (q/c + 1) = q + c := by field_simp [ne_of_gt hc]
    rw [hid] at he
    linarith
  have hp : (q + 1)^k ≤ (c * Real.exp (q/c))^k := by gcongr
  calc
    _ ≤ (c * Real.exp (q/c))^k * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2
      dsimp [c]
      field_simp [ne_of_gt hkR]; ring

theorem summable_polynomial_heat_shells (k : ℕ) (hk : 0 < k) :
    Summable (fun n : ℕ => ((n : ℝ) + 1)^k * Real.exp (-(n : ℝ))) := by
  have hr : Real.exp (-(1/2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(1/2 : ℝ))).le hr
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (hs.mul_left ((2*(k : ℝ))^k))
  intro n
  rw [← Real.exp_natCast_mul]
  have he : (n : ℝ) * (-(1/2 : ℝ)) = -(n : ℝ)/2 := by ring
  rw [he]
  exact polynomial_gaussian_envelope k n hk (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.polynomial_gaussian_envelope
#print axioms ATUF.Winding.summable_polynomial_heat_shells
