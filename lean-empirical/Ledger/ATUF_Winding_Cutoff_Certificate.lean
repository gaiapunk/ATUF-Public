import Mathlib
set_option warningAsError true

namespace ATUF.Winding

-- This coarser envelope suffices for the rational saddle enclosures.
theorem cubic_heat_tail_envelope (q : ℝ) (hq : 1 ≤ q) :
    q^3 * Real.exp (-(3/10 : ℝ)*q) ≤
      8000 * Real.exp (-(3/20 : ℝ)*q) := by
  have h := Real.add_one_le_exp (q/20)
  have h₁ : q ≤ 20*Real.exp (q/20) := by linarith
  have hq0 : 0 ≤ q := by linarith
  have h₃ := pow_le_pow_left₀ hq0 h₁ 3
  calc
    _ ≤ (20*Real.exp (q/20))^3 * Real.exp (-(3/10 : ℝ)*q) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
      ring

theorem cutoff_gaussian_small : Real.exp (-(3/20 : ℝ)*25^2) ≤ (1/2 : ℝ)^93 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  calc
    _ ≤ Real.exp (-93) := Real.exp_le_exp.mpr (by norm_num)
    _ = Real.exp (-1)^93 := by rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ (1/2 : ℝ)^93 := pow_le_pow_left₀ (Real.exp_pos _).le hinv 93

theorem cutoff_tail_constants :
    (4 : ℝ)*8000*2*15*(1/2 : ℝ)^93 < 1/10^20 := by norm_num

theorem cutoff_axis_tail :
    (∑' n : ℕ, Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2)) ≤ 2*(1/2 : ℝ)^93 := by
  have hr : (1/2 : ℝ) < 1 := by norm_num
  have hgeo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) hr
  have hs := hgeo.mul_left ((1/2 : ℝ)^93)
  have hle (n : ℕ) : Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2) ≤
      (1/2 : ℝ)^93*(1/2 : ℝ)^n := by
    have hpow : Real.exp (-(n : ℝ)) ≤ (1/2 : ℝ)^n := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hh : Real.exp (-1) ≤ (1/2 : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h
      rw [show -(n : ℝ) = (n : ℝ)*(-1) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh n
    calc
      _ ≤ Real.exp (-(3/20 : ℝ)*25^2) * Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul cutoff_gaussian_small hpow (Real.exp_pos _).le (by positivity)
  have hl := Summable.of_nonneg_of_le (fun n : ℕ => (Real.exp_pos (-(3/20 : ℝ)*(25+(n : ℝ))^2)).le) hle hs
  calc
    _ ≤ ∑' n : ℕ, (1/2 : ℝ)^93*(1/2 : ℝ)^n := hl.tsum_le_tsum hle hs
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) hr]
      norm_num

end ATUF.Winding
#print axioms ATUF.Winding.cubic_heat_tail_envelope
#print axioms ATUF.Winding.cutoff_gaussian_small
#print axioms ATUF.Winding.cutoff_tail_constants
#print axioms ATUF.Winding.cutoff_axis_tail
