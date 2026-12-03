import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem exp_bounds_for_stretch (u : ℝ) (hu : |u| ≤ Real.log 2) :
    1/2 ≤ Real.exp u ∧ Real.exp u ≤ 2 := by
  have h := abs_le.mp hu
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hhalf : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, h2]
    norm_num
  exact ⟨hhalf ▸ Real.exp_le_exp.mpr h.1, h2 ▸ Real.exp_le_exp.mpr h.2⟩

theorem rectangular_length_bounds (u m n : ℝ) (hu : |u| ≤ Real.log 2) :
    (m^2+n^2)/2 ≤ Real.exp (-u)*m^2+Real.exp u*n^2 ∧
    Real.exp (-u)*m^2+Real.exp u*n^2 ≤ 2*(m^2+n^2) := by
  have a := exp_bounds_for_stretch (-u) (by simpa only [abs_neg] using hu)
  have b := exp_bounds_for_stretch u hu
  constructor <;> linarith [mul_le_mul_of_nonneg_right a.1 (sq_nonneg m),
    mul_le_mul_of_nonneg_right a.2 (sq_nonneg m),
    mul_le_mul_of_nonneg_right b.1 (sq_nonneg n),
    mul_le_mul_of_nonneg_right b.2 (sq_nonneg n)]

theorem rectangular_first_factor_bound (u m n : ℝ) (hu : |u| ≤ Real.log 2) :
    |Real.exp u*n^2-Real.exp (-u)*m^2| ≤ 2*(m^2+n^2) := by
  have h := rectangular_length_bounds u m n hu
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg (Real.exp_pos u).le (sq_nonneg n),
    mul_nonneg (Real.exp_pos (-u)).le (sq_nonneg m)]

theorem rectangular_heat_uniform (β u m n : ℝ) (hb : 0 ≤ β)
    (hu : |u| ≤ Real.log 2) :
    Real.exp (-β*(Real.exp (-u)*m^2+Real.exp u*n^2)) ≤
      Real.exp (-β*((m^2+n^2)/2)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (rectangular_length_bounds u m n hu).1 (neg_nonpos.mpr hb)

theorem rectangular_second_heat_bound (β u m n : ℝ) (hb : 0 ≤ β)
    (hu : |u| ≤ Real.log 2) :
    |(β^2*(Real.exp u*n^2-Real.exp (-u)*m^2)^2 -
      β*(Real.exp (-u)*m^2+Real.exp u*n^2)) *
        Real.exp (-β*(Real.exp (-u)*m^2+Real.exp u*n^2))| ≤
      (β^2*(2*(m^2+n^2))^2+β*(2*(m^2+n^2))) *
        Real.exp (-β*((m^2+n^2)/2)) := by
  let H := Real.exp (-u)*m^2+Real.exp u*n^2
  let D := Real.exp u*n^2-Real.exp (-u)*m^2
  have hH := rectangular_length_bounds u m n hu
  have hD := rectangular_first_factor_bound u m n hu
  have hD2 : D^2 ≤ (2*(m^2+n^2))^2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg D) hD 2
  have h1 := mul_le_mul_of_nonneg_left hD2 (sq_nonneg β)
  have h2 := mul_le_mul_of_nonneg_left hH.2 hb
  have hpoly : |β^2*D^2-β*H| ≤ β^2*(2*(m^2+n^2))^2+β*(2*(m^2+n^2)) := by
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (sq_nonneg β) (sq_nonneg D),
      mul_nonneg hb (show 0 ≤ H by dsimp [H]; positivity),
      mul_nonneg hb (show 0 ≤ 2*(m^2+n^2) by positivity),
      mul_nonneg (sq_nonneg β) (sq_nonneg (2*(m^2+n^2)))]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hpoly (rectangular_heat_uniform β u m n hb hu) (Real.exp_pos _).le (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.exp_bounds_for_stretch
#print axioms ATUF.Winding.rectangular_length_bounds
#print axioms ATUF.Winding.rectangular_first_factor_bound
#print axioms ATUF.Winding.rectangular_heat_uniform
#print axioms ATUF.Winding.rectangular_second_heat_bound
