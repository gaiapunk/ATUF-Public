import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem shear_length_lower (x m n : ℝ) (hx : |x| ≤ 1/2) :
    (m^2+n^2)/2 ≤ (m+n*x)^2+n^2 := by
  have hb := abs_le.mp hx
  have hxx : x^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ x + 1/2 by linarith [hb.1])
      (show 0 ≤ 1/2 - x by linarith [hb.2])]
  nlinarith [sq_nonneg (m+2*n*x),
    mul_nonneg (show 0 ≤ 1/2-x^2 by linarith) (sq_nonneg n)]

theorem shear_first_factor_bound (x m n : ℝ) (hx : |x| ≤ 1/2) :
    |2*n*(m+n*x)| ≤ 2*(m^2+n^2) := by
  have hp := abs_le.mp hx
  have hlo := mul_le_mul_of_nonneg_right hp.1 (sq_nonneg n)
  have hhi := mul_le_mul_of_nonneg_right hp.2 (sq_nonneg n)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (m+n), sq_nonneg (m-n)]

theorem shear_second_factor_bound (m n : ℝ) :
    0 ≤ 2*n^2 ∧ 2*n^2 ≤ 2*(m^2+n^2) := by
  constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]

theorem shear_heat_uniform (β x m n : ℝ) (hb : 0 ≤ β) (hx : |x| ≤ 1/2) :
    Real.exp (-β*((m+n*x)^2+n^2)) ≤ Real.exp (-β*((m^2+n^2)/2)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (shear_length_lower x m n hx) (neg_nonpos.mpr hb)

theorem shear_second_heat_bound (β x m n : ℝ) (hb : 0 ≤ β) (hx : |x| ≤ 1/2) :
    |(β^2 * (2*n*(m+n*x))^2 - β*(2*n^2)) *
      Real.exp (-β*((m+n*x)^2+n^2))| ≤
      (β^2 * (2*(m^2+n^2))^2 + β*(2*(m^2+n^2))) *
        Real.exp (-β*((m^2+n^2)/2)) := by
  have hD := shear_first_factor_bound x m n hx
  have hD2 : (2*n*(m+n*x))^2 ≤ (2*(m^2+n^2))^2 := by
    rw [← sq_abs (2*n*(m+n*x))]
    gcongr
  have hH := shear_second_factor_bound m n
  have h1 := mul_le_mul_of_nonneg_left hD2 (sq_nonneg β)
  have h2 := mul_le_mul_of_nonneg_left hH.2 hb
  have hpoly : |β^2 * (2*n*(m+n*x))^2 - β*(2*n^2)| ≤
      β^2 * (2*(m^2+n^2))^2 + β*(2*(m^2+n^2)) := by
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (sq_nonneg β) (sq_nonneg (2*n*(m+n*x))),
      mul_nonneg hb hH.1, mul_nonneg hb (show 0 ≤ 2*(m^2+n^2) by positivity),
      mul_nonneg (sq_nonneg β) (sq_nonneg (2*(m^2+n^2)))]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hpoly (shear_heat_uniform β x m n hb hx) (Real.exp_pos _).le (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.shear_length_lower
#print axioms ATUF.Winding.shear_first_factor_bound
#print axioms ATUF.Winding.shear_second_factor_bound
#print axioms ATUF.Winding.shear_heat_uniform
#print axioms ATUF.Winding.shear_second_heat_bound
