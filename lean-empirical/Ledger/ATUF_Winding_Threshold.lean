import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem null_slope_sq (A B u x : ℝ) (hB : 0 < B) (hu : u ≠ 0) :
    A * u^2 - B * x^2 = 0 ↔ (x / u)^2 = A / B := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hu) (ne_of_gt hB)]
  constructor <;> intro h <;> linarith

theorem heat_scale (β L q : ℝ) :
    Real.exp (-β * (L^2 * q)) = Real.exp (-(β * L^2) * q) := by
  congr 1
  ring

end ATUF.Winding
#print axioms ATUF.Winding.null_slope_sq
#print axioms ATUF.Winding.heat_scale
