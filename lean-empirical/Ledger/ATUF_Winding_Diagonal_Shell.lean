import Mathlib
set_option warningAsError true

namespace ATUF.Winding

noncomputable def numeratorCorrection (d b : ℝ) : ℝ :=
  -(2*d - 6)*b + 2*(d - 1)

noncomputable def denominatorCorrection (d b : ℝ) : ℝ :=
  8*b - 2*(d - 1)

noncomputable def shellCoefficient (d b : ℝ) : ℝ :=
  (2/3)*b*(2*d + 1 - 10*b)

theorem diagonal_shell_coefficient (d b : ℝ) :
    numeratorCorrection d b - (5*b - 1)*denominatorCorrection d b =
      6*shellCoefficient d b := by
  unfold numeratorCorrection denominatorCorrection shellCoefficient
  ring

theorem shell_quotient_remainder (d b r : ℝ)
    (h : 6 + r*denominatorCorrection d b ≠ 0) :
    (6*(5*b - 1) + r*numeratorCorrection d b) /
      (6 + r*denominatorCorrection d b) =
    (5*b - 1) + r*shellCoefficient d b -
      (r^2*shellCoefficient d b*denominatorCorrection d b) /
        (6 + r*denominatorCorrection d b) := by
  field_simp [h]; unfold numeratorCorrection denominatorCorrection shellCoefficient; ring

theorem dimension_increment (d b : ℝ) :
    shellCoefficient (d + 1) b - shellCoefficient d b = (4/3)*b := by
  unfold shellCoefficient
  ring

end ATUF.Winding
#print axioms ATUF.Winding.diagonal_shell_coefficient
#print axioms ATUF.Winding.shell_quotient_remainder
#print axioms ATUF.Winding.dimension_increment
