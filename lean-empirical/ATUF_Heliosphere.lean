import Mathlib
set_option warningAsError true

namespace ATUF.Heliosphere

-- contraction and invariant denote the identical metric contraction F_ab F^ab.
theorem maxwell_trace_zero (contraction invariant : ℝ)
    (h : contraction = invariant) : contraction - (4 : ℝ) * (invariant / 4) = 0 := by
  rw [h]
  ring

-- An additive trace source is unchanged by adding a traceless Maxwell contribution.
theorem trace_source_unchanged (matterTrace emTrace coupling : ℝ)
    (h : emTrace = 0) : coupling * (matterTrace + emTrace) = coupling * matterTrace := by
  simp [h]

-- 3.4e-13 nm is a rounded upper estimate for the characteristic one-magneton shift.
theorem diffuse_resolution_gap : (10 : ℚ)^13 * (34 / 10^14) < 38 / 10 := by
  norm_num

end ATUF.Heliosphere
#print axioms ATUF.Heliosphere.maxwell_trace_zero
#print axioms ATUF.Heliosphere.trace_source_unchanged
#print axioms ATUF.Heliosphere.diffuse_resolution_gap
