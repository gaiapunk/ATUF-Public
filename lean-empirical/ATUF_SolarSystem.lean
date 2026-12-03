import Mathlib
set_option warningAsError true

namespace ATUF.SolarSystem

-- The flat-background scalar mass is f′(0) / (3 f″(0)).
theorem scalar_mass_mapping (a k w coupling : ℝ) (hk : k ≠ 0)
    (hw : w ≠ 0) (hc : coupling ≠ 0) :
    a / (3 * (coupling^2 / (k * w))) = a * k * w / (3 * coupling^2) := by
  field_simp [hk, hw, hc]

-- If the unscreened model and the published long-range bound apply,
-- their coupling conditions are incompatible.
theorem unscreened_long_range_excluded (alpha : ℚ)
    (model : alpha = 1 / 3) (bound : alpha ≤ 1 / 80000) : False := by
  rw [model] at bound
  norm_num at bound

end ATUF.SolarSystem
#print axioms ATUF.SolarSystem.scalar_mass_mapping
#print axioms ATUF.SolarSystem.unscreened_long_range_excluded
