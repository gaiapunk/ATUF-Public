import Mathlib
set_option warningAsError true

namespace ATUF.Winding

-- Z is the partition sum, L the log-winding sum, D and LD the
-- squared shape-derivative sums, H and LH the second-derivative sums.
theorem covariance_numerator (Z L D LD H LH : ℝ) (hz : 0 < Z) :
    (3 / 10 : ℝ)^2 * (LD / Z - (L / Z) * (D / Z)) -
      (3 / 10 : ℝ) * (LH / Z - (L / Z) * (H / Z)) =
    (Z * (9 * LD - 30 * LH) + L * (30 * H - 9 * D)) / (100 * Z^2) := by
  field_simp [ne_of_gt hz]; ring

theorem saddle_from_enclosures
    (Z L Dₓ Dᵤ LDₓ LDᵤ H LH : ℝ)
    (hz : 9 ≤ Z) (hl0 : 0 ≤ L) (hl2 : L ≤ 2)
    (hdx : 116.35 ≤ Dₓ ∧ Dₓ ≤ 116.36)
    (hdu : 116.35 ≤ Dᵤ ∧ Dᵤ ≤ 116.36)
    (hldx : LDₓ ≤ 26.48) (hldu : 53.41 ≤ LDᵤ)
    (hh : 34.90 ≤ H ∧ H ≤ 34.91)
    (hlh : 9.48 ≤ LH ∧ LH ≤ 9.49) :
    (Z * (9 * LDₓ - 30 * LH) + L * (30 * H - 9 * Dₓ)) / (100 * Z^2) < 0 ∧
    0 < (Z * (9 * LDᵤ - 30 * LH) + L * (30 * H - 9 * Dᵤ)) / (100 * Z^2) := by
  have hz0 : 0 < Z := by linarith
  have den : 0 < 100 * Z^2 := by positivity
  have ax : 9 * LDₓ - 30 * LH ≤ -40 := by linarith [hlh.1]
  have au : 180 ≤ 9 * LDᵤ - 30 * LH := by linarith [hlh.2]
  have bx : 30 * H - 9 * Dₓ ≤ 2 := by linarith [hh.2, hdx.1]
  have bu : -2 ≤ 30 * H - 9 * Dᵤ := by linarith [hh.1, hdu.2]
  constructor
  · apply div_neg_of_neg_of_pos _ den
    linarith [mul_le_mul_of_nonneg_left ax hz0.le, mul_le_mul_of_nonneg_left bx hl0]
  · apply div_pos _ den
    linarith [mul_le_mul_of_nonneg_left au hz0.le, mul_le_mul_of_nonneg_left bu hl0]

end ATUF.Winding
#print axioms ATUF.Winding.covariance_numerator
#print axioms ATUF.Winding.saddle_from_enclosures
