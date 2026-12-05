import Mathlib

/-! Algebra for nonnegative two-state switching on active arcs.
The high-frequency killed-transfer limit and its stochastic interpretation
are analytic inputs to the accompanying proof. -/

namespace PC677.Modern

/-- Two adjacent critical arc matrices with separated gauge multipliers
have the same normalized left null row when their sum is singular.
The two diagonals on each arc are `-p` and `-m`. -/
theorem criticalArc_normalized_nullrow_eq
    (pL mL dL pR mR dR : ℝ)
    (hpL : 0 ≤ pL) (hmL : 0 ≤ mL) (hpR : 0 ≤ pR) (hmR : 0 ≤ mR)
    (hL : 0 < pL + mL) (hR : 0 < pR + mR)
    (hdL : 0 < dL) (hgap : dL < dR)
    (hDet : (pL + pR) * (mL + mR) =
      (pL * dL + pR * dR) * (mL / dL + mR / dR)) :
    mL / (mL + pL * dL) = mR / (mR + pR * dR) ∧
      (pL * dL) / (mL + pL * dL) = (pR * dR) / (mR + pR * dR) := by
  have hdR : 0 < dR := hdL.trans hgap
  have hProduct := congrArg (fun z : ℝ => z * (dL * dR)) hDet
  have hCleared :
      (pL + pR) * (mL + mR) * (dL * dR) =
        (pL * dL + pR * dR) * (mL * dR + mR * dL) := by
    calc
      _ = ((pL * dL + pR * dR) * (mL / dL + mR / dR)) * (dL * dR) :=
        hProduct
      _ = _ := by field_simp
  have hFactor : (dR - dL) * (pL * mR * dL - pR * mL * dR) = 0 := by
    linear_combination hCleared
  have hCross : pL * mR * dL = pR * mL * dR :=
    sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_left (sub_pos.mpr hgap).ne')
  have hSumL : 0 < mL + pL * dL := by
    rcases hpL.eq_or_lt with h | h
    · rw [← h, zero_mul, add_zero]
      linarith
    · exact add_pos_of_nonneg_of_pos hmL (mul_pos h hdL)
  have hSumR : 0 < mR + pR * dR := by
    rcases hpR.eq_or_lt with h | h
    · rw [← h, zero_mul, add_zero]
      linarith
    · exact add_pos_of_nonneg_of_pos hmR (mul_pos h hdR)
  constructor <;> apply (div_eq_div_iff hSumL.ne' hSumR.ne').2
  · linear_combination -hCross
  · linear_combination hCross

/-- The zero projection of a critical active arc pairs strictly positively
with positive outer vectors even when one rate vanishes. -/
theorem criticalArc_projection_pairing_pos
    (p m d x₁ x₂ y₁ y₂ : ℝ)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (ha : 0 < p + m) (hd : 0 < d)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    0 < (x₁ + x₂ / d) * (m * y₁ + p * d * y₂) / (p + m) := by
  have hImage : 0 < m * y₁ + p * d * y₂ := by
    rcases hp.eq_or_lt with h | h
    · have hmPos : 0 < m := by linarith
      rw [← h, zero_mul, zero_mul, add_zero]
      exact mul_pos hmPos hy₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hm hy₁.le)
        (mul_pos (mul_pos h hd) hy₂)
  exact div_pos (mul_pos (add_pos hx₁ (div_pos hx₂ hd)) hImage) ha

end PC677.Modern

#print axioms PC677.Modern.criticalArc_normalized_nullrow_eq
#print axioms PC677.Modern.criticalArc_projection_pairing_pos
