import Mathlib

/-! Finite spectral identities underlying the arithmetic resolution filter.
Infinite product convergence and identification with the xi function are
external analytic obligations, not axioms of this module. -/

namespace ATUF.Spectral

/-- Each positive spectral factor is submultiplicative on nonnegative inputs. -/
theorem factor_submultiplicative (a x y : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 + a * (x + y) ≤ (1 + a * x) * (1 + a * y) := by
  have h : 0 ≤ (a * x) * (a * y) :=
    mul_nonneg (mul_nonneg ha hx) (mul_nonneg ha hy)
  nlinarith only [h]

/-- The reciprocal inequality is reversed: shared filtering is weaker. -/
theorem inverse_factor_supermultiplicative (a x y : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 / ((1 + a * x) * (1 + a * y)) ≤ 1 / (1 + a * (x + y)) := by
  have hp : 0 < 1 + a * (x + y) := by
    have := mul_nonneg ha (add_nonneg hx hy)
    linarith
  exact one_div_le_one_div_of_le hp (factor_submultiplicative a x y ha hx hy)

/-- A two-point shared latent variable generates nonnegative covariance
for monotone responses ordered in the same direction. -/
theorem two_point_covariance (p f₀ f₁ g₀ g₁ : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hf : f₁ ≤ f₀) (hg : g₁ ≤ g₀) :
    0 ≤ p*f₀*g₀ + (1-p)*f₁*g₁ -
      (p*f₀ + (1-p)*f₁)*(p*g₀ + (1-p)*g₁) := by
  have h : 0 ≤ p * (1-p) * (f₀-f₁) * (g₀-g₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1))
      (sub_nonneg.mpr hf)) (sub_nonneg.mpr hg)
  calc
    0 ≤ p * (1-p) * (f₀-f₁) * (g₀-g₁) := h
    _ = _ := by ring

end ATUF.Spectral
