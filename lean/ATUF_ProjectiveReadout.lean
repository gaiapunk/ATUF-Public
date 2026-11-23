import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A conditional projective readout for positive heights

A weight-one scale action, a unit calibration and the squared-amplitude rule
specify a Bernoulli model. These lemmas concern the specified model.
-/
namespace ATUF.ProjectiveReadout

/-- Equivariance of the second ray coordinate fixes it once its value at
height one is fixed. -/
theorem equivariant_coordinate (r : ℝ → ℝ) (href : r 1 = 1)
    (hscale : ∀ (t h : ℝ), 0 < t → 0 < h → r (t * h) = t * r h)
    (γ : ℝ) (hγ : 0 < γ) : r γ = γ := by
  simpa only [mul_one, href] using hscale γ 1 hγ zero_lt_one

noncomputable def probability (γ : ℝ) : ℝ := (1 + γ^2)⁻¹

private theorem den_pos (γ : ℝ) : 0 < 1 + γ^2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg γ)

theorem squared_amplitude (γ : ℝ) :
    ((Real.sqrt (1 + γ^2))⁻¹)^2 = probability γ := by
  rw [inv_pow, Real.sq_sqrt (den_pos γ).le]
  rfl

theorem probability_complement (γ : ℝ) :
    1 - probability γ = γ^2 / (1 + γ^2) := by
  unfold probability
  field_simp [(den_pos γ).ne']

theorem interior_probability (γ : ℝ) (hγ : 0 < γ) :
    0 < probability γ ∧ probability γ < 1 := by
  constructor
  · exact inv_pos.mpr (den_pos γ)
  · exact sub_pos.mp <| by
      rw [probability_complement]
      exact div_pos (pow_pos hγ 2) (den_pos γ)

theorem odds_inverse_square (γ : ℝ) (hγ : 0 < γ) :
    probability γ / (1 - probability γ) = (γ^2)⁻¹ := by
  rw [probability_complement]
  unfold probability
  field_simp [(den_pos γ).ne', hγ.ne']

theorem probability_derivative (γ : ℝ) :
    HasDerivAt probability (-(2 * γ) / (1 + γ^2)^2) γ := by
  have h : HasDerivAt (fun t : ℝ => 1 + t^2) (2 * γ) γ := by
    simpa using HasDerivAt.add (hasDerivAt_const γ (1 : ℝ)) (hasDerivAt_pow 2 γ)
  exact HasDerivAt.inv h (den_pos γ).ne'

noncomputable def bernoulliFisher (γ : ℝ) : ℝ :=
  (deriv probability γ)^2 / (probability γ * (1 - probability γ))

theorem fisher_coefficient (γ : ℝ) (hγ : 0 < γ) :
    bernoulliFisher γ = 4 / (1 + γ^2)^2 := by
  rw [bernoulliFisher, (probability_derivative γ).deriv, probability_complement]
  unfold probability
  field_simp [(den_pos γ).ne', hγ.ne']
  ring

#print axioms equivariant_coordinate
#print axioms squared_amplitude
#print axioms probability_complement
#print axioms interior_probability
#print axioms odds_inverse_square
#print axioms probability_derivative
#print axioms fisher_coefficient

end ATUF.ProjectiveReadout
