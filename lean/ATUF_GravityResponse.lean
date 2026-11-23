import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The trace equation of a scalar-tensor model is an input from continuum
gravity. This module checks the real-variable linearization of its potential
term and the relation of the calibrated potential to the scalar mass.
-/

namespace ATUF.GravityResponse

/-- With scalar constraint `R = U′(F)`, the vacuum trace has the supplied form
`3 □F = F U′(F) - 2 U(F)`. This is the derivative of the right-hand side at
the normalized background `F = 1`. -/
theorem normalizedTraceSlope {U U₁ : ℝ → ℝ} {U₂ : ℝ}
    (hU : HasDerivAt U (U₁ 1) 1) (hU₁ : HasDerivAt U₁ U₂ 1) :
    HasDerivAt (fun F => F * U₁ F - 2 * U F) (U₂ - U₁ 1) 1 := by
  have h := ((hasDerivAt_id (1 : ℝ)).mul hU₁).sub (hU.const_mul 2)
  convert h using 1
  simp
  ring

/-- At a stationary vacuum the trace slope equals the potential curvature. -/
theorem stationaryTraceSlope {U U₁ : ℝ → ℝ} {U₂ : ℝ}
    (hU : HasDerivAt U (U₁ 1) 1) (hU₁ : HasDerivAt U₁ U₂ 1)
    (hstationary : U₁ 1 = 0) :
    HasDerivAt (fun F => F * U₁ F - 2 * U F) U₂ 1 := by
  simpa only [hstationary, sub_zero] using normalizedTraceSlope hU hU₁

/-- The affine calibration of the arithmetic potential. -/
noncomputable def calibratedPotential (A κ coupling : ℝ) (w : ℝ → ℝ) (F : ℝ) : ℝ :=
  A * κ * w ((F - 1) / (A * coupling))

private theorem affineCalibrationDerivative (d F : ℝ) :
    HasDerivAt (fun x : ℝ => (x - 1) / d) d⁻¹ F := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id F).sub_const 1).mul_const d⁻¹

theorem calibratedPotentialDerivative {w w₁ : ℝ → ℝ} (A κ coupling F : ℝ)
    (hw : HasDerivAt w (w₁ ((F - 1) / (A * coupling))) ((F - 1) / (A * coupling))) :
    HasDerivAt (calibratedPotential A κ coupling w)
      (A * κ * (w₁ ((F - 1) / (A * coupling)) * (A * coupling)⁻¹)) F := by
  exact (hw.comp F (affineCalibrationDerivative (A * coupling) F)).const_mul (A * κ)

/-- With the affine calibration, the curvature of the potential at `F = 1`
is `κ m/(A coupling²)`. Here `m` is the supplied derivative of the arithmetic slope. -/
theorem calibratedSlopeAtOne {w₁ : ℝ → ℝ} {m : ℝ} {A κ coupling : ℝ}
    (hA : A ≠ 0) (hcoupling : coupling ≠ 0) (hw₁ : HasDerivAt w₁ m 0) :
    HasDerivAt (fun F => A * κ * (w₁ ((F - 1) / (A * coupling)) * (A * coupling)⁻¹))
      (κ * m / (A * coupling^2)) 1 := by
  have hw₁' : HasDerivAt w₁ m ((1 - 1 : ℝ) / (A * coupling)) := by simpa using hw₁
  have hc := hw₁'.comp 1 (affineCalibrationDerivative (A * coupling) 1)
  have h := (hc.mul_const (A * coupling)⁻¹).const_mul (A * κ)
  convert h using 1
  field_simp [hA, hcoupling]
  ring

/-- Scalar mass normalization for the supplied trace equation. -/
theorem traceMassCalibration (A κ coupling m : ℝ) :
    (κ * m / (A * coupling^2)) / 3 = κ * m / (3 * A * coupling^2) := by
  rw [div_div]
  congr 1
  ring

/-- If the calibrated potential is known on the regular branch, it
determines the arithmetic potential wherever that calibration has `F > 0`.
The coupling constants are held fixed and known. -/
theorem responseEqOnOfCalibratedPotentialEqOn {w v : ℝ → ℝ} {A κ coupling : ℝ}
    (hA : A ≠ 0) (hκ : κ ≠ 0) (hcoupling : coupling ≠ 0)
    (h : Set.EqOn (calibratedPotential A κ coupling w)
      (calibratedPotential A κ coupling v) {F | 0 < F}) :
    Set.EqOn w v {x | 0 < 1 + A * coupling * x} := by
  intro x hx
  have hEq := h (show (1 + A * coupling * x) ∈ {F | 0 < F} from hx)
  have hx' : (1 + A * coupling * x - 1) / (A * coupling) = x := by
    field_simp [hA, hcoupling]
  simp only [calibratedPotential, hx'] at hEq
  exact mul_left_cancel₀ (mul_ne_zero hA hκ) hEq

/-- Rescaling the supplied arithmetic potential and inversely rescaling
its amplitude gives exactly the same Jordan-frame potential. -/
theorem calibratedPotential_rescale (A κ coupling scale : ℝ) (hscale : scale ≠ 0)
    (w : ℝ → ℝ) :
    calibratedPotential A (κ / scale) coupling (fun x => scale * w x) =
      calibratedPotential A κ coupling w := by
  funext F
  unfold calibratedPotential
  field_simp [hscale]
  ring

#print axioms normalizedTraceSlope
#print axioms stationaryTraceSlope
#print axioms calibratedPotentialDerivative
#print axioms calibratedSlopeAtOne
#print axioms traceMassCalibration
#print axioms responseEqOnOfCalibratedPotentialEqOn
#print axioms calibratedPotential_rescale

end ATUF.GravityResponse
