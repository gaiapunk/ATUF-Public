import Mathlib

noncomputable section
open MeasureTheory
namespace ATUF.Spectral

/-- The static unsubtracted response for a measure supported on positive frequencies. -/
def staticMoment (μ : Measure ℝ) : ℝ := ∫ ν, (ν ^ 2)⁻¹ ∂μ

theorem staticMoment_pos (μ : Measure ℝ)
    (mass : 0 < μ (Set.Ioi 0)) (finiteMoment : Integrable (fun ν : ℝ => (ν^2)⁻¹) μ) :
    0 < staticMoment μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => by positivity) finiteMoment).2
  apply lt_of_lt_of_le mass (measure_mono _)
  intro x hx
  change (x^2)⁻¹ ≠ 0
  exact inv_ne_zero (pow_ne_zero _ (ne_of_gt hx))

theorem static_matching_obstruction (μ : Measure ℝ)
    (contact : ℝ) :
    staticMoment μ + contact = 0 ↔ contact = -staticMoment μ := by constructor <;> intro h <;> linarith

theorem required_contact_negative (μ : Measure ℝ)
    (mass : 0 < μ (Set.Ioi 0)) (finiteMoment : Integrable (fun ν : ℝ => (ν^2)⁻¹) μ)
    {contact : ℝ} (matching : staticMoment μ + contact = 0) : contact < 0 := by
  linarith [staticMoment_pos μ mass finiteMoment]

/-- Discrete inverse response on the imaginary axis; ω is the bath frequency. -/
def inverseImaginary {n : ℕ} (K I y : ℝ) (ω c : Fin n → ℝ) :=
  K + I*y^2 + ∑ i, c i ^ 2 * ((ω i ^ 2)⁻¹ - (ω i ^ 2 + y^2)⁻¹)

theorem inverse_at_zero {n : ℕ} (K I : ℝ) (ω c : Fin n → ℝ) :
    inverseImaginary K I 0 ω c = K := by simp [inverseImaginary]

theorem counterterm_identity (ω y : ℝ) (hω : 0 < ω) :
    (ω^2)⁻¹ - (ω^2 + y^2)⁻¹ = y^2 / (ω^2 * (ω^2+y^2)) := by
  have h : 0 < ω^2 + y^2 := by positivity
  field_simp [h.ne', hω.ne']

theorem imaginary_axis_bound {n : ℕ} (K I y : ℝ) (ω c : Fin n → ℝ)
    (hω : ∀ i, 0 < ω i) : K + I*y^2 ≤ inverseImaginary K I y ω c := by
  unfold inverseImaginary
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  rw [counterterm_identity _ _ (hω i)]
  positivity

theorem no_imaginary_axis_pole {n : ℕ} (K I y : ℝ) (ω c : Fin n → ℝ)
    (hK : 0 < K) (hI : 0 ≤ I) (hω : ∀ i, 0 < ω i) :
    inverseImaginary K I y ω c ≠ 0 := by
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (imaginary_axis_bound K I y ω c hω))

/-- Lapse-antisymmetrized scalar Hamiltonian bracket density after applying the product rule.
b is the volume factor, u the raised scalar gradient, p the scalar momentum,
divU the divergence of the densitized gradient, and v the potential derivative. -/
theorem scalar_bracket_density (b u p divU v N M dN dM : ℝ) (hb : b ≠ 0) :
    (-dN*b*u - N*divU + N*b*v) * (M*p/b) -
    (N*p/b) * (-dM*b*u - M*divU + M*b*v) =
    p*u*(N*dM-M*dN) := by
  field_simp; ring

end ATUF.Spectral

#print axioms ATUF.Spectral.staticMoment_pos
#print axioms ATUF.Spectral.static_matching_obstruction
#print axioms ATUF.Spectral.required_contact_negative
#print axioms ATUF.Spectral.inverse_at_zero
#print axioms ATUF.Spectral.counterterm_identity
#print axioms ATUF.Spectral.imaginary_axis_bound
#print axioms ATUF.Spectral.no_imaginary_axis_pole
#print axioms ATUF.Spectral.scalar_bracket_density
