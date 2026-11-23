import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise algebra for the Jordan-frame scalar completion

The continuum variational formulas and the Dirac brackets are derived
in the gravity note. These lemmas check the regularity of the mixed
trace velocity sector, the exact Legendre kinetic term, and the factor
in the structure function under a Weyl rescaling.
-/
namespace ATUF.JordanConstraints

/-- Traced metric momentum and nonminimal scalar momentum.
Here s is √det q, k is tr K, and v is the normal derivative of F. -/
noncomputable def traceMomenta (A s F k v : ℝ) : ℝ × ℝ :=
  (s / A * (-2 * F * k - 3 * v), s / A * (-2 * k))

noncomputable def traceVelocities (A s F P pF : ℝ) : ℝ × ℝ :=
  (-A * pF / (2*s), A * (F*pF - P) / (3*s))

theorem traceVelocities_momenta (A s F k v : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    traceVelocities A s F (traceMomenta A s F k v).1 (traceMomenta A s F k v).2 = (k,v) := by
  unfold traceVelocities traceMomenta
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem traceMomenta_velocities (A s F P pF : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    traceMomenta A s F (traceVelocities A s F P pF).1 (traceVelocities A s F P pF).2 = (P,pF) := by
  unfold traceVelocities traceMomenta
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Q is the squared norm of the trace-free part of the metric momentum.
The right side is the pullback of the Einstein ADM and scalar kinetic densities. -/
theorem jordan_kinetic_eq (A s F Q P pF : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) (hF : F ≠ 0) :
    let k := (traceVelocities A s F P pF).1
    let v := (traceVelocities A s F P pF).2
    s/A * (F * ((A/(s*F))^2 * Q - (2/3)*k^2) - 2*k*v) =
      A/(F*s) * (Q - P^2/6 + (F*pF-P)^2/6) := by
  dsimp [traceVelocities]
  field_simp
  ring

/-- Field-dependent rescalings of the lapses contribute cancelling gradients. -/
theorem lapse_antisymmetry (b db N M dN dM : ℝ) :
    (b*N) * (db*M+b*dM) - (b*M) * (db*N+b*dN) = b^2 * (N*dM-M*dN) := by
  ring

/-- The conformal inverse metric factor cancels that of the two rescaled lapses. -/
theorem jordan_structure_factor (F b db N M dN dM qInv : ℝ)
    (hF : F ≠ 0) (hb : b^2 = F) :
    (qInv / F) * ((b*N)*(db*M+b*dM) - (b*M)*(db*N+b*dN)) =
      qInv * (N*dM-M*dN) := by
  rw [lapse_antisymmetry, hb]
  field_simp
  ring

/-- The scalaron mass from the quadratic expansion of the Einstein potential. -/
theorem scalaron_mass_sq (A κ m coupling : ℝ) (hA : 0 < A) (hκ : 0 < κ) (hm : 0 < m)
    (hcoupling : coupling ≠ 0) :
    0 < κ*m/(3*A*coupling^2) := by
  positivity

#print axioms traceVelocities_momenta
#print axioms traceMomenta_velocities
#print axioms jordan_kinetic_eq
#print axioms lapse_antisymmetry
#print axioms jordan_structure_factor
#print axioms scalaron_mass_sq

end ATUF.JordanConstraints
