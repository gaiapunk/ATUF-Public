import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ATUF.TraceReconstruction

/-- The trace force is the integrating-factor derivative of the calibrated
Jordan potential. In a constant-scalar state the supplied trace equation
identifies this force with minus the calibrated matter trace. -/
theorem traceForce_integratingFactor {U : ℝ → ℝ} {F U₁ : ℝ} (hF : F ≠ 0)
    (hU : HasDerivAt U U₁ F) :
    HasDerivAt (fun x => U x / x^2) ((F * U₁ - 2 * U F) / F^3) F := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * F) F := by
    convert (hasDerivAt_id F).mul (hasDerivAt_id F) using 1
    · ext x
      simp [pow_two]
    · simp [two_mul, add_comm]
  have h := hU.div hp (pow_ne_zero 2 hF)
  convert h using 1
  field_simp [hF]
  ring

/-- Agreement of the exact trace force on a positive interval containing the
normalized vacuum determines the potential on that interval. -/
theorem potential_eqOn_of_traceForce_eq {U V U₁ V₁ : ℝ → ℝ} {l r : ℝ}
    (hl : 0 ≤ l) (hanchor : (1 : ℝ) ∈ Set.Ioo l r)
    (hU : ∀ F ∈ Set.Ioo l r, HasDerivAt U (U₁ F) F)
    (hV : ∀ F ∈ Set.Ioo l r, HasDerivAt V (V₁ F) F)
    (hbase : U 1 = V 1)
    (htrace : ∀ F ∈ Set.Ioo l r, F * U₁ F - 2 * U F = F * V₁ F - 2 * V F) :
    Set.EqOn U V (Set.Ioo l r) := by
  have positive {F : ℝ} (hF : F ∈ Set.Ioo l r) : 0 < F := hl.trans_lt hF.1
  have hUQ (F : ℝ) (hF : F ∈ Set.Ioo l r) :=
    traceForce_integratingFactor (ne_of_gt (positive hF)) (hU F hF)
  have hVQ (F : ℝ) (hF : F ∈ Set.Ioo l r) :=
    traceForce_integratingFactor (ne_of_gt (positive hF)) (hV F hF)
  have hq : Set.EqOn (fun F => U F / F^2) (fun F => V F / F^2) (Set.Ioo l r) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l r).isPreconnected (x := (1 : ℝ))
    · intro F hF
      exact (hUQ F hF).differentiableAt.differentiableWithinAt
    · intro F hF
      exact (hVQ F hF).differentiableAt.differentiableWithinAt
    · intro F hF
      rw [(hUQ F hF).deriv, (hVQ F hF).deriv, htrace F hF]
    · exact hanchor
    · simp [hbase]
  intro F hF
  exact (div_left_inj' (pow_ne_zero 2 (ne_of_gt (positive hF)))).mp (hq hF)

#print axioms traceForce_integratingFactor
#print axioms potential_eqOn_of_traceForce_eq

end ATUF.TraceReconstruction
