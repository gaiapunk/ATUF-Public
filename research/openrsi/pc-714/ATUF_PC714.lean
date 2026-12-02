import ATUF_PC714Jet
import ATUF_PC714Time
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# PC-714: periodic covariance at the initial time

The average is the actual normalized integral over one period in each spatial
coordinate. The first two velocity components are layered and the third is zero.
See `research/OpenRSI-PC-714.md` for the construction of smooth solutions.
-/

namespace ATUF.PC714

open Set

private def waveX : Fin 5 → ℤ := ![0, 1, 1, 1, 1]
private def waveZ : Fin 5 → ℤ := ![1, 0, 1, -1, 2]

private noncomputable def mode (i : Fin 5) : ℝ → ℝ → ℝ :=
  sineMode (waveX i) (waveZ i)

@[fun_prop]
private theorem continuous_mode (i : Fin 5) :
    Continuous (fun p : ℝ × ℝ => mode i p.1 p.2) :=
  continuous_sineMode (waveX i) (waveZ i)

private theorem correlation_mode (i j : Fin 5) (hx hz : ℝ) :
    correlation (mode i) (mode j) hx hz =
      if i = j then (1 / 2 : ℝ) * Real.cos ((waveX j : ℝ) * hx + (waveZ j : ℝ) * hz)
      else 0 := by
  have hsum : waveX i + waveX j ≠ 0 ∨ waveZ i + waveZ j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> decide
  have hsame : (waveX i = waveX j ∧ waveZ i = waveZ j) ↔ i = j := by
    fin_cases i <;> fin_cases j <;> decide
  unfold mode
  rw [correlation_sineMode hx hz hsum]
  simp only [hsame]

private theorem initialA_modes : initialA = mode 0 := by
  funext x z
  simp [initialA, mode, sineMode, waveX, waveZ]

private theorem initialB_modes (s : ℝ) :
    initialB s = fun x z => mode 1 x z + s * mode 2 x z := by
  funext x z
  simp [initialB, mode, sineMode, waveX, waveZ]

/-- Each initial component has zero spatial mean. -/
theorem periodic_initial_means (s : ℝ) :
    torusAverage initialA = 0 ∧ torusAverage (initialB s) = 0 := by
  rw [initialA_modes, initialB_modes,
    torusAverage_add (f := mode 1) (g := fun x z => s * mode 2 x z)
      (continuous_mode 1) (continuous_const.mul (continuous_mode 2)),
    torusAverage_const_mul]
  simp [mode]

private theorem initialDtA_modes (ν : ℝ) :
    initialDtA ν = fun x z => -ν * mode 0 x z := by
  funext x z
  rw [initialDtA_eq]
  simp [mode, sineMode, waveX, waveZ]

private theorem initialDtB_modes (s ν : ℝ) :
    initialDtB s ν = fun x z =>
      (-ν + s / 2) * mode 1 x z + (-2 * ν * s - 1 / 2) * mode 2 x z +
        (1 / 2) * mode 3 x z + (-(s / 2)) * mode 4 x z := by
  funext x z
  rw [initialDtB_eq]
  simp [mode, sineMode, waveX, waveZ, sub_eq_add_neg, mul_comm (2 : ℝ)]

/-- Coordinate fields in the order `x`, `y`, `z`. -/
noncomputable def component (a b : ℝ → ℝ → ℝ) (i : Fin 3) : ℝ → ℝ → ℝ :=
  ![a, b, fun _ _ => 0] i

/-- The full spatially averaged tensor. The omitted separation `h_y` is arbitrary. -/
noncomputable def covariance (a b : ℝ → ℝ → ℝ) (hx hz : ℝ) (i j : Fin 3) : ℝ :=
  correlation (component a b i) (component a b j) hx hz

/-- The trace of the tensor for the layered fields. -/
noncomputable def covarianceTrace (a b : ℝ → ℝ → ℝ) (hx hz : ℝ) : ℝ :=
  correlation a a hx hz + correlation b b hx hz

theorem covarianceTrace_eq_sum (a b : ℝ → ℝ → ℝ) (hx hz : ℝ) :
    covarianceTrace a b hx hz = ∑ i, covariance a b hx hz i i := by
  simp [covarianceTrace, covariance, component, Fin.sum_univ_succ]

/-- The three diagonal entries, in coordinate order, of the common initial tensor. -/
noncomputable def initialCovarianceDiagonal (hx hz : ℝ) (i : Fin 3) : ℝ :=
  ![(1 / 2 : ℝ) * Real.cos hz, (1 / 2 : ℝ) * (Real.cos hx + Real.cos (hx + hz)), 0] i

/-- Each entry of each sign's initial tensor, at every separation. -/
theorem periodic_initial_covariance (s hx hz : ℝ) (hs : s = 1 ∨ s = -1) (i j : Fin 3) :
    covariance initialA (initialB s) hx hz i j =
      if i = j then initialCovarianceDiagonal hx hz i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) (disch := fun_prop)
      [covariance, component, initialCovarianceDiagonal,
      initialA_modes, initialB_modes, correlation_add_left, correlation_add_right,
      correlation_const_mul_left, correlation_const_mul_right, correlation_mode, waveX, waveZ]
  all_goals rcases hs with rfl | rfl <;> ring

/-- The normalized trace's differentiated product using the spatial PDE right-hand side. -/
noncomputable def initialTraceVariation (s ν hx hz : ℝ) : ℝ :=
  (correlation (initialDtA ν) initialA hx hz + correlation initialA (initialDtA ν) hx hz) +
    (correlation (initialDtB s ν) (initialB s) hx hz +
      correlation (initialB s) (initialDtB s ν) hx hz)

/-- The initial trace derivative calculation, prior to specializing the separation. -/
theorem periodic_initial_trace_variation (s ν hx hz : ℝ) (hs : s = 1 ∨ s = -1) :
    initialTraceVariation s ν hx hz =
      -ν * Real.cos hz - ν * Real.cos hx - 2 * ν * Real.cos (hx + hz) +
        s / 2 * (Real.cos hx - Real.cos (hx + hz)) := by
  simp (config := { decide := true }) (disch := fun_prop)
    [initialTraceVariation, initialA_modes, initialB_modes,
    initialDtA_modes, initialDtB_modes, correlation_add_left, correlation_add_right,
    correlation_const_mul_left, correlation_const_mul_right, correlation_mode,
    waveX, waveZ, -neg_mul]
  rcases hs with rfl | rfl <;> ring

/-- At the vertical half-period the two signs give different initial trace derivatives. -/
theorem periodic_trace_variation_split (ν : ℝ) :
    initialTraceVariation 1 ν 0 Real.pi = 2 * ν + 1 ∧
    initialTraceVariation (-1) ν 0 Real.pi = 2 * ν - 1 := by
  rw [periodic_initial_trace_variation _ _ _ _ (Or.inl rfl),
    periodic_initial_trace_variation _ _ _ _ (Or.inr rfl)]
  constructor <;> simp [Real.cos_pi] <;> ring

/-- Joint continuity and pointwise time differentiation on nonnegative times. -/
structure HasContinuousTimeDerivative (f df : ℝ → ℝ → ℝ → ℝ) : Prop where
  continuous_field : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {p | 0 ≤ p.1}
  continuous_derivative :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2) {p | 0 ≤ p.1}
  pointwise (t : ℝ) (ht : 0 ≤ t) (x z : ℝ) :
    HasDerivWithinAt (fun τ => f τ x z) (df t x z) (Ici 0) t

/-- The differentiated trace is the actual right derivative for layered solutions. -/
theorem periodic_hasDerivWithinAt_trace
    {s ν : ℝ} {a b da db : ℝ → ℝ → ℝ → ℝ}
    (h : IsLayeredSolutionAtZero s ν a b)
    (ha : HasContinuousTimeDerivative a da) (hb : HasContinuousTimeDerivative b db)
    (hx hz : ℝ) :
    HasDerivWithinAt (fun t => covarianceTrace (a t) (b t) hx hz)
      (initialTraceVariation s ν hx hz) (Ici 0) 0 := by
  have unique := uniqueDiffOn_Ici (0 : ℝ) 0 left_mem_Ici
  have da₀ : da 0 = initialDtA ν := by
    funext x z
    exact ((ha.pointwise 0 le_rfl x z).derivWithin unique).symm.trans
      ((h.hasDerivWithinAt_A x z).derivWithin unique)
  have db₀ : db 0 = initialDtB s ν := by
    funext x z
    exact ((hb.pointwise 0 le_rfl x z).derivWithin unique).symm.trans
      ((h.hasDerivWithinAt_B x z).derivWithin unique)
  have hA := hasDerivWithinAt_correlation_zero ha.continuous_field ha.continuous_field
    ha.continuous_derivative ha.continuous_derivative ha.pointwise ha.pointwise hx hz
  have hB := hasDerivWithinAt_correlation_zero hb.continuous_field hb.continuous_field
    hb.continuous_derivative hb.continuous_derivative hb.pointwise hb.pointwise hx hz
  simpa only [covarianceTrace, initialTraceVariation, h.initial_A, h.initial_B, da₀, db₀]
    using hA.add hB

/-- Equal initial covariance at every separation and different right trace derivatives.
The analytic existence argument supplies the two layered solutions in this statement. -/
theorem periodic_layered_covariance_split
    {ν : ℝ} (_hν : 0 < ν) {aPlus bPlus daPlus dbPlus aMinus bMinus daMinus dbMinus : ℝ → ℝ → ℝ → ℝ}
    (plus : IsLayeredSolutionAtZero 1 ν aPlus bPlus)
    (minus : IsLayeredSolutionAtZero (-1) ν aMinus bMinus)
    (haPlus : HasContinuousTimeDerivative aPlus daPlus) (hbPlus : HasContinuousTimeDerivative bPlus dbPlus)
    (haMinus : HasContinuousTimeDerivative aMinus daMinus) (hbMinus : HasContinuousTimeDerivative bMinus dbMinus) :
    (∀ hx hz, covariance (aPlus 0) (bPlus 0) hx hz = covariance (aMinus 0) (bMinus 0) hx hz) ∧
    HasDerivWithinAt (fun t => covarianceTrace (aPlus t) (bPlus t) 0 Real.pi)
      (2 * ν + 1) (Ici 0) 0 ∧
    HasDerivWithinAt (fun t => covarianceTrace (aMinus t) (bMinus t) 0 Real.pi)
      (2 * ν - 1) (Ici 0) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx hz
    funext i j
    rw [plus.initial_A, plus.initial_B, minus.initial_A, minus.initial_B,
      periodic_initial_covariance 1 hx hz (Or.inl rfl),
      periodic_initial_covariance (-1) hx hz (Or.inr rfl)]
  · rw [← (periodic_trace_variation_split ν).1]
    exact periodic_hasDerivWithinAt_trace plus haPlus hbPlus 0 Real.pi
  · rw [← (periodic_trace_variation_split ν).2]
    exact periodic_hasDerivWithinAt_trace minus haMinus hbMinus 0 Real.pi

end ATUF.PC714
