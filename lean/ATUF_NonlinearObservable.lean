import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
An exact nonlinear discrimination test for finite ATUF spectra with the
same first normalized moment. The test compares the model potential at
equal field and couplings. Deriving an observable from matter or metric
data requires a separate physical model.
-/

open Filter Topology

namespace ATUF.NonlinearObservable

noncomputable def factorLog (a t : ℝ) : ℝ := Real.log (1 + a * t)

noncomputable def splitResponse (a b t : ℝ) : ℝ :=
  factorLog a t + factorLog b t

/-- Splitting one normalized coefficient into two gives an exact log gap. -/
theorem splitResponse_gap {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    splitResponse a b t - factorLog (a + b) t =
      Real.log (1 + a * b * t^2 / (1 + (a + b) * t)) := by
  have h₁ : 0 < 1 + a * t := by positivity
  have h₂ : 0 < 1 + b * t := by positivity
  have h₃ : 0 < 1 + (a + b) * t := by positivity
  unfold splitResponse factorLog
  rw [← Real.log_mul h₁.ne' h₂.ne', ← Real.log_div (mul_pos h₁ h₂).ne' h₃.ne']
  congr 1
  field_simp [h₃.ne']
  ring

theorem splitResponse_strict {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    factorLog (a + b) t < splitResponse a b t := by
  have h : 0 < a * b * t^2 / (1 + (a + b) * t) := by positivity
  have hp : 0 < Real.log (1 + a * b * t^2 / (1 + (a + b) * t)) :=
    Real.log_pos (lt_add_of_pos_right 1 h)
  linarith only [splitResponse_gap ha.le hb.le ht.le, hp]

private theorem factorAffine_deriv (a t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + a * x) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).const_add 1

private theorem factorLog_deriv {a t : ℝ} (h : 1 + a * t ≠ 0) :
    HasDerivAt (factorLog a) (a / (1 + a * t)) t :=
  (factorAffine_deriv a t).log h

theorem factorLog_slope_at_zero (a : ℝ) : HasDerivAt (factorLog a) a 0 := by
  simpa using factorLog_deriv (a := a) (t := 0) (by simp)

theorem splitResponse_same_slope (a b : ℝ) :
    HasDerivAt (splitResponse a b) (a + b) 0 :=
  (factorLog_slope_at_zero a).add (factorLog_slope_at_zero b)

/-- A second derivative in the transformed variable t, distinct from the
second derivative in u at t = 2(cosh u − 1). -/
theorem factorLog_curvature_at_zero (a : ℝ) :
    HasDerivAt (deriv (factorLog a)) (-(a^2)) 0 := by
  have hh := (hasDerivAt_const (0 : ℝ) a).div (factorAffine_deriv a 0) (by simp)
  have hh' : HasDerivAt (fun t : ℝ => a / (1 + a * t)) (-(a^2)) 0 := by
    convert hh using 1
    simp [pow_two]
  apply hh'.congr_of_eventuallyEq
  have hf : ∀ᶠ t : ℝ in 𝓝 0, (1 + a * t) ≠ 0 := by
    exact (factorAffine_deriv a 0).continuousAt.eventually_ne (by simp)
  filter_upwards [hf] with t ht
  exact (factorLog_deriv ht).deriv

/-- At zero, both responses have the same slope in t, but splitting
increases the second derivative in t by 2ab. -/
theorem splitResponse_curvature_gap (a b : ℝ) :
    deriv (deriv (splitResponse a b)) 0 - deriv (deriv (factorLog (a+b))) 0 = 2 * a * b := by
  have hₐ : ∀ᶠ t : ℝ in 𝓝 0, (1 + a * t) ≠ 0 :=
    (factorAffine_deriv a 0).continuousAt.eventually_ne (by simp)
  have hᵦ : ∀ᶠ t : ℝ in 𝓝 0, (1 + b * t) ≠ 0 :=
    (factorAffine_deriv b 0).continuousAt.eventually_ne (by simp)
  have hsplit :
      HasDerivAt (deriv (splitResponse a b)) (-(a^2) + -(b^2)) 0 := by
    apply ((factorLog_curvature_at_zero a).add (factorLog_curvature_at_zero b)).congr_of_eventuallyEq
    filter_upwards [hₐ, hᵦ] with t ha hb
    rw [show deriv (splitResponse a b) t = a / (1 + a * t) + b / (1 + b * t)
      from ((factorLog_deriv ha).add (factorLog_deriv hb)).deriv]
    rw [(factorLog_deriv ha).deriv, (factorLog_deriv hb).deriv]
  rw [hsplit.deriv, (factorLog_curvature_at_zero (a+b)).deriv]
  ring

/-- Transformed scale in the ATUF log-scale response. -/
noncomputable def transformedScale (u : ℝ) : ℝ := 2 * (Real.cosh u - 1)

private theorem transformedScale_deriv (u : ℝ) :
    HasDerivAt transformedScale (2 * Real.sinh u) u :=
  ((Real.hasDerivAt_cosh u).sub_const 1).const_mul 2

private theorem factorLog_logscale_deriv {a u : ℝ}
    (h : 1 + a * transformedScale u ≠ 0) :
    HasDerivAt (fun x => factorLog a (transformedScale x))
      (a / (1 + a * transformedScale u) * (2 * Real.sinh u)) u :=
  (factorLog_deriv h).comp u (transformedScale_deriv u)

private theorem logscale_denominator_near_zero (a : ℝ) :
    ∀ᶠ u : ℝ in 𝓝 0, 1 + a * transformedScale u ≠ 0 :=
  by
    have h := (factorAffine_deriv a (transformedScale 0)).comp 0 (transformedScale_deriv 0)
    exact h.continuousAt.eventually_ne (by simp [transformedScale])

/-- The physical model's input stiffness is the second derivative in u,
twice the first derivative in t. -/
theorem factorLog_logscale_stiffness (a : ℝ) :
    HasDerivAt (deriv (fun u => factorLog a (transformedScale u))) (2 * a) 0 := by
  have hz : transformedScale 0 = 0 := by simp [transformedScale]
  have ht : HasDerivAt transformedScale 0 0 := by simpa using transformedScale_deriv 0
  have hf : HasDerivAt (deriv (factorLog a)) (-(a^2)) (transformedScale 0) := by
    rw [hz]
    exact factorLog_curvature_at_zero a
  have hc : HasDerivAt (fun u => deriv (factorLog a) (transformedScale u)) 0 0 := by
    simpa using hf.comp 0 ht
  have hsinh : HasDerivAt (fun u => 2 * Real.sinh u) 2 0 := by
    simpa using (Real.hasDerivAt_sinh (0 : ℝ)).const_mul 2
  have hmul : HasDerivAt
      (fun u => deriv (factorLog a) (transformedScale u) * (2 * Real.sinh u)) (2*a) 0 := by
    convert hc.mul hsinh using 1
    simp [hz, (factorLog_slope_at_zero a).deriv, mul_comm]
  apply hmul.congr_of_eventuallyEq
  filter_upwards [logscale_denominator_near_zero a] with u h
  rw [(factorLog_logscale_deriv h).deriv, (factorLog_deriv h).deriv]

theorem splitResponse_logscale_stiffness_eq (a b : ℝ) :
    deriv (deriv (fun u => splitResponse a b (transformedScale u))) 0 =
      deriv (deriv (fun u => factorLog (a + b) (transformedScale u))) 0 := by
  have hsum :
      HasDerivAt (deriv (fun u => splitResponse a b (transformedScale u))) (2*a + 2*b) 0 := by
    apply ((factorLog_logscale_stiffness a).add (factorLog_logscale_stiffness b))
      |>.congr_of_eventuallyEq
    filter_upwards [logscale_denominator_near_zero a, logscale_denominator_near_zero b]
      with u ha hb
    rw [show deriv (fun u => splitResponse a b (transformedScale u)) u = _
      from ((factorLog_logscale_deriv ha).add (factorLog_logscale_deriv hb)).deriv]
    rw [(factorLog_logscale_deriv ha).deriv, (factorLog_logscale_deriv hb).deriv]
  rw [hsum.deriv, (factorLog_logscale_stiffness (a+b)).deriv]
  ring

/-- The worked pair in the Explorer evaluated at t = 1. -/
theorem unit_scale_example :
    splitResponse (1/8) (1/8) 1 - factorLog (1/4) 1 = Real.log (81/80) := by
  have h := splitResponse_gap (a := (1/8 : ℝ)) (b := (1/8 : ℝ)) (t := 1)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num

/-- At matched positive amplitude B and fixed nonzero field calibration d,
a value of F away from 1 distinguishes the two scalar potentials. The
scalar-tensor prescription supplies B = Aκ and d = Aλ. -/
theorem calibrated_potential_strict {a b B d F : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hd : d ≠ 0) (hF : F ≠ 1) :
    B * factorLog (a + b) (transformedScale ((F - 1) / d)) <
      B * splitResponse a b (transformedScale ((F - 1) / d)) := by
  have hu : (F - 1) / d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hF) hd
  have ht : 0 < transformedScale ((F - 1) / d) :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hu))
  exact mul_lt_mul_of_pos_left (splitResponse_strict ha hb ht) hB

/-- Conditional trace readout in the vacuum scalar-tensor model. Here R
and boxF are values of the Ricci scalar and d'Alembertian of the scalar
field, supplied by a model solution. The trace equation reads
F*R - 3*boxF = 2*U(F). -/
theorem calibrated_trace_discriminator {a b B d F R₁ R₂ box₁ box₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hd : d ≠ 0) (hF : F ≠ 1)
    (h₁ : F * R₁ - 3 * box₁ =
      2 * (B * factorLog (a + b) (transformedScale ((F - 1) / d))))
    (h₂ : F * R₂ - 3 * box₂ =
      2 * (B * splitResponse a b (transformedScale ((F - 1) / d)))) :
    F * R₁ - 3 * box₁ < F * R₂ - 3 * box₂ := by
  rw [h₁, h₂]
  exact mul_lt_mul_of_pos_left (calibrated_potential_strict ha hb hB hd hF) (by norm_num)

private theorem splitResponse_slope_strict {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (a + b) / (1 + (a + b) * t) <
      a / (1 + a * t) + b / (1 + b * t) := by
  have h₁ : 0 < 1 + a * t := by positivity
  have h₂ : 0 < 1 + b * t := by positivity
  have h₃ : 0 < 1 + (a + b) * t := by positivity
  have hgap :
      a / (1 + a * t) + b / (1 + b * t) - (a+b) / (1 + (a+b)*t) =
        a*b*t*(2+(a+b)*t) / ((1+a*t)*(1+b*t)*(1+(a+b)*t)) := by
    field_simp [h₁.ne', h₂.ne', h₃.ne']
    ring
  have hp : 0 < a*b*t*(2+(a+b)*t) / ((1+a*t)*(1+b*t)*(1+(a+b)*t)) := by
    positivity
  linarith only [hgap, hp]

/-- On the upper-field branch F > 1 the calibrated split potential has
larger slope at the same F. The scalar field equation R = U′(F) identifies
this slope with the Ricci scalar inside the supplied scalar-tensor model. -/
theorem calibrated_ricci_strict {a b B d F : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hd : d ≠ 0) (hF : 1 < F) :
    deriv (fun f => B * factorLog (a + b) (transformedScale ((f - 1) / d))) F <
      deriv (fun f => B * splitResponse a b (transformedScale ((f - 1) / d))) F := by
  let u := (F - 1) / d
  let t := transformedScale u
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hF.ne') hd
  have ht : 0 < t := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hu))
  have h₁ : 1 + a * t ≠ 0 := by positivity
  have h₂ : 1 + b * t ≠ 0 := by positivity
  have h₃ : 1 + (a + b) * t ≠ 0 := by positivity
  have hAffine : HasDerivAt (fun f => (f - 1) / d) d⁻¹ F := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id F).sub_const 1).mul_const d⁻¹
  have hpos : 0 < (2 * Real.sinh u) * d⁻¹ := by
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · have hn : u < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hF) hd'
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by norm_num) (Real.sinh_neg_iff.mpr hn)) (inv_neg''.mpr hd')
    · have hp : 0 < u := div_pos (sub_pos.mpr hF) hd'
      exact mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hp)) (inv_pos.mpr hd')
  have hOne := (((factorLog_logscale_deriv h₃).comp F hAffine).const_mul B).deriv
  have hTwo := ((((factorLog_logscale_deriv h₁).add
    (factorLog_logscale_deriv h₂)).comp F hAffine).const_mul B).deriv
  simp only [Function.comp_apply] at hOne hTwo
  change deriv (fun f => B * factorLog (a + b) (transformedScale ((f-1)/d))) F <
    deriv (fun f => B * (factorLog a (transformedScale ((f-1)/d)) +
      factorLog b (transformedScale ((f-1)/d)))) F
  rw [hOne, hTwo]
  have hs := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (splitResponse_slope_strict ha hb ht) hpos) hB
  convert hs using 1 <;> dsimp [t] <;> ring

#print axioms splitResponse_gap
#print axioms splitResponse_strict
#print axioms factorLog_slope_at_zero
#print axioms splitResponse_same_slope
#print axioms factorLog_curvature_at_zero
#print axioms splitResponse_curvature_gap
#print axioms factorLog_logscale_stiffness
#print axioms splitResponse_logscale_stiffness_eq
#print axioms unit_scale_example
#print axioms calibrated_potential_strict
#print axioms calibrated_trace_discriminator
#print axioms calibrated_ricci_strict

end ATUF.NonlinearObservable
