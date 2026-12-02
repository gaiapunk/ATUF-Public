import ATUF_PC714Correlation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ATUF.PC714

open MeasureTheory Filter Set
open scoped Topology Filter Interval

private theorem hasDerivAt_intervalIntegral
    {f df : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hdf : Continuous (Function.uncurry df))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (df t x) t) (t a b : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, f s x) (∫ x in a..b, df t x) t := by
  have hcompact : IsCompact (Icc (t - 1) (t + 1) ×ˢ uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hdf.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := df) (x₀ := t) (μ := volume) (a := a) (b := b)
    (bound := fun _ => M) zero_lt_one
    (Eventually.of_forall fun s => (hf.uncurry_left s).aestronglyMeasurable)
    ((hf.uncurry_left t).intervalIntegrable a b) (hdf.uncurry_left t).aestronglyMeasurable
    (Eventually.of_forall ?_) (continuous_const.intervalIntegrable a b)
    (Eventually.of_forall fun x _ s _ => hd s x)).2
  intro x hx s hs
  have hs' : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  obtain ⟨hl, hr⟩ := abs_lt.mp hs'
  exact hM (s, x) ⟨⟨by linarith, by linarith⟩, uIoc_subset_uIcc hx⟩

private theorem continuous_section {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (x : ℝ) :
    Continuous (Function.uncurry fun t z => f t x z) := by
  exact hf.comp (show Continuous (fun p : ℝ × ℝ => (p.1, x, p.2)) by fun_prop)

private theorem continuous_interval_section {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) (a b : ℝ) :
    Continuous (Function.uncurry fun t x => ∫ z in a..b, f t x z) := by
  let g : (ℝ × ℝ) → ℝ → ℝ := fun p z => f p.1 p.2 z
  have hg : Continuous (Function.uncurry g) :=
    hf.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a b

/-- Time differentiation of the normalized, iterated spatial integral. The continuity
assumptions give bounds on the integrands and their derivatives on compact rectangles. -/
theorem hasDerivAt_torusAverage {f df : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hdf : Continuous (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2))
    (hd : ∀ t x z, HasDerivAt (fun s => f s x z) (df t x z) t) (t : ℝ) :
    HasDerivAt (fun s => torusAverage (f s)) (torusAverage (df t)) t := by
  have hinner (s x : ℝ) :
      HasDerivAt (fun r => ∫ z in (0)..torusPeriod, f r x z)
        (∫ z in (0)..torusPeriod, df s x z) s :=
    hasDerivAt_intervalIntegral (continuous_section hf x) (continuous_section hdf x)
      (fun r z => hd r x z) s 0 torusPeriod
  exact (hasDerivAt_intervalIntegral (continuous_interval_section hf 0 torusPeriod)
    (continuous_interval_section hdf 0 torusPeriod) hinner t 0 torusPeriod).div_const _

/-- The time derivative of a separated two-point correlation is obtained by
differentiating each velocity factor. The same statement gives the right derivative at
the initial time by restricting any continuously differentiable extension to `Ici 0`. -/
theorem hasDerivAt_correlation {f g df dg : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hdf : Continuous (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2))
    (hdg : Continuous (fun p : ℝ × ℝ × ℝ => dg p.1 p.2.1 p.2.2))
    (hft : ∀ t x z, HasDerivAt (fun s => f s x z) (df t x z) t)
    (hgt : ∀ t x z, HasDerivAt (fun s => g s x z) (dg t x z) t) (t hx hz : ℝ) :
    HasDerivAt (fun s => correlation (f s) (g s) hx hz)
      (correlation (df t) (g t) hx hz + correlation (f t) (dg t) hx hz) t := by
  have hshift : Continuous (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + hx, p.2.2 + hz)) :=
    by fun_prop
  have hgShift := hg.comp hshift
  have hdgShift := hdg.comp hshift
  have h₁ : Continuous (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2 *
      g p.1 (p.2.1 + hx) (p.2.2 + hz)) := hdf.mul hgShift
  have h₂ : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2 *
      dg p.1 (p.2.1 + hx) (p.2.2 + hz)) := hf.mul hdgShift
  have hpoint (r x z : ℝ) :
      HasDerivAt (fun s => f s x z * g s (x + hx) (z + hz))
        (df r x z * g r (x + hx) (z + hz) + f r x z * dg r (x + hx) (z + hz)) r :=
    (hft r x z).mul (hgt r (x + hx) (z + hz))
  have ha := hasDerivAt_torusAverage
    (f := fun r x z => f r x z * g r (x + hx) (z + hz))
    (df := fun r x z => df r x z * g r (x + hx) (z + hz) + f r x z * dg r (x + hx) (z + hz))
    (hf.mul hgShift) (h₁.add h₂) hpoint t
  change HasDerivAt (fun s => correlation (f s) (g s) hx hz) _ t at ha
  have hprefix : Continuous (fun p : ℝ × ℝ => (t, p)) := by fun_prop
  rw [torusAverage_add
    (f := fun x z => df t x z * g t (x + hx) (z + hz))
    (g := fun x z => f t x z * dg t (x + hx) (z + hz))
    (h₁.comp hprefix) (h₂.comp hprefix)] at ha
  exact ha

private noncomputable def extendTime (f df : ℝ → ℝ → ℝ → ℝ) (t x z : ℝ) : ℝ :=
  f (max t 0) x z + min t 0 * df 0 x z

private theorem extendTime_nonneg (f df : ℝ → ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendTime f df t = f t := by
  funext x z
  simp [extendTime, max_eq_left ht, min_eq_right ht]

private theorem continuous_clamp_time :
    Continuous (fun p : ℝ × ℝ × ℝ => (max p.1 0, p.2)) :=
  (continuous_fst.max continuous_const).prodMk continuous_snd

private theorem continuous_extendTime {f df : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {p | 0 ≤ p.1})
    (hdf : ContinuousOn (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2) {p | 0 ≤ p.1}) :
    Continuous (fun p : ℝ × ℝ × ℝ => extendTime f df p.1 p.2.1 p.2.2) := by
  have hzero : Continuous (fun p : ℝ × ℝ × ℝ => ((0 : ℝ), p.2)) := by fun_prop
  have hmin : Continuous (fun p : ℝ × ℝ × ℝ => min p.1 0) :=
    continuous_fst.min continuous_const
  exact (hf.comp_continuous continuous_clamp_time
    (fun p => show (0 : ℝ) ≤ max p.1 0 from le_max_right _ _)).add
    (hmin.mul (hdf.comp_continuous hzero (fun _ => show (0 : ℝ) ≤ 0 from le_rfl)))

private theorem continuous_extendTime_deriv {df : ℝ → ℝ → ℝ → ℝ}
    (hdf : ContinuousOn (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2) {p | 0 ≤ p.1}) :
    Continuous (fun p : ℝ × ℝ × ℝ => df (max p.1 0) p.2.1 p.2.2) :=
  hdf.comp_continuous continuous_clamp_time
    (fun p => show (0 : ℝ) ≤ max p.1 0 from le_max_right _ _)

private theorem hasDerivAt_extendTime {f df : ℝ → ℝ → ℝ → ℝ}
    (hd : ∀ t ≥ 0, ∀ x z, HasDerivWithinAt (fun s => f s x z) (df t x z) (Ici 0) t)
    (t x z : ℝ) :
    HasDerivAt (fun s => extendTime f df s x z) (df (max t 0) x z) t := by
  have hpos (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : extendTime f df s x z = f s x z := by
    rw [extendTime_nonneg f df hs]
  have hneg (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) :
      extendTime f df s x z = f 0 x z + s * df 0 x z := by
    simp [extendTime, max_eq_right (show s ≤ 0 from hs), min_eq_left (show s ≤ 0 from hs)]
  have haffine (s : ℝ) :
      HasDerivAt (fun r => f 0 x z + r * df 0 x z) (df 0 x z) s :=
    (hasDerivAt_mul_const (df 0 x z)).const_add _
  by_cases ht : 0 < t
  · rw [max_eq_left ht.le]
    exact ((hd t ht.le x z).congr_of_mem hpos ht.le).hasDerivAt (Ici_mem_nhds ht)
  by_cases ht' : t < 0
  · rw [max_eq_right ht'.le]
    exact ((haffine t).hasDerivWithinAt.congr_of_mem hneg ht'.le).hasDerivAt (Iic_mem_nhds ht')
  have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (le_of_not_gt ht')
  subst t
  rw [max_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact ((haffine 0).hasDerivWithinAt.congr_of_mem hneg right_mem_Iic).union
    ((hd 0 le_rfl x z).congr_of_mem hpos left_mem_Ici)

/-- The covariance product rule at the initial right endpoint for fields and time
derivatives jointly continuous on the nonnegative time half-space. -/
theorem hasDerivWithinAt_correlation_zero {f g df dg : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {p | 0 ≤ p.1})
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) {p | 0 ≤ p.1})
    (hdf : ContinuousOn (fun p : ℝ × ℝ × ℝ => df p.1 p.2.1 p.2.2) {p | 0 ≤ p.1})
    (hdg : ContinuousOn (fun p : ℝ × ℝ × ℝ => dg p.1 p.2.1 p.2.2) {p | 0 ≤ p.1})
    (hft : ∀ t ≥ 0, ∀ x z, HasDerivWithinAt (fun s => f s x z) (df t x z) (Ici 0) t)
    (hgt : ∀ t ≥ 0, ∀ x z, HasDerivWithinAt (fun s => g s x z) (dg t x z) (Ici 0) t)
    (hx hz : ℝ) :
    HasDerivWithinAt (fun s => correlation (f s) (g s) hx hz)
      (correlation (df 0) (g 0) hx hz + correlation (f 0) (dg 0) hx hz) (Ici 0) 0 := by
  have h := hasDerivAt_correlation (f := extendTime f df) (g := extendTime g dg)
    (df := fun s => df (max s 0)) (dg := fun s => dg (max s 0))
    (continuous_extendTime hf hdf) (continuous_extendTime hg hdg)
    (continuous_extendTime_deriv hdf) (continuous_extendTime_deriv hdg)
    (hasDerivAt_extendTime hft) (hasDerivAt_extendTime hgt) 0 hx hz
  simp only [max_self, extendTime_nonneg f df (t := 0) le_rfl,
    extendTime_nonneg g dg (t := 0) le_rfl] at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ left_mem_Ici
  intro s hs
  rw [extendTime_nonneg f df hs, extendTime_nonneg g dg hs]

end ATUF.PC714
