import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gaussian-mixture inequalities for the ATUF spherical curvature bound

Research direction: ATUF Research; AI-assisted formalization.
Draft Lean 4/mathlib source; compilation status is tracked separately.

Each centered Gaussian contributes exp(-z) to the central-density-normalized
density, where z = r²/(4t) and t>0. Its normalized negative logarithmic radial
slope contributes 2 z exp(-z). These functions are nonnegative, the density
decreases with radius, and the slope is bounded by 2/e <= 1.

The finite and probability-measure averaging lemmas lift those inequalities
to positive mixtures. The actual measure construction from the Riemann
determinant, integrability, differentiation under the integral, and the
normalization of the radial mass integral are separate analytic obligations.
The continuous mixture theorem assumes the indicated integrability explicitly.
-/

open scoped BigOperators
open MeasureTheory

namespace ATUF.Gaussian

noncomputable def density (z : ℝ) : ℝ := Real.exp (-z)
noncomputable def slope (z : ℝ) : ℝ := 2 * z * density z

theorem density_bounds (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ density z ∧ density z ≤ 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · unfold density
    calc
      Real.exp (-z) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

theorem density_antitone {u v : ℝ} (h : u ≤ v) :
    density v ≤ density u := by
  unfold density
  exact Real.exp_le_exp.mpr (by linarith)

/-- Tangent-line inequality for the exponential, centered at z=1. -/
theorem slope_sharp_upper (z : ℝ) : slope z ≤ 2 * Real.exp (-1) := by
  have h : z ≤ Real.exp (z - 1) := by
    have h' := Real.add_one_le_exp (z - 1)
    linarith
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-z)).le
  have he : Real.exp (z - 1) * Real.exp (-z) = Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  unfold slope density
  linarith

theorem slope_bound_le_one : 2 * Real.exp (-1) ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have h' := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-1)).le
  have he : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he] at hm
  exact hm

theorem slope_bounds (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ slope z ∧ slope z ≤ 1 := by
  constructor
  · unfold slope density
    positivity
  · exact (slope_sharp_upper z).trans slope_bound_le_one

theorem central_density : density 0 = 1 := by simp [density]
theorem central_slope : slope 0 = 0 := by simp [slope]
theorem slope_sharp_at_one : slope 1 = 2 * Real.exp (-1) := by
  simp [slope, density]

noncomputable def radialZ (r t : ℝ) : ℝ := r^2 / (4*t)

theorem radialZ_nonneg (r t : ℝ) (ht : 0 < t) :
    0 ≤ radialZ r t := by
  unfold radialZ
  positivity

theorem radialZ_mono {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (ht : 0 < t) : radialZ r t ≤ radialZ s t := by
  unfold radialZ
  have hp : 0 < 4*t := by positivity
  apply (div_le_div_iff_of_pos_right hp).2
  have hss : 0 ≤ s + r := by linarith
  have hsr := mul_nonneg (sub_nonneg.mpr hrs) hss
  nlinarith only [hsr]

theorem radial_density_antitone {r s t : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (ht : 0 < t) :
    density (radialZ s t) ≤ density (radialZ r t) :=
  density_antitone (radialZ_mono hr hrs ht)

/-- Before averaging, the pointwise component has the exact radial derivative
needed to identify the normalized slope. -/
theorem radial_density_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun x : ℝ => density (radialZ x t))
      (-(2*r/(4*t)) * density (radialZ r t)) r := by
  unfold density radialZ
  have hz : HasDerivAt (fun x : ℝ => x^2 / (4*t)) (2*r/(4*t)) r := by
    convert ((hasDerivAt_id r).pow 2).div_const (4*t) using 1
    simp
  convert hz.neg.exp using 1
  ring

theorem radial_slope_eq_neg_mul_deriv (r t : ℝ) :
    slope (radialZ r t) =
      -r * deriv (fun x : ℝ => density (radialZ x t)) r := by
  rw [(radial_density_hasDerivAt r t).deriv]
  unfold slope radialZ
  ring

/-- A normalized positive finite weighted sum preserves interval bounds. -/
theorem finite_average_bounds {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (lo hi : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ i, lo ≤ f i ∧ f i ≤ hi) :
    lo ≤ (∑ i, w i * f i) ∧ (∑ i, w i * f i) ≤ hi := by
  constructor
  · calc
      lo = ∑ i, w i * lo := by
        rw [← Finset.sum_mul, hn, one_mul]
      _ ≤ ∑ i, w i * f i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (hw i)
  · calc
      ∑ i, w i * f i ≤ ∑ i, w i * hi :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hw i)
      _ = hi := by rw [← Finset.sum_mul, hn, one_mul]

noncomputable def finiteDensity {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, w i * density (radialZ r (t i))

noncomputable def finiteSlope {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, w i * slope (radialZ r (t i))

theorem finite_density_bounds {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (ht : ∀ i, 0 < t i) :
    0 ≤ finiteDensity w t r ∧ finiteDensity w t r ≤ 1 :=
  finite_average_bounds w _ 0 1 hw hn
    (fun i => density_bounds _ (radialZ_nonneg r _ (ht i)))

theorem finite_slope_bounds {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (ht : ∀ i, 0 < t i) :
    0 ≤ finiteSlope w t r ∧ finiteSlope w t r ≤ 2 * Real.exp (-1) := by
  apply finite_average_bounds w _ 0 (2 * Real.exp (-1)) hw hn
  intro i
  exact ⟨(slope_bounds _ (radialZ_nonneg r _ (ht i))).1, slope_sharp_upper _⟩

theorem finite_density_antitone {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (r s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    finiteDensity w t s ≤ finiteDensity w t r := by
  unfold finiteDensity
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (radial_density_antitone hr hrs (ht i)) (hw i)

section Continuous

variable {α : Type*} [MeasurableSpace α]

/-- The normalized positive-measure analogue of the finite averaging lemma. -/
theorem average_bounds (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (lo hi : ℝ) (hf : Integrable f μ)
    (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    lo ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ hi := by
  have hlo : (∫ _x : α, lo ∂μ) ≤ ∫ x, f x ∂μ :=
    integral_mono (integrable_const lo) hf (fun x => (h x).1)
  have hhi : (∫ x, f x ∂μ) ≤ ∫ _x : α, hi ∂μ :=
    integral_mono hf (integrable_const hi) (fun x => (h x).2)
  constructor
  · simpa using hlo
  · simpa using hhi

/-- A central-density-normalized Gaussian mixture obeys the two needed
pointwise estimates for curvature. Integrability is an explicit premise. -/
theorem continuous_mixture_bounds (μ : Measure α) [IsProbabilityMeasure μ]
    (t : α → ℝ) (r : ℝ) (ht : ∀ x, 0 < t x)
    (hb : Integrable (fun x => density (radialZ r (t x))) μ)
    (hd : Integrable (fun x => slope (radialZ r (t x))) μ) :
    (0 ≤ (∫ x, density (radialZ r (t x)) ∂μ) ∧
      (∫ x, density (radialZ r (t x)) ∂μ) ≤ 1) ∧
    (0 ≤ (∫ x, slope (radialZ r (t x)) ∂μ) ∧
      (∫ x, slope (radialZ r (t x)) ∂μ) ≤ 2 * Real.exp (-1)) := by
  constructor
  · exact average_bounds μ _ 0 1 hb
      (fun x => density_bounds _ (radialZ_nonneg r _ (ht x)))
  · exact average_bounds μ _ 0 (2 * Real.exp (-1)) hd
      (fun x => ⟨(slope_bounds _ (radialZ_nonneg r _ (ht x))).1, slope_sharp_upper _⟩)

theorem continuous_density_antitone (μ : Measure α)
    (t : α → ℝ) (r s : ℝ) (ht : ∀ x, 0 < t x)
    (hr : 0 ≤ r) (hrs : r ≤ s)
    (hfr : Integrable (fun x => density (radialZ r (t x))) μ)
    (hfs : Integrable (fun x => density (radialZ s (t x))) μ) :
    (∫ x, density (radialZ s (t x)) ∂μ) ≤
      (∫ x, density (radialZ r (t x)) ∂μ) :=
  integral_mono hfs hfr (fun x => radial_density_antitone hr hrs (ht x))

/-- The normalized mean density A is a positive average over interior points.
For any such probability measure, monotonicity establishes B ≤ A ≤ 1.
For the actual spherical mass integral the averaging measure is 3 s²/r³ ds
on [0,r]; construction of that probability measure is a separate lemma. -/
theorem mean_density_bounds (μ : Measure α) [IsProbabilityMeasure μ]
    (B : ℝ → ℝ) (s : α → ℝ) (r : ℝ)
    (hB0 : ∀ v, 0 ≤ v → 0 ≤ B v)
    (hB1 : ∀ v, 0 ≤ v → B v ≤ 1)
    (hmono : ∀ u v, 0 ≤ u → u ≤ v → B v ≤ B u)
    (hr : 0 ≤ r) (hs0 : ∀ x, 0 ≤ s x) (hsr : ∀ x, s x ≤ r)
    (hf : Integrable (fun x => B (s x)) μ) :
    0 ≤ B r ∧ B r ≤ (∫ x, B (s x) ∂μ) ∧ (∫ x, B (s x) ∂μ) ≤ 1 := by
  refine ⟨hB0 r hr, ?_⟩
  exact average_bounds μ _ (B r) 1 hf
    (fun x => ⟨hmono (s x) r (hs0 x) (hsr x), hB1 (s x) (hs0 x)⟩)

end Continuous

#print axioms slope_sharp_upper
#print axioms radial_slope_eq_neg_mul_deriv
#print axioms finite_slope_bounds
#print axioms continuous_mixture_bounds
#print axioms mean_density_bounds

end ATUF.Gaussian
