import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ATUF.SharpCurvature

/-- Split off the constant term of the even series. Coefficients are indexed
from the quadratic term. -/
def HasPositiveEvenSeries (M : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ c n) ∧ ∀ u, HasSum (fun n ↦ c n * (u ^ 2) ^ (n + 1)) (M u - 1)

theorem series_one_le {M : ℝ → ℝ} {c : ℕ → ℝ}
    (h : HasPositiveEvenSeries M c) (u : ℝ) : 1 ≤ M u := by
  have hz : 0 ≤ M u - 1 := by
    rw [← (h.2 u).tsum_eq]
    exact tsum_nonneg fun n ↦ mul_nonneg (h.1 n) (pow_nonneg (sq_nonneg u) _)
  linarith

theorem positive_series_interpolate {M : ℝ → ℝ} {c : ℕ → ℝ}
    (h : HasPositiveEvenSeries M c) {u a : ℝ}
    (hu : 0 ≤ u) (hua : u ≤ a) (ha : 0 < a) :
    M u ≤ 1 + (u ^ 2 / a ^ 2) * (M a - 1) := by
  have hsquares : u ^ 2 ≤ a ^ 2 := by gcongr
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  have hterm (n : ℕ) :
      c n * (u ^ 2) ^ (n + 1) ≤
        (u ^ 2 / a ^ 2) * (c n * (a ^ 2) ^ (n + 1)) := by
    simp only [pow_succ]
    calc
      c n * ((u ^ 2) ^ n * u ^ 2) = (c n * u ^ 2) * (u ^ 2) ^ n := by ring
      _ ≤ (c n * u ^ 2) * (a ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg u) hsquares _)
          (mul_nonneg (h.1 n) (sq_nonneg u))
      _ = u ^ 2 / a ^ 2 * (c n * ((a ^ 2) ^ n * a ^ 2)) := by
        field_simp [ha2]
        ring
  have hsum := hasSum_le hterm (h.2 u) ((h.2 a).mul_left (u ^ 2 / a ^ 2))
  linarith

theorem xi_half_rational_barrier {πFactor gammaFactor rootFactor etaFactor : ℝ}
    (hp : (3 / 4 : ℝ) < πFactor) (hg : (16 / 5 : ℝ) < gammaFactor)
    (hr : (12 / 5 : ℝ) < rootFactor) (he : (57 / 100 : ℝ) < etaFactor) :
    (513 / 1250 : ℝ) < 1 / 8 * πFactor * gammaFactor * rootFactor * etaFactor := by
  calc
    (513 / 1250 : ℝ) = 1 / 8 * (3 / 4) * (16 / 5) * (12 / 5) * (57 / 100) := by
      norm_num
    _ < _ := by gcongr

theorem xi_three_rational_barrier {zetaThree piValue : ℝ}
    (hz : zetaThree < 5 / 4) (hp : 3 < piValue) :
    3 * zetaThree / (2 * piValue) < 5 / 8 := by
  apply (div_lt_iff₀ (by linarith : 0 < 2 * piValue)).2
  linarith

theorem eta_half_rational_barrier {etaHalf : ℝ}
    (heta : 3 / 4 - 1 / (4 * Real.sqrt 2) ≤ etaHalf) :
    (57 / 100 : ℝ) < etaHalf := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : 25 / 18 < Real.sqrt 2 := by
    by_contra! hhi
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hhi)]
  have hfrac : 1 / (4 * Real.sqrt 2) < (18 / 100 : ℝ) :=
    (div_lt_iff₀ (by linarith : 0 < 4 * Real.sqrt 2)).mpr (by linarith)
  linarith

theorem xi_endpoint_ratio {xiHalf xiThree : ℝ}
    (hh : 513 / 1250 < xiHalf) (ht : xiThree < 5 / 8) :
    xiThree / xiHalf < (25 / 16 : ℝ) := by
  apply (div_lt_iff₀ (by linarith : 0 < xiHalf)).2
  linarith

/-- Data obtained from a positive symmetric moment generating function, with
slope and curvature standing for the first two log derivatives. -/
structure KernelBounds (M slope curvature : ℝ → ℝ) (v : ℝ) : Prop where
  series : ∃ c, HasPositiveEvenSeries M c
  endpoint : M (5 / 2) < 25 / 16
  variance_pos : 0 < v
  slope_monotone : Monotone slope
  slope_lower : ∀ u, 0 ≤ u → u * v / M u ≤ slope u
  curvature_lower : ∀ u, v / (M u) ^ 2 ≤ curvature u
  curvature_zero : curvature 0 = v
  slope_odd : Function.Odd slope
  curvature_even : Function.Even curvature

/-- The transformed second derivative at the coordinate u = 2 sinh s. -/
def stiffness (slope curvature : ℝ → ℝ) (u : ℝ) : ℝ :=
  (4 + u ^ 2) * curvature u + u * slope u

theorem stiffness_strict_of_pos {M slope curvature : ℝ → ℝ} {v u : ℝ}
    (h : KernelBounds M slope curvature v) (hu : 0 < u) :
    4 * v < stiffness slope curvature u := by
  obtain ⟨c, hc⟩ := h.series
  have hMu : 0 < M u := lt_of_lt_of_le (by norm_num) (series_one_le hc u)
  have hv := h.variance_pos
  have hcurv := h.curvature_lower u
  have hcurv_pos : 0 < curvature u :=
    lt_of_lt_of_le (div_pos hv (pow_pos hMu _)) hcurv
  by_cases hsmall : u ≤ 5 / 2
  · let t : ℝ := u ^ 2 / (5 / 2 : ℝ) ^ 2
    let m : ℝ := M (5 / 2)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht_one : t ≤ 1 := by
      apply (div_le_iff₀ (by norm_num : 0 < (5 / 2 : ℝ) ^ 2)).mpr
      have hpow : u ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by gcongr
      simpa only [one_mul] using hpow
    have hm : 1 ≤ m := series_one_le hc _
    have hm_sq : m ^ 2 < 1 + (5 / 2 : ℝ) ^ 2 / 4 := by
      have hm_pos : 0 ≤ m := by linarith
      have hm_le : m ≤ (25 / 16 : ℝ) := h.endpoint.le
      have h_sq : m ^ 2 ≤ (25 / 16 : ℝ) ^ 2 := by gcongr
      linarith
    have h_interp : M u ≤ 1 + t * (m - 1) :=
      positive_series_interpolate hc hu.le hsmall (by norm_num)
    have h_sq1 : (M u) ^ 2 ≤ (1 + t * (m - 1)) ^ 2 := by gcongr
    have h_sq2 : (1 + t * (m - 1)) ^ 2 ≤ 1 + t * (m ^ 2 - 1) := by
      nlinarith only [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht_one))
        (sq_nonneg (m - 1))]
    have h_sq3 : 1 + t * (m ^ 2 - 1) < 1 + u ^ 2 / 4 := by
      have hb := mul_lt_mul_of_pos_left (sub_lt_sub_right hm_sq 1) ht
      dsimp only [t] at hb ⊢
      ring_nf at hb ⊢
      linarith only [hb]
    have hM2 : (M u) ^ 2 < 1 + u ^ 2 / 4 :=
      h_sq1.trans_lt (h_sq2.trans_lt h_sq3)
    have hprod : 4 * v < (4 + u ^ 2) * (v / (M u) ^ 2) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ (pow_pos hMu 2)).mpr
      nlinarith only [mul_pos (sub_pos.mpr hM2) hv]
    have hslope_pos : 0 < slope u :=
      lt_of_lt_of_le (div_pos (mul_pos hu hv) hMu) (h.slope_lower u hu.le)
    have hb := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ 4 + u ^ 2)
    unfold stiffness
    linarith [mul_nonneg hu.le hslope_pos.le]
  · have ha : (5 / 2 : ℝ) ≤ u := le_of_lt (lt_of_not_ge hsmall)
    have hMa : 0 < M (5 / 2) :=
      lt_of_lt_of_le (by norm_num) (series_one_le hc _)
    have hx : 0 < (5 / 2 : ℝ) * v / M (5 / 2) := by positivity
    have hslope : (5 / 2 : ℝ) * v / M (5 / 2) ≤ slope u :=
      (h.slope_lower _ (by norm_num)).trans (h.slope_monotone ha)
    have hb : (5 / 2 : ℝ) * ((5 / 2 : ℝ) * v / M (5 / 2)) ≤ u * slope u :=
      mul_le_mul ha hslope hx.le (le_trans (by norm_num) ha)
    have hs : 4 * v < (5 / 2 : ℝ) * ((5 / 2 : ℝ) * v / M (5 / 2)) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hMa).mpr
      have he : 4 * M (5 / 2) < (5 / 2 : ℝ) ^ 2 := by linarith [h.endpoint]
      nlinarith only [mul_pos (sub_pos.mpr he) hv]
    unfold stiffness
    linarith [mul_nonneg (by positivity : 0 ≤ 4 + u ^ 2) hcurv_pos.le]

theorem stiffness_zero {M slope curvature : ℝ → ℝ} {v : ℝ}
    (h : KernelBounds M slope curvature v) :
    stiffness slope curvature 0 = 4 * v := by
  simp [stiffness, h.curvature_zero]

theorem stiffness_strict_away_from_zero {M slope curvature : ℝ → ℝ} {v u : ℝ}
    (h : KernelBounds M slope curvature v) (hu : u ≠ 0) :
    4 * v < stiffness slope curvature u := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have hb := stiffness_strict_of_pos h (neg_pos.mpr hn)
    rwa [stiffness, h.curvature_even u, h.slope_odd u, neg_sq, neg_mul_neg, ← stiffness] at hb
  · exact stiffness_strict_of_pos h hp

theorem strain_second_derivative {h slope curvature : ℝ → ℝ}
    (hs : ∀ u, HasDerivAt h (slope u) u)
    (hc : ∀ u, HasDerivAt slope (curvature u) u) (s : ℝ) :
    deriv (deriv (fun x ↦ h (2 * Real.sinh x))) s =
      stiffness slope curvature (2 * Real.sinh s) := by
  have hu (x : ℝ) : HasDerivAt (fun z ↦ 2 * Real.sinh z) (2 * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul 2
  have hfirst : deriv (fun x ↦ h (2 * Real.sinh x)) =
      fun x ↦ slope (2 * Real.sinh x) * (2 * Real.cosh x) := by
    funext x
    exact ((hs (2 * Real.sinh x)).comp x (hu x)).deriv
  have hsecond : HasDerivAt (fun x ↦ slope (2 * Real.sinh x) * (2 * Real.cosh x))
      ((curvature (2 * Real.sinh s) * (2 * Real.cosh s)) * (2 * Real.cosh s) +
        slope (2 * Real.sinh s) * (2 * Real.sinh s)) s :=
    ((hc (2 * Real.sinh s)).comp s (hu s)).mul ((Real.hasDerivAt_cosh s).const_mul 2)
  rw [hfirst, hsecond.deriv, stiffness]
  nlinarith only [congrArg (fun z : ℝ ↦ 4 * z * curvature (2 * Real.sinh s))
    (Real.cosh_sq_sub_sinh_sq s)]

theorem strain_unique_minimum {M h slope curvature : ℝ → ℝ} {v : ℝ}
    (hb : KernelBounds M slope curvature v)
    (hs : ∀ u, HasDerivAt h (slope u) u)
    (hc : ∀ u, HasDerivAt slope (curvature u) u) :
    deriv (deriv (fun x ↦ h (2 * Real.sinh x))) 0 = 4 * v ∧
      ∀ s, s ≠ 0 → 4 * v < deriv (deriv (fun x ↦ h (2 * Real.sinh x))) s := by
  constructor
  · rw [strain_second_derivative hs hc, Real.sinh_zero, mul_zero, stiffness_zero hb]
  · intro s hne
    rw [strain_second_derivative hs hc]
    exact stiffness_strict_away_from_zero hb
      (mul_ne_zero (by norm_num) (Real.sinh_ne_zero.mpr hne))

theorem series_even {M : ℝ → ℝ} {c : ℕ → ℝ}
    (h : HasPositiveEvenSeries M c) : Function.Even M := by
  intro u
  have hm : HasSum (fun n ↦ c n * (u ^ 2) ^ (n + 1)) (M (-u) - 1) := by
    simpa only [neg_sq] using h.2 (-u)
  linarith [hm.unique (h.2 u)]

theorem derivative_of_even_odd {f f' : ℝ → ℝ}
    (he : Function.Even f) (hd : ∀ u, HasDerivAt f (f' u) u) :
    Function.Odd f' := by
  intro u
  have hneg : HasDerivAt (fun x ↦ f (-x)) (f' (-u) * (-1)) u :=
    (hd (-u)).comp u (hasDerivAt_id' u).neg
  have hf : (fun x ↦ f (-x)) = f := funext he
  rw [hf] at hneg
  linarith [hneg.unique (hd u)]

theorem derivative_of_odd_even {f f' : ℝ → ℝ}
    (ho : Function.Odd f) (hd : ∀ u, HasDerivAt f (f' u) u) :
    Function.Even f' := by
  intro u
  have hneg : HasDerivAt (fun x ↦ f (-x)) (f' (-u) * (-1)) u :=
    (hd (-u)).comp u (hasDerivAt_id' u).neg
  have hf : (fun x ↦ f (-x)) = (fun x ↦ -f x) := funext ho
  rw [hf] at hneg
  linarith [hneg.unique (hd u).neg]

/-- Unique minimum for a normalized kernel once its analytic log derivative
bounds and its two endpoint estimates are supplied. -/
theorem log_strain_unique_minimum {M slope curvature : ℝ → ℝ} {c : ℕ → ℝ}
    {v xiHalf xiThree : ℝ} (hSeries : HasPositiveEvenSeries M c)
    (hRatio : M (5 / 2) = xiThree / xiHalf)
    (hHalf : 513 / 1250 < xiHalf) (hThree : xiThree < 5 / 8) (hv : 0 < v)
    (hs : ∀ u, HasDerivAt (fun x ↦ Real.log (M x)) (slope u) u)
    (hc : ∀ u, HasDerivAt slope (curvature u) u)
    (hSlope : ∀ u, 0 ≤ u → u * v / M u ≤ slope u)
    (hCurv : ∀ u, v / (M u) ^ 2 ≤ curvature u)
    (hZero : curvature 0 = v) :
    deriv (deriv (fun x ↦ Real.log (M (2 * Real.sinh x)))) 0 = 4 * v ∧
      ∀ s, s ≠ 0 → 4 * v < deriv (deriv (fun x ↦ Real.log (M (2 * Real.sinh x)))) s := by
  have hEven : Function.Even (fun x ↦ Real.log (M x)) :=
    fun u ↦ congrArg Real.log (series_even hSeries u)
  have hOdd := derivative_of_even_odd hEven hs
  refine strain_unique_minimum (M := M)
    ⟨⟨c, hSeries⟩, ?_, hv, ?_, hSlope, hCurv, hZero, hOdd,
      derivative_of_odd_even hOdd hc⟩ hs hc
  · rw [hRatio]
    exact xi_endpoint_ratio hHalf hThree
  · apply monotone_of_deriv_nonneg (fun u ↦ (hc u).differentiableAt)
    intro u
    rw [(hc u).deriv]
    exact le_trans (div_nonneg hv.le (sq_nonneg _)) (hCurv u)

/-- Normalize and compute the actual log derivatives from the first and
second derivatives of the moment generating function. -/
theorem log_strain_minimum_from_moment_derivatives {M first second : ℝ → ℝ}
    {c : ℕ → ℝ} {xiHalf xiThree : ℝ} (hSeries : HasPositiveEvenSeries M c)
    (hRatio : M (5 / 2) = xiThree / xiHalf)
    (hHalf : 513 / 1250 < xiHalf) (hThree : xiThree < 5 / 8)
    (hVar : 0 < second 0)
    (hFirst : ∀ u, HasDerivAt M (first u) u)
    (hSecond : ∀ u, HasDerivAt first (second u) u)
    (hSlope : ∀ u, 0 ≤ u → u * second 0 ≤ first u)
    (hCurv : ∀ u, second 0 ≤ M u * second u - (first u) ^ 2) :
    deriv (deriv (fun x ↦ Real.log (M (2 * Real.sinh x)))) 0 = 4 * second 0 ∧
      ∀ s, s ≠ 0 → 4 * second 0 <
        deriv (deriv (fun x ↦ Real.log (M (2 * Real.sinh x)))) s := by
  have hPos (u : ℝ) : 0 < M u :=
    lt_of_lt_of_le (by norm_num) (series_one_le hSeries u)
  have hM0 : M 0 = 1 := by
    have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (M 0 - 1) := by
      simpa using hSeries.2 0
    linarith [hz.unique hasSum_zero]
  have hFirst0 : first 0 = 0 := by
    have hz := derivative_of_even_odd (series_even hSeries) hFirst 0
    rw [neg_zero] at hz
    linarith
  let slope (u : ℝ) := first u / M u
  let curvature (u : ℝ) := (M u * second u - (first u) ^ 2) / (M u) ^ 2
  have hs (u : ℝ) : HasDerivAt (fun x ↦ Real.log (M x)) (slope u) u :=
    (hFirst u).log (hPos u).ne'
  have hc (u : ℝ) : HasDerivAt slope (curvature u) u := by
    convert (hSecond u).div (hFirst u) (hPos u).ne' using 1
    dsimp [curvature]
    ring
  refine log_strain_unique_minimum hSeries hRatio hHalf hThree hVar hs hc ?_ ?_ ?_
  · intro u hu
    exact div_le_div_of_nonneg_right (hSlope u hu) (hPos u).le
  · intro u
    exact div_le_div_of_nonneg_right (hCurv u) (sq_nonneg _)
  · simp [curvature, hM0, hFirst0]

open MeasureTheory

/-- The Taylor series of the expected hyperbolic cosine follows by dominated
convergence and has nonnegative even coefficients. -/
theorem cosh_integral_positive_even_series (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hCosh : ∀ u : ℝ, Integrable (fun x : ℝ ↦ Real.cosh (u * x)) μ) :
    ∃ c, HasPositiveEvenSeries (fun u ↦ ∫ x : ℝ, Real.cosh (u * x) ∂μ) c := by
  let c (n : ℕ) : ℝ :=
    (∫ x : ℝ, (x ^ 2) ^ (n + 1) ∂μ) / ((2 * (n + 1)).factorial : ℝ)
  refine ⟨c, ?_, ?_⟩
  · intro n
    apply div_nonneg
    · exact integral_nonneg fun x ↦ pow_nonneg (sq_nonneg x) _
    · positivity
  · intro u
    let F (n : ℕ) (x : ℝ) : ℝ :=
      (((u * x) ^ 2) ^ (n + 1)) / ((2 * (n + 1)).factorial : ℝ)
    have hSum (x : ℝ) : HasSum (fun n ↦ F n x) (Real.cosh (u * x) - 1) := by
      have hs := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
        (u * x) ^ (2 * n) / ((2 * n).factorial : ℝ)) 1).2 (Real.hasSum_cosh (u * x))
      simpa [F, pow_mul] using hs
    have hfMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
      ((((continuous_const.mul continuous_id).pow 2).pow (n + 1)).div_const _).aestronglyMeasurable
    have hNorm (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ F n x := by
      apply Filter.Eventually.of_forall
      intro x
      exact le_of_eq (Real.norm_of_nonneg (by dsimp [F]; positivity))
    have hSummable : ∀ᵐ x ∂μ, Summable fun n ↦ F n x :=
      Filter.Eventually.of_forall fun x ↦ (hSum x).summable
    have hI : Integrable (fun x ↦ ∑' n, F n x) μ := by
      simp_rw [(hSum _).tsum_eq]
      exact (hCosh u).sub (integrable_const 1)
    have hTaylor := hasSum_integral_of_dominated_convergence F hfMeas hNorm hSummable hI
      (Filter.Eventually.of_forall hSum)
    rw [integral_sub (hCosh u) (integrable_const 1),
      show (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 by simp] at hTaylor
    have hcoeff (n : ℕ) : (∫ x, F n x ∂μ) = c n * (u ^ 2) ^ (n + 1) := by
      calc
        _ = ∫ x : ℝ, (u ^ 2) ^ (n + 1) *
            ((x ^ 2) ^ (n + 1) / ((2 * (n + 1)).factorial : ℝ)) ∂μ := by
          congr 1
          funext x
          dsimp [F]
          rw [mul_pow, mul_pow]
          ring
        _ = _ := by rw [integral_const_mul, integral_div]; simp [c, mul_comm]
    simpa only [hcoeff] using hTaylor

#print axioms HasPositiveEvenSeries
#print axioms series_one_le
#print axioms positive_series_interpolate
#print axioms xi_half_rational_barrier
#print axioms xi_three_rational_barrier
#print axioms eta_half_rational_barrier
#print axioms xi_endpoint_ratio
#print axioms KernelBounds
#print axioms stiffness
#print axioms stiffness_strict_of_pos
#print axioms stiffness_zero
#print axioms stiffness_strict_away_from_zero
#print axioms strain_second_derivative
#print axioms strain_unique_minimum
#print axioms series_even
#print axioms derivative_of_even_odd
#print axioms derivative_of_odd_even
#print axioms log_strain_unique_minimum
#print axioms log_strain_minimum_from_moment_derivatives

#print axioms cosh_integral_positive_even_series

end ATUF.SharpCurvature
