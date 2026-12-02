import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalized torus averages and the real sine modes used by the periodic covariance example. -/

namespace ATUF.PC714

open scoped Interval

noncomputable def torusPeriod : ℝ := 2 * Real.pi

theorem torusPeriod_pos : 0 < torusPeriod := Real.two_pi_pos

theorem torusPeriod_ne_zero : torusPeriod ≠ 0 := ne_of_gt torusPeriod_pos

/-- Normalized spatial average for a field that depends only on the `x` and `z` coordinates. -/
noncomputable def torusAverage (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0)..torusPeriod, ∫ z in (0)..torusPeriod, f x z) / torusPeriod ^ 2

/-- Integrating the independent `y` coordinate contributes one factor of the period. -/
theorem torusAverage_eq_three_dimensional (f : ℝ → ℝ → ℝ) :
    torusAverage f =
      (∫ x in (0)..torusPeriod, ∫ z in (0)..torusPeriod, ∫ _y in (0)..torusPeriod,
        f x z) / torusPeriod ^ 3 := by
  simp only [torusAverage, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  field_simp [torusPeriod_ne_zero]
  ring

theorem torusAverage_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    torusAverage (fun x z => f x z + g x z) = torusAverage f + torusAverage g := by
  have inner (x : ℝ) : (∫ z in (0)..torusPeriod, f x z + g x z) =
      (∫ z in (0)..torusPeriod, f x z) + (∫ z in (0)..torusPeriod, g x z) :=
    intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hf.uncurry_left x).intervalIntegrable _ _)
      ((hg.uncurry_left x).intervalIntegrable _ _)
  have outer_f := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 torusPeriod
  have outer_g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hg 0 torusPeriod
  simp_rw [torusAverage, inner]
  rw [intervalIntegral.integral_add (μ := MeasureTheory.volume) (outer_f.intervalIntegrable _ _)
    (outer_g.intervalIntegrable _ _), add_div]

theorem torusAverage_const_mul (a : ℝ) (f : ℝ → ℝ → ℝ) :
    torusAverage (fun x z => a * f x z) = a * torusAverage f := by
  simp only [torusAverage, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem torusAverage_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    torusAverage (fun x z => f x z - g x z) = torusAverage f - torusAverage g := by
  have hneg : Continuous (Function.uncurry (fun x z => (-1 : ℝ) * g x z)) :=
    continuous_const.mul hg
  simpa only [neg_one_mul, ← sub_eq_add_neg] using
    (torusAverage_add hf hneg).trans (congrArg (torusAverage f + ·)
      (torusAverage_const_mul (-1) g))

@[simp] theorem torusAverage_zero : torusAverage (fun _ _ => 0) = 0 := by
  simp [torusAverage]

/-- Spatial correlation, with the first field evaluated at the base point. -/
noncomputable def correlation (f g : ℝ → ℝ → ℝ) (hx hz : ℝ) : ℝ :=
  torusAverage (fun x z => f x z * g (x + hx) (z + hz))

private theorem continuous_correlation_integrand {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hx hz : ℝ) : Continuous (Function.uncurry (fun x z => f x z * g (x + hx) (z + hz))) := by
  change Continuous (fun p : ℝ × ℝ => Function.uncurry f p *
    Function.uncurry g (p.1 + hx, p.2 + hz))
  exact hf.mul (hg.comp ((continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const)))

theorem correlation_add_left {f g p : ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2))
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hp : Continuous (fun q : ℝ × ℝ => p q.1 q.2)) (hx hz : ℝ) :
    correlation (fun x z => f x z + g x z) p hx hz = correlation f p hx hz + correlation g p hx hz := by
  simp only [correlation, add_mul]
  exact torusAverage_add (continuous_correlation_integrand hf hp hx hz)
    (continuous_correlation_integrand hg hp hx hz)

theorem correlation_add_right {f g p : ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2))
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hp : Continuous (fun q : ℝ × ℝ => p q.1 q.2)) (hx hz : ℝ) :
    correlation f (fun x z => g x z + p x z) hx hz = correlation f g hx hz + correlation f p hx hz := by
  simp only [correlation, mul_add]
  exact torusAverage_add (continuous_correlation_integrand hf hg hx hz)
    (continuous_correlation_integrand hf hp hx hz)

theorem correlation_const_mul_left (a : ℝ) (f g : ℝ → ℝ → ℝ) (hx hz : ℝ) :
    correlation (fun x z => a * f x z) g hx hz = a * correlation f g hx hz := by
  simp only [correlation, mul_assoc, torusAverage_const_mul]

theorem correlation_const_mul_right (a : ℝ) (f g : ℝ → ℝ → ℝ) (hx hz : ℝ) :
    correlation f (fun x z => a * g x z) hx hz = a * correlation f g hx hz := by
  have h (x z : ℝ) : f x z * (a * g (x + hx) (z + hz)) =
      a * (f x z * g (x + hx) (z + hz)) := mul_left_comm _ _ _
  simp_rw [correlation, h, torusAverage_const_mul]

@[simp] theorem correlation_zero_left (f : ℝ → ℝ → ℝ) (hx hz : ℝ) :
    correlation (fun _ _ => 0) f hx hz = 0 := by
  simp [correlation]

@[simp] theorem correlation_zero_right (f : ℝ → ℝ → ℝ) (hx hz : ℝ) :
    correlation f (fun _ _ => 0) hx hz = 0 := by
  simp [correlation]

noncomputable def sineMode (kx kz : ℤ) (x z : ℝ) : ℝ :=
  Real.sin ((kx : ℝ) * x + (kz : ℝ) * z)

@[fun_prop] theorem continuous_sineMode (kx kz : ℤ) :
    Continuous (Function.uncurry (sineMode kx kz)) :=
  Real.continuous_sin.comp ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))

private theorem integral_cos_int (k : ℤ) (c : ℝ) :
    (∫ x in (0)..torusPeriod, Real.cos ((k : ℝ) * x + c)) =
      if k = 0 then torusPeriod * Real.cos c else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd (x : ℝ) : HasDerivAt (fun u : ℝ => Real.sin ((k : ℝ) * u + c) / (k : ℝ))
        (Real.cos ((k : ℝ) * x + c)) x := by
      have ha : HasDerivAt (fun u : ℝ => (k : ℝ) * u + c) (k : ℝ) x := by
        simpa only [mul_one] using ((hasDerivAt_id x).const_mul (k : ℝ)).add_const c
      simpa only [mul_div_cancel_right₀ _ hkr, Function.comp_apply] using
        ((Real.hasDerivAt_sin _).comp x ha).div_const (k : ℝ)
    have hint : Continuous (fun x : ℝ => Real.cos ((k : ℝ) * x + c)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hint.intervalIntegrable _ _)]
    have hperiod : Real.sin ((k : ℝ) * torusPeriod + c) = Real.sin c := by
      rw [add_comm, torusPeriod, Real.sin_add_int_mul_two_pi]
    simp [hk, hperiod]

private theorem torusAverage_cos_mode (kx kz : ℤ) (c : ℝ) :
    torusAverage (fun x z => Real.cos ((kx : ℝ) * x + (kz : ℝ) * z + c)) =
      if kx = 0 ∧ kz = 0 then Real.cos c else 0 := by
  have inner (x : ℝ) :
      (∫ z in (0)..torusPeriod, Real.cos ((kx : ℝ) * x + (kz : ℝ) * z + c)) =
        if kz = 0 then torusPeriod * Real.cos ((kx : ℝ) * x + c) else 0 := by
    have hphase (z : ℝ) : (kx : ℝ) * x + (kz : ℝ) * z + c =
        (kz : ℝ) * z + ((kx : ℝ) * x + c) := by ring
    simp_rw [hphase]
    exact integral_cos_int kz _
  unfold torusAverage
  simp_rw [inner]
  by_cases hz : kz = 0
  · have hfrequency : (kx = 0 ∧ kz = 0) ↔ kx = 0 :=
      ⟨And.left, fun hx => ⟨hx, hz⟩⟩
    simp only [if_pos hz, hfrequency, intervalIntegral.integral_const_mul, integral_cos_int]
    by_cases hx : kx = 0
    · simp only [if_pos hx]
      field_simp [torusPeriod_ne_zero]
      ring
    · simp [hx]
  · simp [hz]

@[simp] theorem torusAverage_sineMode (kx kz : ℤ) : torusAverage (sineMode kx kz) = 0 := by
  have h : sineMode kx kz =
      fun x z => Real.cos ((kx : ℝ) * x + (kz : ℝ) * z + (-Real.pi / 2)) := by
    funext x z
    simp only [sineMode, neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  rw [h, torusAverage_cos_mode]
  by_cases hzero : kx = 0 ∧ kz = 0 <;> simp [hzero, neg_div, Real.cos_pi_div_two]

/-- The phase is from the shifted mode. The sum-frequency condition rules out opposite modes. -/
theorem correlation_sineMode {kx kz lx lz : ℤ} (hx hz : ℝ)
    (hsum : kx + lx ≠ 0 ∨ kz + lz ≠ 0) :
    correlation (sineMode kx kz) (sineMode lx lz) hx hz =
      if kx = lx ∧ kz = lz then (1 / 2 : ℝ) * Real.cos ((lx : ℝ) * hx + (lz : ℝ) * hz)
      else 0 := by
  let phase := (lx : ℝ) * hx + (lz : ℝ) * hz
  let difference (x z : ℝ) :=
    Real.cos (((kx - lx : ℤ) : ℝ) * x + ((kz - lz : ℤ) : ℝ) * z + (-phase))
  let total (x z : ℝ) := Real.cos (((kx + lx : ℤ) : ℝ) * x + ((kz + lz : ℤ) : ℝ) * z + phase)
  have product (x z : ℝ) : sineMode kx kz x z * sineMode lx lz (x + hx) (z + hz) =
      (1 / 2 : ℝ) * (difference x z - total x z) := by
    have hdiff : ((kx : ℝ) * x + (kz : ℝ) * z) - ((lx : ℝ) * (x + hx) + (lz : ℝ) * (z + hz)) =
        ((kx - lx : ℤ) : ℝ) * x + ((kz - lz : ℤ) : ℝ) * z + (-phase) := by
      dsimp [phase]
      simp only [Int.cast_sub]
      ring
    have htotal : ((kx : ℝ) * x + (kz : ℝ) * z) + ((lx : ℝ) * (x + hx) + (lz : ℝ) * (z + hz)) =
        ((kx + lx : ℤ) : ℝ) * x + ((kz + lz : ℤ) : ℝ) * z + phase := by
      dsimp [phase]
      simp only [Int.cast_add]
      ring
    have h := Real.two_mul_sin_mul_sin ((kx : ℝ) * x + (kz : ℝ) * z)
      ((lx : ℝ) * (x + hx) + (lz : ℝ) * (z + hz))
    rw [hdiff, htotal] at h
    simp only [sineMode, difference, total]
    rw [← h]
    ring
  have hdiff : Continuous (Function.uncurry difference) := by
    dsimp [Function.uncurry, difference]
    fun_prop
  have htotal : Continuous (Function.uncurry total) := by
    dsimp [Function.uncurry, total]
    fun_prop
  unfold correlation
  simp_rw [product]
  rw [torusAverage_const_mul, torusAverage_sub hdiff htotal]
  simp only [difference, total, torusAverage_cos_mode, sub_eq_zero, Real.cos_neg]
  have hnonzero : ¬ (kx + lx = 0 ∧ kz + lz = 0) := by
    rintro ⟨h₁, h₂⟩
    exact hsum.elim (fun h => h h₁) (fun h => h h₂)
  rw [if_neg hnonzero]
  by_cases hsame : kx = lx ∧ kz = lz
  · simp [hsame, phase]
  · simp [hsame]

end ATUF.PC714
