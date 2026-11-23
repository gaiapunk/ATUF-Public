import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ATUF.Cutoff

/-- Logarithm of a finite product of positive reciprocal spectral factors. -/
def potential {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :=
  ∑ i, Real.log (1 + a i * Real.sinh s ^ 2)

theorem factor_growth (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Real.log (1 + a * Real.sinh s ^ 2) ≤ Real.log (1+a) + 2*s := by
  have hse : Real.sinh s ≤ Real.exp s := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-s), Real.exp_pos s]
  have hsq : Real.sinh s ^ 2 ≤ Real.exp s ^ 2 :=
    pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hs) hse 2
  have hone : 1 ≤ Real.exp s := Real.one_le_exp hs
  have he : 1 ≤ Real.exp s ^ 2 := by nlinarith
  have hb : 1 + a * Real.sinh s ^ 2 ≤ (1+a) * Real.exp s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  have h := Real.log_le_log (by positivity) hb
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h

theorem finite_growth {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℝ) (hs : 0 ≤ s) :
    potential a s ≤ (∑ i, Real.log (1+a i)) + (n:ℝ)*(2*s) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => factor_growth (a i) s (ha i) hs)
  simpa [potential, Finset.sum_add_distrib] using h

/-- A uniform curvature floor would force at least quadratic growth. -/
theorem quadratic_lower (f : ℝ → ℝ) (m : ℝ) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hm : ∀ x, m ≤ deriv (deriv f) x)
    (s : ℝ) (hs : 0 < s) :
    f 0 + deriv f 0*s + m/2*s^2 ≤ f s := by
  let g := fun x : ℝ => f x - m/2*x^2
  have dg (x : ℝ) : HasDerivAt g (deriv f x - m*x) x := by
    convert (hf x).hasDerivAt.sub (((hasDerivAt_id x).pow 2).const_mul (m/2)) using 1
    simp; ring
  have mg : Monotone (deriv g) := by
    intro x y h
    rw [(dg x).deriv, (dg y).deriv]
    linarith [mul_sub_le_image_sub_of_le_deriv hd hm h]
  have cv := Monotone.convexOn_univ_of_deriv (fun x => (dg x).differentiableAt) mg
  have h := cv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ s) hs (dg 0)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hs)] at h
  dsimp [g] at h
  nlinarith

theorem finite_no_uniform_stiffness {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hf : Differentiable ℝ (potential a)) (hd : Differentiable ℝ (deriv (potential a)))
    (m : ℝ) (hm : 0 < m) : ¬ ∀ x, m ≤ deriv (deriv (potential a)) x := by
  intro lower
  let C := ∑ i, Real.log (1+a i)
  let b := 2*(n:ℝ) - deriv (potential a) 0
  let s := 1 + 2*(|C|+|b|+1)/m
  have hp : 0 < 2*(|C|+|b|+1)/m := by positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have he : m*s = m + 2*(|C|+|b|+1) := by dsimp [s]; field_simp
  have upper := finite_growth a ha s (by linarith)
  have low := quadratic_lower _ m hf hd lower s (by linarith)
  have hzero : potential a 0 = 0 := by simp [potential]
  rw [hzero] at low
  change potential a s ≤ C + (n:ℝ)*(2*s) at upper
  have h1 : |C| ≤ |C| * s := by nlinarith [mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hs)]
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self b) (show 0 ≤ s by linarith)
  have h3 := congrArg (fun t : ℝ => t*s) he
  dsimp only at h3
  have h4 : 0 ≤ m*s := mul_nonneg hm.le (by linarith)
  have hsmall : m/2*s^2 ≤ C+b*s := by
    calc
      m/2*s^2 ≤ potential a s - deriv (potential a) 0*s := by
        apply le_sub_iff_add_le.mpr
        simpa only [zero_add, add_comm] using low
      _ ≤ (C + (n:ℝ)*(2*s)) - deriv (potential a) 0*s := sub_le_sub_right upper _
      _ = C+b*s := by dsimp only [b]; ring
  have hbound : m/2*s^2 ≤ |C| * s + |b| * s :=
    hsmall.trans (add_le_add ((le_abs_self C).trans h1) h2)
  have hexact : m/2*s^2 = m*s/2 + |C| * s + |b| * s + s := by
    linear_combination h3 / 2
  rw [hexact] at hbound
  have pos : 0 < m*s/2+s := add_pos_of_nonneg_of_pos (div_nonneg h4 (by norm_num)) (lt_of_lt_of_le zero_lt_one hs)
  have bad := lt_add_of_pos_right (|C| * s + |b| * s) pos
  have eqn : |C| * s + |b| * s + (m*s/2+s) = m*s/2 + |C| * s + |b| * s + s := by ring
  rw [eqn] at bad
  exact (not_lt_of_ge hbound) bad

/-- Every finite cutoff with nonnegative coefficients fails every positive global floor. -/
theorem cutoff_fails_every_floor {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (m : ℝ) (hm : 0 < m) : ∃ s, deriv (deriv (potential a)) s < m := by
  have smooth : ContDiff ℝ (1+1) (potential a) := by
    unfold potential
    apply ContDiff.sum
    intro i _
    apply (contDiff_const.add (contDiff_const.mul (Real.contDiff_sinh.pow 2))).log
    intro x
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ha i) (sq_nonneg _)))
  have h := contDiff_succ_iff_deriv.mp smooth
  have hn := finite_no_uniform_stiffness a ha h.1 (h.2.2.differentiable (by norm_num)) m hm
  push_neg at hn
  exact hn

end ATUF.Cutoff
#print axioms ATUF.Cutoff.factor_growth
#print axioms ATUF.Cutoff.finite_growth
#print axioms ATUF.Cutoff.quadratic_lower
#print axioms ATUF.Cutoff.finite_no_uniform_stiffness

#print axioms ATUF.Cutoff.cutoff_fails_every_floor
