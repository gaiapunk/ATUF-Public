import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information geometry of a finite reciprocal spectrum

The two independent Bernoulli occupations have difference masses
`a`, `1 - 2 * a`, and `a` on `-1`, `0`, and `1`, where `a = p * (1 - p)`.
The formalization uses this explicit three-point law and ordinary real calculus.
-/
namespace ATUF.InformationGeometry

open Finset

noncomputable def occupancy (c : ℝ) : ℝ := c / (1 + c)
noncomputable def weight (p : ℝ) : ℝ := p * (1 - p)

noncomputable def independentMGF (p u : ℝ) : ℝ :=
  (1 - p + p * Real.exp u) * (1 - p + p * Real.exp (-u))

noncomputable def partition (p u : ℝ) : ℝ :=
  1 - 2 * weight p + weight p * Real.exp u + weight p * Real.exp (-u)

noncomputable def firstMoment (p u : ℝ) : ℝ :=
  weight p * Real.exp u - weight p * Real.exp (-u)

noncomputable def secondMoment (p u : ℝ) : ℝ :=
  weight p * Real.exp u + weight p * Real.exp (-u)

/-- Variance after normalizing the three Boltzmann weights. -/
noncomputable def fisher (p u : ℝ) : ℝ :=
  secondMoment p u / partition p u - (firstMoment p u / partition p u)^2

theorem difference_mass_zero (p : ℝ) :
    p^2 + (1 - p)^2 = 1 - 2 * weight p := by
  unfold weight
  ring

theorem occupancy_bounds (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ occupancy c ∧ occupancy c < 1 := by
  have hden : 0 < 1 + c := by linarith
  exact ⟨div_nonneg hc hden.le, (div_lt_one hden).2 (by linarith)⟩

theorem normalized_weight (c : ℝ) (hc : 0 ≤ c) :
    weight (occupancy c) = c / (1 + c)^2 := by
  have hden : 1 + c ≠ 0 := by linarith
  have hcomplement : 1 - c / (1 + c) = 1 / (1 + c) := by
    field_simp [hden]
  unfold occupancy weight
  rw [hcomplement, div_mul_div_comm, mul_one, pow_two]

theorem independentMGF_eq_partition (p u : ℝ) :
    independentMGF p u = partition p u := by
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold independentMGF partition weight
  calc
    _ = 1 - 2 * (p * (1 - p)) + p * (1 - p) * Real.exp u +
        p * (1 - p) * Real.exp (-u) + p^2 * (Real.exp u * Real.exp (-u) - 1) := by ring
    _ = _ := by rw [hexp, sub_self, mul_zero, add_zero]

theorem reciprocal_eq_partition (c u : ℝ) (hc : 0 ≤ c) :
    ((1 + c * Real.exp u) * (1 + c * Real.exp (-u))) / (1 + c)^2 =
      partition (occupancy c) u := by
  have hden : 1 + c ≠ 0 := by linarith
  rw [← independentMGF_eq_partition]
  unfold independentMGF occupancy
  field_simp [hden]
  ring

theorem partition_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : ℝ) :
    0 < partition p u := by
  have ha : 0 ≤ weight p := mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
  have hbase : 0 < 1 - 2 * weight p := by
    unfold weight
    nlinarith [sq_nonneg (2 * p - 1)]
  unfold partition
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hbase (mul_nonneg ha (Real.exp_pos u).le))
    (mul_nonneg ha (Real.exp_pos (-u)).le)

/-- Variance equals the expected square of the centered score for a normalized
law on -1, 0, and 1. -/
theorem three_point_score (minus zero plus : ℝ) (hnorm : minus + zero + plus = 1) :
    let mean := plus - minus
    minus * (-1 - mean)^2 + zero * (0 - mean)^2 + plus * (1 - mean)^2 =
      (plus + minus) - mean^2 := by
  dsimp only
  have hz : zero = 1 - minus - plus := by linarith
  rw [hz]
  ring

private theorem hasDerivAt_exp_neg' (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
  simpa only [Function.comp_def, id, mul_neg, mul_one] using
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg

theorem hasDerivAt_partition (p u : ℝ) :
    HasDerivAt (partition p) (firstMoment p u) u := by
  have ha := (Real.hasDerivAt_exp u).const_mul (weight p)
  have hb := (hasDerivAt_exp_neg' u).const_mul (weight p)
  simpa only [partition, firstMoment, zero_add, mul_neg, sub_eq_add_neg] using
    ((hasDerivAt_const u (1 - 2 * weight p)).add ha).add hb

theorem hasDerivAt_firstMoment (p u : ℝ) :
    HasDerivAt (firstMoment p) (secondMoment p u) u := by
  have ha := (Real.hasDerivAt_exp u).const_mul (weight p)
  have hb := (hasDerivAt_exp_neg' u).const_mul (weight p)
  simpa only [firstMoment, secondMoment, mul_neg, sub_neg_eq_add] using ha.sub hb

theorem hasDerivAt_log_partition {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : ℝ) :
    HasDerivAt (fun t => Real.log (partition p t))
      (firstMoment p u / partition p u) u :=
  (hasDerivAt_partition p u).log (partition_pos hp₀ hp₁ u).ne'

theorem hasDerivAt_log_partition_score {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : ℝ) :
    HasDerivAt (fun t => firstMoment p t / partition p t) (fisher p u) u := by
  have hden := (partition_pos hp₀ hp₁ u).ne'
  convert (hasDerivAt_firstMoment p u).div (hasDerivAt_partition p u) hden using 1
  unfold fisher
  field_simp [hden]
  ring

theorem fisher_zero (p : ℝ) : fisher p 0 = 2 * weight p := by
  have hz : partition p 0 = 1 := by
    simp only [partition, neg_zero, Real.exp_zero, mul_one]
    ring
  simp only [fisher, firstMoment, secondMoment, hz, neg_zero, Real.exp_zero,
    mul_one, div_one, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
  ring

theorem finite_log_partition_second {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp₀ : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∀ i ∈ s, p i ≤ 1) (u : ℝ) :
    deriv (deriv (fun t => ∑ i ∈ s, Real.log (partition (p i) t))) u =
      ∑ i ∈ s, fisher (p i) u := by
  have hfirst : deriv (fun t => ∑ i ∈ s, Real.log (partition (p i) t)) =
      (fun t => ∑ i ∈ s, firstMoment (p i) t / partition (p i) t) := by
    funext v
    have h : HasDerivAt (fun t => ∑ i ∈ s, Real.log (partition (p i) t))
        (∑ i ∈ s, firstMoment (p i) v / partition (p i) v) v :=
      HasDerivAt.sum (fun i hi => hasDerivAt_log_partition (hp₀ i hi) (hp₁ i hi) v)
    exact h.deriv
  rw [hfirst]
  have h : HasDerivAt (fun t => ∑ i ∈ s, firstMoment (p i) t / partition (p i) t)
      (∑ i ∈ s, fisher (p i) u) u :=
    HasDerivAt.sum (fun i hi => hasDerivAt_log_partition_score (hp₀ i hi) (hp₁ i hi) u)
  exact h.deriv

theorem finite_log_partition_equilibrium {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp₀ : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∀ i ∈ s, p i ≤ 1) :
    deriv (deriv (fun t => ∑ i ∈ s, Real.log (partition (p i) t))) 0 =
      2 * ∑ i ∈ s, weight (p i) := by
  rw [finite_log_partition_second s p hp₀ hp₁]
  simp_rw [fisher_zero, Finset.mul_sum]

/-- A single common scalar parameter pulls back to a singular two-dimensional form. -/
theorem pullback_det_zero (information du dv : ℝ) :
    (information * du^2) * (information * dv^2) - (information * du * dv)^2 = 0 := by ring

#print axioms difference_mass_zero
#print axioms occupancy_bounds
#print axioms normalized_weight
#print axioms independentMGF_eq_partition
#print axioms reciprocal_eq_partition
#print axioms partition_pos
#print axioms three_point_score
#print axioms hasDerivAt_partition
#print axioms hasDerivAt_firstMoment
#print axioms hasDerivAt_log_partition
#print axioms hasDerivAt_log_partition_score
#print axioms fisher_zero
#print axioms finite_log_partition_second
#print axioms finite_log_partition_equilibrium
#print axioms pullback_det_zero

end ATUF.InformationGeometry
