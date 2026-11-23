import ATUF_CalibratedScale
import ATUF_RecoveryFromLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

namespace ATUF.FisherRecovery

private theorem deriv_zero_of_even {U : ℝ → ℝ} (hU : ∀ u, U (-u) = U u) :
    deriv U 0 = 0 := by
  by_cases h : DifferentiableAt ℝ U 0
  · have hd : HasDerivAt U (deriv U 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using h.hasDerivAt
    have hneg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) 0 := (hasDerivAt_id 0).neg
    have hc := hd.comp 0 hneg
    have hfun : (fun u : ℝ => U (-u)) = U := funext hU
    have he : HasDerivAt U (-(deriv U 0)) 0 := by
      simpa only [Function.comp_def, hfun, mul_neg, mul_one] using hc
    linarith only [he.deriv]
  · exact deriv_zero_of_not_differentiableAt h

/-- Twice differentiable potentials with equal Hessian and common value and
slope at equilibrium are equal throughout the chosen open interval. -/
theorem logPartition_eqOn_of_fisher_eq {U V : ℝ → ℝ} {l r : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Ioo l r)
    (hU : DifferentiableOn ℝ U (Set.Ioo l r))
    (hV : DifferentiableOn ℝ V (Set.Ioo l r))
    (hU₂ : DifferentiableOn ℝ (deriv U) (Set.Ioo l r))
    (hV₂ : DifferentiableOn ℝ (deriv V) (Set.Ioo l r))
    (hbase : U 0 = V 0) (hslope : deriv U 0 = deriv V 0)
    (hfisher : Set.EqOn (deriv (deriv U)) (deriv (deriv V)) (Set.Ioo l r)) :
    Set.EqOn U V (Set.Ioo l r) := by
  have hc := (convex_Ioo l r).isPreconnected
  have h₁ := isOpen_Ioo.eqOn_of_deriv_eq hc hU₂ hV₂ hfisher h0 hslope
  exact isOpen_Ioo.eqOn_of_deriv_eq hc hU hV h₁ h0 hbase

noncomputable def logPartition (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' k, Real.log (1 + a k * (2 * (Real.cosh u - 1)))

/-- Exact equality of the Fisher metric in the common log scale coordinate
recovers each nonzero weight multiplicity. Differentiability of the two
log partitions and their first derivatives is supplied on the interval. -/
theorem multiplicity_eq_of_fisher_eq {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hna : ∀ k, 0 ≤ a k) (hnb : ∀ k, 0 ≤ b k) {l r : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Ioo l r)
    (hU : DifferentiableOn ℝ (logPartition a) (Set.Ioo l r))
    (hV : DifferentiableOn ℝ (logPartition b) (Set.Ioo l r))
    (hU₂ : DifferentiableOn ℝ (deriv (logPartition a)) (Set.Ioo l r))
    (hV₂ : DifferentiableOn ℝ (deriv (logPartition b)) (Set.Ioo l r))
    (hfisher : Set.EqOn (deriv (deriv (logPartition a))) (deriv (deriv (logPartition b)))
      (Set.Ioo l r)) {c : ℂ} (hc : c ≠ 0) :
    ({k : ℕ | (a k : ℂ) = c} : Set ℕ).ncard = ({k : ℕ | (b k : ℂ) = c} : Set ℕ).ncard := by
  have hs (w : ℕ → ℝ) : deriv (logPartition w) 0 = 0 := by
    apply deriv_zero_of_even
    intro u
    simp [logPartition, Real.cosh_neg]
  have hlog := logPartition_eqOn_of_fisher_eq h0 hU hV hU₂ hV₂
    (by simp [logPartition]) ((hs a).trans (hs b).symm) hfisher
  have hF₀ : (1 : ℝ) ∈ Set.Ioo (l+1) (r+1) :=
    ⟨by linarith [h0.1], by linarith [h0.2]⟩
  obtain ⟨R, hR, hcover⟩ := CalibratedScale.responseScale_covers_positive_interval hF₀ one_ne_zero
  have ht (t : ℝ) (ht' : t ∈ Set.Ioo 0 R) :
      (∑' k, Real.log (1 + a k * t)) = ∑' k, Real.log (1 + b k * t) := by
    obtain ⟨F, hF, hval⟩ := hcover ht'
    have hu : F - 1 ∈ Set.Ioo l r := ⟨by linarith [hF.1], by linarith [hF.2]⟩
    have eq := hlog hu
    simp only [CalibratedScale.responseScale, div_one] at hval
    simpa only [logPartition, hval] using eq
  simpa only [← Set.ncard_eq_toFinset_card] using
    RecoveryFromLog.logResponse_multiplicity_eq ha hb hna hnb le_rfl hR hc ht

#print axioms logPartition_eqOn_of_fisher_eq
#print axioms multiplicity_eq_of_fisher_eq

end ATUF.FisherRecovery
