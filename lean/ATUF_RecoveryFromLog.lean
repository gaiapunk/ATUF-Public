import ATUF_InfiniteSpectrum
import ATUF_InfiniteMultiplicity

namespace ATUF.RecoveryFromLog

private theorem norm_summable {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ k, 0 ≤ a k) : Summable fun k => ‖(a k : ℂ)‖ := by
  apply ha.congr
  intro k
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn k)]

/-- Exact agreement of the log response on a nonempty positive real interval
determines each nonzero normalized coefficient's multiplicity. -/
theorem logResponse_multiplicity_eq {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (hna : ∀ k, 0 ≤ a k) (hnb : ∀ k, 0 ≤ b k)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ t ∈ Set.Ioo l r,
      (∑' k, Real.log (1 + a k * t)) = ∑' k, Real.log (1 + b k * t)) :
    (InfiniteMultiplicity.finite_fiber (norm_summable ha hna).of_norm hc).toFinset.card =
      (InfiniteMultiplicity.finite_fiber (norm_summable hb hnb).of_norm hc).toFinset.card := by
  apply InfiniteMultiplicity.multiplicity_eq_of_real_interval
    (norm_summable ha hna) (norm_summable hb hnb) hc hlr
  intro t ht
  have hta : 0 ≤ t := hl.trans ht.1.le
  change InfiniteSpectrum.response (fun k => (a k : ℂ)) (t : ℂ) =
    InfiniteSpectrum.response (fun k => (b k : ℂ)) (t : ℂ)
  rw [← InfiniteSpectrum.exp_logResponse_eq_response ha hna hta,
    ← InfiniteSpectrum.exp_logResponse_eq_response hb hnb hta, h t ht]

#print axioms logResponse_multiplicity_eq

end ATUF.RecoveryFromLog
