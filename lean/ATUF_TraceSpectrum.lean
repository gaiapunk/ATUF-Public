import ATUF_TraceReconstruction
import ATUF_RecoveryFromLog
import ATUF_CalibratedScale
import Mathlib.Data.Set.Card

namespace ATUF.TraceSpectrum

/-- Exact agreement of constant-scalar trace forces determines all nonzero
normalized coefficient multiplicities under a shared, nonzero calibration.
The scalar interval contains the normalized vacuum, and the calibration must
cover a nonempty positive interval of the log-response scale. -/
theorem multiplicity_eq_of_calibrated_trace
    {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hna : ∀ k, 0 ≤ a k) (hnb : ∀ k, 0 ≤ b k)
    {U V U₁ V₁ scale : ℝ → ℝ} {A l r tl tr : ℝ}
    (hA : A ≠ 0) (hl : 0 ≤ l) (hanchor : (1 : ℝ) ∈ Set.Ioo l r)
    (hscale : scale 1 = 0) (htl : 0 ≤ tl) (htr : tl < tr)
    (hcover : Set.Ioo tl tr ⊆ scale '' Set.Ioo l r)
    (hU : ∀ F ∈ Set.Ioo l r, HasDerivAt U (U₁ F) F)
    (hV : ∀ F ∈ Set.Ioo l r, HasDerivAt V (V₁ F) F)
    (hUa : ∀ F ∈ Set.Ioo l r, U F = A * ∑' k, Real.log (1 + a k * scale F))
    (hVb : ∀ F ∈ Set.Ioo l r, V F = A * ∑' k, Real.log (1 + b k * scale F))
    (htrace : ∀ F ∈ Set.Ioo l r, F * U₁ F - 2 * U F = F * V₁ F - 2 * V F)
    {c : ℂ} (hc : c ≠ 0) :
    ({k : ℕ | (a k : ℂ) = c} : Set ℕ).ncard = ({k : ℕ | (b k : ℂ) = c} : Set ℕ).ncard := by
  have hbase : U 1 = V 1 := by
    simp [hUa 1 hanchor, hVb 1 hanchor, hscale]
  have hpot := TraceReconstruction.potential_eqOn_of_traceForce_eq
    hl hanchor hU hV hbase htrace
  have hlog (t : ℝ) (ht : t ∈ Set.Ioo tl tr) :
      (∑' k, Real.log (1 + a k * t)) = ∑' k, Real.log (1 + b k * t) := by
    obtain ⟨F, hF, rfl⟩ := hcover ht
    exact mul_left_cancel₀ hA ((hUa F hF).symm.trans ((hpot hF).trans (hVb F hF)))
  simpa only [← Set.ncard_eq_toFinset_card] using
    RecoveryFromLog.logResponse_multiplicity_eq ha hb hna hnb htl htr hc hlog

#print axioms multiplicity_eq_of_calibrated_trace

/-- For the reciprocal response scale, interval coverage follows from the
nonzero calibration denominator and the interior vacuum anchor. -/
theorem multiplicity_eq_of_cosh_calibrated_trace
    {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hna : ∀ k, 0 ≤ a k) (hnb : ∀ k, 0 ≤ b k)
    {U V U₁ V₁ : ℝ → ℝ} {A d l r : ℝ}
    (hA : A ≠ 0) (hd : d ≠ 0) (hl : 0 ≤ l) (hanchor : (1 : ℝ) ∈ Set.Ioo l r)
    (hU : ∀ F ∈ Set.Ioo l r, HasDerivAt U (U₁ F) F)
    (hV : ∀ F ∈ Set.Ioo l r, HasDerivAt V (V₁ F) F)
    (hUa : ∀ F ∈ Set.Ioo l r,
      U F = A * ∑' k, Real.log (1 + a k * CalibratedScale.responseScale d F))
    (hVb : ∀ F ∈ Set.Ioo l r,
      V F = A * ∑' k, Real.log (1 + b k * CalibratedScale.responseScale d F))
    (htrace : ∀ F ∈ Set.Ioo l r, F * U₁ F - 2 * U F = F * V₁ F - 2 * V F)
    {c : ℂ} (hc : c ≠ 0) :
    ({k : ℕ | (a k : ℂ) = c} : Set ℕ).ncard = ({k : ℕ | (b k : ℂ) = c} : Set ℕ).ncard := by
  obtain ⟨R, hR, hcover⟩ := CalibratedScale.responseScale_covers_positive_interval hanchor hd
  exact multiplicity_eq_of_calibrated_trace ha hb hna hnb hA hl hanchor
    (by simp [CalibratedScale.responseScale]) le_rfl hR hcover hU hV hUa hVb htrace hc

#print axioms multiplicity_eq_of_cosh_calibrated_trace

end ATUF.TraceSpectrum
