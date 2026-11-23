import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace ATUF.InfiniteSpectrum

noncomputable def response (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' k, (1 + a k * z)

theorem response_multipliable {a : ℕ → ℂ} (ha : Summable a) (z : ℂ) :
    Multipliable (fun k => 1 + a k * z) :=
  Complex.multipliable_one_add_of_summable (ha.mul_right z)

theorem response_eq_zero_iff {a : ℕ → ℂ} (ha : Summable a) (z : ℂ) :
    response a z = 0 ↔ ∃ k, 1 + a k * z = 0 := by
  constructor
  · intro hz
    by_contra h
    have hne := not_exists.mp h
    have hlog := Complex.summable_log_one_add_of_summable (ha.mul_right z)
    have hexp := Complex.cexp_tsum_eq_tprod hne hlog
    change (∏' k, (1 + a k * z)) = 0 at hz
    exact Complex.exp_ne_zero _ (hexp.trans hz)
  · intro h
    exact tprod_of_exists_eq_zero h

private theorem range_subset_of_response_eq {a b : ℕ → ℂ}
    (ha : Summable a) (hb : Summable b) (hne : ∀ k, a k ≠ 0)
    (h : response a = response b) : Set.range a ⊆ Set.range b := by
  rintro _ ⟨k, rfl⟩
  let z : ℂ := -(a k)⁻¹
  have hz : z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hne k))
  have hfactor : 1 + a k * z = 0 := by
    dsimp [z]
    rw [mul_neg, mul_inv_cancel₀ (hne k), add_neg_cancel]
  have hzero := (response_eq_zero_iff ha z).2 ⟨k, hfactor⟩
  rw [h] at hzero
  obtain ⟨j, hj⟩ := (response_eq_zero_iff hb z).1 hzero
  exact ⟨j, mul_right_cancel₀ hz (add_left_cancel (hj.trans hfactor.symm))⟩

/-- The entire pointwise response determines the set of nonzero coefficients.
This statement assumes agreement at every complex argument and does not count
multiplicities or extend agreement from a real interval. -/
theorem range_eq_of_response_eq {a b : ℕ → ℂ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ k, a k ≠ 0) (hb0 : ∀ k, b k ≠ 0)
    (h : response a = response b) : Set.range a = Set.range b :=
  Set.Subset.antisymm (range_subset_of_response_eq ha hb ha0 h)
    (range_subset_of_response_eq hb ha hb0 h.symm)

/-- On the positive real branch the real log response exponentiates to
the complex product evaluated on the real axis. -/
theorem exp_logResponse_eq_response {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ k, 0 ≤ a k) {t : ℝ} (ht : 0 ≤ t) :
    (↑(Real.exp (∑' k, Real.log (1 + a k * t))) : ℂ) =
      response (fun k => (a k : ℂ)) (t : ℂ) := by
  have hpos (k : ℕ) : 0 < 1 + a k * t :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (hn k) ht))
  have hlogs := Real.summable_log_one_add_of_summable (ha.mul_right t)
  have hp := Real.hasProd_of_hasSum_log hpos hlogs.hasSum
  have hc : HasProd (fun k => ((1 + a k * t : ℝ) : ℂ))
      ((Real.exp (∑' k, Real.log (1 + a k * t)) : ℝ) : ℂ) :=
    hp.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  simpa only [response, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one] using hc.tprod_eq.symm

#print axioms response_multipliable
#print axioms response_eq_zero_iff
#print axioms range_eq_of_response_eq
#print axioms exp_logResponse_eq_response

end ATUF.InfiniteSpectrum
