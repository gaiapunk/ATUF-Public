import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Ring

import ATUF_EntireSpectrum

open Filter Topology
open scoped BigOperators Classical

namespace ATUF.InfiniteMultiplicity

noncomputable def spectrumProduct (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' k, (1 + a k * z)

noncomputable def eraseCoefficient (a : ℕ → ℂ) (c : ℂ) (k : ℕ) : ℂ :=
  if a k = c then 0 else a k

theorem finite_fiber {a : ℕ → ℂ} (ha : Summable a) {c : ℂ} (hc : c ≠ 0) :
    {k | a k = c}.Finite := by
  have h : ∀ᶠ k in cofinite, a k ∈ ({c} : Set ℂ)ᶜ :=
    ha.tendsto_cofinite_zero.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hc))
  simpa using (eventually_cofinite.mp h)

theorem summable_norm_eraseCoefficient {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) (c : ℂ) :
    Summable fun k => ‖eraseCoefficient a c k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha
  by_cases h : a k = c
  · simp [eraseCoefficient, h]
  · simp [eraseCoefficient, h]

private theorem eraseCoefficient_ne (a : ℕ → ℂ) {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    eraseCoefficient a c k ≠ c := by
  by_cases h : a k = c
  · simpa [eraseCoefficient, h] using Ne.symm hc
  · simp [eraseCoefficient, h]

theorem spectrumProduct_factor {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    spectrumProduct a z =
      (1 + c * z) ^ (finite_fiber ha.of_norm hc).toFinset.card *
        spectrumProduct (eraseCoefficient a c) z := by
  let s := (finite_fiber ha.of_norm hc).toFinset
  let f : ℕ → ℂ := fun k => if k ∈ s then 1 + c * z else 1
  let g : ℕ → ℂ := fun k => 1 + eraseCoefficient a c k * z
  have hs (k : ℕ) : k ∈ s ↔ a k = c := Set.Finite.mem_toFinset _
  have hf : Multipliable f := by
    apply multipliable_of_finite_mulSupport
    refine s.finite_toSet.subset ?_
    intro k hk
    by_contra h
    have hn : k ∉ s := h
    exact hk (by simp [f, hn])
  have hg : Multipliable g :=
    Complex.multipliable_one_add_of_summable
      ((summable_norm_eraseCoefficient ha c).of_norm.mul_right z)
  change (∏' k, (1 + a k * z)) = (1 + c * z) ^ s.card * ∏' k, g k
  calc
    (∏' k, (1 + a k * z)) = ∏' k, (f k * g k) := by
      apply tprod_congr
      intro k
      by_cases h : k ∈ s
      · have he := (hs k).mp h
        simp [f, g, h, he, eraseCoefficient]
      · have he : a k ≠ c := fun he => h ((hs k).mpr he)
        simp [f, g, h, he, eraseCoefficient]
    _ = (∏' k, f k) * ∏' k, g k := hf.tprod_mul hg
    _ = (1 + c * z) ^ s.card * ∏' k, g k := by
      rw [tprod_eq_prod (s := s) (fun k hk => by simp [f, hk])]
      simp [f]

theorem spectrumProduct_erase_nonzero {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) {c : ℂ} (hc : c ≠ 0) :
    spectrumProduct (eraseCoefficient a c) (-c⁻¹) ≠ 0 := by
  have hs := (summable_norm_eraseCoefficient ha c).of_norm.mul_right (-c⁻¹)
  have hne (k : ℕ) : 1 + eraseCoefficient a c k * (-c⁻¹) ≠ 0 := by
    intro h
    apply eraseCoefficient_ne a hc k
    have hcancel : eraseCoefficient a c k * (-c⁻¹) = c * (-c⁻¹) := by
      apply add_left_cancel (a := (1 : ℂ))
      rw [h, mul_neg, mul_inv_cancel₀ hc, add_neg_cancel]
    exact mul_right_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hc)) hcancel
  unfold spectrumProduct
  rw [← Complex.cexp_tsum_eq_tprod hne (Complex.summable_log_one_add_of_summable hs)]
  exact Complex.exp_ne_zero _

theorem spectrumProduct_order {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) {c : ℂ} (hc : c ≠ 0)
    (hA : AnalyticAt ℂ (spectrumProduct a) (-c⁻¹))
    (hE : AnalyticAt ℂ (spectrumProduct (eraseCoefficient a c)) (-c⁻¹)) :
    hA.order = (finite_fiber ha.of_norm hc).toFinset.card := by
  let n := (finite_fiber ha.of_norm hc).toFinset.card
  rw [AnalyticAt.order_eq_nat_iff]
  refine ⟨fun z => c ^ n * spectrumProduct (eraseCoefficient a c) z, ?_, ?_, ?_⟩
  · exact analyticAt_const.mul hE
  · exact mul_ne_zero (pow_ne_zero _ hc) (spectrumProduct_erase_nonzero ha hc)
  · apply Filter.Eventually.of_forall
    intro z
    have hlin : 1 + c * z = c * (z - -c⁻¹) := by
      rw [mul_sub, mul_neg, mul_inv_cancel₀ hc]
      ring
    rw [spectrumProduct_factor ha hc, hlin, mul_pow, smul_eq_mul]
    change c ^ n * (z - -c⁻¹) ^ n * _ = (z - -c⁻¹) ^ n * (c ^ n * _)
    ring

theorem multiplicity_eq_of_response_eq {a b : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    {c : ℂ} (hc : c ≠ 0)
    (hA : AnalyticAt ℂ (spectrumProduct a) (-c⁻¹))
    (hEa : AnalyticAt ℂ (spectrumProduct (eraseCoefficient a c)) (-c⁻¹))
    (hEb : AnalyticAt ℂ (spectrumProduct (eraseCoefficient b c)) (-c⁻¹))
    (heq : spectrumProduct a = spectrumProduct b) :
    (finite_fiber ha.of_norm hc).toFinset.card =
      (finite_fiber hb.of_norm hc).toFinset.card := by
  have hB : AnalyticAt ℂ (spectrumProduct b) (-c⁻¹) := heq ▸ hA
  have horder : hA.order = hB.order :=
    (hA.order_congr (Filter.EventuallyEq.of_eq heq)).symm
  rw [spectrumProduct_order ha hc hA hEa, spectrumProduct_order hb hc hB hEb] at horder
  exact ENat.coe_inj.mp horder


/-- The local analyticity hypotheses follow from absolute summability. -/
theorem multiplicity_eq_of_entire_response_eq {a b : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    {c : ℂ} (hc : c ≠ 0) (heq : spectrumProduct a = spectrumProduct b) :
    (finite_fiber ha.of_norm hc).toFinset.card =
      (finite_fiber hb.of_norm hc).toFinset.card := by
  exact multiplicity_eq_of_response_eq ha hb hc
    ((EntireSpectrum.differentiable_response ha).analyticAt _)
    ((EntireSpectrum.differentiable_response (summable_norm_eraseCoefficient ha c)).analyticAt _)
    ((EntireSpectrum.differentiable_response (summable_norm_eraseCoefficient hb c)).analyticAt _)
    heq

/-- Exact agreement on a nonempty real open interval determines every nonzero
coefficient's multiplicity, for absolutely summable complex sequences. -/
theorem multiplicity_eq_of_real_interval {a b : ℕ → ℂ} {l r : ℝ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    {c : ℂ} (hc : c ≠ 0) (hlr : l < r)
    (h : ∀ x ∈ Set.Ioo l r, spectrumProduct a (x : ℂ) = spectrumProduct b (x : ℂ)) :
    (finite_fiber ha.of_norm hc).toFinset.card =
      (finite_fiber hb.of_norm hc).toFinset.card :=
  multiplicity_eq_of_entire_response_eq ha hb hc
    (EntireSpectrum.response_eq_of_real_interval ha hb hlr h)

#print axioms finite_fiber
#print axioms spectrumProduct_factor
#print axioms spectrumProduct_erase_nonzero
#print axioms spectrumProduct_order
#print axioms multiplicity_eq_of_response_eq
#print axioms multiplicity_eq_of_entire_response_eq
#print axioms multiplicity_eq_of_real_interval

end ATUF.InfiniteMultiplicity
