import ATUF_SpectrumRecovery
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Card

namespace ATUF.FiniteSamples

open Polynomial SpectrumWeight

private theorem factor_degree_le (c : Weight) : (factor c).natDegree ≤ 1 := by
  unfold factor
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le_of_le (m := 0) (n := 1) (by simp) (by simp)
  · simp

theorem product_degree_le (weights : Multiset Weight) :
    (product weights).natDegree ≤ weights.card := by
  induction weights using Multiset.induction_on with
  | empty => simp [product]
  | cons c s ih =>
    simpa only [product, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, Nat.add_comm] using
      (natDegree_mul_le_of_le (factor_degree_le c) ih)

theorem product_eval_zero (weights : Multiset Weight) :
    (product weights).eval 0 = 1 := by
  rw [eval_product]
  simp

/-- If both spectra have at most N weights, N distinct nonzero response
samples determine the spectrum, using the shared normalization at zero. -/
theorem spectrum_eq_of_finite_samples (s t : Multiset Weight)
    (samples : Finset ℝ) (hzero : 0 ∉ samples)
    (hs : s.card ≤ samples.card) (ht : t.card ≤ samples.card)
    (heval : ∀ x ∈ samples, (product s).eval x = (product t).eval x) :
    s = t := by
  classical
  apply product_injective
  by_contra hne
  let p := product s - product t
  have hp : p ≠ 0 := sub_ne_zero.mpr hne
  have hdegree : p.natDegree ≤ samples.card :=
    (natDegree_sub_le _ _).trans (max_le ((product_degree_le s).trans hs)
      ((product_degree_le t).trans ht))
  have hroots : insert 0 samples ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    change (product s - product t).eval x = 0
    rw [eval_sub, sub_eq_zero]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [product_eval_zero, product_eval_zero]
    · exact heval x hx
  have hcard := (Finset.card_le_card hroots).trans
    ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hdegree))
  rw [Finset.card_insert_of_not_mem hzero] at hcard
  exact Nat.not_succ_le_self _ hcard

#print axioms product_degree_le
#print axioms product_eval_zero
#print axioms spectrum_eq_of_finite_samples

end ATUF.FiniteSamples
