import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace ATUF.PassiveSpectrum

/-- Every arbitrarily long finite prefix of a nonnegative energy sequence
makes the scaled sum of its unit-weight resolvents arbitrarily large. -/
theorem scaled_resolvent_unbounded (energy : ℕ → ℝ) (hn : ∀ k, 0 ≤ energy k)
    (hs : ∀ z > 0, Summable (fun k => (z + energy k)⁻¹)) (M : ℝ) :
    ∃ z > 0, M < z * (∑' k, (z + energy k)⁻¹) := by
  obtain ⟨n, hnM⟩ := exists_nat_gt (2 * M)
  let z : ℝ := 1 + ∑ k ∈ Finset.range n, energy k
  have hz : 0 < z := by
    unfold z
    have := Finset.sum_nonneg (s := Finset.range n) (fun k _ => hn k)
    linarith
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (1 / 2 : ℝ) ≤ z / (z + energy k) := by
    have hle : energy k ≤ ∑ i ∈ Finset.range n, energy i :=
      Finset.single_le_sum (fun i _ => hn i) hk
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hz (hn k))).mpr
    unfold z
    linarith
  have hfinite : (n : ℝ)/2 ≤ ∑ k ∈ Finset.range n, z / (z + energy k) := by
    calc
      _ = ∑ k ∈ Finset.range n, (1/2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hsr : Summable fun k => z / (z + energy k) := by
    simpa only [div_eq_mul_inv] using (hs z hz).mul_left z
  have hle := hsr.sum_le_tsum (Finset.range n)
    (fun k _ => div_nonneg hz.le (add_nonneg hz.le (hn k)))
  refine ⟨z, hz, ?_⟩
  have hM : M < (n : ℝ)/2 := by linarith
  have h := hM.trans_le (hfinite.trans hle)
  simpa only [div_eq_mul_inv, tsum_mul_left] using h

/-- In the same affine spectral variable, a probe whose scaled resolvent is
bounded by its total positive spectral mass cannot reproduce the response
of an infinite set of modes of unit weight. The mass bound is a supplied
property of the probe, as for a single Hilbert-space resolvent vector. -/
theorem no_finite_mass_resolvent_match (energy : ℕ → ℝ) (hn : ∀ k, 0 ≤ energy k)
    (hs : ∀ z > 0, Summable (fun k => (z + energy k)⁻¹))
    (probe : ℝ → ℝ) (M : ℝ) (hbound : ∀ z > 0, z * probe z ≤ M) :
    ¬ ∀ z > 0, probe z = ∑' k, (z + energy k)⁻¹ := by
  intro hmatch
  obtain ⟨z,hz,hbig⟩ := scaled_resolvent_unbounded energy hn hs M
  rw [← hmatch z hz] at hbig
  exact (not_lt_of_ge (hbound z hz)) hbig

#print axioms scaled_resolvent_unbounded
#print axioms no_finite_mass_resolvent_match

end ATUF.PassiveSpectrum
