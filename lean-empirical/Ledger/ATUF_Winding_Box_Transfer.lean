import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem sum_integer_axis_box (f : ℤ → ℝ) :
    (∑ i ∈ Finset.range 49, f ((i : ℤ)-24)) = ∑ z ∈ Finset.Icc (-24 : ℤ) 24, f z := by
  apply Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)-24)
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    omega
  · intro z hz
    have h := Finset.mem_Icc.mp hz
    refine ⟨(z+24).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro i _
    rfl

theorem sum_integer_square_box (f : ℤ × ℤ → ℝ) :
    (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) =
      ∑ p ∈ (Finset.Icc (-24 : ℤ) 24 ×ˢ Finset.Icc (-24 : ℤ) 24), f p := by
  rw [Finset.sum_product]
  calc
    _ = ∑ i ∈ Finset.range 49, ∑ z ∈ Finset.Icc (-24 : ℤ) 24, f ((i : ℤ)-24,z) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_integer_axis_box (fun z => f ((i : ℤ)-24,z))
    _ = _ := sum_integer_axis_box (fun z => ∑ w ∈ Finset.Icc (-24 : ℤ) 24, f (z,w))

theorem real_lattice_box_plus_tail (f : ℤ × ℤ → ℝ) (hs : Summable f) :
    (∑' p, f p) =
      (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) +
      ∑' p : ℤ × ℤ,
        if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0 := by
  let s := Finset.Icc (-24 : ℤ) 24 ×ˢ Finset.Icc (-24 : ℤ) 24
  have hmem (p : ℤ × ℤ) : p ∉ s ↔
      (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) := by
    simp only [s, Finset.mem_product, Finset.mem_Icc]
    omega
  rw [sum_integer_square_box]
  have h := (hs.sum_add_tsum_compl (s := s)).symm
  rw [tsum_subtype] at h
  simpa only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, hmem] using h

set_option maxRecDepth 4000 in
theorem full_moment_enclosed_by_box {f : ℤ × ℤ → ℝ} (hs : Summable f)
    (lo hi δ : ℝ)
    (hlo : lo ≤ ∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24))
    (hhi : (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) ≤ hi)
    (hf : ∀ p, 0 ≤ f p)
    (htail : (∑' p : ℤ × ℤ,
        if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0) < δ) :
    lo ≤ (∑' p, f p) ∧ (∑' p, f p) < hi+δ := by
  have hnon : 0 ≤ ∑' p : ℤ × ℤ,
      if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0 := by
    apply tsum_nonneg
    intro p
    split
    · exact hf p
    · exact le_rfl
  rw [real_lattice_box_plus_tail f hs]
  constructor
  · simpa only [add_zero] using add_le_add hlo hnon
  · exact add_lt_add_of_le_of_lt hhi htail

end ATUF.Winding
#print axioms ATUF.Winding.sum_integer_axis_box
#print axioms ATUF.Winding.sum_integer_square_box
#print axioms ATUF.Winding.real_lattice_box_plus_tail
#print axioms ATUF.Winding.full_moment_enclosed_by_box
