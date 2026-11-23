import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-!
Consequences of a uniform bound on shifts of indexed levels. Operator
min–max estimates and the target's asymptotic discrepancy are separate inputs.
-/

namespace ATUF.HamiltonianBound

private theorem level_lower {b p C : ℝ} (h : |p - b| ≤ C) : b - C ≤ p := by
  calc
    b - C = -C + b := by rw [sub_eq_add_neg, add_comm]
    _ ≤ (p - b) + b := add_le_add_right (abs_le.mp h).1 b
    _ = p := sub_add_cancel _ _

private theorem level_upper {b p C : ℝ} (h : |p - b| ≤ C) : p ≤ b + C := by
  calc
    p = (p - b) + b := (sub_add_cancel _ _).symm
    _ ≤ C + b := add_le_add_right (abs_le.mp h).2 b
    _ = b + C := add_comm _ _

/-- Matching a target below the proposed first-level threshold requires a
shift strictly larger than the gap between the two certified thresholds. -/
theorem first_level_gap_requires_larger_shift {base perturbed target : ℕ → ℝ}
    {B T C : ℝ} (hB : B ≤ base 0) (hT : target 0 < T)
    (hshift : ∀ n, |perturbed n - base n| ≤ C) (hmatch : perturbed 0 = target 0) :
    B - T < C := by
  have hbelow : perturbed 0 < T := hmatch ▸ hT
  apply sub_lt_comm.mp
  exact (sub_le_sub_right hB C).trans_lt ((level_lower (hshift 0)).trans_lt hbelow)

theorem no_exact_match_under_first_level_bound {base perturbed target : ℕ → ℝ}
    {B T C : ℝ} (hB : B ≤ base 0) (hT : target 0 < T) (hC : C ≤ B - T)
    (hshift : ∀ n, |perturbed n - base n| ≤ C) :
    perturbed ≠ target := by
  intro h
  exact (not_lt_of_ge hC) (first_level_gap_requires_larger_shift hB hT hshift (congrFun h 0))

/-- Count individual indexed levels with multiplicity, through a finite
index set and with the same convention for both endpoint inequalities. -/
noncomputable def levelCount {ι : Type*} (s : Finset ι) (levels : ι → ℝ) (E : ℝ) : ℕ :=
  (s.filter fun i => levels i ≤ E).card

theorem finite_level_count_sandwich {ι : Type*} (s : Finset ι) {base perturbed : ι → ℝ}
    (E C : ℝ) (hshift : ∀ i ∈ s, |perturbed i - base i| ≤ C) :
    levelCount s base (E - C) ≤ levelCount s perturbed E ∧
      levelCount s perturbed E ≤ levelCount s base (E + C) := by
  unfold levelCount
  constructor <;> apply Finset.card_le_card
  · intro i hi
    obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hs, (level_upper (hshift i hs)).trans ?_⟩
    exact (add_le_add_right hi C).trans_eq (sub_add_cancel E C)
  · intro i hi
    obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨hs, sub_le_iff_le_add.mp ((level_lower (hshift i hs)).trans hi)⟩

/-- A count sandwich preserves an explicit bounded remainder when the smooth
comparison count varies by at most a fixed amount in the energy window. -/
theorem count_remainder_bound {baseCount shiftedCount smooth : ℝ → ℝ}
    {C M K E₀ E : ℝ} (hC : 0 ≤ C) (hE : E₀ + C ≤ E)
    (hbase : ∀ x ≥ E₀, |baseCount x - smooth x| ≤ M)
    (hwindowLeft : |smooth (E - C) - smooth E| ≤ K)
    (hwindowRight : |smooth (E + C) - smooth E| ≤ K)
    (hleft : baseCount (E - C) ≤ shiftedCount E)
    (hright : shiftedCount E ≤ baseCount (E + C)) :
    |shiftedCount E - smooth E| ≤ M + K := by
  have hEleft : E₀ ≤ E - C := le_sub_iff_add_le.mpr hE
  have hEright : E₀ ≤ E + C :=
    (le_add_of_nonneg_right hC).trans (hE.trans (le_add_of_nonneg_right hC))
  apply abs_le.mpr
  constructor
  · calc
      -(M + K) = -M + -K := neg_add _ _
      _ ≤ (baseCount (E - C) - smooth (E - C)) + (smooth (E - C) - smooth E) :=
        add_le_add (abs_le.mp (hbase _ hEleft)).1 (abs_le.mp hwindowLeft).1
      _ = baseCount (E - C) - smooth E := sub_add_sub_cancel _ _ _
      _ ≤ shiftedCount E - smooth E := sub_le_sub_right hleft _
  · calc
      shiftedCount E - smooth E ≤ baseCount (E + C) - smooth E := sub_le_sub_right hright _
      _ = (baseCount (E + C) - smooth (E + C)) + (smooth (E + C) - smooth E) :=
        (sub_add_sub_cancel _ _ _).symm
      _ ≤ M + K := add_le_add (abs_le.mp (hbase _ hEright)).2 (abs_le.mp hwindowRight).2

/-- Presupplied unbounded target fluctuations exclude an exact count match. -/
theorem no_count_match_of_unbounded_remainder {shiftedCount targetCount smooth : ℝ → ℝ}
    {E₀ L : ℝ} (hshifted : ∀ E ≥ E₀, |shiftedCount E - smooth E| ≤ L)
    (htarget : ∀ bound : ℝ, ∃ E ≥ E₀, bound < |targetCount E - smooth E|) :
    shiftedCount ≠ targetCount := by
  intro h
  obtain ⟨E, hE, hlarge⟩ := htarget L
  rw [← h] at hlarge
  exact (not_lt_of_ge (hshifted E hE)) hlarge

/-- The count obstruction for an eventual comparison with the same smooth
count at any fixed displacement. These count hypotheses are supplied. -/
theorem no_count_match_of_count_sandwich {baseCount shiftedCount targetCount smooth : ℝ → ℝ}
    {C M K E₀ : ℝ} (hC : 0 ≤ C)
    (hbase : ∀ x ≥ E₀, |baseCount x - smooth x| ≤ M)
    (hwindow : ∀ E ≥ E₀ + C,
      |smooth (E - C) - smooth E| ≤ K ∧ |smooth (E + C) - smooth E| ≤ K)
    (hsandwich : ∀ E ≥ E₀ + C,
      baseCount (E - C) ≤ shiftedCount E ∧ shiftedCount E ≤ baseCount (E + C))
    (htarget : ∀ bound : ℝ, ∃ E ≥ E₀ + C, bound < |targetCount E - smooth E|) :
    shiftedCount ≠ targetCount := by
  apply no_count_match_of_unbounded_remainder (E₀ := E₀ + C) (L := M + K) ?_ htarget
  intro E hE
  exact count_remainder_bound hC hE hbase
    (hwindow E hE).1 (hwindow E hE).2 (hsandwich E hE).1 (hsandwich E hE).2

#print axioms first_level_gap_requires_larger_shift
#print axioms no_exact_match_under_first_level_bound
#print axioms finite_level_count_sandwich
#print axioms count_remainder_bound
#print axioms no_count_match_of_unbounded_remainder
#print axioms no_count_match_of_count_sandwich

end ATUF.HamiltonianBound
