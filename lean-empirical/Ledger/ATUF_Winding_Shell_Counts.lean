import Mathlib
set_option warningAsError true

namespace ATUF.Winding

-- Axis cycles are signed coordinate choices.
def axisShell (d : ℕ) : Finset (Fin d × Bool) := Finset.univ

-- A diagonal cycle chooses two coordinates and one sign per coordinate.
def diagonalShell (d : ℕ) : Finset (Finset (Fin d) × (Bool × Bool)) :=
  (Finset.univ : Finset (Fin d)).powersetCard 2 ×ˢ Finset.univ

theorem axis_count (d : ℕ) : (axisShell d).card = 2*d := by
  simp [axisShell, Nat.mul_comm]

theorem diagonal_count (d : ℕ) : (diagonalShell d).card = 4 * d.choose 2 := by
  simp [diagonalShell, Finset.card_powersetCard, Nat.mul_comm]

-- The off-diagonal shear on the selected coordinate pair has squared
-- derivative four for every sign assignment.
def signValue (b : Bool) : ℤ := if b then 1 else -1

theorem diagonal_selected_pair_moment :
    (∑ p ∈ (Finset.univ : Finset (Bool × Bool)),
      (2 * signValue p.1 * signValue p.2)^2) = 16 := by
  decide

end ATUF.Winding
#print axioms ATUF.Winding.axis_count
#print axioms ATUF.Winding.diagonal_count
#print axioms ATUF.Winding.diagonal_selected_pair_moment
