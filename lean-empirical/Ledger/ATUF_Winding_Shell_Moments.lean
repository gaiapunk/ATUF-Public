import Mathlib
set_option warningAsError true

namespace ATUF.Winding

def shellSign (b : Bool) : ℤ := if b then 1 else -1

theorem axis_stretch_moment :
    (∑ p ∈ (Finset.univ : Finset (Bool × Bool)),
      (if p.1 then shellSign p.2 ^ 2 else -(shellSign p.2 ^ 2))^2) = 4 := by
  decide

theorem doubled_axis_stretch_moment :
    (∑ p ∈ (Finset.univ : Finset (Bool × Bool)),
      (if p.1 then (2 * shellSign p.2)^2 else -((2 * shellSign p.2)^2))^2) = 64 := by
  decide

theorem diagonal_one_axis_stretch_moment :
    (∑ p ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
      (if p.1 then shellSign p.2.1 ^ 2 else -(shellSign p.2.1 ^ 2))^2) = 8 := by
  decide

theorem diagonal_two_axes_stretch_zero (a b : Bool) :
    (shellSign a ^ 2 - shellSign b ^ 2)^2 = 0 := by
  cases a <;> cases b <;> decide

theorem winding_length_floor (g q : ℕ) (hg : 2 ≤ g) (hq : 1 ≤ q) :
    4 ≤ g^2 * q := by
  calc
    4 = 2^2 * 1 := by decide
    _ ≤ g^2 * q := by gcongr

theorem winding_floor_equality (g q : ℕ) (hg : 2 ≤ g) (hq : 1 ≤ q)
    (h : g^2 * q = 4) : g = 2 ∧ q = 1 := by
  have hg2 : g = 2 := by
    by_contra hn
    have h3 : 3 ≤ g := by omega
    have hh : 3^2 * 1 ≤ g^2 * q := by gcongr
    omega
  subst g
  norm_num at h
  exact ⟨rfl, by omega⟩

end ATUF.Winding
#print axioms ATUF.Winding.axis_stretch_moment
#print axioms ATUF.Winding.doubled_axis_stretch_moment
#print axioms ATUF.Winding.diagonal_one_axis_stretch_moment
#print axioms ATUF.Winding.diagonal_two_axes_stretch_zero
#print axioms ATUF.Winding.winding_length_floor
#print axioms ATUF.Winding.winding_floor_equality
