import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem small_shell_coordinates (d : ℕ) (v : Fin d → ℤ)
    (h : (∑ i, (v i).natAbs^2) ≤ 2) (i : Fin d) : (v i).natAbs ≤ 1 := by
  have hi : (v i).natAbs^2 ≤ ∑ j, (v j).natAbs^2 :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((v j).natAbs^2)) (Finset.mem_univ i)
  by_contra hn
  have htwo : 2 ≤ (v i).natAbs := by omega
  have hs : 2^2 ≤ (v i).natAbs^2 := by gcongr
  omega

theorem small_shell_support_card (d : ℕ) (v : Fin d → ℤ)
    (h : (∑ i, (v i).natAbs^2) ≤ 2) :
    ((Finset.univ : Finset (Fin d)).filter (fun i => v i ≠ 0)).card =
      ∑ i, (v i).natAbs^2 := by
  classical
  calc
    _ = ∑ i : Fin d, if v i ≠ 0 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := small_shell_coordinates d v h i
      by_cases hz : v i = 0
      · simp [hz]
      · have hpos : (v i).natAbs ≠ 0 := by simpa using hz
        have hone : (v i).natAbs = 1 := by omega
        simp [hz, hone]

theorem lattice_squared_length_scale (d : ℕ) (v : Fin d → ℤ) (a : ℤ) :
    (∑ i, (a * v i).natAbs^2) = a.natAbs^2 * ∑ i, (v i).natAbs^2 := by
  simp only [Int.natAbs_mul, mul_pow, Finset.mul_sum]

theorem doubled_axis_support (d : ℕ) (v : Fin d → ℤ)
    (h : (∑ i, ((2 : ℤ) * v i).natAbs^2) = 4) :
    ((Finset.univ : Finset (Fin d)).filter (fun i => v i ≠ 0)).card = 1 := by
  rw [lattice_squared_length_scale] at h
  norm_num at h
  have hsum : (∑ i, (v i).natAbs^2) = 1 := by omega
  rw [small_shell_support_card d v (by omega), hsum]

end ATUF.Winding
#print axioms ATUF.Winding.small_shell_coordinates
#print axioms ATUF.Winding.small_shell_support_card
#print axioms ATUF.Winding.lattice_squared_length_scale
#print axioms ATUF.Winding.doubled_axis_support
