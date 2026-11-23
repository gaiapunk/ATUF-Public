import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ATUF.AdditionalChecks

/-- Discrete displacement sum for the seven equal dwells. -/
def displacement (d : Fin 7) : ℕ :=
  let dist (i : ℕ) := (Int.ofNat i - Int.ofNat ((i + d.val) % 7)).natAbs
  dist 0 + dist 1 + dist 2 + dist 3 + dist 4 + dist 5 + dist 6

theorem displacement_exact (d : Fin 7) :
    displacement d = 2 * d.val * (7 - d.val) := by
  fin_cases d <;> decide

theorem displacement_max (d : Fin 7) : displacement d ≤ 24 := by
  fin_cases d <;> decide

theorem displacement_attained : displacement 3 = 24 ∧ displacement 4 = 24 := by
  decide

/-- The scalar polynomial cancellation in the compact-product ADM example. -/
theorem kinetic_cancellation (A p f : ℝ) (hA : A ≠ 0)
    (hr : 0 ≤ 4 * p^2 - 2 * f / A) :
    let u := p + Real.sqrt (4 * p^2 - 2 * f / A)
    A * (u^2 / 2 - p * u - 3 * p^2 / 2) + f = 0 := by
  have hs := Real.sq_sqrt hr
  have hf : A * (f / A) = f := by
    rw [mul_comm, div_mul_cancel₀ _ hA]
  dsimp
  calc
    _ = A / 2 * ((Real.sqrt (4 * p^2 - 2 * f / A))^2 - 4 * p^2) + f := by ring
    _ = 0 := by
      rw [hs]
      linarith [show A / 2 * (4 * p^2 - 2 * f / A - 4 * p^2) = -(A * (f / A)) by ring]

/-- Strict sign once the geometric integral is strictly positive. -/
theorem obstruction_sign (A p integral : ℝ)
    (hA : 0 < A) (hp : 0 < p) (hI : 0 < integral) :
    -2 * A * p * integral < 0 := by
  have hprod := mul_pos (mul_pos hA hp) hI
  linarith

#print axioms displacement
#print axioms displacement_exact
#print axioms displacement_max
#print axioms displacement_attained
#print axioms kinetic_cancellation
#print axioms obstruction_sign

end ATUF.AdditionalChecks
