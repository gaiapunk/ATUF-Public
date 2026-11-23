import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebra of the normalized flat torus

The columns represent an oriented cycle basis for a flat two-torus of area one.
These lemmas check the Gram matrices and generator congruences. The geometric
quotient, Einstein reduction, and scattering operator are separate arguments.
-/
namespace ATUF.ModularSector

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def gram (x y : ℝ) : Matrix2 :=
  !![1 / y, x / y; x / y, (x ^ 2 + y ^ 2) / y]

noncomputable def cycleT : Matrix2 := !![1, 1; 0, 1]
noncomputable def cycleS : Matrix2 := !![0, -1; 1, 0]

theorem gram_det (x y : ℝ) (hy : 0 < y) : (gram x y).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [gram, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val']
  field_simp [hy.ne']
  ring

theorem gram_rectangular (y : ℝ) (hy : 0 < y) :
    gram 0 y = !![y⁻¹, 0; 0, y] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, one_div]
  field_simp [hy.ne']
  ring

theorem gram_cycleT (x y : ℝ) (hy : 0 < y) :
    gram (x + 1) y = cycleT.transpose * gram x y * cycleT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, cycleT, Matrix.mul_apply, Fin.sum_univ_two]
  <;> field_simp [hy.ne']
  <;> ring

theorem gram_cycleS (x y : ℝ) (hy : 0 < y) :
    gram (-x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) =
      cycleS.transpose * gram x y * cycleS := by
  have hq : x ^ 2 + y ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy.ne')).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, cycleS, Matrix.mul_apply, Fin.sum_univ_two]
  <;> field_simp [hy.ne', hq]
  <;> ring

/-- The explicit adjugate is the inverse because the determinant is one. -/
noncomputable def gramAdj (x y : ℝ) : Matrix2 :=
  !![(x ^ 2 + y ^ 2) / y, -(x / y); -(x / y), 1 / y]

theorem gramAdj_mul_gram (x y : ℝ) (hy : 0 < y) :
    gramAdj x y * gram x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramAdj, gram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  <;> field_simp [hy.ne']
  <;> ring

/-- Entries of the directional derivative of the Gram matrix. -/
noncomputable def gramTangent (x y dx dy : ℝ) : Matrix2 :=
  !![-dy / y ^ 2, dx / y - x * dy / y ^ 2;
    dx / y - x * dy / y ^ 2, 2 * x * dx / y + (1 - x ^ 2 / y ^ 2) * dy]

theorem gramTangent_trace (x y dx dy : ℝ) (hy : 0 < y) :
    (gramAdj x y * gramTangent x y dx dy).trace = 0 := by
  rw [Matrix.trace_fin_two]
  simp [gramAdj, gramTangent, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hy.ne']
  ring

theorem gramTangent_norm (x y dx dy : ℝ) (hy : 0 < y) :
    let velocity := gramAdj x y * gramTangent x y dx dy
    (velocity * velocity).trace / 2 = (dx ^ 2 + dy ^ 2) / y ^ 2 := by
  dsimp only
  rw [Matrix.trace_fin_two]
  simp [gramAdj, gramTangent, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hy.ne']
  ring

/-- Equivalent markings of the same square torus can have different traces. -/
theorem square_rebase_trace :
    (gram 0 1).trace = 2 ∧ (gram 1 1).trace = 3 := by
  norm_num [gram, Matrix.trace_fin_two]

#print axioms gram_det
#print axioms gram_rectangular
#print axioms gram_cycleT
#print axioms gram_cycleS
#print axioms gramAdj_mul_gram
#print axioms gramTangent_trace
#print axioms gramTangent_norm
#print axioms square_rebase_trace

end ATUF.ModularSector
