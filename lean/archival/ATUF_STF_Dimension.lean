import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The linear version of the milestone's Cartesian reconstruction.
The ten slots are xxx, xxy, xxz, xyy, xyz, xzz, yyy, yyz, yzz, zzz. -/
namespace ATUF.STFDimension

def traceMap : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q 0 + q 3 + q 5, q 1 + q 6 + q 8, q 2 + q 7 + q 9]
  map_add' q r := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a q := by
    ext i
    fin_cases i <;> simp <;> ring

def cartesian : (Fin 7 → ℝ) ≃ₗ[ℝ] (LinearMap.ker traceMap) where
  toFun v := ⟨![v 0, v 1, v 2, v 3, v 4, -v 0 - v 3, v 5, v 6,
                 -v 1 - v 5, -v 2 - v 6], by
    apply LinearMap.mem_ker.mpr
    ext i
    fin_cases i <;> simp [traceMap]⟩
  invFun q := ![q.val 0, q.val 1, q.val 2, q.val 3, q.val 4, q.val 6, q.val 7]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    have hz := LinearMap.mem_ker.mp q.property
    have h0 : q.val 0 + q.val 3 + q.val 5 = 0 := congrFun hz 0
    have h1 : q.val 1 + q.val 6 + q.val 8 = 0 := congrFun hz 1
    have h2 : q.val 2 + q.val 7 + q.val 9 = 0 := congrFun hz 2
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> linarith
  map_add' v w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a v := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> ring

theorem finrank_octupole : Module.finrank ℝ (LinearMap.ker traceMap) = 7 := by
  rw [← cartesian.finrank_eq]
  simp

#print axioms traceMap
#print axioms cartesian
#print axioms finrank_octupole

end ATUF.STFDimension
