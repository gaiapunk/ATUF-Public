import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite regulated quantum sector

A Hermitian matrix compressed to a supplied orthogonal projection generates
unitary time evolution which preserves the projected sector. The projection
and Hermitian Hamiltonian are assumed. These theorems do not construct a
projection from ATUF field constraints or control a continuum limit.
-/

open Matrix
open scoped Matrix

namespace ATUF.QuantumSector

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def evolution (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ℂ ((-((t : ℂ) * Complex.I)) • H)

theorem evolution_zero (H : Matrix n n ℂ) : evolution H 0 = 1 := by
  simp [evolution]

theorem evolution_add (H : Matrix n n ℂ) (t s : ℝ) :
    evolution H (t + s) = evolution H t * evolution H s := by
  have hComm : Commute ((-((t : ℂ) * Complex.I)) • H) ((-((s : ℂ) * Complex.I)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  unfold evolution
  rw [Complex.ofReal_add, add_mul, neg_add, add_smul]
  exact Matrix.exp_add_of_commute ℂ _ _ hComm

theorem evolution_adjoint (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (evolution H t)ᴴ = evolution H (-t) := by
  rw [evolution, evolution, ← Matrix.exp_conjTranspose ℂ, Matrix.conjTranspose_smul,
    show Hᴴ = H from hH]
  congr 2
  simp [Complex.star_def]

theorem evolution_unitary (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (evolution H t)ᴴ * evolution H t = 1 ∧
      evolution H t * (evolution H t)ᴴ = 1 := by
  rw [evolution_adjoint H hH t, ← evolution_add, ← evolution_add,
    neg_add_cancel, add_neg_cancel, evolution_zero]
  exact ⟨rfl, rfl⟩

theorem evolution_inner_product (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ)
    (v w : n → ℂ) :
    star (evolution H t *ᵥ v) ⬝ᵥ (evolution H t *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, (evolution_unitary H hH t).1, one_mulVec]

omit [DecidableEq n] in
theorem compressed_isHermitian (P H : Matrix n n ℂ) (hP : P.IsHermitian) (hH : H.IsHermitian) :
    (P * H * P).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, show Pᴴ = P from hP, show Hᴴ = H from hH,
    Matrix.mul_assoc]

omit [DecidableEq n] in
theorem compressed_commutes (P H : Matrix n n ℂ) (hPP : P * P = P) :
    Commute P (P * H * P) := by
  show P * (P * H * P) = P * H * P * P
  calc
    P * (P * H * P) = (P * P) * H * P := by simp only [Matrix.mul_assoc]
    _ = P * H * (P * P) := by rw [hPP]
    _ = P * H * P * P := (Matrix.mul_assoc (P * H) P P).symm

theorem compressed_preserves_sector (P H : Matrix n n ℂ) (hPP : P * P = P)
    (t : ℝ) (v : n → ℂ) (hv : P *ᵥ v = v) :
    P *ᵥ (evolution (P * H * P) t *ᵥ v) = evolution (P * H * P) t *ᵥ v := by
  have hComm : Commute P (evolution (P * H * P) t) :=
    ((compressed_commutes P H hPP).smul_right _).exp_right ℂ
  rw [mulVec_mulVec, hComm.eq, ← mulVec_mulVec, hv]

/-- A nonempty finite regulator cannot satisfy an exact canonical commutator
equal to a nonzero scalar multiple of the identity. -/
theorem no_nonzero_scalar_commutator [Nonempty n] (Q P : Matrix n n ℂ)
    (κ : ℂ) (hκ : κ ≠ 0) : Q * P - P * Q ≠ κ • (1 : Matrix n n ℂ) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm Q P, sub_self, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul] at ht
  exact (mul_ne_zero hκ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ht.symm

/-- Positive-frequency branch for the homogeneous free scalar mode,
using the trace-mass normalization of the calibrated model. -/
noncomputable def calibratedFrequency (A κ coupling m : ℝ) : ℝ :=
  Real.sqrt (κ * m / (3 * A * coupling^2))

theorem calibratedFrequency_pos {A κ coupling m : ℝ} (hA : 0 < A) (hκ : 0 < κ)
    (hcoupling : coupling ≠ 0) (hm : 0 < m) :
    0 < calibratedFrequency A κ coupling m := by
  unfold calibratedFrequency
  exact Real.sqrt_pos.2
    (div_pos (mul_pos hκ hm) (mul_pos (mul_pos zero_lt_three hA) (sq_pos_of_ne_zero hcoupling)))

/-- Retained occupation-basis energies in units with ℏ = 1. The free oscillator
Hamiltonian and this choice of truncation are model inputs. -/
noncomputable def occupationEnergy (ω : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * ω

theorem occupationEnergy_strictMono {ω : ℝ} (hω : 0 < ω) :
    StrictMono (occupationEnergy ω) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (add_lt_add_right (Nat.cast_lt.mpr hij) _) hω

noncomputable def oscillatorHamiltonian (N : ℕ) (ω : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  diagonal fun j => (occupationEnergy ω j.val : ℂ)

theorem oscillatorHamiltonian_isHermitian (N : ℕ) (ω : ℝ) :
    (oscillatorHamiltonian N ω).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext j
  change star (occupationEnergy ω j.val : ℂ) = (occupationEnergy ω j.val : ℂ)
  simp [Complex.star_def]

theorem calibratedOscillator_preserves_inner_product (N : ℕ) (A κ coupling m t : ℝ)
    (v w : Fin (N + 1) → ℂ) :
    star (evolution (oscillatorHamiltonian N (calibratedFrequency A κ coupling m)) t *ᵥ v) ⬝ᵥ
      (evolution (oscillatorHamiltonian N (calibratedFrequency A κ coupling m)) t *ᵥ w) =
    star v ⬝ᵥ w :=
  evolution_inner_product _ (oscillatorHamiltonian_isHermitian _ _) t v w

#print axioms ATUF.QuantumSector.evolution_zero
#print axioms ATUF.QuantumSector.evolution_add
#print axioms ATUF.QuantumSector.evolution_adjoint
#print axioms ATUF.QuantumSector.evolution_unitary
#print axioms ATUF.QuantumSector.evolution_inner_product
#print axioms ATUF.QuantumSector.compressed_isHermitian
#print axioms ATUF.QuantumSector.compressed_commutes
#print axioms ATUF.QuantumSector.compressed_preserves_sector
#print axioms ATUF.QuantumSector.no_nonzero_scalar_commutator
#print axioms ATUF.QuantumSector.calibratedFrequency_pos
#print axioms ATUF.QuantumSector.occupationEnergy_strictMono
#print axioms ATUF.QuantumSector.oscillatorHamiltonian_isHermitian
#print axioms ATUF.QuantumSector.calibratedOscillator_preserves_inner_product

end ATUF.QuantumSector
