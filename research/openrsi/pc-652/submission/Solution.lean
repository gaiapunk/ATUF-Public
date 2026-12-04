/- A complete bipartite counterexample to the universal Ising scan comparison. -/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

section ComparisonModel

noncomputable section

/-- Encode a spin assignment by its set of plus spins. -/
abbrev IsingConfig (V : Type) := V → Bool

def isingSpin (spin : Bool) : ℝ :=
  if spin then (1 : ℝ) else -1

def isingFlip {V : Type} [DecidableEq V] (state : IsingConfig V) (i : V) : IsingConfig V :=
  Function.update state i (Bool.not (state i))

def isingEdgeProd {V : Type} (state : IsingConfig V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => isingSpin (state i) * isingSpin (state j),
    fun i j => mul_comm (isingSpin (state i)) (isingSpin (state j))⟩

def isingWeight {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ) :
    IsingConfig V → ℝ :=
  fun state => Real.exp (graph.edgeFinset.sum (fun bond => strength bond * isingEdgeProd state bond))

def isingPartition {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ) : ℝ :=
  Finset.univ.sum (isingWeight graph strength)

def isingGibbs {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ) :
    IsingConfig V → ℝ :=
  fun state => isingWeight graph strength state / isingPartition graph strength

/-- Resample along the two configurations in the single-site fiber. -/
def isingSiteKernel {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ) (site : V) :
    Matrix (IsingConfig V) (IsingConfig V) ℝ :=
  fun start finish =>
    if finish = start ∨ finish = isingFlip start site then
      isingGibbs graph strength finish /
        (isingGibbs graph strength start + isingGibbs graph strength (isingFlip start site))
    else 0

def isingRandomScan {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ) :
    Matrix (IsingConfig V) (IsingConfig V) ℝ :=
  Inv.inv (Fintype.card V : ℝ) • Finset.univ.sum (isingSiteKernel graph strength)

def isingSystematicScan {V : Type} [Fintype V] [DecidableEq V]
    (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ)
    (order : Fin (Fintype.card V) ≃ V) :
    Matrix (IsingConfig V) (IsingConfig V) ℝ :=
  List.prod (List.ofFn fun i => isingSiteKernel graph strength (order i))

def totalVariationDist {Ω : Type} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Finset.univ.sum (fun x => |μ x - ν x|)

def isingMixingTime {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (law : Ω → ℝ) (kernel : Matrix Ω Ω ℝ) : ℕ :=
  sInf (Set.ofPred fun steps : ℕ => ∀ start : Ω,
    totalVariationDist ((kernel ^ steps) start) law ≤ (1 / 4 : ℝ))

/-- Compare one update of the random scan and one sweep of the ordered scan
by charging each sweep one update for every vertex. -/
def pc652Comparison : Prop :=
  ∃ constant : ℝ, 0 < constant ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (graph : SimpleGraph V) [DecidableRel graph.Adj] (strength : Sym2 V → ℝ),
      (∀ bond ∈ graph.edgeSet, 0 ≤ strength bond) →
      ∀ order : Fin (Fintype.card V) ≃ V,
        (Fintype.card V : ℝ) *
          (isingMixingTime (isingGibbs graph strength) (isingSystematicScan graph strength order) : ℝ) ≤
        constant * (isingMixingTime (isingGibbs graph strength) (isingRandomScan graph strength) : ℝ)

end
end ComparisonModel

section Combined_PortablePC652

/- Generated from the verified ATUF PC-652 imports by review/pc652/pack_solution.py.
The standalone theorem is ATUF.PC652.finite_bipartite_mixing_times_separation. -/


/- Source ATUF_PC652TotalVariationMode.lean -/
section Portable_ATUF_PC652TotalVariationMode

namespace ATUF.PC652

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Total variation on finite probability weights, given by half the
absolute sum of their signed difference. -/
noncomputable def finiteTotalVariation (p q : Ω → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

/-- Every bounded real test gives a total variation lower bound. The
triangle inequality uses only the signed difference of the weights. -/
theorem abs_expectation_difference_le_totalVariation (p q f : Ω → ℝ) {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) :
    |(∑ x, p x * f x) - ∑ x, q x * f x| ≤ 2 * B * finiteTotalVariation p q := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ x, |(p x - q x) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x - q x| * B := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold finiteTotalVariation; ring

/-- A nonzero centered mode with the stated iterated expectations gives
one starting state that witnesses the TV lower bound at every time. -/
theorem exists_start_eigenmode_totalVariation_lower
    (p : ℕ → Ω → Ω → ℝ) (π f : Ω → ℝ) {eigenvalue : ℝ} (hNe : f ≠ 0)
    (hCenter : ∑ x, π x * f x = 0)
    (hIter : ∀ t x, ∑ y, p t x y * f y = eigenvalue ^ t * f x) :
    ∃ x, ∀ t, |eigenvalue| ^ t / 2 ≤ finiteTotalVariation (p t x) π := by
  have hNonzero : ∃ x, f x ≠ 0 := by
    by_contra! hZero
    exact hNe (funext hZero)
  obtain ⟨y, hy⟩ := hNonzero
  obtain ⟨x, _, hMax⟩ := Finset.exists_max_image Finset.univ (fun z => |f z|)
    ⟨y, Finset.mem_univ y⟩
  have hBound (z : Ω) : |f z| ≤ |f x| := hMax z (Finset.mem_univ z)
  have hPos : 0 < |f x| := (abs_pos.mpr hy).trans_le (hBound y)
  refine ⟨x, fun t => ?_⟩
  have hDual := abs_expectation_difference_le_totalVariation (p t x) π f hBound
  rw [hIter t x, hCenter, sub_zero, abs_mul, abs_pow] at hDual
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (mul_le_mul_iff_of_pos_left hPos).mp
  calc
    _ = |eigenvalue| ^ t * |f x| := by ring
    _ ≤ 2 * |f x| * finiteTotalVariation (p t x) π := hDual
    _ = _ := by ring

#print axioms abs_expectation_difference_le_totalVariation
#print axioms exists_start_eigenmode_totalVariation_lower

end ATUF.PC652

end Portable_ATUF_PC652TotalVariationMode

/- Source ATUF_PC652GroundStartup.lean -/
section Portable_ATUF_PC652GroundStartup

namespace ATUF.PC652

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Nonnegative weights of mass one. -/
structure IsProbabilityWeight (w : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  sum_eq_one : ∑ x, w x = 1

/-- Apply a finite kernel to a row of weights. -/
noncomputable def applyFiniteKernel (K : Ω → Ω → ℝ) (w : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, w x * K x y

theorem finiteTotalVariation_mixture_le
    (rows : Ω → Ω → ℝ) (w π : Ω → ℝ) (hw : IsProbabilityWeight w) :
    finiteTotalVariation (applyFiniteKernel rows w) π ≤
      ∑ x, w x * finiteTotalVariation (rows x) π := by
  have hDifference (y : Ω) :
      applyFiniteKernel rows w y - π y = ∑ x, w x * (rows x y - π y) := by
    unfold applyFiniteKernel
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  unfold finiteTotalVariation
  calc
    _ ≤ (∑ y, ∑ x, |w x * (rows x y - π y)|) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      rw [hDifference]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (hw.nonneg _)]
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

theorem finiteTotalVariation_le_one {w π : Ω → ℝ}
    (hw : IsProbabilityWeight w) (hπ : IsProbabilityWeight π) :
    finiteTotalVariation w π ≤ 1 := by
  unfold finiteTotalVariation
  calc
    _ ≤ (∑ x, (w x + π x)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro x _
      exact abs_le.mpr ⟨by linarith [hw.nonneg x], by linarith [hπ.nonneg x]⟩
    _ = _ := by rw [Finset.sum_add_distrib, hw.sum_eq_one, hπ.sum_eq_one]; norm_num

/-- Applying a stochastic kernel contracts total variation. -/
theorem finiteTotalVariation_applyFiniteKernel_le
    (K : Ω → Ω → ℝ) (hK : ∀ x, IsProbabilityWeight (K x)) (w π : Ω → ℝ) :
    finiteTotalVariation (applyFiniteKernel K w) (applyFiniteKernel K π) ≤
      finiteTotalVariation w π := by
  unfold finiteTotalVariation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |w x - π x| * K x y := by
      apply Finset.sum_le_sum
      intro y _
      unfold applyFiniteKernel
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      simpa only [abs_mul, abs_of_nonneg ((hK _).nonneg _)] using
        (Finset.abs_sum_le_sum_abs (fun x => (w x - π x) * K x y) Finset.univ)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hK _).sum_eq_one, mul_one]

variable [DecidableEq Ω]

/-- The transition rows, defined by taking the first step. -/
noncomputable def finiteKernelRows (K : Ω → Ω → ℝ) : ℕ → Ω → Ω → ℝ
  | 0, x, y => if y = x then 1 else 0
  | n + 1, x, y => ∑ z, K x z * finiteKernelRows K n z y

theorem finiteKernelRows_probability (K : Ω → Ω → ℝ)
    (hK : ∀ x, IsProbabilityWeight (K x)) (n : ℕ) (x : Ω) :
    IsProbabilityWeight (finiteKernelRows K n x) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro y
      simp only [finiteKernelRows]
      split <;> norm_num
    · simp [finiteKernelRows]
  | succ n ih =>
    constructor
    · intro y
      apply Finset.sum_nonneg
      intro z _
      exact mul_nonneg ((hK x).nonneg z) ((ih z).nonneg y)
    · simp only [finiteKernelRows]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (ih _).sum_eq_one, mul_one]
      exact (hK x).sum_eq_one

/-- Probability of avoiding the ground set through time n, including time zero. -/
noncomputable def finiteGroundSurvival (K : Ω → Ω → ℝ) (ground : Finset Ω) : ℕ → Ω → ℝ
  | 0, x => if x ∈ ground then 0 else 1
  | n + 1, x =>
      if x ∈ ground then 0 else ∑ z, K x z * finiteGroundSurvival K ground n z

theorem finiteGroundSurvival_ground (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (n : ℕ) {x : Ω} (hx : x ∈ ground) :
    finiteGroundSurvival K ground n x = 0 := by
  cases n <;> simp [finiteGroundSurvival, hx]

theorem finiteGroundSurvival_nonneg (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (hK : ∀ x, IsProbabilityWeight (K x)) (n : ℕ) (x : Ω) :
    0 ≤ finiteGroundSurvival K ground n x := by
  induction n generalizing x with
  | zero =>
    simp only [finiteGroundSurvival]
    split <;> norm_num
  | succ n ih =>
    simp only [finiteGroundSurvival]
    split
    · exact le_refl 0
    · exact Finset.sum_nonneg fun z _ => mul_nonneg ((hK x).nonneg z) (ih z)

/-- An upper bound for one block factors out after any prefix. -/
theorem finiteGroundSurvival_add_le (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (hK : ∀ x, IsProbabilityWeight (K x)) {block : ℕ} {failure : ℝ}
    (hBlock : ∀ x, finiteGroundSurvival K ground block x ≤ failure)
    (n : ℕ) (x : Ω) :
    finiteGroundSurvival K ground (n + block) x ≤
      failure * finiteGroundSurvival K ground n x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add]
    by_cases hx : x ∈ ground
    · simp [finiteGroundSurvival_ground K ground block hx, finiteGroundSurvival, hx]
    · simpa [finiteGroundSurvival, hx] using hBlock x
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases hx : x ∈ ground
    · simp [finiteGroundSurvival, hx]
    · simp only [finiteGroundSurvival, ite_eq_right hx]
      calc
        _ ≤ ∑ z, K x z * (failure * finiteGroundSurvival K ground n z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) ((hK x).nonneg z)
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring

/-- A uniform hit probability in each block yields geometric startup failure. -/
theorem finiteGroundSurvival_blocks_le (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (hK : ∀ x, IsProbabilityWeight (K x)) {block : ℕ} {p : ℝ} (hp : p ≤ 1)
    (hBlock : ∀ x, finiteGroundSurvival K ground block x ≤ 1 - p)
    (k : ℕ) (x : Ω) :
    finiteGroundSurvival K ground (k * block) x ≤ (1 - p) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, finiteGroundSurvival]
    split <;> norm_num
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    calc
      _ ≤ (1 - p) * finiteGroundSurvival K ground (k * block) x :=
        finiteGroundSurvival_add_le K ground hK hBlock _ _
      _ ≤ (1 - p) * (1 - p) ^ k := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp)
      _ = _ := mul_comm _ _

/-- First hits contribute the bound from ground starts. Surviving paths
contribute at most one. The recurrence includes the horizon's endpoints. -/
theorem finiteKernelRows_totalVariation_le_groundSurvival
    (K : Ω → Ω → ℝ) (ground : Finset Ω) (hK : ∀ x, IsProbabilityWeight (K x))
    (π : Ω → ℝ) (hπ : IsProbabilityWeight π) {s : ℕ} {d : ℝ}
    (hGround : ∀ x ∈ ground, ∀ t ≥ s, finiteTotalVariation (finiteKernelRows K t x) π ≤ d)
    (n : ℕ) (x : Ω) :
    finiteTotalVariation (finiteKernelRows K (n + s) x) π ≤
      finiteGroundSurvival K ground n x + (1 - finiteGroundSurvival K ground n x) * d := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add]
    by_cases hx : x ∈ ground
    · simpa [finiteGroundSurvival, hx] using hGround x hx s le_rfl
    · simpa [finiteGroundSurvival, hx] using
        finiteTotalVariation_le_one (finiteKernelRows_probability K hK s x) hπ
  | succ n ih =>
    by_cases hx : x ∈ ground
    · simpa [finiteGroundSurvival, hx] using hGround x hx (n + 1 + s) (Nat.le_add_left _ _)
    · rw [Nat.succ_add]
      simp only [finiteKernelRows, finiteGroundSurvival, ite_eq_right hx]
      calc
        _ ≤ ∑ z, K x z * finiteTotalVariation (finiteKernelRows K (n + s) z) π :=
          finiteTotalVariation_mixture_le (finiteKernelRows K (n + s)) (K x) π (hK x)
        _ ≤ ∑ z, K x z *
            (finiteGroundSurvival K ground n z + (1 - finiteGroundSurvival K ground n z) * d) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) ((hK x).nonneg z)
        _ = ∑ z, (K x z * finiteGroundSurvival K ground n z +
            (K x z - K x z * finiteGroundSurvival K ground n z) * d) := by
          exact Finset.sum_congr rfl fun z _ => by ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, (hK x).sum_eq_one]

/-- Geometric startup loss plus the ground-start total variation bound. -/
theorem finiteKernelRows_totalVariation_le_startup
    (K : Ω → Ω → ℝ) (ground : Finset Ω) (hK : ∀ x, IsProbabilityWeight (K x))
    (π : Ω → ℝ) (hπ : IsProbabilityWeight π) {block s : ℕ} {p d : ℝ}
    (hp : p ≤ 1) (hd : 0 ≤ d)
    (hBlock : ∀ x, finiteGroundSurvival K ground block x ≤ 1 - p)
    (hGround : ∀ x ∈ ground, ∀ t ≥ s, finiteTotalVariation (finiteKernelRows K t x) π ≤ d)
    (k : ℕ) (x : Ω) :
    finiteTotalVariation (finiteKernelRows K (k * block + s) x) π ≤ (1 - p) ^ k + d := by
  have hSurvival := finiteGroundSurvival_blocks_le K ground hK hp hBlock k x
  have hNonneg := finiteGroundSurvival_nonneg K ground hK (k * block) x
  calc
    _ ≤ finiteGroundSurvival K ground (k * block) x +
        (1 - finiteGroundSurvival K ground (k * block) x) * d :=
      finiteKernelRows_totalVariation_le_groundSurvival K ground hK π hπ hGround _ _
    _ ≤ finiteGroundSurvival K ground (k * block) x + d := by
      nlinarith only [mul_nonneg hNonneg hd]
    _ ≤ _ := add_le_add_left hSurvival d

/-- The same rows result when the last step is taken separately. -/
theorem finiteKernelRows_succ_right (K : Ω → Ω → ℝ) (n : ℕ) (x : Ω) :
    finiteKernelRows K (n + 1) x = applyFiniteKernel K (finiteKernelRows K n x) := by
  funext y
  induction n generalizing x with
  | zero =>
    simp [finiteKernelRows, applyFiniteKernel, mul_ite, ite_mul, eq_comm]
  | succ n ih =>
    change (∑ z, K x z * finiteKernelRows K (n + 1) z y) =
      ∑ z, (∑ w, K x w * finiteKernelRows K n w z) * K z y
    simp_rw [ih, applyFiniteKernel]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Distance to a stationary law is nonincreasing for each individual start. -/
theorem finiteKernelRows_totalVariation_monoTime
    (K : Ω → Ω → ℝ) (hK : ∀ x, IsProbabilityWeight (K x))
    (π : Ω → ℝ) (hπ : applyFiniteKernel K π = π) (x : Ω) {s t : ℕ} (hst : s ≤ t) :
    finiteTotalVariation (finiteKernelRows K t x) π ≤
      finiteTotalVariation (finiteKernelRows K s x) π := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = finiteTotalVariation (applyFiniteKernel K (finiteKernelRows K (s + n) x))
          (applyFiniteKernel K π) := by rw [hπ, Nat.add_succ, finiteKernelRows_succ_right]
      _ ≤ finiteTotalVariation (finiteKernelRows K (s + n) x) π :=
        finiteTotalVariation_applyFiniteKernel_le K hK _ _
      _ ≤ _ := ih

/-- A lower bound on the per-block hit chance and a fixed-time TV bound
from ground states give a startup estimate for every starting state. -/
theorem finiteKernelRows_totalVariation_le_startup_of_stationary
    (K : Ω → Ω → ℝ) (ground : Finset Ω) (hK : ∀ x, IsProbabilityWeight (K x))
    (π : Ω → ℝ) (hπ : IsProbabilityWeight π) (hStationary : applyFiniteKernel K π = π)
    {block s : ℕ} {p d : ℝ} (hp : p ≤ 1) (hd : 0 ≤ d)
    (hBlock : ∀ x, finiteGroundSurvival K ground block x ≤ 1 - p)
    (hGround : ∀ x ∈ ground, finiteTotalVariation (finiteKernelRows K s x) π ≤ d)
    (k : ℕ) (x : Ω) :
    finiteTotalVariation (finiteKernelRows K (k * block + s) x) π ≤ (1 - p) ^ k + d := by
  apply finiteKernelRows_totalVariation_le_startup K ground hK π hπ hp hd hBlock _ k x
  intro y hy t ht
  exact (finiteKernelRows_totalVariation_monoTime K hK π hStationary y ht).trans (hGround y hy)

theorem finiteGroundSurvival_le_one (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (hK : ∀ x, IsProbabilityWeight (K x)) (n : ℕ) (x : Ω) :
    finiteGroundSurvival K ground n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    simp only [finiteGroundSurvival]
    split <;> norm_num
  | succ n ih =>
    simp only [finiteGroundSurvival]
    split
    · norm_num
    · calc
        _ ≤ ∑ z, K x z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) ((hK x).nonneg z)
        _ = 1 := by simp only [mul_one, (hK x).sum_eq_one]

theorem finiteGroundHit_step_ge (K : Ω → Ω → ℝ) (ground : Finset Ω)
    (hK : ∀ x, IsProbabilityWeight (K x)) (n : ℕ) (x y : Ω) :
    K x y * (1 - finiteGroundSurvival K ground n y) ≤
      1 - finiteGroundSurvival K ground (n + 1) x := by
  by_cases hx : x ∈ ground
  · rw [finiteGroundSurvival_ground K ground (n + 1) hx, sub_zero]
    calc
      _ ≤ K x y * 1 := (mul_le_mul_of_nonneg_left
        (sub_le_self 1 (finiteGroundSurvival_nonneg K ground hK n y)) ((hK x).nonneg y))
      _ = K x y := mul_one _
      _ ≤ ∑ z, K x z := Finset.single_le_sum
        (fun z _ => (hK x).nonneg z) (Finset.mem_univ y)
      _ = 1 := (hK x).sum_eq_one
  · rw [finiteGroundSurvival, ite_eq_right hx]
    calc
      _ ≤ ∑ z, K x z * (1 - finiteGroundSurvival K ground n z) :=
        Finset.single_le_sum (fun z _ => mul_nonneg ((hK x).nonneg z)
          (sub_nonneg.mpr (finiteGroundSurvival_le_one K ground hK n z))) (Finset.mem_univ y)
      _ = _ := by simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (hK x).sum_eq_one]

/-- One prescribed path of length n to the ground set with each row entry
at least q gives hit probability at least q^n. -/
theorem finiteGroundSurvival_le_of_path
    (K : Ω → Ω → ℝ) (ground : Finset Ω) (hK : ∀ x, IsProbabilityWeight (K x))
    {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (path : ℕ → Ω) (hEnd : path n ∈ ground)
    (hPath : ∀ i < n, q ≤ K (path i) (path (i + 1))) :
    finiteGroundSurvival K ground n (path 0) ≤ 1 - q ^ n := by
  apply le_sub_comm.mp
  induction n generalizing path with
  | zero =>
    simp [finiteGroundSurvival, hEnd]
  | succ n ih =>
    have hRemaining := ih (fun i => path (i + 1)) hEnd
      (fun i hi => hPath (i + 1) (Nat.succ_lt_succ hi))
    rw [pow_succ']
    calc
      _ ≤ K (path 0) (path 1) * (1 - finiteGroundSurvival K ground n (path 1)) :=
        mul_le_mul (hPath 0 (Nat.succ_pos n)) hRemaining (pow_nonneg hq n)
          ((hK (path 0)).nonneg (path 1))
      _ ≤ _ := finiteGroundHit_step_ge K ground hK n (path 0) (path 1)

/-- Stationary startup TV using a prescribed path to the ground from each row. -/
theorem finiteKernelRows_totalVariation_le_startup_of_paths
    (K : Ω → Ω → ℝ) (ground : Finset Ω) (hK : ∀ x, IsProbabilityWeight (K x))
    (π : Ω → ℝ) (hπ : IsProbabilityWeight π) (hStationary : applyFiniteKernel K π = π)
    {block s : ℕ} {q d : ℝ} (hq : 0 ≤ q) (hqOne : q ≤ 1) (hd : 0 ≤ d)
    (hPaths : ∀ x, ∃ path : ℕ → Ω,
      path 0 = x ∧ path block ∈ ground ∧ ∀ i < block, q ≤ K (path i) (path (i + 1)))
    (hGround : ∀ x ∈ ground, finiteTotalVariation (finiteKernelRows K s x) π ≤ d)
    (k : ℕ) (x : Ω) :
    finiteTotalVariation (finiteKernelRows K (k * block + s) x) π ≤ (1 - q ^ block) ^ k + d := by
  apply finiteKernelRows_totalVariation_le_startup_of_stationary K ground hK π hπ hStationary
    (pow_le_one₀ hq hqOne) hd _ hGround k x
  intro y
  obtain ⟨path, hStart, hEnd, hPath⟩ := hPaths y
  rw [← hStart]
  exact finiteGroundSurvival_le_of_path K ground hK hq block path hEnd hPath

#print axioms finiteGroundSurvival_blocks_le
#print axioms finiteKernelRows_totalVariation_le_groundSurvival
#print axioms finiteKernelRows_totalVariation_le_startup
#print axioms finiteTotalVariation_applyFiniteKernel_le
#print axioms finiteKernelRows_totalVariation_monoTime
#print axioms finiteKernelRows_totalVariation_le_startup_of_stationary

#print axioms finiteGroundSurvival_le_of_path
#print axioms finiteKernelRows_totalVariation_le_startup_of_paths

end ATUF.PC652

end Portable_ATUF_PC652GroundStartup

/- Source ATUF_PC652ExponentialKernel.lean -/
section Portable_ATUF_PC652ExponentialKernel

/-! The positive quadratic form of the exponential product kernel. -/

namespace ATUF.PC652

open scoped BigOperators

/-- The exact sum-of-squares expansion of the exponential product kernel. -/
theorem exponential_kernel_hasSum {I : Type*} [Fintype I]
    (J : ℝ) (d c : I → ℝ) :
    HasSum (fun k : ℕ => (J ^ k / (Nat.factorial k : ℝ)) * (∑ i, c i * d i ^ k) ^ 2)
      (∑ i, ∑ j, c i * c j * Real.exp (J * d i * d j)) := by
  classical
  have hTerms (i j : I) :
      HasSum (fun k : ℕ => c i * c j * ((J * d i * d j) ^ k / (Nat.factorial k : ℝ)))
        (c i * c j * Real.exp (J * d i * d j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (J * d i * d j)).mul_left (c i * c j)
  have hInner (i : I) :
      HasSum (fun k : ℕ => ∑ j : I, c i * c j * ((J * d i * d j) ^ k / (Nat.factorial k : ℝ)))
        (∑ j : I, c i * c j * Real.exp (J * d i * d j)) :=
    hasSum_sum fun j _ => hTerms i j
  refine (hasSum_sum (s := (Finset.univ : Finset I)) fun i _ => hInner i).congr_fun ?_
  intro k
  symm
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem exponential_kernel_quadratic_nonneg {I : Type*} [Fintype I]
    (J : ℝ) (hJ : 0 ≤ J) (d c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.exp (J * d i * d j) := by
  have hSeries := exponential_kernel_hasSum J d c
  rw [← hSeries.tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (div_nonneg (pow_nonneg hJ k) (by positivity))
    (sq_nonneg _)

private theorem all_moments_zero (J : ℝ) (hJ : 0 < J) {I : Type*} [Fintype I]
    (d c : I → ℝ) (hQ : ∑ i, ∑ j, c i * c j * Real.exp (J * d i * d j) = 0) :
    ∀ k : ℕ, (∑ i, c i * d i ^ k) = 0 := by
  intro k
  have hSeries := exponential_kernel_hasSum J d c
  have hNonneg (l : ℕ) : 0 ≤ (J ^ l / (Nat.factorial l : ℝ)) * (∑ i, c i * d i ^ l) ^ 2 :=
    mul_nonneg (div_nonneg (pow_nonneg hJ.le l) (by positivity)) (sq_nonneg _)
  have hLe := hSeries.summable.le_tsum k (fun l _ => hNonneg l)
  rw [hSeries.tsum_eq, hQ] at hLe
  have hZero := le_antisymm hLe (hNonneg k)
  have hFactor : 0 < J ^ k / (Nat.factorial k : ℝ) := by positivity
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hZero).resolve_left hFactor.ne'))

/-- Zero power moments determine zero coefficients on a finite set of distinct
nodes. Multiplication by the elementary separating factors isolates each node. -/
theorem coeff_eq_zero_of_all_power_moments_eq_zero {I : Type*} [Fintype I]
    (d c : I → ℝ) (hInj : Function.Injective d)
    (hMoment : ∀ k : ℕ, (∑ i, c i * d i ^ k) = 0) :
    ∀ i, c i = 0 := by
  classical
  have hWeighted (s : Finset I) (k : ℕ) :
      (∑ i, (c i * ∏ j ∈ s, (d i - d j)) * d i ^ k) = 0 := by
    induction s using Finset.induction_on generalizing k with
    | empty => simpa using hMoment k
    | insert x s hx ih =>
      calc
        _ = (∑ i, (c i * ∏ j ∈ s, (d i - d j)) * d i ^ (k+1)) -
          d x * (∑ i, (c i * ∏ j ∈ s, (d i - d j)) * d i ^ k) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.prod_insert hx, pow_succ]
          ring
        _ = 0 := by rw [ih (k+1), ih k, mul_zero, sub_zero]
  intro i
  have hEq := hWeighted (Finset.univ.erase i) 0
  simp only [pow_zero, mul_one] at hEq
  rw [Finset.sum_eq_single i] at hEq
  · have hProd : (∏ j ∈ Finset.univ.erase i, (d i - d j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 ((hInj h).symm))
    exact (mul_eq_zero.mp hEq).resolve_right hProd
  · intro j _ hj
    have hMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [Finset.prod_eq_zero hMem (sub_self _), mul_zero]
  · simp

/-- At a positive coupling and distinct nodes, the exponential product kernel
has a strictly positive quadratic form on every nonzero vector. -/
theorem exponential_kernel_quadratic_pos {I : Type*} [Fintype I]
    (J : ℝ) (hJ : 0 < J) (d c : I → ℝ) (hInj : Function.Injective d)
    (hNonzero : ∃ i, c i ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * Real.exp (J * d i * d j) := by
  refine lt_of_le_of_ne (exponential_kernel_quadratic_nonneg J hJ.le d c) ?_
  intro hZero
  obtain ⟨i, hi⟩ := hNonzero
  exact hi (coeff_eq_zero_of_all_power_moments_eq_zero d c hInj
    (all_moments_zero J hJ d c hZero.symm) i)

#print axioms exponential_kernel_hasSum
#print axioms exponential_kernel_quadratic_pos

end ATUF.PC652

end Portable_ATUF_PC652ExponentialKernel

/- Source ATUF_PC652RandomCount.lean -/
section Portable_ATUF_PC652RandomCount

/-!
The random single-site heat-bath on the complete bipartite Ising graph.
The operator acts on observables, averaging over the site and its new spin.
True represents plus. Count states use natural coordinates.
-/

namespace ATUF.PC652

open scoped BigOperators

abbrev SpinConfig (a : ℕ) := (Fin a ⊕ Fin a) → Bool

def spinBit (b : Bool) : ℕ := if b then 1 else 0

def plusCount {a : ℕ} (s : Fin a → Bool) : ℕ := ∑ i, spinBit (s i)

def leftBlock {a : ℕ} (s : SpinConfig a) : Fin a → Bool := fun i => s (.inl i)

def rightBlock {a : ℕ} (s : SpinConfig a) : Fin a → Bool := fun i => s (.inr i)

def blockCounts {a : ℕ} (s : SpinConfig a) : ℕ × ℕ :=
  (plusCount (leftBlock s), plusCount (rightBlock s))

theorem plusCount_eq_card_filter {a : ℕ} (s : Fin a → Bool) :
    plusCount s = ((Finset.univ : Finset (Fin a)).filter (fun i => s i = true)).card := by
  unfold plusCount spinBit
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem plusCount_le {a : ℕ} (s : Fin a → Bool) : plusCount s ≤ a := by
  unfold plusCount
  calc
    _ ≤ ∑ _i : Fin a, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by cases s i <;> decide)
    _ = _ := by simp

theorem plusCount_update {a : ℕ} (s : Fin a → Bool) (i : Fin a) (b : Bool) :
    plusCount (Function.update s i b) + spinBit (s i) = plusCount s + spinBit b := by
  classical
  have hOld := Finset.sum_erase_add Finset.univ (f := fun j => spinBit (s j)) (Finset.mem_univ i)
  have hNew := Finset.sum_erase_add Finset.univ
    (f := fun j => spinBit (Function.update s i b j)) (Finset.mem_univ i)
  have hErase : ∑ j ∈ (Finset.univ : Finset (Fin a)).erase i,
      spinBit (Function.update s i b j) =
      ∑ j ∈ (Finset.univ : Finset (Fin a)).erase i, spinBit (s j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold plusCount
  rw [← hOld, ← hNew, hErase]
  simp only [Function.update_self]
  ac_rfl

private theorem leftBlock_update_left {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    leftBlock (Function.update s (.inl i) b) = Function.update (leftBlock s) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [leftBlock]
  · have h' : (Sum.inl j : Fin a ⊕ Fin a) ≠ Sum.inl i := fun hji => h (Sum.inl.inj hji)
    simp [leftBlock, Function.update_of_ne h, Function.update_of_ne h']

private theorem rightBlock_update_left {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    rightBlock (Function.update s (.inl i) b) = rightBlock s := by
  funext j
  simp [rightBlock, Function.update_of_ne]

private theorem leftBlock_update_right {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    leftBlock (Function.update s (.inr i) b) = leftBlock s := by
  funext j
  simp [leftBlock, Function.update_of_ne]

private theorem rightBlock_update_right {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    rightBlock (Function.update s (.inr i) b) = Function.update (rightBlock s) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rightBlock]
  · have h' : (Sum.inr j : Fin a ⊕ Fin a) ≠ Sum.inr i := fun hji => h (Sum.inr.inj hji)
    simp [rightBlock, Function.update_of_ne h, Function.update_of_ne h']

theorem blockCounts_update_left {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    blockCounts (Function.update s (.inl i) b) =
      (plusCount (Function.update (leftBlock s) i b), (blockCounts s).2) := by
  simp [blockCounts, leftBlock_update_left, rightBlock_update_left]

theorem blockCounts_update_right {a : ℕ} (s : SpinConfig a) (i : Fin a) (b : Bool) :
    blockCounts (Function.update s (.inr i) b) =
      ((blockCounts s).1, plusCount (Function.update (rightBlock s) i b)) := by
  simp [blockCounts, leftBlock_update_right, rightBlock_update_right]

theorem sum_by_spin {a : ℕ} (s : Fin a → Bool) (atPlus atMinus : ℝ) :
    (∑ i, if s i then atPlus else atMinus) =
      (plusCount s : ℝ) * atPlus + ((a - plusCount s : ℕ) : ℝ) * atMinus := by
  have hcast : (plusCount s : ℝ) = ∑ i, (spinBit (s i) : ℝ) := by
    simp [plusCount, Nat.cast_sum]
  calc
    _ = ∑ i, ((spinBit (s i) : ℝ) * (atPlus - atMinus) + atMinus) := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : s i <;> simp [ spinBit]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hcast, Nat.cast_sub (plusCount_le s)]
      simp
      ring

noncomputable section

/-- If the opposite side has `m` plus spins, the unnormalized weights
for a plus and a minus spin are respectively `q^m` and `q^(a-m)`. -/
def plusProbability (q : ℝ) (a m : ℕ) : ℝ := q^m / (q^m + q^(a-m))

theorem one_sub_plusProbability {q : ℝ} (hq : 0 < q) (a m : ℕ) :
    1 - plusProbability q a m = q^(a-m) / (q^m + q^(a-m)) := by
  have hden : 0 < q^m + q^(a-m) := by positivity
  unfold plusProbability
  field_simp [hden.ne']
  ring

theorem plusProbability_nonneg {q : ℝ} (hq : 0 < q) (a m : ℕ) :
    0 ≤ plusProbability q a m := by unfold plusProbability; positivity

theorem plusProbability_le_one {q : ℝ} (hq : 0 < q) (a m : ℕ) :
    plusProbability q a m ≤ 1 := by
  have h := one_sub_plusProbability hq a m
  have h' : 0 ≤ q^(a-m) / (q^m + q^(a-m)) := by positivity
  linarith

def siteHeatBath {a : ℕ} (q : ℝ) (f : SpinConfig a → ℝ) (s : SpinConfig a)
    (i : Fin a ⊕ Fin a) : ℝ :=
  let p := match i with
    | .inl _ => plusProbability q a (blockCounts s).2
    | .inr _ => plusProbability q a (blockCounts s).1
  p * f (Function.update s i true) + (1 - p) * f (Function.update s i false)

def randomHeatBath {a : ℕ} (q : ℝ) (f : SpinConfig a → ℝ) (s : SpinConfig a) : ℝ :=
  (∑ i : Fin a ⊕ Fin a, siteHeatBath q f s i) / (2 * a)

def leftUp (q : ℝ) (a x y : ℕ) : ℝ :=
  ((a - x : ℕ) : ℝ) * plusProbability q a y / (2 * a)

def leftDown (q : ℝ) (a x y : ℕ) : ℝ :=
  (x : ℝ) * (1 - plusProbability q a y) / (2 * a)

def rightUp (q : ℝ) (a x y : ℕ) : ℝ := leftUp q a y x

def rightDown (q : ℝ) (a x y : ℕ) : ℝ := leftDown q a y x

def hold (q : ℝ) (a x y : ℕ) : ℝ :=
  1 - (leftUp q a x y + leftDown q a x y + rightUp q a x y + rightDown q a x y)

/-- A coordinate can fall below zero only syntactically: natural subtraction
clamps it and the downward rate is zero there. The upward rate is zero at
the upper boundary, where the observable at the out-of-range index is unused. -/
def countHeatBath (q : ℝ) (a : ℕ) (g : ℕ × ℕ → ℝ) (c : ℕ × ℕ) : ℝ :=
  let (x, y) := c
  leftUp q a x y * g (x+1,y) + leftDown q a x y * g (x-1,y) +
    rightUp q a x y * g (x,y+1) + rightDown q a x y * g (x,y-1) +
    hold q a x y * g (x,y)

private theorem site_left_count_test {a : ℕ} (q : ℝ) (g : ℕ × ℕ → ℝ)
    (s : SpinConfig a) (i : Fin a) :
    let x := (blockCounts s).1
    let y := (blockCounts s).2
    let p := plusProbability q a y
    siteHeatBath q (fun s' => g (blockCounts s')) s (.inl i) =
      if leftBlock s i then p * g (x,y) + (1-p)*g (x-1,y)
      else p * g (x+1,y) + (1-p)*g (x,y) := by
  dsimp [siteHeatBath]
  rw [blockCounts_update_left, blockCounts_update_left]
  have hTrue := plusCount_update (leftBlock s) i true
  have hFalse := plusCount_update (leftBlock s) i false
  cases h : leftBlock s i
  · simp [h, spinBit] at hTrue hFalse
    simp [ hTrue, hFalse, blockCounts]
  · simp [h, spinBit] at hTrue hFalse
    have hMinus : plusCount (Function.update (leftBlock s) i false) =
        plusCount (leftBlock s) - 1 := by omega
    simp [ hTrue, hMinus, blockCounts]

private theorem site_right_count_test {a : ℕ} (q : ℝ) (g : ℕ × ℕ → ℝ)
    (s : SpinConfig a) (i : Fin a) :
    let x := (blockCounts s).1
    let y := (blockCounts s).2
    let p := plusProbability q a x
    siteHeatBath q (fun s' => g (blockCounts s')) s (.inr i) =
      if rightBlock s i then p * g (x,y) + (1-p)*g (x,y-1)
      else p * g (x,y+1) + (1-p)*g (x,y) := by
  dsimp [siteHeatBath]
  rw [blockCounts_update_right, blockCounts_update_right]
  have hTrue := plusCount_update (rightBlock s) i true
  have hFalse := plusCount_update (rightBlock s) i false
  cases h : rightBlock s i
  · simp [h, spinBit] at hTrue hFalse
    simp [ hTrue, hFalse, blockCounts]
  · simp [h, spinBit] at hTrue hFalse
    have hMinus : plusCount (Function.update (rightBlock s) i false) =
        plusCount (rightBlock s) - 1 := by omega
    simp [ hTrue, hMinus, blockCounts]

/-- The five count coefficients give the pushforward of each physical random
single-site update, as equality of Markov operators on all count tests. -/
theorem randomHeatBath_lumps {a : ℕ} (ha : 0 < a) (q : ℝ) (g : ℕ × ℕ → ℝ)
    (s : SpinConfig a) :
    randomHeatBath q (fun s' => g (blockCounts s')) s =
      countHeatBath q a g (blockCounts s) := by
  have ha₀ : (a : ℝ) ≠ 0 := by positivity
  unfold randomHeatBath
  rw [Fintype.sum_sum_type]
  simp_rw [site_left_count_test, site_right_count_test]
  rw [sum_by_spin, sum_by_spin]
  simp only [countHeatBath, blockCounts, hold, leftUp, leftDown, rightUp, rightDown]
  rw [Nat.cast_sub (plusCount_le _), Nat.cast_sub (plusCount_le _)]
  field_simp
  ring

theorem countHeatBath_row_sum (q : ℝ) (a x y : ℕ) :
    countHeatBath q a (fun _ => 1) (x,y) = 1 := by
  simp [countHeatBath, hold]

theorem hold_eq_probability {a x y : ℕ} (ha : 0 < a) (hx : x ≤ a) (hy : y ≤ a) (q : ℝ) :
    hold q a x y =
      ((x : ℝ)*plusProbability q a y + ((a-x : ℕ) : ℝ)*(1-plusProbability q a y) +
       (y : ℝ)*plusProbability q a x + ((a-y : ℕ) : ℝ)*(1-plusProbability q a x)) /
      (2*a) := by
  have ha₀ : (a : ℝ) ≠ 0 := by positivity
  unfold hold rightUp rightDown leftUp leftDown
  rw [Nat.cast_sub hx, Nat.cast_sub hy]
  field_simp
  ring

theorem countHeatBath_rates_nonnegative {a x y : ℕ} (ha : 0 < a)
    (hx : x ≤ a) (hy : y ≤ a) {q : ℝ} (hq : 0 < q) :
    0 ≤ leftUp q a x y ∧ 0 ≤ leftDown q a x y ∧ 0 ≤ rightUp q a x y ∧
      0 ≤ rightDown q a x y ∧ 0 ≤ hold q a x y := by
  have hpX := plusProbability_nonneg hq a x
  have hpY := plusProbability_nonneg hq a y
  have hmX : 0 ≤ 1 - plusProbability q a x := sub_nonneg.mpr (plusProbability_le_one hq a x)
  have hmY : 0 ≤ 1 - plusProbability q a y := sub_nonneg.mpr (plusProbability_le_one hq a y)
  rw [hold_eq_probability ha hx hy]
  unfold rightUp rightDown leftUp leftDown
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- The usual logistic odds form using the opposite spin sum as a signed exponent. -/
theorem plusProbability_logistic {q : ℝ} (hq : 0 < q) {a m : ℕ} (hm : m ≤ a) :
    plusProbability q a m = q ^ (2 * (m : ℤ) - (a : ℤ)) /
      (1 + q ^ (2 * (m : ℤ) - (a : ℤ))) := by
  have hExp : 2 * (m : ℤ) - (a : ℤ) = (m : ℤ) - ((a-m : ℕ) : ℤ) := by omega
  rw [hExp, zpow_sub₀ hq.ne', zpow_natCast, zpow_natCast]
  have hpow : 0 < q^(a-m) := pow_pos hq _
  have hsum : 0 < q^m + q^(a-m) := by positivity
  have hfrac : 0 < 1 + q^m / q^(a-m) := by positivity
  unfold plusProbability
  field_simp
  ring

/-- The weight of an individual configuration with these counts in odds notation. -/
def microWeight (q : ℝ) (a x y : ℕ) : ℝ := q^(x*y+(a-x)*(a-y))

theorem microWeight_swap (q : ℝ) (a x y : ℕ) :
    microWeight q a x y = microWeight q a y x := by
  unfold microWeight
  congr 1
  ring

def spinValue (b : Bool) : ℝ := if b then 1 else -1

/-- Interaction on exactly the edges across the two sides of the graph. -/
def isingEnergy {a : ℕ} (s : SpinConfig a) : ℝ :=
  ∑ i : Fin a, ∑ j : Fin a, spinValue (s (.inl i)) * spinValue (s (.inr j))

theorem isingEnergy_eq {a : ℕ} (s : SpinConfig a) :
    isingEnergy s =
      (2 * ((blockCounts s).1 : ℝ) - a) * (2 * ((blockCounts s).2 : ℝ) - a) := by
  have hs (v : Fin a → Bool) :
      (∑ i, spinValue (v i)) = 2 * (plusCount v : ℝ) - a := by
    unfold spinValue
    rw [sum_by_spin, Nat.cast_sub (plusCount_le _)]
    ring
  unfold isingEnergy
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ i, spinValue (leftBlock s i)) * (∑ j, spinValue (rightBlock s j)) = _
  rw [hs, hs]
  rfl

/-- The odds weight differs from the physical zero-field Gibbs weight by a
single constant independent of the spin configuration. -/
theorem microWeight_exp_eq_ising {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    microWeight (Real.exp (2*J)) a (blockCounts s).1 (blockCounts s).2 =
      Real.exp (J * (a : ℝ)^2) * Real.exp (J * isingEnergy s) := by
  rw [isingEnergy_eq, ← Real.exp_add]
  unfold microWeight
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  change (↑(plusCount (leftBlock s)) * ↑(plusCount (rightBlock s)) +
    ↑(a - plusCount (leftBlock s)) * ↑(a - plusCount (rightBlock s))) * (2*J) = _
  rw [Nat.cast_sub (plusCount_le (leftBlock s)), Nat.cast_sub (plusCount_le (rightBlock s))]
  simp only [blockCounts]
  ring

private theorem microWeight_adjacent {q : ℝ} {a x y : ℕ} (hx : x < a) :
    let common := q^(x*y + (a-(x+1))*(a-y))
    microWeight q a (x+1) y = q^y * common ∧
      microWeight q a x y = q^(a-y) * common := by
  dsimp
  unfold microWeight
  simp only [← pow_add]
  constructor
  · congr 1
    ring
  · have hsub : a - x = (a - (x+1)) + 1 := by omega
    nth_rw 1 [hsub]
    congr 1
    ring

theorem plusProbability_eq_weight_ratio {q : ℝ} (hq : 0 < q) {a x y : ℕ} (hx : x < a) :
    plusProbability q a y =
      microWeight q a (x+1) y / (microWeight q a (x+1) y + microWeight q a x y) := by
  obtain ⟨hPlus, hMinus⟩ := microWeight_adjacent (q := q) (y := y) hx
  rw [hPlus, hMinus, ← add_mul]
  unfold plusProbability
  rw [mul_div_mul_right _ _ (pow_pos hq _).ne']

private theorem update_plus_minus {a : ℕ} (v : Fin a → Bool) (i : Fin a) :
    plusCount (Function.update v i true) = plusCount (Function.update v i false) + 1 := by
  have hp := plusCount_update v i true
  have hm := plusCount_update v i false
  simp only [spinBit, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hp hm
  omega

/-- Normalized Gibbs weight of the plus state in the two-element conditional
fiber of an arbitrary physical spin update. -/
theorem site_plusProbability_eq_conditional {q : ℝ} (hq : 0 < q) {a : ℕ}
    (s : SpinConfig a) (i : Fin a ⊕ Fin a) :
    (match i with
      | .inl _ => plusProbability q a (blockCounts s).2
      | .inr _ => plusProbability q a (blockCounts s).1) =
    let bcPlus := blockCounts (Function.update s i true)
    let bcMinus := blockCounts (Function.update s i false)
    microWeight q a bcPlus.1 bcPlus.2 /
      (microWeight q a bcPlus.1 bcPlus.2 + microWeight q a bcMinus.1 bcMinus.2) := by
  cases i with
  | inl i =>
    dsimp
    rw [blockCounts_update_left, blockCounts_update_left]
    dsimp only
    rw [update_plus_minus]
    apply plusProbability_eq_weight_ratio hq
    have hle := plusCount_le (Function.update (leftBlock s) i true)
    rw [update_plus_minus] at hle
    omega
  | inr i =>
    dsimp
    rw [blockCounts_update_right, blockCounts_update_right]
    dsimp only
    rw [update_plus_minus]
    rw [microWeight_swap q a (blockCounts s).1, microWeight_swap q a (blockCounts s).1]
    apply plusProbability_eq_weight_ratio hq
    have hle := plusCount_le (Function.update (rightBlock s) i true)
    rw [update_plus_minus] at hle
    omega

/-- Unnormalized macrostate mass after multiplying by both binomial multiplicities. -/
def randomCountWeight (q : ℝ) (a x y : ℕ) : ℝ :=
  (a.choose x : ℝ) * (a.choose y : ℝ) * microWeight q a x y

theorem randomCountWeight_swap (q : ℝ) (a x y : ℕ) :
    randomCountWeight q a x y = randomCountWeight q a y x := by
  unfold randomCountWeight
  rw [microWeight_swap q a x y, mul_comm (a.choose x : ℝ) (a.choose y : ℝ)]

theorem randomCountWeight_pos {q : ℝ} (hq : 0 < q) {a x y : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) : 0 < randomCountWeight q a x y := by
  have hcx : 0 < (a.choose x : ℝ) := by exact_mod_cast Nat.choose_pos hx
  have hcy : 0 < (a.choose y : ℝ) := by exact_mod_cast Nat.choose_pos hy
  unfold randomCountWeight microWeight
  positivity

/-- Detailed balance across a horizontal count edge, with unnormalized masses. -/
theorem randomCount_left_detailedBalance {q : ℝ} (hq : 0 < q) {a x y : ℕ} (hx : x < a) :
    randomCountWeight q a x y * leftUp q a x y =
      randomCountWeight q a (x+1) y * leftDown q a (x+1) y := by
  have hChoose :
      (a.choose (x+1) : ℝ) * ((x+1 : ℕ) : ℝ) =
        (a.choose x : ℝ) * ((a-x : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq a x
  obtain ⟨hPlus, hMinus⟩ := microWeight_adjacent (q := q) (y := y) hx
  let common := (a.choose y : ℝ) * q^(x*y+(a-(x+1))*(a-y)) *
    q^y * q^(a-y) / (q^y+q^(a-y)) / (2*a)
  unfold randomCountWeight leftUp leftDown
  rw [hPlus, hMinus, one_sub_plusProbability hq]
  unfold plusProbability
  calc
    _ = ((a.choose x : ℝ) * ((a-x : ℕ) : ℝ)) * common := by dsimp [common]; ring
    _ = ((a.choose (x+1) : ℝ) * ((x+1 : ℕ) : ℝ)) * common := by rw [hChoose]
    _ = _ := by dsimp [common]; ring

theorem randomCount_right_detailedBalance {q : ℝ} (hq : 0 < q) {a x y : ℕ} (hy : y < a) :
    randomCountWeight q a x y * rightUp q a x y =
      randomCountWeight q a x (y+1) * rightDown q a x (y+1) := by
  rw [randomCountWeight_swap q a x y, randomCountWeight_swap q a x (y+1)]
  exact randomCount_left_detailedBalance hq hy

abbrev CountState (a : ℕ) := Fin (a+1) × Fin (a+1)

def naturalCount {a : ℕ} (c : CountState a) : ℕ × ℕ := (c.1.val, c.2.val)

def finiteBlockCounts {a : ℕ} (s : SpinConfig a) : CountState a :=
  (⟨(blockCounts s).1, Nat.lt_succ_of_le (plusCount_le (leftBlock s))⟩,
   ⟨(blockCounts s).2, Nat.lt_succ_of_le (plusCount_le (rightBlock s))⟩)

theorem naturalCount_finiteBlockCounts {a : ℕ} (s : SpinConfig a) :
    naturalCount (finiteBlockCounts s) = blockCounts s := rfl

/-- Count transition matrix evaluated on a destination-state indicator. -/
def countTransition (q : ℝ) (a : ℕ) (c c' : ℕ × ℕ) : ℝ :=
  countHeatBath q a (fun w => if w = c' then 1 else 0) c

def finiteCountTransition {a : ℕ} (q : ℝ) (c c' : CountState a) : ℝ :=
  countTransition q a (naturalCount c) (naturalCount c')

theorem countTransition_nonneg {a x y : ℕ} (ha : 0 < a) (hx : x ≤ a) (hy : y ≤ a)
    {q : ℝ} (hq : 0 < q) (c' : ℕ × ℕ) :
    0 ≤ countTransition q a (x,y) c' := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := countHeatBath_rates_nonnegative ha hx hy hq
  unfold countTransition countHeatBath
  positivity

private theorem countIndicator_sum (a : ℕ) (d : ℕ × ℕ) :
    (∑ c' : CountState a, if d = naturalCount c' then (1 : ℝ) else 0) =
      if d.1 ≤ a ∧ d.2 ≤ a then 1 else 0 := by
  classical
  by_cases h : d.1 ≤ a ∧ d.2 ≤ a
  · let c : CountState a := (⟨d.1, Nat.lt_succ_of_le h.1⟩, ⟨d.2, Nat.lt_succ_of_le h.2⟩)
    have hc : naturalCount c = d := rfl
    have hInj : Function.Injective (@naturalCount a) := by
      intro x y hxy
      exact Prod.ext (Fin.ext (congrArg Prod.fst hxy)) (Fin.ext (congrArg Prod.snd hxy))
    have hIff (c' : CountState a) : d = naturalCount c' ↔ c' = c := by
      rw [← hc]
      exact ⟨fun he => (hInj he).symm, fun he => congrArg naturalCount he.symm⟩
    simp_rw [hIff]
    simp [h]
  · have hNe (c' : CountState a) : d ≠ naturalCount c' := by
      intro hEq
      apply h
      rw [hEq]
      exact ⟨Nat.le_of_lt_succ c'.1.isLt, Nat.le_of_lt_succ c'.2.isLt⟩
    simp [h, hNe]

theorem finiteCountTransition_row_sum {a : ℕ} (q : ℝ) (c : CountState a) :
    ∑ c' : CountState a, finiteCountTransition q c c' = 1 := by
  obtain ⟨⟨x,hx0⟩,⟨y,hy0⟩⟩ := c
  have hx : x ≤ a := Nat.le_of_lt_succ hx0
  have hy : y ≤ a := Nat.le_of_lt_succ hy0
  change (∑ c' : CountState a, countHeatBath q a
    (fun w => if w = naturalCount c' then 1 else 0) (x,y)) = 1
  simp only [countHeatBath]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [countIndicator_sum, countIndicator_sum, countIndicator_sum,
    countIndicator_sum, countIndicator_sum]
  have hxRate : leftUp q a x y * (if (x+1) ≤ a ∧ y ≤ a then 1 else 0) =
      leftUp q a x y := by
    by_cases h : x+1 ≤ a
    · simp [h,hy]
    · have he : x = a := by omega
      simp [he,leftUp]
  have hyRate : rightUp q a x y * (if x ≤ a ∧ (y+1) ≤ a then 1 else 0) =
      rightUp q a x y := by
    by_cases h : y+1 ≤ a
    · simp [h,hx]
    · have he : y = a := by omega
      simp [he,rightUp,leftUp]
  change leftUp q a x y * (if x+1 ≤ a ∧ y ≤ a then 1 else 0) +
    leftDown q a x y * (if x-1 ≤ a ∧ y ≤ a then 1 else 0) +
    rightUp q a x y * (if x ≤ a ∧ y+1 ≤ a then 1 else 0) +
    rightDown q a x y * (if x ≤ a ∧ y-1 ≤ a then 1 else 0) +
    hold q a x y * (if x ≤ a ∧ y ≤ a then 1 else 0) = 1
  rw [hxRate, hyRate]
  have hx' : x-1 ≤ a := (Nat.sub_le x 1).trans hx
  have hy' : y-1 ≤ a := (Nat.sub_le y 1).trans hy
  simp [hx, hy, hx', hy', hold]

theorem finiteCountTransition_nonneg {a : ℕ} (ha : 0 < a) {q : ℝ} (hq : 0 < q)
    (c c' : CountState a) : 0 ≤ finiteCountTransition q c c' :=
  countTransition_nonneg ha (Nat.le_of_lt_succ c.1.isLt) (Nat.le_of_lt_succ c.2.isLt)
    hq (naturalCount c')

/-- The physical single-site scan pushes forward to each finite count row. -/
theorem finiteCountTransition_is_pushforward {a : ℕ} (ha : 0 < a) (q : ℝ) (s : SpinConfig a)
    (c' : CountState a) :
    randomHeatBath q (fun s' => if finiteBlockCounts s' = c' then 1 else 0) s =
      finiteCountTransition q (finiteBlockCounts s) c' := by
  have hIff (s' : SpinConfig a) :
      finiteBlockCounts s' = c' ↔ blockCounts s' = naturalCount c' := by
    constructor
    · intro h
      simpa [naturalCount_finiteBlockCounts] using congrArg naturalCount h
    · intro h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  simp_rw [hIff]
  rw [randomHeatBath_lumps ha q (fun d => if d = naturalCount c' then 1 else 0) s,
    finiteCountTransition, naturalCount_finiteBlockCounts]
  rfl

theorem countTransition_leftUp (q : ℝ) (a x y : ℕ) :
    countTransition q a (x,y) (x+1,y) = leftUp q a x y := by
  have hX : x-1 ≠ x+1 := by omega
  simp [countTransition, countHeatBath, hX]

theorem countTransition_leftDown (q : ℝ) (a x y : ℕ) (hx : 0 < x) :
    countTransition q a (x,y) (x-1,y) = leftDown q a x y := by
  have hX : x ≠ x-1 := by omega
  have hX' : x+1 ≠ x-1 := by omega
  simp [countTransition, countHeatBath, hX, hX']

theorem countTransition_rightUp (q : ℝ) (a x y : ℕ) :
    countTransition q a (x,y) (x,y+1) = rightUp q a x y := by
  have hY : y-1 ≠ y+1 := by omega
  simp [countTransition, countHeatBath, hY]

theorem countTransition_rightDown (q : ℝ) (a x y : ℕ) (hy : 0 < y) :
    countTransition q a (x,y) (x,y-1) = rightDown q a x y := by
  have hY : y ≠ y-1 := by omega
  have hY' : y+1 ≠ y-1 := by omega
  simp [countTransition, countHeatBath, hY, hY']

private theorem leftDown_mul_indicator_self (q : ℝ) (a x : ℕ) (y : ℕ) :
    leftDown q a x y * (if (x-1,y) = (x,y) then 1 else 0) = 0 := by
  by_cases h : x=0
  · simp [h, leftDown]
  · have hX : x-1 ≠ x := by omega
    simp [hX]

theorem countTransition_hold (q : ℝ) (a x y : ℕ) :
    countTransition q a (x,y) (x,y) = hold q a x y := by
  have hY : rightDown q a x y * (if (x,y-1) = (x,y) then 1 else 0) = 0 := by
    simpa [rightDown] using leftDown_mul_indicator_self q a y x
  unfold countTransition countHeatBath
  dsimp only
  rw [leftDown_mul_indicator_self, hY]
  simp

theorem countTransition_nonadjacent (q : ℝ) (a x y : ℕ) (c' : ℕ × ℕ)
    (hUpL : (x+1,y) ≠ c') (hDownL : (x-1,y) ≠ c')
    (hUpR : (x,y+1) ≠ c') (hDownR : (x,y-1) ≠ c') (hHold : (x,y) ≠ c') :
    countTransition q a (x,y) c' = 0 := by
  simp [countTransition, countHeatBath, hUpL, hDownL, hUpR, hDownR, hHold]

theorem countTransition_left_detailedBalance {q : ℝ} (hq : 0 < q)
    {a x y : ℕ} (hx : x < a) :
    randomCountWeight q a x y * countTransition q a (x,y) (x+1,y) =
      randomCountWeight q a (x+1) y * countTransition q a (x+1,y) (x,y) := by
  rw [countTransition_leftUp]
  have hd := countTransition_leftDown q a (x+1) y (by omega)
  rw [Nat.add_sub_cancel] at hd
  rw [hd]
  exact randomCount_left_detailedBalance hq hx

theorem countTransition_right_detailedBalance {q : ℝ} (hq : 0 < q)
    {a x y : ℕ} (hy : y < a) :
    randomCountWeight q a x y * countTransition q a (x,y) (x,y+1) =
      randomCountWeight q a x (y+1) * countTransition q a (x,y+1) (x,y) := by
  rw [countTransition_rightUp]
  have hd := countTransition_rightDown q a x (y+1) (by omega)
  rw [Nat.add_sub_cancel] at hd
  rw [hd]
  exact randomCount_right_detailedBalance hq hy

end

#print axioms plusCount_eq_card_filter
#print axioms plusCount_update
#print axioms plusProbability_logistic
#print axioms microWeight_exp_eq_ising
#print axioms site_plusProbability_eq_conditional
#print axioms randomHeatBath_lumps
#print axioms countHeatBath_rates_nonnegative
#print axioms finiteCountTransition_nonneg
#print axioms finiteCountTransition_row_sum
#print axioms finiteCountTransition_is_pushforward
#print axioms countTransition_leftUp
#print axioms countTransition_leftDown
#print axioms countTransition_rightUp
#print axioms countTransition_rightDown
#print axioms countTransition_hold
#print axioms countTransition_nonadjacent
#print axioms countTransition_left_detailedBalance
#print axioms countTransition_right_detailedBalance

end ATUF.PC652

end Portable_ATUF_PC652RandomCount

/- Source ATUF_PC652CountGibbs.lean -/
section Portable_ATUF_PC652CountGibbs

/-! Block conditionals, the induced count kernel, and its reversible Gibbs law. -/

namespace ATUF.PC652

open scoped BigOperators
open Finset

noncomputable section

def blockSpinSupport {a : ℕ} (s : Fin a → Bool) : Finset (Fin a) :=
  univ.filter fun i => s i = true

def blockPlusCount {a : ℕ} (s : Fin a → Bool) : Fin (a + 1) :=
  ⟨(blockSpinSupport s).card, Nat.lt_succ_of_le (by
    unfold blockSpinSupport
    simpa using card_filter_le (s := (univ : Finset (Fin a))) (fun i => s i = true))⟩

def blockMagnetization {a : ℕ} (s : Fin a → Bool) : ℝ := ∑ i, spinValue (s i)

def countMagnetization {a : ℕ} (j : Fin (a + 1)) : ℝ := 2 * (j.val : ℝ) - a

theorem blockMagnetization_eq_count {a : ℕ} (s : Fin a → Bool) :
    blockMagnetization s = countMagnetization (blockPlusCount s) := by
  have hSpin (b : Bool) : spinValue b = 2 * (if b = true then (1 : ℝ) else 0) - 1 := by
    cases b <;> norm_num [spinValue]
  simp_rw [blockMagnetization, hSpin, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [countMagnetization, blockPlusCount, blockSpinSupport]

theorem countMagnetization_injective (a : ℕ) :
    Function.Injective (countMagnetization (a := a)) := by
  intro i j h
  apply Fin.ext
  unfold countMagnetization at h
  exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)

def bipartiteWeight {a : ℕ} (J : ℝ) (s t : Fin a → Bool) : ℝ :=
  Real.exp (∑ i, ∑ j, J * spinValue (s i) * spinValue (t j))

theorem bipartiteWeight_eq_magnetization {a : ℕ} (J : ℝ) (s t : Fin a → Bool) :
    bipartiteWeight J s t = Real.exp (J * blockMagnetization s * blockMagnetization t) := by
  unfold bipartiteWeight blockMagnetization
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum]

def blockSingleProbability (x : ℝ) (b : Bool) : ℝ :=
  Real.exp (x * spinValue b) / (Real.exp x + Real.exp (-x))

def blockGibbsConditional {a : ℕ} (J : ℝ) (s t : Fin a → Bool) : ℝ :=
  bipartiteWeight J s t / ∑ v : Fin a → Bool, bipartiteWeight J s v

theorem blockPartition_eq_power {a : ℕ} (J : ℝ) (s : Fin a → Bool) :
    (∑ t : Fin a → Bool, bipartiteWeight J s t) =
      (Real.exp (J * blockMagnetization s) + Real.exp (-(J * blockMagnetization s))) ^ a := by
  calc
    _ = ∑ t : Fin a → Bool, ∏ i, Real.exp (J * blockMagnetization s * spinValue (t i)) := by
      apply sum_congr rfl
      intro t ht
      rw [bipartiteWeight_eq_magnetization,
        show blockMagnetization t = ∑ i, spinValue (t i) by rfl, mul_sum, Real.exp_sum]
    _ = (∑ b : Bool, Real.exp (J * blockMagnetization s * spinValue b)) ^ a :=
      (Fintype.sum_pow (fun b : Bool => Real.exp (J * blockMagnetization s * spinValue b)) a).symm
    _ = _ := by simp [ spinValue]

/-- The block conditional under all complete-bipartite couplings is the
product of the single-spin conditionals. -/
theorem blockGibbsConditional_eq_prod {a : ℕ} (J : ℝ) (s t : Fin a → Bool) :
    blockGibbsConditional J s t =
      ∏ i, blockSingleProbability (J * blockMagnetization s) (t i) := by
  unfold blockGibbsConditional blockSingleProbability
  rw [blockPartition_eq_power, bipartiteWeight_eq_magnetization,
    show blockMagnetization t = ∑ i, spinValue (t i) by rfl,
    mul_sum, Real.exp_sum, prod_div_distrib]
  simp

theorem blockSingleProbability_true (x : ℝ) :
    blockSingleProbability x true = 1 / (1 + Real.exp (-2 * x)) := by
  have hx : 0 < Real.exp x := Real.exp_pos _
  have hy : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have hExp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold blockSingleProbability
  rw [show spinValue true = 1 by rfl, mul_one]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [mul_add, mul_one, hExp, one_mul]

theorem blockSingleProbability_false (x : ℝ) :
    blockSingleProbability x false = 1 - blockSingleProbability x true := by
  apply eq_sub_iff_add_eq.mpr
  unfold blockSingleProbability
  simp only [show spinValue true = 1 by rfl, show spinValue false = -1 by rfl,
    mul_one, mul_neg, ← add_div]
  rw [add_comm (Real.exp (-x)), div_self (by positivity)]

def countChoose {a : ℕ} (i : Fin (a + 1)) : ℝ := (Nat.choose a i.val : ℝ)

theorem countChoose_pos {a : ℕ} (i : Fin (a + 1)) : 0 < countChoose i :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))

def countOppWeight {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) : ℝ :=
  countChoose j * Real.exp (J * countMagnetization i * countMagnetization j)

def countRowMass {a : ℕ} (J : ℝ) (i : Fin (a + 1)) : ℝ :=
  ∑ j, countOppWeight J i j

theorem countRowMass_pos {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    0 < countRowMass J i := by
  unfold countRowMass
  exact sum_pos (fun j _ => mul_pos (countChoose_pos j) (Real.exp_pos _)) univ_nonempty

def bulkCountConditional {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) : ℝ :=
  countOppWeight J i j / countRowMass J i

theorem bulkCountConditional_pos {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    0 < bulkCountConditional J i j :=
  div_pos (mul_pos (countChoose_pos j) (Real.exp_pos _)) (countRowMass_pos J i)

theorem bulkCountConditional_sum {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    (∑ j, bulkCountConditional J i j) = 1 := by
  unfold bulkCountConditional
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← countRowMass, mul_inv_cancel₀ (countRowMass_pos J i).ne']

theorem blockPlusCount_fiber_card {a : ℕ} (j : Fin (a + 1)) :
    Fintype.card {t : Fin a → Bool // blockPlusCount t = j} = Nat.choose a j.val := by
  classical
  let e : {t : Fin a → Bool // blockPlusCount t = j} ≃ ↑(univ.powersetCard j.val : Finset (Finset (Fin a))) :=
    { toFun := fun t => ⟨blockSpinSupport t.val, mem_powersetCard.mpr
        ⟨subset_univ _, congrArg Fin.val t.property⟩⟩
      invFun := fun u => ⟨fun i => decide (i ∈ u.val), by
        apply Fin.ext
        change (blockSpinSupport (fun i => decide (i ∈ u.val))).card = j.val
        have hSupport : blockSpinSupport (fun i => decide (i ∈ u.val)) = u.val := by
          ext i
          simp [blockSpinSupport]
        rw [hSupport]
        exact (mem_powersetCard.mp u.property).2⟩
      left_inv := by
        intro t
        apply Subtype.ext
        funext i
        cases h : t.val i <;> simp [blockSpinSupport, h]
      right_inv := by
        intro u
        apply Subtype.ext
        ext i
        simp [blockSpinSupport] }
  calc
    _ = Fintype.card ↑(univ.powersetCard j.val : Finset (Finset (Fin a))) := Fintype.card_congr e
    _ = _ := by simp

theorem block_fiber_weight_sum {a : ℕ} (J : ℝ) (s : Fin a → Bool) (j : Fin (a + 1)) :
    (∑ t : {t : Fin a → Bool // blockPlusCount t = j}, bipartiteWeight J s t.val) =
      countOppWeight J (blockPlusCount s) j := by
  have hWeight (t : {t : Fin a → Bool // blockPlusCount t = j}) :
      bipartiteWeight J s t.val =
        Real.exp (J * countMagnetization (blockPlusCount s) * countMagnetization j) := by
    rw [bipartiteWeight_eq_magnetization, blockMagnetization_eq_count, blockMagnetization_eq_count,
      t.property]
  simp_rw [hWeight]
  rw [sum_const, card_univ, blockPlusCount_fiber_card, nsmul_eq_mul]
  rfl

theorem countRowMass_eq_blockPartition {a : ℕ} (J : ℝ) (s : Fin a → Bool) :
    countRowMass J (blockPlusCount s) = ∑ t : Fin a → Bool, bipartiteWeight J s t := by
  calc
    _ = ∑ j : Fin (a + 1), ∑ t : {t : Fin a → Bool // blockPlusCount t = j},
        bipartiteWeight J s t.val := by simp_rw [block_fiber_weight_sum, countRowMass]
    _ = _ := Fintype.sum_fiberwise blockPlusCount (bipartiteWeight J s)

/-- The macro conditional is the sum of the exact micro conditionals in its
target count fiber. -/
theorem blockGibbsConditional_lumps {a : ℕ} (J : ℝ) (s : Fin a → Bool) (j : Fin (a + 1)) :
    (∑ t : {t : Fin a → Bool // blockPlusCount t = j}, blockGibbsConditional J s t.val) =
      bulkCountConditional J (blockPlusCount s) j := by
  unfold blockGibbsConditional bulkCountConditional
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, block_fiber_weight_sum, countRowMass_eq_blockPartition]

theorem countRowMass_eq_power {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    countRowMass J i =
      (Real.exp (J * countMagnetization i) + Real.exp (-(J * countMagnetization i))) ^ a := by
  have hCard : 0 < Fintype.card {s : Fin a → Bool // blockPlusCount s = i} := by
    rw [blockPlusCount_fiber_card]
    exact Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp hCard
  simpa only [blockMagnetization_eq_count, s.property] using
    (countRowMass_eq_blockPartition J s.val).trans (blockPartition_eq_power J s.val)

theorem bulkCountConditional_eq_binomial {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    bulkCountConditional J i j = countChoose j *
      blockSingleProbability (J * countMagnetization i) true ^ j.val *
      blockSingleProbability (J * countMagnetization i) false ^ (a - j.val) := by
  have hj : j.val ≤ a := Nat.le_of_lt_succ j.isLt
  have hExp : J * countMagnetization i * countMagnetization j =
      (j.val : ℝ) * (J * countMagnetization i) +
        ((a - j.val : ℕ) : ℝ) * (-(J * countMagnetization i)) := by
    rw [Nat.cast_sub hj]
    unfold countMagnetization
    ring
  unfold bulkCountConditional countOppWeight blockSingleProbability
  rw [countRowMass_eq_power, hExp, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  simp only [show spinValue true = 1 by rfl, show spinValue false = -1 by rfl,
    mul_one, mul_neg, div_pow]
  rw [mul_div_assoc, mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj]

def countJointWeight {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) : ℝ :=
  countChoose i * countOppWeight J i j

theorem countJointWeight_symm {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    countJointWeight J i j = countJointWeight J j i := by
  unfold countJointWeight countOppWeight
  rw [show J * countMagnetization i * countMagnetization j =
      J * countMagnetization j * countMagnetization i by ring]
  ring

theorem countJointWeight_eq_micro_fibers {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    (∑ s : {s : Fin a → Bool // blockPlusCount s = i},
      ∑ t : {t : Fin a → Bool // blockPlusCount t = j}, bipartiteWeight J s.val t.val) =
      countJointWeight J i j := by
  simp_rw [block_fiber_weight_sum]
  have h (s : {s : Fin a → Bool // blockPlusCount s = i}) :
      countOppWeight J (blockPlusCount s.val) j = countOppWeight J i j := by
    rw [s.property]
  simp_rw [h]
  rw [sum_const, card_univ, blockPlusCount_fiber_card, nsmul_eq_mul]
  rfl

def countPartition {a : ℕ} (J : ℝ) : ℝ :=
  ∑ i : Fin (a + 1), countChoose i * countRowMass J i

theorem countPartition_pos (a : ℕ) (J : ℝ) : 0 < countPartition (a := a) J := by
  unfold countPartition
  exact sum_pos (fun i _ => mul_pos (countChoose_pos i) (countRowMass_pos J i)) univ_nonempty

def bipartitePartition (a : ℕ) (J : ℝ) : ℝ :=
  ∑ s : Fin a → Bool, ∑ t : Fin a → Bool, bipartiteWeight J s t

theorem block_first_fiber_weight_sum {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    (∑ s : {s : Fin a → Bool // blockPlusCount s = i}, ∑ t, bipartiteWeight J s.val t) =
      countChoose i * countRowMass J i := by
  simp_rw [← countRowMass_eq_blockPartition]
  have h (s : {s : Fin a → Bool // blockPlusCount s = i}) :
      countRowMass J (blockPlusCount s.val) = countRowMass J i := by
    rw [s.property]
  simp_rw [h]
  rw [sum_const, card_univ, blockPlusCount_fiber_card, nsmul_eq_mul]
  rfl

theorem bipartitePartition_eq_countPartition (a : ℕ) (J : ℝ) :
    bipartitePartition a J = countPartition (a := a) J := by
  unfold bipartitePartition countPartition
  rw [← Fintype.sum_fiberwise blockPlusCount
    (fun s : Fin a → Bool => ∑ t, bipartiteWeight J s t)]
  simp_rw [block_first_fiber_weight_sum]

def countStationary {a : ℕ} (J : ℝ) (i : Fin (a + 1)) : ℝ :=
  countChoose i * countRowMass J i / countPartition (a := a) J

theorem countStationary_eq_micro_marginal {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    (∑ s : {s : Fin a → Bool // blockPlusCount s = i},
      ∑ t, bipartiteWeight J s.val t / bipartitePartition a J) = countStationary J i := by
  unfold countStationary
  simp_rw [bipartitePartition_eq_countPartition, div_eq_mul_inv, ← sum_mul]
  rw [block_first_fiber_weight_sum]

theorem countStationary_pos {a : ℕ} (J : ℝ) (i : Fin (a + 1)) : 0 < countStationary J i :=
  div_pos (mul_pos (countChoose_pos i) (countRowMass_pos J i)) (countPartition_pos a J)

theorem countStationary_sum (a : ℕ) (J : ℝ) :
    (∑ i : Fin (a + 1), countStationary J i) = 1 := by
  unfold countStationary
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← countPartition, mul_inv_cancel₀ (countPartition_pos a J).ne']

theorem countConditional_conductance {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    countStationary J i * bulkCountConditional J i j =
      countJointWeight J i j / countPartition (a := a) J := by
  unfold countStationary bulkCountConditional countJointWeight
  calc
    _ = (countChoose i * (countRowMass J i * (countOppWeight J i j / countRowMass J i))) /
        countPartition (a := a) J := by ring
    _ = _ := by rw [mul_div_cancel₀ _ (countRowMass_pos J i).ne']

theorem countConditional_detailedBalance {a : ℕ} (J : ℝ) (i j : Fin (a + 1)) :
    countStationary J i * bulkCountConditional J i j =
      countStationary J j * bulkCountConditional J j i := by
  rw [countConditional_conductance, countConditional_conductance, countJointWeight_symm]

theorem countStationary_invariant {a : ℕ} (J : ℝ) (j : Fin (a + 1)) :
    (∑ i, countStationary J i * bulkCountConditional J i j) = countStationary J j := by
  simp_rw [countConditional_detailedBalance J _ j]
  rw [← mul_sum, bulkCountConditional_sum, mul_one]

def countKernelQuadratic {a : ℕ} (J : ℝ) (f : Fin (a + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (countStationary J i * bulkCountConditional J i j) * f i * f j

theorem countKernelQuadratic_eq_weighted_dot {a : ℕ} (J : ℝ) (f : Fin (a + 1) → ℝ) :
    countKernelQuadratic J f =
      ∑ i, (countStationary J i * f i) * ∑ j, bulkCountConditional J i j * f j := by
  unfold countKernelQuadratic
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

theorem countKernelQuadratic_eq_exp {a : ℕ} (J : ℝ) (f : Fin (a + 1) → ℝ) :
    countKernelQuadratic J f =
      (∑ i, ∑ j, (countChoose i * f i) * (countChoose j * f j) *
        Real.exp (J * countMagnetization i * countMagnetization j)) /
        countPartition (a := a) J := by
  unfold countKernelQuadratic
  simp_rw [countConditional_conductance, div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  unfold countJointWeight countOppWeight
  ring

theorem countKernelQuadratic_nonneg {a : ℕ} (J : ℝ) (hJ : 0 ≤ J)
    (f : Fin (a + 1) → ℝ) : 0 ≤ countKernelQuadratic J f := by
  rw [countKernelQuadratic_eq_exp]
  exact div_nonneg (exponential_kernel_quadratic_nonneg J hJ countMagnetization
    (fun i => countChoose i * f i)) (countPartition_pos a J).le

theorem countKernelQuadratic_pos {a : ℕ} (J : ℝ) (hJ : 0 < J)
    (f : Fin (a + 1) → ℝ) (hNonzero : ∃ i, f i ≠ 0) :
    0 < countKernelQuadratic J f := by
  rw [countKernelQuadratic_eq_exp]
  refine div_pos (exponential_kernel_quadratic_pos J hJ countMagnetization
    (fun i => countChoose i * f i) (countMagnetization_injective a) ?_)
    (countPartition_pos a J)
  obtain ⟨i, hi⟩ := hNonzero
  exact ⟨i, mul_ne_zero (countChoose_pos i).ne' hi⟩

end

#print axioms bipartiteWeight_eq_magnetization
#print axioms blockGibbsConditional_eq_prod
#print axioms blockPlusCount_fiber_card
#print axioms blockGibbsConditional_lumps
#print axioms bulkCountConditional_eq_binomial
#print axioms countJointWeight_eq_micro_fibers
#print axioms countStationary_eq_micro_marginal
#print axioms countConditional_detailedBalance
#print axioms countStationary_invariant
#print axioms countKernelQuadratic_eq_weighted_dot
#print axioms countKernelQuadratic_pos

end ATUF.PC652

end Portable_ATUF_PC652CountGibbs

/- Source ATUF_PC652CountFiberTV.lean -/
section Portable_ATUF_PC652CountFiberTV

namespace ATUF.PC652

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Apply a finite kernel to a row of weights. The source index is first. -/
noncomputable def applyCountFiberKernel (K : A → B → ℝ) (p : A → ℝ) (y : B) : ℝ :=
  ∑ x, p x * K x y

/-- A nonnegative row-stochastic kernel contracts finite total variation. -/
theorem finiteTotalVariation_applyKernel_le (K : A → B → ℝ)
    (hpos : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) (p q : A → ℝ) :
    finiteTotalVariation (applyCountFiberKernel K p) (applyCountFiberKernel K q) ≤
      finiteTotalVariation p q := by
  unfold finiteTotalVariation
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
  simp only [applyCountFiberKernel, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    (∑ y, |∑ x, (p x - q x) * K x y|) ≤ ∑ y, ∑ x, |(p x - q x) * K x y| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| * (∑ y, K x y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hpos x y)]
    _ = ∑ x, |p x - q x| := by simp [hrow]

omit [Fintype B] in
/-- Only the row indexed by the count of a configuration contributes to
the lifted weight at that configuration. -/
theorem applyCountFiberKernel_at_count (count : B → A) (K : A → B → ℝ)
    (hsupport : ∀ x y, count y ≠ x → K x y = 0) (p : A → ℝ) (y : B) :
    applyCountFiberKernel K p y = p (count y) * K (count y) y := by
  classical
  unfold applyCountFiberKernel
  apply Finset.sum_eq_single (count y)
  · intro x _ hx
    rw [hsupport x y hx.symm, mul_zero]
  · simp

/-- Applying the deterministic count map recovers the original count
weights from a normalized lift supported on the count fibers. -/
theorem applyCountFiberKernel_count_left_inverse [DecidableEq A]
    (count : B → A) (K : A → B → ℝ)
    (hsupport : ∀ x y, count y ≠ x → K x y = 0)
    (hrow : ∀ x, ∑ y, K x y = 1) (p : A → ℝ) :
    applyCountFiberKernel (fun y x => if count y = x then 1 else 0)
      (applyCountFiberKernel K p) = p := by
  funext x
  calc
    _ = ∑ y, p x * K x y := by
      change (∑ y, applyCountFiberKernel K p y * (if count y = x then 1 else 0)) =
        ∑ y, p x * K x y
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : count y = x
      · rw [ite_eq_left hy, mul_one, applyCountFiberKernel_at_count count K hsupport p y, hy]
      · rw [ite_eq_right hy, mul_zero, hsupport x y hy, mul_zero]
    _ = p x := by rw [← Finset.mul_sum, hrow, mul_one]

/-- A shared conditional law on disjoint count fibers preserves TV
exactly. No uniformity of the conditional law within a fiber is needed. -/
theorem finiteTotalVariation_countFiber_eq (count : B → A) (K : A → B → ℝ)
    (hsupport : ∀ x y, count y ≠ x → K x y = 0)
    (hpos : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) (p q : A → ℝ) :
    finiteTotalVariation (applyCountFiberKernel K p) (applyCountFiberKernel K q) =
      finiteTotalVariation p q := by
  classical
  let projection (y : B) (x : A) : ℝ := if count y = x then 1 else 0
  have hprojection : ∀ y x, 0 ≤ projection y x := by
    intro y x
    simp only [projection]
    split <;> norm_num
  have hrows : ∀ y, ∑ x, projection y x = 1 := by
    intro y
    simp [projection, Finset.sum_ite_eq]
  have hback := finiteTotalVariation_applyKernel_le projection hprojection hrows
    (applyCountFiberKernel K p) (applyCountFiberKernel K q)
  change finiteTotalVariation
      (applyCountFiberKernel (fun y x => if count y = x then 1 else 0) (applyCountFiberKernel K p))
      (applyCountFiberKernel (fun y x => if count y = x then 1 else 0) (applyCountFiberKernel K q))
      ≤ _ at hback
  rw [applyCountFiberKernel_count_left_inverse count K hsupport hrow p,
    applyCountFiberKernel_count_left_inverse count K hsupport hrow q] at hback
  exact le_antisymm (finiteTotalVariation_applyKernel_le K hpos hrow p q) hback

/-- A surjective map of initial states leaves the set of worst-start
distances unchanged when all final rows use the same conditional lift. -/
theorem range_totalVariation_countFiber_eq
    {Start StartCount : Type*} (initial : Start → StartCount)
    (hsurj : Function.Surjective initial) (count : B → A) (K : A → B → ℝ)
    (hsupport : ∀ x y, count y ≠ x → K x y = 0)
    (hpos : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1)
    (q : A → ℝ) (rows : StartCount → A → ℝ) (physical : Start → B → ℝ)
    (hrows : ∀ s, physical s = applyCountFiberKernel K (rows (initial s))) :
    (Set.range fun s => finiteTotalVariation (physical s) (applyCountFiberKernel K q)) =
      Set.range (fun c => finiteTotalVariation (rows c) q) := by
  ext distance
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨initial s, ?_⟩
    change finiteTotalVariation (rows (initial s)) q =
      finiteTotalVariation (physical s) (applyCountFiberKernel K q)
    rw [hrows s, finiteTotalVariation_countFiber_eq count K hsupport hpos hrow]
  · rintro ⟨c, rfl⟩
    obtain ⟨s, hs⟩ := hsurj c
    refine ⟨s, ?_⟩
    change finiteTotalVariation (physical s) (applyCountFiberKernel K q) =
      finiteTotalVariation (rows c) q
    rw [hrows s, finiteTotalVariation_countFiber_eq count K hsupport hpos hrow, hs]

omit [Fintype B] in
/-- At time zero, the TV distance from a deterministic state to a
normalized nonnegative row is one minus that state's mass. -/
theorem finiteTotalVariation_pointMass_eq [DecidableEq A]
    (p : A → ℝ) (hpos : ∀ y, 0 ≤ p y) (htotal : ∑ y, p y = 1) (x : A) :
    finiteTotalVariation (fun y => if y = x then 1 else 0) p = 1 - p x := by
  have hx : p x ≤ 1 := by
    rw [← htotal]
    exact Finset.single_le_sum (fun y _ => hpos y) (Finset.mem_univ x)
  let f (y : A) : ℝ := |(if y = x then 1 else 0) - p y|
  have hfx : f x = 1 - p x := by simp [f, abs_of_nonneg (sub_nonneg.mpr hx)]
  have hother : (∑ y ∈ Finset.univ.erase x, f y) = ∑ y ∈ Finset.univ.erase x, p y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [f, (Finset.mem_erase.mp hy).1, abs_of_nonneg (hpos y)]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset A) p (Finset.mem_univ x)
  rw [htotal] at hsplit
  change (∑ y, f y) / 2 = _
  rw [← Finset.sum_erase_add (Finset.univ : Finset A) f (Finset.mem_univ x), hfx, hother]
  linarith

omit [Fintype B] in
/-- A state space with at least two starts has time-zero worst-start TV
distance at least one half from every normalized nonnegative row. -/
theorem exists_pointMass_totalVariation_ge_half [DecidableEq A] [Nontrivial A]
    (p : A → ℝ) (hpos : ∀ y, 0 ≤ p y) (htotal : ∑ y, p y = 1) :
    ∃ x : A, (1 / 2 : ℝ) ≤ finiteTotalVariation (fun y => if y = x then 1 else 0) p := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have hpair : p x + p y ≤ 1 := by
    rw [← htotal, ← Finset.sum_pair hxy]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hpos z)
  by_cases hx : p x ≤ 1 / 2
  · refine ⟨x, ?_⟩
    rw [finiteTotalVariation_pointMass_eq p hpos htotal x]
    linarith
  · refine ⟨y, ?_⟩
    rw [finiteTotalVariation_pointMass_eq p hpos htotal y]
    linarith

/-- If a positive integer sweep time corresponds to `2t - 1` count
steps, the first system time at the threshold is `countTime / 2 + 1`.
The time-zero check is explicit. -/
theorem systematic_threshold_iff {dCount dSweep : ℕ → ℝ} {threshold : ℝ} {countTime : ℕ}
    (hcount : ∀ s, dCount s ≤ threshold ↔ countTime ≤ s)
    (hsweep : ∀ t, 0 < t → dSweep t = dCount (2 * t - 1))
    (hzero : threshold < dSweep 0) (t : ℕ) :
    dSweep t ≤ threshold ↔ countTime / 2 + 1 ≤ t := by
  cases t with
  | zero =>
    have hf : ¬ countTime / 2 + 1 ≤ 0 := by omega
    simp only [not_le.mpr hzero, hf]
  | succ t =>
    rw [hsweep _ (Nat.succ_pos t), hcount]
    omega

#print axioms finiteTotalVariation_applyKernel_le
#print axioms applyCountFiberKernel_at_count
#print axioms applyCountFiberKernel_count_left_inverse
#print axioms finiteTotalVariation_countFiber_eq
#print axioms range_totalVariation_countFiber_eq
#print axioms finiteTotalVariation_pointMass_eq
#print axioms exists_pointMass_totalVariation_ge_half
#print axioms systematic_threshold_iff

end ATUF.PC652

end Portable_ATUF_PC652CountFiberTV

/- Source ATUF_PC652SweepFactor.lean -/
section Portable_ATUF_PC652SweepFactor

namespace ATUF.PC652

open scoped Matrix BigOperators

variable {A B K X Y : Type*}

/-- A deterministic count map, represented as a matrix on row laws. -/
noncomputable def countProjection (count : X → K) : Matrix X K ℝ := by
  classical
  exact Matrix.of fun x i => if i = count x then 1 else 0

/-- First update: replace the first side and hold the second side fixed. -/
noncomputable def firstBlockUpdate (countB : B → K) (sampleA : Matrix K A ℝ) :
    Matrix (A × B) (A × B) ℝ := by
  classical
  exact Matrix.of fun x y => if y.2 = x.2 then sampleA (countB x.2) y.1 else 0

/-- Second update: replace the second side and hold the first side fixed. -/
noncomputable def secondBlockUpdate (countA : A → K) (sampleB : Matrix K B ℝ) :
    Matrix (A × B) (A × B) ℝ := by
  classical
  exact Matrix.of fun x y => if y.1 = x.1 then sampleB (countA x.1) y.2 else 0

/-- Recover the full pair from the final first-side count, by sampling
its first-side labels and then its second-side conditional. -/
def firstCountLift (labelsA : Matrix K A ℝ) (sampleB : Matrix K B ℝ) :
    Matrix K (A × B) ℝ :=
  Matrix.of fun i y => labelsA i y.1 * sampleB i y.2

@[simp] theorem countProjection_mul_apply [Fintype K]
    (count : X → K) (M : Matrix K Y ℝ) (x : X) (y : Y) :
    (countProjection count * M) x y = M (count x) y := by
  classical
  simp [Matrix.mul_apply, countProjection, ite_mul, Finset.sum_ite_eq']

/-- One complete ordered sweep samples the new first side from the old
second count, then the new second side from the new first count. -/
theorem twoBlockSweep_apply [Fintype A] [Fintype B]
    (countA : A → K) (countB : B → K) (sampleA : Matrix K A ℝ) (sampleB : Matrix K B ℝ)
    (x y : A × B) : (firstBlockUpdate countB sampleA * secondBlockUpdate countA sampleB) x y =
      sampleA (countB x.2) y.1 * sampleB (countA y.1) y.2 := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [firstBlockUpdate, secondBlockUpdate, ite_mul, mul_ite, Finset.sum_ite_eq']

/-- The sweep factors as projection to the old second count, a count
transition, and the fixed conditional lift from the new first count. -/
theorem twoBlockSweep_factor [Fintype A] [Fintype B] [Fintype K]
    (countA : A → K) (countB : B → K) (T : Matrix K K ℝ)
    (sampleA : Matrix K A ℝ) (sampleB : Matrix K B ℝ) (labelsA : Matrix K A ℝ)
    (hSampleA : ∀ i a, sampleA i a = T i (countA a) * labelsA (countA a) a)
    (hSupport : ∀ i a, i ≠ countA a → labelsA i a = 0) :
    firstBlockUpdate countB sampleA * secondBlockUpdate countA sampleB =
      countProjection (countB ∘ Prod.snd) * T * firstCountLift labelsA sampleB := by
  classical
  ext x y
  rw [twoBlockSweep_apply, hSampleA, Matrix.mul_apply]
  simp only [countProjection_mul_apply, Function.comp_apply, firstCountLift, Matrix.of_apply]
  rw [Finset.sum_eq_single (countA y.1)]
  · rw [mul_assoc]
  · intro i _ hi
    simp [hSupport i y.1 hi]
  · simp

/-- The second count of a lifted law follows the second-side sampling
kernel, regardless of the uniformly or otherwise labeled first side. -/
theorem firstCountLift_mul_secondProjection [Fintype A] [Fintype B]
    (countB : B → K) (labelsA : Matrix K A ℝ) (sampleB : Matrix K B ℝ)
    (hLabels : ∀ i, ∑ a, labelsA i a = 1) :
    firstCountLift labelsA sampleB * countProjection (countB ∘ Prod.snd) =
      sampleB * countProjection countB := by
  ext i j
  change (∑ y : A × B, firstCountLift labelsA sampleB i y *
      countProjection (countB ∘ Prod.snd) y j) =
    ∑ b : B, sampleB i b * countProjection countB b j
  rw [Fintype.sum_prod_type]
  change (∑ a : A, ∑ b : B, labelsA i a * sampleB i b * countProjection countB b j) = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hLabels, one_mul]

/-- The first count is retained by the lift because the labels are
supported on the selected fiber. -/
theorem firstCountLift_mul_firstProjection [Fintype A] [Fintype B] [DecidableEq K]
    (countA : A → K) (labelsA : Matrix K A ℝ) (sampleB : Matrix K B ℝ)
    (hLabels : ∀ i, ∑ a, labelsA i a = 1) (hSampleB : ∀ i, ∑ b, sampleB i b = 1)
    (hSupport : ∀ i a, i ≠ countA a → labelsA i a = 0) :
    firstCountLift labelsA sampleB * countProjection (fun x : A × B => countA x.1) =
      (1 : Matrix K K ℝ) := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ a : A, ∑ b : B, labelsA i a * sampleB i b * countProjection countA a j) = _
  have hSum : (∑ a : A, ∑ b : B, labelsA i a * sampleB i b * countProjection countA a j) =
      ∑ a : A, labelsA i a * countProjection countA a j := by
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ b : B, (labelsA i a * countProjection countA a j) * sampleB i b := by
        apply Finset.sum_congr rfl
        intro b _
        exact mul_right_comm _ _ _
      _ = _ := by rw [← Finset.mul_sum, hSampleB, mul_one]
  rw [hSum]
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq, ← hLabels i]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : i = countA a
    · simp [countProjection, ha]
    · simp [hSupport i a ha]
  · rw [Matrix.one_apply_ne hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : i = countA a
    · simp [countProjection, ← ha, Ne.symm hij]
    · simp [hSupport i a ha]

/-- A rectangular count factorization with return kernel `T` contributes
one count transition in the first sweep and two in each later sweep. -/
theorem factoredSweep_pow_succ [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq K]
    (P : Matrix X K ℝ) (T : Matrix K K ℝ) (L : Matrix K X ℝ) (hReturn : L * P = T)
    (n : ℕ) : (P * T * L) ^ (n + 1) = P * T ^ (2 * n + 1) * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, show 2 * n.succ + 1 = (2 * n + 1) + 2 by omega,
      pow_add T (2 * n + 1) 2, pow_two T]
    calc
      _ = P * T ^ (2 * n + 1) * (L * P) * T * L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hReturn]; simp only [Matrix.mul_assoc]

/-- Matrix law after a positive number of sweeps, with power `2*t-1`
of the count transition. -/
theorem factoredSweep_pow_of_pos [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq K]
    (P : Matrix X K ℝ) (T : Matrix K K ℝ) (L : Matrix K X ℝ) (hReturn : L * P = T)
    {t : ℕ} (ht : 0 < t) : (P * T * L) ^ t = P * T ^ (2 * t - 1) * L := by
  cases t with
  | zero => exact (Nat.lt_irrefl 0 ht).elim
  | succ n =>
    rw [show 2 * n.succ - 1 = 2 * n + 1 by omega]
    exact factoredSweep_pow_succ P T L hReturn n

/-- The conditional lift is normalized when both of its sampling rows are. -/
theorem firstCountLift_row_sum [Fintype A] [Fintype B]
    (labelsA : Matrix K A ℝ) (sampleB : Matrix K B ℝ)
    (hLabels : ∀ i, ∑ a, labelsA i a = 1) (hSampleB : ∀ i, ∑ b, sampleB i b = 1)
    (i : K) : ∑ y, firstCountLift labelsA sampleB i y = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ a : A, ∑ b : B, labelsA i a * sampleB i b) = 1
  simp_rw [← Finset.mul_sum, hSampleB, mul_one]
  exact hLabels i

/-- The lifted law puts all its mass in the designated first-count fiber. -/
theorem firstCountLift_zero_off_fiber (countA : A → K)
    (labelsA : Matrix K A ℝ) (sampleB : Matrix K B ℝ)
    (hSupport : ∀ i a, i ≠ countA a → labelsA i a = 0)
    {i : K} {y : A × B} (hy : countA y.1 ≠ i) : firstCountLift labelsA sampleB i y = 0 := by
  change labelsA i y.1 * sampleB i y.2 = 0
  rw [hSupport _ _ hy.symm, zero_mul]

/-- Once the law has been lifted, one more sweep advances its count row
by two transitions and then lifts again. -/
theorem factoredSweep_lifted_row [Fintype X] [Fintype K]
    (P : Matrix X K ℝ) (T : Matrix K K ℝ) (L : Matrix K X ℝ) (hReturn : L * P = T)
    (p : K → ℝ) : (p ᵥ* L) ᵥ* (P * T * L) = (p ᵥ* (T * T)) ᵥ* L := by
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc L (P * T) L,
    ← Matrix.mul_assoc L P T, hReturn]

/-- The full row law at positive sweep time is the fixed lift of the
initial count row evolved for exactly `2*t-1` count steps. -/
theorem factoredSweep_power_row_law [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq K]
    (countB : X → K) (T : Matrix K K ℝ) (L : Matrix K X ℝ)
    (hReturn : L * countProjection countB = T) {t : ℕ} (ht : 0 < t) (x : X) :
    ((countProjection countB * T * L) ^ t) x = (T ^ (2 * t - 1)) (countB x) ᵥ* L := by
  rw [factoredSweep_pow_of_pos _ _ _ hReturn ht]
  funext y
  rw [Matrix.mul_apply]
  simp only [Matrix.vecMul, dotProduct, countProjection_mul_apply]

/-- Projecting the lifted law to its retained first count gives exactly
the odd-step count transition. -/
theorem factoredSweep_power_first_count [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq K]
    (P Q : Matrix X K ℝ) (T : Matrix K K ℝ) (L : Matrix K X ℝ)
    (hReturn : L * P = T) (hRetain : L * Q = 1) {t : ℕ} (ht : 0 < t) :
    (P * T * L) ^ t * Q = P * T ^ (2 * t - 1) := by
  rw [factoredSweep_pow_of_pos P T L hReturn ht, Matrix.mul_assoc, hRetain, Matrix.mul_one]

#print axioms twoBlockSweep_apply
#print axioms twoBlockSweep_factor
#print axioms firstCountLift_mul_secondProjection
#print axioms firstCountLift_mul_firstProjection
#print axioms factoredSweep_pow_succ
#print axioms factoredSweep_pow_of_pos
#print axioms firstCountLift_row_sum
#print axioms firstCountLift_zero_off_fiber
#print axioms factoredSweep_lifted_row
#print axioms factoredSweep_power_row_law
#print axioms factoredSweep_power_first_count

end ATUF.PC652

end Portable_ATUF_PC652SweepFactor

/- Source ATUF_PC652SweepMixing.lean -/
section Portable_ATUF_PC652SweepMixing

namespace ATUF.PC652

open scoped Matrix BigOperators

variable {A B C Ω : Type*}

/-- If the count row is stationary, its conditional lift is stationary
under the factored sweep. -/
theorem factoredSweep_lift_stationary [Fintype Ω] [Fintype C]
    (P : Matrix Ω C ℝ) (T : Matrix C C ℝ) (L : Matrix C Ω ℝ)
    (hReturn : L * P = T) (q : C → ℝ) (hq : q ᵥ* T = q) :
    (q ᵥ* L) ᵥ* (P * T * L) = q ᵥ* L := by
  rw [factoredSweep_lifted_row P T L hReturn, ← Matrix.vecMul_vecMul, hq, hq]

/-- At positive sweep time, TV from the lifted stationary row is
exactly the TV of the odd-time count row. -/
theorem factoredSweep_totalVariation_row [Fintype Ω] [Fintype C]
    [DecidableEq Ω] [DecidableEq C] (countA countB : Ω → C)
    (T : Matrix C C ℝ) (L : Matrix C Ω ℝ)
    (hReturn : L * countProjection countB = T)
    (hSupport : ∀ i y, countA y ≠ i → L i y = 0)
    (hNonneg : ∀ i y, 0 ≤ L i y) (hRow : ∀ i, ∑ y, L i y = 1)
    (q : C → ℝ) {t : ℕ} (ht : 0 < t) (x : Ω) :
    finiteTotalVariation (((countProjection countB * T * L) ^ t) x) (q ᵥ* L) =
      finiteTotalVariation ((T ^ (2 * t - 1)) (countB x)) q := by
  rw [factoredSweep_power_row_law countB T L hReturn ht x]
  exact finiteTotalVariation_countFiber_eq countA L hSupport hNonneg hRow _ q

/-- Every positive-time sweep row and the corresponding count row
have equal TV distances from their respective equilibrium weights. If
the initial second count is onto, every count distance occurs. -/
theorem twoBlockSweep_totalVariation_range
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] (countA : A → C) (countB : B → C)
    (hSurjB : Function.Surjective countB) (T : Matrix C C ℝ)
    (sampleA : Matrix C A ℝ) (sampleB : Matrix C B ℝ) (labelsA : Matrix C A ℝ)
    (hSampleA : ∀ i a, sampleA i a = T i (countA a) * labelsA (countA a) a)
    (hSampleBCount : sampleB * countProjection countB = T)
    (hSupport : ∀ i a, i ≠ countA a → labelsA i a = 0)
    (hLabelsNonneg : ∀ i a, 0 ≤ labelsA i a)
    (hSampleBNonneg : ∀ i b, 0 ≤ sampleB i b)
    (hLabels : ∀ i, ∑ a, labelsA i a = 1)
    (hSampleB : ∀ i, ∑ b, sampleB i b = 1)
    (q : C → ℝ) {t : ℕ} (ht : 0 < t) :
    (Set.range fun x =>
        finiteTotalVariation (((firstBlockUpdate countB sampleA *
          secondBlockUpdate countA sampleB) ^ t) x) (q ᵥ* firstCountLift labelsA sampleB)) =
      Set.range (fun i => finiteTotalVariation ((T ^ (2 * t - 1)) i) q) := by
  let L := firstCountLift labelsA sampleB
  have hReturn : L * countProjection (countB ∘ Prod.snd) = T :=
    (firstCountLift_mul_secondProjection countB labelsA sampleB hLabels).trans hSampleBCount
  have hLpos (i : C) (y : A × B) : 0 ≤ L i y :=
    mul_nonneg (hLabelsNonneg i y.1) (hSampleBNonneg i y.2)
  have hTV (x : A × B) :
      finiteTotalVariation (((firstBlockUpdate countB sampleA *
        secondBlockUpdate countA sampleB) ^ t) x) (q ᵥ* L) =
        finiteTotalVariation ((T ^ (2 * t - 1)) (countB x.2)) q := by
    rw [twoBlockSweep_factor countA countB T sampleA sampleB labelsA hSampleA hSupport]
    exact factoredSweep_totalVariation_row (countA ∘ Prod.fst) (countB ∘ Prod.snd) T L
      hReturn (fun _ _ h => firstCountLift_zero_off_fiber countA labelsA sampleB hSupport h)
      hLpos (firstCountLift_row_sum labelsA sampleB hLabels hSampleB) q ht x
  ext d
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨countB x.2, (hTV x).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := hSurjB i
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨(a, b), (hTV (a, b)).trans (congrArg
      (fun j => finiteTotalVariation ((T ^ (2 * t - 1)) j) q) hb)⟩

/-- A closed form for the first positive sweep threshold when the
count distances decrease and eventually meet the cutoff. -/
theorem systematic_threshold_eq_of_odd_steps {dCount dSweep : ℕ → ℝ} {cutoff : ℝ}
    (hDecrease : Antitone dCount) (hexists : ∃ n, dCount n ≤ cutoff)
    (hLink : ∀ t, 0 < t → dSweep t = dCount (2 * t - 1))
    (hzero : cutoff < dSweep 0) :
    (∃ t, dSweep t ≤ cutoff) ∧
      ∀ t, dSweep t ≤ cutoff ↔ Nat.find hexists / 2 + 1 ≤ t := by
  have hcount (n : ℕ) : dCount n ≤ cutoff ↔ Nat.find hexists ≤ n := by
    constructor
    · exact Nat.find_min' hexists
    · intro hn
      exact (hDecrease hn).trans (Nat.find_spec hexists)
  have hsweep := systematic_threshold_iff hcount hLink hzero
  exact ⟨⟨Nat.find hexists / 2 + 1, (hsweep _).2 le_rfl⟩, hsweep⟩

#print axioms factoredSweep_lift_stationary
#print axioms factoredSweep_totalVariation_row
#print axioms twoBlockSweep_totalVariation_range
#print axioms systematic_threshold_eq_of_odd_steps

end ATUF.PC652

end Portable_ATUF_PC652SweepMixing

/- Source ATUF_PC652StationaryCut.lean -/
section Portable_ATUF_PC652StationaryCut

/-! A worst-start total variation lower bound from stationary cut flow. -/
namespace ATUF.PC652

open scoped BigOperators Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable def finiteEventMass (p : Ω → ℝ) (S : Finset Ω) : ℝ :=
  ∑ x ∈ S, p x

noncomputable def stationaryCutFlow (T : Matrix Ω Ω ℝ) (π : Ω → ℝ) (H : Finset Ω) : ℝ :=
  ∑ x ∈ H, ∑ y ∈ Finset.univ \ H, π x * T x y

noncomputable def halfCutStart (π : Ω → ℝ) (H : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ H then 2 * π x else 0

/-- A centered event indicator realizes the sharp TV event bound. -/
theorem finiteEventMass_abs_sub_le_totalVariation (p q : Ω → ℝ) (S : Finset Ω)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    |finiteEventMass p S - finiteEventMass q S| ≤ finiteTotalVariation p q := by
  let test (x : Ω) : ℝ := (if x ∈ S then 1 else 0) - 1 / 2
  have htest (x : Ω) : |test x| ≤ 1 / 2 := by
    unfold test
    split <;> norm_num
  have hEval (w : Ω → ℝ) (hw : ∑ x, w x = 1) :
      (∑ x, w x * test x) = finiteEventMass w S - 1 / 2 := by
    simp only [test, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, hw, one_mul]
    rfl
  have h := abs_expectation_difference_le_totalVariation p q test htest
  rw [hEval p hp, hEval q hq] at h
  rw [show finiteEventMass p S - 1 / 2 - (finiteEventMass q S - 1 / 2) =
    finiteEventMass p S - finiteEventMass q S by ring] at h
  norm_num at h
  exact h

omit [DecidableEq Ω] in
private theorem finiteEventMass_vecMul (v : Ω → ℝ) (T : Matrix Ω Ω ℝ) (S : Finset Ω) :
    finiteEventMass (v ᵥ* T) S = ∑ x, v x * finiteEventMass (T x) S := by
  unfold finiteEventMass Matrix.vecMul dotProduct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum S (T x) (v x)).symm

/-- Conditioning a stationary row on a half-mass set gives densities between
zero and twice the stationary row at all subsequent times. -/
theorem halfCutStart_power_bounds
    (T : Matrix Ω Ω ℝ) (π : Ω → ℝ) (H : Finset Ω)
    (hT : ∀ x y, 0 ≤ T x y) (hπ : ∀ x, 0 ≤ π x) (hStat : π ᵥ* T = π)
    (t : ℕ) (x : Ω) :
    0 ≤ (halfCutStart π H ᵥ* T ^ t) x ∧
      (halfCutStart π H ᵥ* T ^ t) x ≤ 2 * π x := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one]
    unfold halfCutStart
    split <;> have := hπ x <;> constructor <;> linarith
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    let w := halfCutStart π H ᵥ* T ^ t
    change 0 ≤ (w ᵥ* T) x ∧ (w ᵥ* T) x ≤ 2 * π x
    constructor
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y).1 (hT y x)
    · change (∑ y, w y * T y x) ≤ _
      calc
        _ ≤ ∑ y, (2 * π y) * T y x :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (ih y).2 (hT y x)
        _ = 2 * (π ᵥ* T) x := by
          simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
        _ = 2 * π x := by rw [hStat]

private theorem stationaryCut_one_step
    (T : Matrix Ω Ω ℝ) (π v : Ω → ℝ) (H : Finset Ω)
    (hT : ∀ x y, 0 ≤ T x y) (hr : ∀ x, ∑ y, T x y = 1)
    (hv : ∀ x, 0 ≤ v x) (hdom : ∀ x, v x ≤ 2 * π x) :
    finiteEventMass (v ᵥ* T) (Finset.univ \ H) ≤
      finiteEventMass v (Finset.univ \ H) + 2 * stationaryCutFlow T π H := by
  let C := Finset.univ \ H
  have hInside :
      (∑ x ∈ H, v x * finiteEventMass (T x) C) ≤ 2 * stationaryCutFlow T π H := by
    calc
      _ ≤ ∑ x ∈ H, (2 * π x) * finiteEventMass (T x) C :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hdom x) (Finset.sum_nonneg fun y _ => hT x y)
      _ = _ := by
        simp only [finiteEventMass, stationaryCutFlow, C, Finset.mul_sum, mul_assoc]
  have hOutside :
      (∑ x ∈ C, v x * finiteEventMass (T x) C) ≤ finiteEventMass v C := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hmass : finiteEventMass (T x) C ≤ 1 := by
      rw [← hr x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hT x y)
    simpa using mul_le_mul_of_nonneg_left hmass (hv x)
  change finiteEventMass (v ᵥ* T) C ≤ _
  rw [finiteEventMass_vecMul, ← Finset.sum_sdiff (Finset.subset_univ H)]
  exact add_le_add hOutside hInside

/-- The mass outside the half-mass set at the observation time is bounded by
the accumulated one-step stationary flow out of the set. -/
theorem halfCutStart_power_exit_le
    (T : Matrix Ω Ω ℝ) (π : Ω → ℝ) (H : Finset Ω)
    (hT : ∀ x y, 0 ≤ T x y) (hr : ∀ x, ∑ y, T x y = 1)
    (hπ : ∀ x, 0 ≤ π x) (hStat : π ᵥ* T = π) (t : ℕ) :
    finiteEventMass (halfCutStart π H ᵥ* T ^ t) (Finset.univ \ H) ≤
      2 * (t : ℝ) * stationaryCutFlow T π H := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one]
    have hzero : finiteEventMass (halfCutStart π H) (Finset.univ \ H) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right (Finset.mem_sdiff.1 hx).2
    simp [hzero]
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    have hd x := halfCutStart_power_bounds T π H hT hπ hStat t x
    calc
      _ ≤ finiteEventMass (halfCutStart π H ᵥ* T^t) (Finset.univ \ H) +
            2 * stationaryCutFlow T π H :=
        stationaryCut_one_step T π _ H hT hr (fun x => (hd x).1) (fun x => (hd x).2)
      _ ≤ 2 * (t : ℝ) * stationaryCutFlow T π H + 2 * stationaryCutFlow T π H :=
        add_le_add_left ih _
      _ = _ := by push_cast; ring

/-- A half-mass stationary cut gives a deterministic starting state in the
cut whose time-t total variation is at least 1/2 minus twice the time-flow product. -/
theorem stationaryCut_worstStart_totalVariation_ge
    (T : Matrix Ω Ω ℝ) (π : Ω → ℝ) (H : Finset Ω)
    (hT : ∀ x y, 0 ≤ T x y) (hr : ∀ x, ∑ y, T x y = 1)
    (hπ : ∀ x, 0 ≤ π x) (hTotal : ∑ x, π x = 1) (hStat : π ᵥ* T = π)
    (hHalf : finiteEventMass π H = 1 / 2) (t : ℕ) :
    ∃ x ∈ H, 1 / 2 - 2 * (t : ℝ) * stationaryCutFlow T π H ≤
      finiteTotalVariation ((T ^ t) x) π := by
  let C := Finset.univ \ H
  have hRows (n : ℕ) (x : Ω) : ∑ y, (T ^ n) x y = 1 := by
    induction n with
    | zero => simp [Matrix.one_apply, Finset.sum_ite_eq]
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hr, mul_one]
      exact ih
  have hH : H.Nonempty := by
    by_contra he
    have hEmpty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    norm_num [hEmpty, finiteEventMass] at hHalf
  obtain ⟨x, hx, hMin⟩ :=
    Finset.exists_min_image H (fun y => finiteEventMass ((T ^ t) y) C) hH
  have hWeights : ∑ y ∈ H, 2 * π y = 1 := by
    rw [← Finset.mul_sum]
    change 2 * finiteEventMass π H = 1
    rw [hHalf]
    norm_num
  have hAvg : finiteEventMass ((T ^ t) x) C ≤ finiteEventMass (halfCutStart π H ᵥ* T ^ t) C := by
    rw [finiteEventMass_vecMul]
    simp only [halfCutStart, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    calc
      _ = (∑ y ∈ H, 2 * π y) * finiteEventMass ((T ^ t) x) C := by rw [hWeights, one_mul]
      _ = ∑ y ∈ H, (2 * π y) * finiteEventMass ((T ^ t) x) C := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hMin y hy) (mul_nonneg (by norm_num) (hπ y))
  have hLeak := hAvg.trans (halfCutStart_power_exit_le T π H hT hr hπ hStat t)
  have hComp : finiteEventMass π C = 1 / 2 := by
    have hsplit : finiteEventMass π C + finiteEventMass π H = ∑ y, π y :=
      Finset.sum_sdiff (Finset.subset_univ H)
    linarith only [hsplit, hTotal, hHalf]
  have hTV := finiteEventMass_abs_sub_le_totalVariation ((T ^ t) x) π C (hRows t x) hTotal
  refine ⟨x, hx, ?_⟩
  calc
    _ ≤ -(finiteEventMass ((T ^ t) x) C - finiteEventMass π C) := by
      linarith only [hLeak, hComp]
    _ ≤ |finiteEventMass ((T ^ t) x) C - finiteEventMass π C| := neg_le_abs _
    _ ≤ _ := hTV

#print axioms finiteEventMass_abs_sub_le_totalVariation
#print axioms halfCutStart_power_bounds
#print axioms halfCutStart_power_exit_le
#print axioms stationaryCut_worstStart_totalVariation_ge

end ATUF.PC652

end Portable_ATUF_PC652StationaryCut

/- Source ATUF_PC652GibbsSweepTV.lean -/
section Portable_ATUF_PC652GibbsSweepTV

namespace ATUF.PC652

open scoped Matrix BigOperators

/-- At a fixed count, the Gibbs distribution assigns equal mass to all
labelings of one side. -/
noncomputable def blockUniformLabels (a : ℕ) : Matrix (Fin (a + 1)) (Fin a → Bool) ℝ :=
  Matrix.of fun i s => if blockPlusCount s = i then (countChoose i)⁻¹ else 0

theorem blockUniformLabels_row_sum (a : ℕ) (i : Fin (a + 1)) :
    (∑ s, blockUniformLabels a i s) = 1 := by
  classical
  change (∑ s, if blockPlusCount s = i then (countChoose i)⁻¹ else 0) = _
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_const, Finset.subtype_univ, Finset.card_univ, blockPlusCount_fiber_card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (countChoose_pos i).ne'

theorem blockPlusCount_surjective (a : ℕ) : Function.Surjective (blockPlusCount (a := a)) := by
  intro i
  have h : 0 < Fintype.card {s : Fin a → Bool // blockPlusCount s = i} := by
    rw [blockPlusCount_fiber_card]
    exact Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp h
  exact ⟨s.val, s.property⟩

/-- The count-driven one-block sampling row of the physical system. -/
noncomputable def countDrivenBlockSample (a : ℕ) (J : ℝ) :
    Matrix (Fin (a + 1)) (Fin a → Bool) ℝ :=
  Matrix.of fun i s => bulkCountConditional J i (blockPlusCount s) *
    blockUniformLabels a (blockPlusCount s) s

theorem countDrivenBlockSample_eq_gibbs {a : ℕ} (J : ℝ) (s t : Fin a → Bool) :
    countDrivenBlockSample a J (blockPlusCount s) t = blockGibbsConditional J s t := by
  simp only [countDrivenBlockSample, Matrix.of_apply, blockUniformLabels, ite_true,
    bulkCountConditional, countOppWeight, blockGibbsConditional]
  rw [← countRowMass_eq_blockPartition, bipartiteWeight_eq_magnetization,
    blockMagnetization_eq_count, blockMagnetization_eq_count]
  field_simp [(countChoose_pos (blockPlusCount t)).ne', (countRowMass_pos J (blockPlusCount s)).ne']

theorem countDrivenBlockSample_mul_projection (a : ℕ) (J : ℝ) :
    countDrivenBlockSample a J * countProjection (blockPlusCount (a := a)) =
      Matrix.of (bulkCountConditional (a := a) J) := by
  classical
  ext i j
  have hRow : countDrivenBlockSample a J i =
      applyCountFiberKernel (blockUniformLabels a) (bulkCountConditional J i) := by
    funext s
    rw [applyCountFiberKernel_at_count (blockPlusCount (a := a)) (blockUniformLabels a)]
    · rfl
    · intro k t h
      simp [blockUniformLabels, h]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  change applyCountFiberKernel (countProjection (blockPlusCount (a := a)))
    (countDrivenBlockSample a J i) j = _
  rw [hRow]
  have hrecover := applyCountFiberKernel_count_left_inverse (blockPlusCount (a := a))
    (blockUniformLabels a) (fun k t h => by simp [blockUniformLabels, h])
    (blockUniformLabels_row_sum a) (bulkCountConditional J i)
  have hProjection : countProjection (blockPlusCount (a := a)) =
      (fun s k => if blockPlusCount s = k then 1 else 0) := by
    funext s k
    simp [countProjection, eq_comm]
  rw [hProjection]
  exact congrFun hrecover j

theorem countDrivenBlockSample_row_sum (a : ℕ) (J : ℝ) (i : Fin (a + 1)) :
    (∑ s, countDrivenBlockSample a J i s) = 1 := by
  rw [← Fintype.sum_fiberwise (blockPlusCount (a := a))]
  have hFiber (j : Fin (a + 1)) :
      (∑ s : {s : Fin a → Bool // blockPlusCount s = j}, countDrivenBlockSample a J i s.val) =
        bulkCountConditional J i j := by
    have hMass (s : {s : Fin a → Bool // blockPlusCount s = j}) :
        countDrivenBlockSample a J i s.val = bulkCountConditional J i j * (countChoose j)⁻¹ := by
      simp only [countDrivenBlockSample, Matrix.of_apply, blockUniformLabels, s.property, ite_true]
    simp_rw [hMass]
    rw [Finset.sum_const, Finset.card_univ, blockPlusCount_fiber_card, nsmul_eq_mul]
    change countChoose j * (bulkCountConditional J i j * (countChoose j)⁻¹) =
      bulkCountConditional J i j
    field_simp [(countChoose_pos j).ne']
  simp_rw [hFiber]
  exact bulkCountConditional_sum J i

/-- The actual two-block Gibbs sweep has exactly the odd-step
worst-start count TV distances. -/
theorem gibbs_twoBlockSweep_totalVariation_range (a : ℕ) (J : ℝ)
    {t : ℕ} (ht : 0 < t) :
    (Set.range fun x =>
      finiteTotalVariation (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ t) x)
        (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J)) =
      Set.range (fun i => finiteTotalVariation
        (((Matrix.of (bulkCountConditional (a := a) J)) ^ (2 * t - 1)) i) (countStationary J)) := by
  let T := Matrix.of (bulkCountConditional (a := a) J)
  let L := firstCountLift (blockUniformLabels a) (countDrivenBlockSample a J)
  have hSupport (i : Fin (a + 1)) (x : Fin a → Bool) (h : i ≠ blockPlusCount x) :
      blockUniformLabels a i x = 0 := by simp [blockUniformLabels, h.symm]
  have hLabels (i : Fin (a + 1)) (s : Fin a → Bool) : 0 ≤ blockUniformLabels a i s := by
    by_cases h : blockPlusCount s = i
    · simpa [blockUniformLabels, h] using (inv_nonneg.mpr (countChoose_pos i).le)
    · simp [blockUniformLabels, h]
  have hSample (i : Fin (a + 1)) (s : Fin a → Bool) :
      0 ≤ countDrivenBlockSample a J i s :=
    mul_nonneg (bulkCountConditional_pos J i (blockPlusCount s)).le (hLabels _ s)
  have hπ : countStationary J ᵥ* L =
      (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) := by
    funext y
    change applyCountFiberKernel L (countStationary J) y = _
    rw [applyCountFiberKernel_at_count (fun z => blockPlusCount z.1) L
      (fun i z hz => firstCountLift_zero_off_fiber blockPlusCount (blockUniformLabels a)
        (countDrivenBlockSample a J) hSupport hz)]
    simp only [L, firstCountLift, Matrix.of_apply, countStationary,
      blockUniformLabels, ite_true, countDrivenBlockSample, bulkCountConditional,
      countOppWeight, bipartitePartition_eq_countPartition, bipartiteWeight_eq_magnetization,
      blockMagnetization_eq_count]
    field_simp [(countChoose_pos (blockPlusCount y.1)).ne',
      (countChoose_pos (blockPlusCount y.2)).ne',
      (countRowMass_pos J (blockPlusCount y.1)).ne', (countPartition_pos a J).ne']
  rw [← hπ]
  exact twoBlockSweep_totalVariation_range blockPlusCount blockPlusCount
    (blockPlusCount_surjective a) T (countDrivenBlockSample a J) (countDrivenBlockSample a J)
    (blockUniformLabels a) (fun _ _ => rfl) (countDrivenBlockSample_mul_projection a J)
    hSupport hLabels hSample (blockUniformLabels_row_sum a) (countDrivenBlockSample_row_sum a J)
    (countStationary J) ht

/-- A half-mass cut in the count chain bounds the mixing time of the
physical Gibbs sweep. -/
theorem gibbs_twoBlockSweep_time_ge_of_half_cut (a : ℕ) (J : ℝ)
    (H : Finset (Fin (a + 1))) (hHalf : finiteEventMass (countStationary J) H = 1 / 2)
    {t : ℕ} (ht : 0 < t)
    (hMixed : ∀ x, finiteTotalVariation
      (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ t) x)
      (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) ≤ 1 / 4) :
    1 / 4 ≤ 2 * ((2 * t - 1 : ℕ) : ℝ) *
      stationaryCutFlow (Matrix.of (bulkCountConditional J)) (countStationary J) H := by
  let T := Matrix.of (bulkCountConditional (a := a) J)
  have hStat : countStationary J ᵥ* T = countStationary J := by
    funext j
    exact countStationary_invariant J j
  obtain ⟨i, _, hi⟩ := stationaryCut_worstStart_totalVariation_ge T (countStationary J) H
    (fun i j => (bulkCountConditional_pos J i j).le) (bulkCountConditional_sum J)
    (fun i => (countStationary_pos J i).le) (countStationary_sum a J) hStat hHalf (2 * t - 1)
  have hIn : finiteTotalVariation ((T ^ (2 * t - 1)) i) (countStationary J) ∈
      Set.range (fun i => finiteTotalVariation ((T ^ (2 * t - 1)) i) (countStationary J)) :=
    ⟨i, rfl⟩
  rw [← gibbs_twoBlockSweep_totalVariation_range a J ht] at hIn
  obtain ⟨x, hx⟩ := hIn
  have hUpper := hx.symm.le.trans (hMixed x)
  dsimp [T] at hi hUpper
  linarith

#print axioms blockUniformLabels_row_sum
#print axioms blockPlusCount_surjective
#print axioms countDrivenBlockSample_eq_gibbs
#print axioms countDrivenBlockSample_mul_projection
#print axioms countDrivenBlockSample_row_sum
#print axioms gibbs_twoBlockSweep_totalVariation_range
#print axioms gibbs_twoBlockSweep_time_ge_of_half_cut

end ATUF.PC652

end Portable_ATUF_PC652GibbsSweepTV

/- Source ATUF_PC652SweepDeadline.lean -/
section Portable_ATUF_PC652SweepDeadline

namespace ATUF.PC652

open scoped Matrix BigOperators

private theorem finiteKernelRows_matrix_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (n : ℕ) (x : Ω) : finiteKernelRows P n x = (P ^ n) x := by
  induction n generalizing x with
  | zero =>
    funext y
    simp [finiteKernelRows, Matrix.one_apply, eq_comm]
  | succ n ih =>
    funext y
    simp only [finiteKernelRows, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [ih z]

/-- A strictly positive finite stochastic kernel contracts toward its
stationary law at a uniform geometric rate. -/
theorem finitePositiveKernel_geometric_totalVariation {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    (hPos : ∀ x y, 0 < P x y) (hRow : ∀ x, ∑ y, P x y = 1)
    (π : Ω → ℝ) (hπ : IsProbabilityWeight π) (hStat : π ᵥ* P = π) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (x : Ω), finiteTotalVariation ((P ^ n) x) π ≤ ρ ^ n := by
  obtain ⟨ij, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Ω × Ω))
    (fun z => P z.1 z.2) Finset.univ_nonempty
  let ε : ℝ := min (1 / 2) (P ij.1 ij.2)
  let Q (x y : Ω) : ℝ := (P x y - ε * π y) / (1 - ε)
  have hε : 0 < ε := lt_min (by norm_num) (hPos _ _)
  have hρ : 0 < 1 - ε := by
    have hHalf : ε ≤ 1 / 2 := min_le_left _ _
    linarith
  have hπle (y : Ω) : π y ≤ 1 := by
    rw [← hπ.sum_eq_one]
    exact Finset.single_le_sum (fun z _ => hπ.nonneg z) (Finset.mem_univ y)
  have hQ (x : Ω) : IsProbabilityWeight (Q x) := by
    constructor
    · intro y
      apply div_nonneg _ hρ.le
      apply sub_nonneg.mpr
      calc
        ε * π y ≤ ε * 1 := mul_le_mul_of_nonneg_left (hπle y) hε.le
        _ = ε := mul_one _
        _ ≤ P ij.1 ij.2 := min_le_right _ _
        _ ≤ P x y := hMin (x, y) (Finset.mem_univ _)
    · have hNumer : ∑ y, (P x y - ε * π y) = 1 - ε := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hπ.sum_eq_one, hRow, mul_one]
      simp only [Q, div_eq_mul_inv, ← Finset.sum_mul, hNumer, mul_inv_cancel₀ hρ.ne']
  have hDecomp (x y : Ω) : P x y = ε * π y + (1 - ε) * Q x y := by
    dsimp [Q]
    rw [mul_div_cancel₀ _ hρ.ne']
    ring
  have hApply (w : Ω → ℝ) (hw : IsProbabilityWeight w) (y : Ω) :
      applyFiniteKernel P w y = ε * π y + (1 - ε) * applyFiniteKernel Q w y := by
    unfold applyFiniteKernel
    simp_rw [hDecomp, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  have hStep (w : Ω → ℝ) (hw : IsProbabilityWeight w) :
      finiteTotalVariation (applyFiniteKernel P w) (applyFiniteKernel P π) ≤
        (1 - ε) * finiteTotalVariation w π := by
    have hDiff (y : Ω) :
        applyFiniteKernel P w y - applyFiniteKernel P π y =
          (1 - ε) * (applyFiniteKernel Q w y - applyFiniteKernel Q π y) := by
      rw [hApply w hw, hApply π hπ]
      ring
    unfold finiteTotalVariation
    simp_rw [hDiff, abs_mul, abs_of_pos hρ, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (finiteTotalVariation_applyFiniteKernel_le Q hQ w π) hρ.le
  have hπ' : applyFiniteKernel P π = π := hStat
  have hP (x : Ω) : IsProbabilityWeight (P x) := ⟨fun y => (hPos x y).le, hRow x⟩
  refine ⟨1 - ε, hρ.le, by linarith, ?_⟩
  intro n x
  rw [← finiteKernelRows_matrix_pow]
  induction n with
  | zero => simpa only [pow_zero] using
      finiteTotalVariation_le_one (finiteKernelRows_probability P hP 0 x) hπ
  | succ n ih =>
    change finiteTotalVariation (finiteKernelRows (fun u v => P u v) (n + 1) x) π ≤
      (1 - ε) ^ (n + 1)
    rw [finiteKernelRows_succ_right, pow_succ']
    calc
      finiteTotalVariation (applyFiniteKernel P (finiteKernelRows P n x)) π ≤
          (1 - ε) * finiteTotalVariation (finiteKernelRows P n x) π := by
        simpa only [hπ'] using hStep _ (finiteKernelRows_probability P hP n x)
      _ ≤ _ := mul_le_mul_of_nonneg_left ih hρ.le

/-- The actual Gibbs sweep reaches a finite positive worst-start deadline. -/
theorem gibbs_twoBlockSweep_exists_mixed (a : ℕ) (J : ℝ) :
    ∃ t : ℕ, 0 < t ∧ ∀ x,
      finiteTotalVariation (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ t) x)
        (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) ≤ 1 / 4 := by
  let P := Matrix.of (bulkCountConditional (a := a) J)
  have hπ : IsProbabilityWeight (countStationary (a := a) J) :=
    ⟨fun x => (countStationary_pos J x).le, countStationary_sum a J⟩
  have hStat : countStationary J ᵥ* P = countStationary J := by
    funext x
    exact countStationary_invariant J x
  obtain ⟨ρ, hρ, hρ₁, hGeo⟩ := finitePositiveKernel_geometric_totalVariation P
    (bulkCountConditional_pos J) (bulkCountConditional_sum J) (countStationary J) hπ hStat
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hρ₁
  have ht : 0 < n + 1 := Nat.succ_pos n
  refine ⟨n + 1, ht, ?_⟩
  intro x
  have hRange := gibbs_twoBlockSweep_totalVariation_range a J ht
  let distance (z : (Fin a → Bool) × (Fin a → Bool)) := finiteTotalVariation
    (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
      secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ (n+1)) z)
    (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J)
  change Set.range distance = _ at hRange
  change distance x ≤ 1 / 4
  have hx : distance x ∈ Set.range distance := ⟨x, rfl⟩
  rw [hRange] at hx
  obtain ⟨i, hi⟩ := hx
  rw [← hi]
  exact (hGeo _ i).trans ((pow_le_pow_of_le_one hρ hρ₁.le (by omega)).trans hn.le)

#print axioms finitePositiveKernel_geometric_totalVariation
#print axioms gibbs_twoBlockSweep_exists_mixed

end ATUF.PC652

end Portable_ATUF_PC652SweepDeadline

/- Source ATUF_PC652OddCountGeometry.lean -/
section Portable_ATUF_PC652OddCountGeometry

/-! Count energy and uphill nearest-neighbor paths for odd complete bipartite graphs. -/
namespace ATUF.PC652

abbrev OddCountState := ℕ × ℕ

def oddPartSize (m : ℕ) : ℕ := 2 * m + 1

def oddCountDeviation (m i : ℕ) : ℤ := 2 * (i : ℤ) - (2 * (m : ℤ) + 1)

def oddCountEnergy (m : ℕ) (p : OddCountState) : ℤ :=
  oddCountDeviation m p.1 * oddCountDeviation m p.2

def oddCountBox (m : ℕ) (p : OddCountState) : Prop :=
  p.1 ≤ oddPartSize m ∧ p.2 ≤ oddPartSize m

def oddCountPositive (m : ℕ) (p : OddCountState) : Prop :=
  m + 1 ≤ p.1 ∧ m + 1 ≤ p.2

def oddCountNeighbor (p q : OddCountState) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))

theorem oddCountDeviation_low_iff (m i : ℕ) :
    oddCountDeviation m i ≤ -1 ↔ i ≤ m := by
  unfold oddCountDeviation
  omega

theorem oddCountDeviation_high_iff (m i : ℕ) :
    1 ≤ oddCountDeviation m i ↔ m + 1 ≤ i := by
  unfold oddCountDeviation
  omega

theorem oddCountDeviation_middle (m : ℕ) : oddCountDeviation m m = -1 := by
  unfold oddCountDeviation
  omega

theorem oddCountDeviation_middle_succ (m : ℕ) : oddCountDeviation m (m + 1) = 1 := by
  unfold oddCountDeviation
  omega

theorem oddCountDeviation_reflect (m i : ℕ) (hi : i ≤ oddPartSize m) :
    oddCountDeviation m (oddPartSize m - i) = -oddCountDeviation m i := by
  unfold oddCountDeviation oddPartSize at *
  omega

theorem oddCountEnergy_swap (m : ℕ) (p : OddCountState) :
    oddCountEnergy m p.swap = oddCountEnergy m p := by
  rcases p with ⟨i, j⟩
  exact mul_comm _ _

theorem oddCountNeighbor_swap (p q : OddCountState) :
    oddCountNeighbor p.swap q.swap ↔ oddCountNeighbor p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  simp [oddCountNeighbor, Prod.swap, or_comm, and_comm]

theorem oddCountEnergy_cross_quadrants (m i j : ℕ) (hi : i ≤ m) (hj : m + 1 ≤ j) :
    oddCountEnergy m (i, j) ≤ -1 ∧
    (oddCountEnergy m (i, j) = -1 ↔ i = m ∧ j = m + 1) ∧
    (¬ (i = m ∧ j = m + 1) → oddCountEnergy m (i, j) ≤ -3) := by
  have hi1 := (oddCountDeviation_low_iff m i).2 hi
  have hj1 := (oddCountDeviation_high_iff m j).2 hj
  have hone : (1 : ℤ) * 1 ≤ (-oddCountDeviation m i) * oddCountDeviation m j :=
    mul_le_mul (by omega) hj1 (by omega) (by omega)
  have hneg :
      (-oddCountDeviation m i) * oddCountDeviation m j = -oddCountEnergy m (i, j) := by
    simp [oddCountEnergy]
  have hstrict (hne : ¬ (i = m ∧ j = m + 1)) : oddCountEnergy m (i, j) ≤ -3 := by
    by_cases hm : i = m
    · have hne' : j ≠ m + 1 := fun he => hne ⟨hm, he⟩
      have hj3 : 3 ≤ oddCountDeviation m j := by
        unfold oddCountDeviation
        omega
      have hb : (1 : ℤ) * 3 ≤ (-oddCountDeviation m i) * oddCountDeviation m j :=
        mul_le_mul (by omega) hj3 (by omega) (by omega)
      omega
    · have hi3 : 3 ≤ -oddCountDeviation m i := by
        unfold oddCountDeviation
        omega
      have hb : (3 : ℤ) * 1 ≤ (-oddCountDeviation m i) * oddCountDeviation m j :=
        mul_le_mul hi3 hj1 (by omega) (by omega)
      omega
  refine ⟨by omega, ?_, hstrict⟩
  constructor
  · intro he
    by_contra hn
    have := hstrict hn
    omega
  · rintro ⟨rfl, rfl⟩
    simp [oddCountEnergy, oddCountDeviation_middle, oddCountDeviation_middle_succ]

theorem oddCountNeighbor_cross_left_iff (m : ℕ) (p q : OddCountState)
    (hp : p.1 ≤ m) (hq : m + 1 ≤ q.1) :
    oddCountNeighbor p q ↔ p.1 = m ∧ q.1 = m + 1 ∧ p.2 = q.2 := by
  unfold oddCountNeighbor
  omega

theorem oddCountEnergy_cross_edge_min (m j : ℕ) :
    min (oddCountEnergy m (m, j)) (oddCountEnergy m (m + 1, j)) =
      -|oddCountDeviation m j| := by
  simp only [oddCountEnergy, oddCountDeviation_middle, oddCountDeviation_middle_succ,
    neg_mul, one_mul]
  by_cases h : 0 ≤ oddCountDeviation m j
  · rw [min_eq_left (by omega), abs_of_nonneg h]
  · rw [min_eq_right (by omega), abs_of_neg (by omega), neg_neg]

/-- The two left-coordinate boundary edges at levels m and m+1 are precisely
those with lower endpoint energy -1. All other levels have lower energy. -/
theorem oddCountEnergy_cross_edge_levels (m j : ℕ) :
    let e := min (oddCountEnergy m (m, j)) (oddCountEnergy m (m + 1, j))
    (e = -1 ↔ j = m ∨ j = m + 1) ∧ (j ≠ m → j ≠ m + 1 → e ≤ -3) := by
  dsimp only
  rw [oddCountEnergy_cross_edge_min]
  by_cases hm : j ≤ m
  · have hd := (oddCountDeviation_low_iff m j).2 hm
    rw [abs_of_nonpos (by omega), neg_neg]
    unfold oddCountDeviation
    omega
  · have hd := (oddCountDeviation_high_iff m j).2 (by omega)
    rw [abs_of_nonneg (by omega)]
    unfold oddCountDeviation
    omega

/-- Every entrance into the upper well is a crossing of one coordinate's middle pair. -/
theorem oddCountPositive_boundary_shape (m : ℕ) (p q : OddCountState)
    (hp : ¬ oddCountPositive m p) (hq : oddCountPositive m q)
    (he : oddCountNeighbor p q) :
    (∃ j, m + 1 ≤ j ∧ p = (m, j) ∧ q = (m + 1, j)) ∨
      (∃ i, m + 1 ≤ i ∧ p = (i, m) ∧ q = (i, m + 1)) := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨u, v⟩
  simp only [oddCountPositive] at hp hq
  simp only [oddCountNeighbor] at he
  rcases he with ⟨hMove, hOther⟩ | ⟨hOther, hMove⟩
  · left
    exact ⟨j, by omega, Prod.ext (by omega) rfl, Prod.ext (by omega) (by omega)⟩
  · right
    exact ⟨i, by omega, Prod.ext rfl (by omega), Prod.ext (by omega) (by omega)⟩

/-- Exactly the central entrance edges can reach the bottleneck level of the
upper well. Every other entrance edge has a lower endpoint energy at most -3. -/
theorem oddCountPositive_boundary_levels (m : ℕ) (p q : OddCountState)
    (hp : ¬ oddCountPositive m p) (hq : oddCountPositive m q)
    (he : oddCountNeighbor p q) :
    ((p = (m, m + 1) ∨ p = (m + 1, m)) ∧ q = (m + 1, m + 1) ∧
      min (oddCountEnergy m p) (oddCountEnergy m q) = -1) ∨
      min (oddCountEnergy m p) (oddCountEnergy m q) ≤ -3 := by
  rcases oddCountPositive_boundary_shape m p q hp hq he with
    ⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · by_cases hm : j = m + 1
    · subst j
      exact Or.inl ⟨Or.inl rfl, rfl, (oddCountEnergy_cross_edge_levels m _).1.2 (Or.inr rfl)⟩
    · exact Or.inr ((oddCountEnergy_cross_edge_levels m j).2 (by omega) hm)
  · have h₁ : oddCountEnergy m (i, m) = oddCountEnergy m (m, i) :=
      oddCountEnergy_swap m (m, i)
    have h₂ : oddCountEnergy m (i, m + 1) = oddCountEnergy m (m + 1, i) :=
      oddCountEnergy_swap m (m + 1, i)
    rw [h₁, h₂]
    by_cases hm : i = m + 1
    · subst i
      exact Or.inl ⟨Or.inr rfl, rfl, (oddCountEnergy_cross_edge_levels m _).1.2 (Or.inr rfl)⟩
    · exact Or.inr ((oddCountEnergy_cross_edge_levels m i).2 (by omega) hm)
theorem oddCountEnergy_left_step (m i j : ℕ) :
    oddCountEnergy m (i + 1, j) =
      oddCountEnergy m (i, j) + 2 * oddCountDeviation m j := by
  simp only [oddCountEnergy, oddCountDeviation, Nat.cast_add, Nat.cast_one]
  ring

/-- An uphill path with prescribed length and all vertices in the allowed set. -/
inductive OddUphillPath (m : ℕ) (allowed : OddCountState → Prop) :
    ℕ → OddCountState → OddCountState → Prop
  | refl (p) (hp : allowed p) : OddUphillPath m allowed 0 p p
  | step {n p q r} (hp : allowed p) (he : oddCountNeighbor p q)
      (hE : oddCountEnergy m p + 2 ≤ oddCountEnergy m q)
      (rest : OddUphillPath m allowed n q r) : OddUphillPath m allowed (n + 1) p r

theorem OddUphillPath.append {m K n k p q r}
    (h₁ : OddUphillPath m K n p q) (h₂ : OddUphillPath m K k q r) :
    OddUphillPath m K (n + k) p r := by
  induction h₁ with
  | refl => simpa using h₂
  | @step n p q s hp he hE rest ih =>
    rw [show n + 1 + k = n + k + 1 by omega]
    exact .step hp he hE (ih h₂)

theorem OddUphillPath.swap {m K n p q} (h : OddUphillPath m K n p q) :
    OddUphillPath m (fun t => K t.swap) n p.swap q.swap := by
  induction h with
  | refl p hp => exact .refl _ hp
  | @step n p q r hp he hE rest ih =>
    exact .step hp ((oddCountNeighbor_swap p q).2 he) (by simpa only [oddCountEnergy_swap] using hE) ih

theorem OddUphillPath.energy_bound {m K n p q} (h : OddUphillPath m K n p q) :
    oddCountEnergy m p + 2 * (n : ℤ) ≤ oddCountEnergy m q := by
  induction h with
  | refl => simp
  | @step n p q r hp he hE rest ih => omega

private theorem oddCountPath_left_up {m i j n : ℕ} {K : OddCountState → Prop}
    (hj : m + 1 ≤ j) (hK : ∀ l ≤ n, K (i + l, j)) :
    OddUphillPath m K n (i, j) (i + n, j) := by
  induction n generalizing i with
  | zero =>
    simpa using (OddUphillPath.refl (m := m) (allowed := K) (i, j) (by simpa using hK 0 (by omega)))
  | succ n ih =>
    have hrest := ih (i := i + 1) (fun l hl => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 l] using hK (l + 1) (by omega))
    have hE : oddCountEnergy m (i, j) + 2 ≤ oddCountEnergy m (i + 1, j) := by
      have hd := (oddCountDeviation_high_iff m j).2 hj
      rw [oddCountEnergy_left_step]
      omega
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact .step (q := (i + 1, j)) (by simpa using hK 0 (by omega))
      (Or.inl ⟨Or.inl rfl, rfl⟩) hE hrest

private theorem oddCountPath_left_down {m i j : ℕ} {K : OddCountState → Prop}
    (hj : j ≤ m) (hK : ∀ l ≤ i, K (l, j)) :
    OddUphillPath m K i (i, j) (0, j) := by
  induction i with
  | zero => exact .refl _ (hK 0 (by omega))
  | succ i ih =>
    have hE : oddCountEnergy m (i + 1, j) + 2 ≤ oddCountEnergy m (i, j) := by
      have hd := (oddCountDeviation_low_iff m j).2 hj
      rw [oddCountEnergy_left_step]
      omega
    exact .step (q := (i, j)) (hK _ (by omega)) (Or.inl ⟨Or.inr rfl, rfl⟩) hE
      (ih (fun l hl => hK l (by omega)))

private theorem oddCountPath_right_up {m i j n : ℕ} {K : OddCountState → Prop}
    (hi : m + 1 ≤ i) (hK : ∀ l ≤ n, K (i, j + l)) :
    OddUphillPath m K n (i, j) (i, j + n) := by
  have h := oddCountPath_left_up (i := j) (j := i) (K := fun p => K p.swap) hi
    (fun l hl => hK l hl)
  simpa using h.swap

private theorem oddCountPath_right_down {m i j : ℕ} {K : OddCountState → Prop}
    (hi : i ≤ m) (hK : ∀ l ≤ j, K (i, l)) :
    OddUphillPath m K j (i, j) (i, 0) := by
  have h := oddCountPath_left_down (i := j) (j := i) (K := fun p => K p.swap) hi
    (fun l hl => hK l hl)
  simpa using h.swap

theorem oddCountPath_positive_ground (m i j : ℕ) (hBox : oddCountBox m (i, j))
    (hPlus : oddCountPositive m (i, j)) :
    OddUphillPath m (fun p => oddCountBox m p ∧ oddCountPositive m p)
      (oddPartSize m - i + (oddPartSize m - j)) (i, j) (oddPartSize m, oddPartSize m) := by
  let a := oddPartSize m
  let K := fun p => oddCountBox m p ∧ oddCountPositive m p
  have hia : i ≤ a := hBox.1
  have hja : j ≤ a := hBox.2
  have hi : m + 1 ≤ i := hPlus.1
  have hj : m + 1 ≤ j := hPlus.2
  have ha : m + 1 ≤ a := by omega
  have h₁ : OddUphillPath m K (a-i) (i,j) (a,j) := by
    have h := oddCountPath_left_up (m := m) (i := i) (j := j) (n := a-i) (K := K) hj
      (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨by change i + l ≤ a; omega, hja⟩, by omega, hj⟩)
    rwa [show i + (a-i) = a by omega] at h
  have h₂ : OddUphillPath m K (a-j) (a,j) (a,a) := by
    have h := oddCountPath_right_up (m := m) (i := a) (j := j) (n := a-j) (K := K) ha
      (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨le_rfl, by change j + l ≤ a; omega⟩, ha, by omega⟩)
    rwa [show j + (a-j) = a by omega] at h
  exact h₁.append h₂

theorem oddCountPath_nonpositive_ground (m i j : ℕ) (hBox : oddCountBox m (i, j))
    (hMinus : ¬ oddCountPositive m (i, j)) :
    OddUphillPath m (fun p => oddCountBox m p ∧ ¬ oddCountPositive m p)
      (i + j) (i, j) (0, 0) := by
  let K := fun p => oddCountBox m p ∧ ¬ oddCountPositive m p
  have hi : i ≤ oddPartSize m := hBox.1
  have hj : j ≤ oddPartSize m := hBox.2
  by_cases hjm : j ≤ m
  · have h₁ : OddUphillPath m K i (i,j) (0,j) :=
      oddCountPath_left_down hjm (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨hl.trans hi, hj⟩, by omega⟩)
    have h₂ : OddUphillPath m K j (0,j) (0,0) :=
      oddCountPath_right_down (by omega) (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨Nat.zero_le _, hl.trans hj⟩, by omega⟩)
    exact h₁.append h₂
  · have him : i ≤ m := by
      unfold oddCountPositive at hMinus
      omega
    have h₁ : OddUphillPath m K j (i,j) (i,0) :=
      oddCountPath_right_down him (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨hi, hl.trans hj⟩, by omega⟩)
    have h₂ : OddUphillPath m K i (i,0) (0,0) :=
      oddCountPath_left_down (by omega) (fun l hl => by
        dsimp [K, oddCountBox, oddCountPositive]
        exact ⟨⟨hl.trans hi, Nat.zero_le _⟩, by omega⟩)
    simpa only [Nat.add_comm] using h₁.append h₂

theorem oddCountPath_ground (m : ℕ) (p : OddCountState) (hBox : oddCountBox m p) :
    ∃ q n, (q = (0, 0) ∨ q = (oddPartSize m, oddPartSize m)) ∧
      n ≤ 2 * oddPartSize m ∧ OddUphillPath m (oddCountBox m) n p q := by
  have weaken {K L : OddCountState → Prop} {n p q} (h : OddUphillPath m K n p q)
      (incl : ∀ x, K x → L x) : OddUphillPath m L n p q := by
    induction h with
    | refl p hp => exact .refl _ (incl p hp)
    | step hp he hE _ ih => exact .step (incl _ hp) he hE ih
  obtain ⟨i, j⟩ := p
  obtain ⟨hi, hj⟩ := hBox
  by_cases hPos : oddCountPositive m (i, j)
  · refine ⟨(oddPartSize m, oddPartSize m), oddPartSize m - i + (oddPartSize m - j),
      Or.inr rfl, ?_, ?_⟩
    · omega
    · exact weaken (oddCountPath_positive_ground m i j ⟨hi, hj⟩ hPos) (fun _ h => h.1)
  · refine ⟨(0, 0), i+j, Or.inl rfl, by omega, ?_⟩
    exact weaken (oddCountPath_nonpositive_ground m i j ⟨hi, hj⟩ hPos) (fun _ h => h.1)

private theorem oddCountDeviation_abs_le (m i : ℕ) (hi : i ≤ oddPartSize m) :
    |oddCountDeviation m i| ≤ (oddPartSize m : ℤ) := by
  rw [abs_le]
  unfold oddCountDeviation oddPartSize at *
  omega

private theorem oddCountDeviation_abs_le_interior (m i : ℕ) (hi : i ≤ oddPartSize m)
    (hi0 : i ≠ 0) (hia : i ≠ oddPartSize m) :
    |oddCountDeviation m i| ≤ (oddPartSize m : ℤ) - 2 := by
  rw [abs_le]
  unfold oddCountDeviation oddPartSize at *
  omega

private theorem oddCountDeviation_zero (m : ℕ) :
    oddCountDeviation m 0 = -(oddPartSize m : ℤ) := by
  unfold oddCountDeviation oddPartSize
  omega

private theorem oddCountDeviation_top (m : ℕ) :
    oddCountDeviation m (oddPartSize m) = (oddPartSize m : ℤ) := by
  unfold oddCountDeviation oddPartSize
  omega

theorem oddCountEnergy_ground_values (m : ℕ) :
    oddCountEnergy m (0, 0) = (oddPartSize m : ℤ)^2 ∧
    oddCountEnergy m (oddPartSize m, oddPartSize m) = (oddPartSize m : ℤ)^2 := by
  simp [oddCountEnergy, oddCountDeviation_zero, oddCountDeviation_top, pow_two]

/-- The sharp loss from the ground score is twice the part size. -/
theorem oddCountEnergy_nonground_gap (m : ℕ) (p : OddCountState)
    (hp : oddCountBox m p)
    (hn : p ≠ (0, 0) ∧ p ≠ (oddPartSize m, oddPartSize m)) :
    oddCountEnergy m p ≤ (oddPartSize m : ℤ)^2 - 2 * (oddPartSize m : ℤ) := by
  rcases p with ⟨i, j⟩
  obtain ⟨hi, hj⟩ := hp
  let A := (oddPartSize m : ℤ)
  have hA : 1 ≤ A := by
    unfold A oddPartSize
    omega
  have hInterior {u v : ℕ} (hU : u ≤ oddPartSize m) (hV : v ≤ oddPartSize m)
      (h0 : u ≠ 0) (hTop : u ≠ oddPartSize m) :
      oddCountEnergy m (u, v) ≤ A^2 - 2 * A := by
    have hU' : |oddCountDeviation m u| ≤ A - 2 :=
      oddCountDeviation_abs_le_interior m u hU h0 hTop
    have hV' : |oddCountDeviation m v| ≤ A := oddCountDeviation_abs_le m v hV
    calc
      oddCountEnergy m (u, v) ≤ |oddCountEnergy m (u, v)| := le_abs_self _
      _ = |oddCountDeviation m u| * |oddCountDeviation m v| := abs_mul _ _
      _ ≤ (A-2) * A :=
        mul_le_mul hU' hV' (abs_nonneg _) ((abs_nonneg _).trans hU')
      _ = A^2 - 2 * A := by ring
  by_cases hiEnd : i = 0 ∨ i = oddPartSize m
  · by_cases hjEnd : j = 0 ∨ j = oddPartSize m
    · have hOpp : -A * A ≤ A^2 - 2 * A := by
        nlinarith only [mul_nonneg (by omega : 0 ≤ A) (by omega : 0 ≤ A-1)]
      rcases hiEnd with rfl | rfl <;> rcases hjEnd with rfl | rfl
      · exact (hn.1 rfl).elim
      · simpa [oddCountEnergy, oddCountDeviation_zero, oddCountDeviation_top, A] using hOpp
      · simpa [oddCountEnergy, oddCountDeviation_zero, oddCountDeviation_top, A, mul_comm] using hOpp
      · exact (hn.2 rfl).elim
    · have h := hInterior hj hi (fun h => hjEnd (Or.inl h)) (fun h => hjEnd (Or.inr h))
      simpa [oddCountEnergy, mul_comm, A] using h
  · exact hInterior hi hj (fun h => hiEnd (Or.inl h)) (fun h => hiEnd (Or.inr h))

theorem oddCountEnergy_ground_iff (m : ℕ) (p : OddCountState) (hp : oddCountBox m p) :
    oddCountEnergy m p = (oddPartSize m : ℤ)^2 ↔
      p = (0, 0) ∨ p = (oddPartSize m, oddPartSize m) := by
  constructor
  · intro he
    by_contra! hn
    have hG := oddCountEnergy_nonground_gap m p hp hn
    have hA : (0 : ℤ) < (oddPartSize m : ℤ) := by
      unfold oddPartSize
      omega
    omega
  · rintro (rfl | rfl)
    · exact (oddCountEnergy_ground_values m).1
    · exact (oddCountEnergy_ground_values m).2

theorem oddCountEnergy_nonground_gap_sharp (m : ℕ) :
    oddCountEnergy m (oddPartSize m - 1, oddPartSize m) =
      (oddPartSize m : ℤ)^2 - 2 * (oddPartSize m : ℤ) := by
  have hD : oddCountDeviation m (oddPartSize m - 1) = (oddPartSize m : ℤ) - 2 := by
    unfold oddCountDeviation oddPartSize
    omega
  simp only [oddCountEnergy, hD, oddCountDeviation_top]
  ring

#print axioms oddCountEnergy_cross_quadrants
#print axioms oddCountNeighbor_cross_left_iff
#print axioms oddCountEnergy_cross_edge_levels
#print axioms oddCountPositive_boundary_levels
#print axioms OddUphillPath.energy_bound
#print axioms oddCountPath_positive_ground
#print axioms oddCountPath_nonpositive_ground
#print axioms oddCountPath_ground
#print axioms oddCountEnergy_nonground_gap
#print axioms oddCountEnergy_ground_iff
#print axioms oddCountEnergy_nonground_gap_sharp

end ATUF.PC652

end Portable_ATUF_PC652OddCountGeometry

/- Source ATUF_PC652LowerGroundingPath.lean -/
section Portable_ATUF_PC652LowerGroundingPath

/-! The lower well's finite grounding path, in the count-kernel state space. -/
namespace ATUF.PC652

open scoped BigOperators

/-- Move the left coordinate down first, then move the right coordinate down.
After time 2m this sequence stays at the ground. -/
def lowerGroundingVertex (m k : ℕ) : CountState (oddPartSize m) :=
  (⟨m - k, by dsimp [oddPartSize]; omega⟩,
   ⟨m - (k - m), by dsimp [oddPartSize]; omega⟩)

def lowerGroundingEdge (m k : ℕ) : CountState (oddPartSize m) × CountState (oddPartSize m) :=
  (lowerGroundingVertex m k, lowerGroundingVertex m (k + 1))

def lowerGroundingEdges (m : ℕ) : Finset (CountState (oddPartSize m) × CountState (oddPartSize m)) :=
  (Finset.range (2 * m)).image (lowerGroundingEdge m)

@[simp] theorem naturalCount_lowerGroundingVertex (m k : ℕ) :
    naturalCount (lowerGroundingVertex m k) = (m - k, m - (k - m)) := rfl

theorem lowerGroundingVertex_first (m : ℕ) :
    naturalCount (lowerGroundingVertex m 0) = (m, m) := by
  simp

theorem lowerGroundingVertex_last (m : ℕ) :
    lowerGroundingVertex m (2 * m) = (0, 0) := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [lowerGroundingVertex, Fin.val_zero]
  all_goals omega

theorem lowerGroundingVertex_lower_well (m k : ℕ) :
    (lowerGroundingVertex m k).1.val ≤ m ∧ (lowerGroundingVertex m k).2.val ≤ m :=
  ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩

private theorem lowerGroundingVertex_sum (m k : ℕ) (hk : k ≤ 2 * m) :
    (lowerGroundingVertex m k).1.val + (lowerGroundingVertex m k).2.val = 2 * m - k := by
  simp only [lowerGroundingVertex]
  omega

theorem lowerGroundingEdge_injective (m : ℕ) :
    Set.InjOn (lowerGroundingEdge m) (↑(Finset.range (2 * m)) : Set ℕ) := by
  intro i hi j hj he
  have hSum := congrArg (fun e : CountState (oddPartSize m) × CountState (oddPartSize m) =>
    e.1.1.val + e.1.2.val) he
  have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  simp only [lowerGroundingEdge,
    lowerGroundingVertex_sum m i hi'.le, lowerGroundingVertex_sum m j hj'.le] at hSum
  omega

theorem lowerGroundingEdges_card (m : ℕ) :
    (lowerGroundingEdges m).card = 2 * m := by
  unfold lowerGroundingEdges
  rw [Finset.card_image_of_injOn (lowerGroundingEdge_injective m), Finset.card_range]

theorem lowerGroundingEdges_no_reverse (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ lowerGroundingEdges m) :
    e.swap ∉ lowerGroundingEdges m := by
  unfold lowerGroundingEdges at *
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  intro hRev
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hRev
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have h₁ := congrArg (fun e : CountState (oddPartSize m) × CountState (oddPartSize m) =>
    e.1.1.val + e.1.2.val) he
  have h₂ := congrArg (fun e : CountState (oddPartSize m) × CountState (oddPartSize m) =>
    e.2.1.val + e.2.2.val) he
  simp only [lowerGroundingEdge, Prod.swap,
    lowerGroundingVertex_sum m i hi'.le, lowerGroundingVertex_sum m j hj'.le,
    lowerGroundingVertex_sum m (i + 1) (by omega),
    lowerGroundingVertex_sum m (j + 1) (by omega)] at h₁ h₂
  omega

/-- Telescope the differences along one representative of every path edge. -/
theorem lowerGroundingEdges_telescoping (m : ℕ) (f : CountState (oddPartSize m) → ℝ) :
    (∑ e ∈ lowerGroundingEdges m, (f e.2 - f e.1)) =
      f (0, 0) - f (lowerGroundingVertex m 0) := by
  unfold lowerGroundingEdges
  rw [Finset.sum_image (lowerGroundingEdge_injective m)]
  change (∑ k ∈ Finset.range (2 * m),
    (f (lowerGroundingVertex m (k + 1)) - f (lowerGroundingVertex m k))) = _
  simpa only [Function.comp_apply, lowerGroundingVertex_last] using
    (Finset.sum_range_sub (f ∘ lowerGroundingVertex m) (2*m))

theorem lowerGroundingVertex_score_ge_one (m k : ℕ) :
    1 ≤ oddCountEnergy m (naturalCount (lowerGroundingVertex m k)) := by
  rw [naturalCount_lowerGroundingVertex]
  unfold oddCountEnergy
  dsimp only
  have hi := (oddCountDeviation_low_iff m (m - k)).2 (Nat.sub_le _ _)
  have hj := (oddCountDeviation_low_iff m (m - (k - m))).2 (Nat.sub_le _ _)
  have hProd : (1 : ℤ) * 1 ≤ (-oddCountDeviation m (m-k)) * (-oddCountDeviation m (m-(k-m))) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  simpa using hProd

private theorem lowerGrounding_decrease_left (m x y : ℕ) (hy : y ≤ m) :
    oddCountEnergy m (x+1,y) + 2 ≤ oddCountEnergy m (x,y) := by
  rw [oddCountEnergy_left_step]
  have h := (oddCountDeviation_low_iff m y).2 hy
  omega

/-- Every path edge is a unit count move and raises the score by at least two. -/
theorem lowerGroundingEdge_uphill (m k : ℕ) (hk : k < 2 * m) :
    oddCountNeighbor (naturalCount (lowerGroundingVertex m k))
      (naturalCount (lowerGroundingVertex m (k + 1))) ∧
    oddCountEnergy m (naturalCount (lowerGroundingVertex m k)) + 2 ≤
      oddCountEnergy m (naturalCount (lowerGroundingVertex m (k + 1))) := by
  simp only [naturalCount_lowerGroundingVertex]
  by_cases hLeft : k < m
  · have hS : m - k = (m - (k + 1)) + 1 := by omega
    have h₁ : m - (k - m) = m := by omega
    have h₂ : m - (k + 1 - m) = m := by omega
    rw [h₁, h₂]
    constructor
    · exact Or.inl ⟨Or.inr hS.symm, rfl⟩
    · rw [hS]
      exact lowerGrounding_decrease_left m _ _ le_rfl
  · have h₁ : m - k = 0 := by omega
    have h₂ : m - (k + 1) = 0 := by omega
    have hS : m - (k - m) = (m - (k + 1 - m)) + 1 := by omega
    rw [h₁, h₂]
    constructor
    · exact Or.inr ⟨rfl, Or.inr hS.symm⟩
    · rw [hS]
      change oddCountEnergy m ((m - (k + 1 - m) + 1, 0) : OddCountState).swap + 2 ≤
        oddCountEnergy m ((m - (k + 1 - m), 0) : OddCountState).swap
      rw [oddCountEnergy_swap, oddCountEnergy_swap]
      exact lowerGrounding_decrease_left m _ _ (Nat.zero_le _)

theorem lowerGroundingEdges_lower_well (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ lowerGroundingEdges m) :
    (e.1.1.val ≤ m ∧ e.1.2.val ≤ m) ∧ (e.2.1.val ≤ m ∧ e.2.2.val ≤ m) := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact ⟨lowerGroundingVertex_lower_well m k, lowerGroundingVertex_lower_well m (k+1)⟩

theorem lowerGroundingEdges_uphill (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ lowerGroundingEdges m) :
    oddCountNeighbor (naturalCount e.1) (naturalCount e.2) ∧
      oddCountEnergy m (naturalCount e.1) + 2 ≤ oddCountEnergy m (naturalCount e.2) ∧
      1 ≤ oddCountEnergy m (naturalCount e.1) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hb⟩ := lowerGroundingEdge_uphill m k (Finset.mem_range.mp hk)
  exact ⟨ha, hb, lowerGroundingVertex_score_ge_one m k⟩

#print axioms lowerGroundingVertex_first
#print axioms lowerGroundingVertex_last
#print axioms lowerGroundingEdges_card
#print axioms lowerGroundingEdges_no_reverse
#print axioms lowerGroundingEdges_telescoping
#print axioms lowerGroundingVertex_score_ge_one
#print axioms lowerGroundingEdge_uphill
#print axioms lowerGroundingEdges_lower_well
#print axioms lowerGroundingEdges_uphill

end ATUF.PC652

end Portable_ATUF_PC652LowerGroundingPath

/- Source ATUF_PC652GroundEdge.lean -/
section Portable_ATUF_PC652GroundEdge

namespace ATUF.PC652

/-- A favorable move has a conditional heat-bath probability at least one half. -/
theorem favorable_plusProbability_ge_half {q : ℝ} (hq : 1 ≤ q) {a y : ℕ} (hy : a ≤ 2 * y) :
    1 / 2 ≤ plusProbability q a y := by
  have hPower : q ^ (a - y) ≤ q ^ y := pow_le_pow_right₀ hq (by omega)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  unfold plusProbability
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hPower]

theorem favorable_minusProbability_ge_half {q : ℝ} (hq : 1 ≤ q) {a y : ℕ} (hy : 2 * y ≤ a) :
    1 / 2 ≤ 1 - plusProbability q a y := by
  have hPower : q ^ y ≤ q ^ (a - y) := pow_le_pow_right₀ hq (by omega)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  rw [one_sub_plusProbability hq₀]
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hPower]

private theorem favorable_rate_ge {a : ℕ} (ha : 0 < a) {eligible p : ℝ}
    (he : 1 ≤ eligible) (hp : 1 / 2 ≤ p) :
    1 / (4 * (a : ℝ)) ≤ eligible * p / (2 * a) := by
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast ha
  have hNumer : 1 / 2 ≤ eligible * p := by
    calc
      (1 : ℝ) / 2 = 1 * (1 / 2) := by ring
      _ ≤ eligible * (1 / 2) := mul_le_mul_of_nonneg_right he (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (zero_le_one.trans he)
  calc
    _ = ((1 : ℝ) / 2) / (2 * a) := by field_simp [ha₀.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right hNumer (by positivity)

theorem favorable_leftUp_ge {q : ℝ} (hq : 1 ≤ q) {a x y : ℕ} (hx : x < a) (hy : a ≤ 2 * y) :
    1 / (4 * (a : ℝ)) ≤ leftUp q a x y := by
  exact favorable_rate_ge (Nat.zero_le x |>.trans_lt hx)
    (by exact_mod_cast (show 1 ≤ a - x by omega)) (favorable_plusProbability_ge_half hq hy)

theorem favorable_leftDown_ge {q : ℝ} (hq : 1 ≤ q) {a x y : ℕ} (ha : 0 < a)
    (hx : 0 < x) (hy : 2 * y ≤ a) : 1 / (4 * (a : ℝ)) ≤ leftDown q a x y := by
  exact favorable_rate_ge ha (by exact_mod_cast hx) (favorable_minusProbability_ge_half hq hy)

private theorem oddCountEnergy_right_step (m x y : ℕ) :
    oddCountEnergy m (x, y + 1) = oddCountEnergy m (x, y) + 2 * oddCountDeviation m x := by
  simp only [oddCountEnergy, oddCountDeviation, Nat.cast_add, Nat.cast_one]
  ring

/-- Any uphill grid edge of the odd count model has transition probability
at least one favorable-spin choice among `2*a` sites. -/
theorem uphill_countTransition_ge {q : ℝ} (hq : 1 ≤ q) {m : ℕ} {p r : OddCountState}
    (hp : oddCountBox m p) (hr : oddCountBox m r) (hEdge : oddCountNeighbor p r)
    (hEnergy : oddCountEnergy m p + 2 ≤ oddCountEnergy m r) :
    1 / (4 * (oddPartSize m : ℝ)) ≤ countTransition q (oddPartSize m) p r := by
  have ha : 0 < oddPartSize m := by unfold oddPartSize; omega
  rcases p with ⟨x, y⟩
  rcases r with ⟨u, v⟩
  simp only [oddCountBox, oddCountNeighbor] at hp hr hEdge
  rcases hEdge with hMove | hMove
  · rcases hMove with ⟨hMove, hSame⟩
    subst v
    rcases hMove with hup | hdown
    · subst u
      rw [oddCountEnergy_left_step] at hEnergy
      have hy := (oddCountDeviation_high_iff m y).1 (by omega)
      rw [countTransition_leftUp]
      exact favorable_leftUp_ge hq (by omega) (by unfold oddPartSize; omega)
    · subst x
      rw [oddCountEnergy_left_step] at hEnergy
      have hy := (oddCountDeviation_low_iff m y).1 (by omega)
      have hMove := countTransition_leftDown q (oddPartSize m) (u + 1) y (by omega)
      rw [Nat.add_sub_cancel] at hMove
      rw [hMove]
      exact favorable_leftDown_ge hq ha (by omega) (by unfold oddPartSize; omega)
  · rcases hMove with ⟨hSame, hMove⟩
    subst u
    rcases hMove with hup | hdown
    · subst v
      rw [oddCountEnergy_right_step] at hEnergy
      have hx := (oddCountDeviation_high_iff m x).1 (by omega)
      rw [countTransition_rightUp]
      exact favorable_leftUp_ge hq (by omega) (by unfold oddPartSize; omega)
    · subst y
      rw [oddCountEnergy_right_step] at hEnergy
      have hx := (oddCountDeviation_low_iff m x).1 (by omega)
      have hMove := countTransition_rightDown q (oddPartSize m) x (v + 1) (by omega)
      rw [Nat.add_sub_cancel] at hMove
      rw [hMove]
      exact favorable_leftDown_ge hq ha (by omega) (by unfold oddPartSize; omega)

/-- The exponent of the rational Gibbs weight equals half the sum of
`a^2` and the count energy, on the count box. -/
theorem oddCountWeightExponent_twice (m : ℕ) {p : OddCountState} (hp : oddCountBox m p) :
    (2 : ℤ) * ((p.1 * p.2 + (oddPartSize m - p.1) * (oddPartSize m - p.2) : ℕ) : ℤ) =
      ((oddPartSize m : ℕ) : ℤ) ^ 2 + oddCountEnergy m p := by
  rcases p with ⟨x, y⟩
  have hx : x ≤ oddPartSize m := hp.1
  have hy : y ≤ oddPartSize m := hp.2
  simp only [ Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_sub hy]
  unfold oddCountEnergy oddCountDeviation oddPartSize
  push_cast
  ring

/-- A lower bound on the exponent supplies a lower bound on the
unnormalized count mass, since both binomial multiplicities are positive. -/
theorem randomCountWeight_ge_pow_of_exponent_le {q : ℝ} (hq : 1 ≤ q) {a x y k : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) (hk : k ≤ x * y + (a - x) * (a - y)) :
    q ^ k ≤ randomCountWeight q a x y := by
  have hcx : (1 : ℝ) ≤ (a.choose x : ℝ) := by exact_mod_cast Nat.choose_pos hx
  have hcy : (1 : ℝ) ≤ (a.choose y : ℝ) := by exact_mod_cast Nat.choose_pos hy
  have hChoose : (1 : ℝ) ≤ (a.choose x : ℝ) * (a.choose y : ℝ) := by
    simpa only [one_mul] using mul_le_mul hcx hcy zero_le_one (zero_le_one.trans hcx)
  unfold randomCountWeight microWeight
  exact (pow_le_pow_right₀ hq hk).trans (le_mul_of_one_le_left (by positivity) hChoose)

/-- Uphill grounding edges that start at count energy at least one have
a uniform normalized conductance bound. The normalizing total is `Z`. -/
theorem positive_energy_uphill_countConductance_ge {q Z : ℝ} (hq : 1 ≤ q) (hZ : 0 < Z)
    {m : ℕ} {p r : OddCountState} (hp : oddCountBox m p) (hr : oddCountBox m r)
    (hEdge : oddCountNeighbor p r) (hEnergy : oddCountEnergy m p + 2 ≤ oddCountEnergy m r)
    (hPosEnergy : 1 ≤ oddCountEnergy m p) :
    q ^ ((oddPartSize m ^ 2 + 1) / 2) / (4 * (oddPartSize m : ℝ) * Z) ≤
      (randomCountWeight q (oddPartSize m) p.1 p.2 / Z) * countTransition q (oddPartSize m) p r := by
  let a := oddPartSize m
  let e := p.1 * p.2 + (a - p.1) * (a - p.2)
  have ha : 0 < (a : ℝ) := by dsimp [a, oddPartSize]; positivity
  have hExp : (2 : ℤ) * (e : ℤ) = (a : ℤ) ^ 2 + oddCountEnergy m p :=
    oddCountWeightExponent_twice m hp
  have hNat : a ^ 2 + 1 ≤ 2 * e := by
    exact_mod_cast (show (a : ℤ) ^ 2 + 1 ≤ 2 * (e : ℤ) by omega)
  have hk : (a ^ 2 + 1) / 2 ≤ e := by omega
  have hWeight := randomCountWeight_ge_pow_of_exponent_le hq hp.1 hp.2 hk
  have hRate := uphill_countTransition_ge hq hp hr hEdge hEnergy
  have hLeft : 0 ≤ (randomCountWeight q a p.1 p.2 / Z) :=
    div_nonneg ((pow_nonneg (zero_le_one.trans hq) _).trans hWeight) hZ.le
  calc
    _ = (q ^ ((a ^ 2 + 1) / 2) / Z) * (1 / (4 * (a : ℝ))) := by
      change q ^ ((a ^ 2 + 1) / 2) / (4 * (a : ℝ) * Z) = _
      field_simp [ha.ne', hZ.ne']
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hWeight hZ.le) hRate (by positivity) hLeft

#print axioms favorable_plusProbability_ge_half
#print axioms favorable_minusProbability_ge_half
#print axioms favorable_leftUp_ge
#print axioms favorable_leftDown_ge
#print axioms uphill_countTransition_ge
#print axioms oddCountWeightExponent_twice
#print axioms randomCountWeight_ge_pow_of_exponent_le
#print axioms positive_energy_uphill_countConductance_ge

end ATUF.PC652

end Portable_ATUF_PC652GroundEdge

/- Source ATUF_PC652CentralCountSquare.lean -/
section Portable_ATUF_PC652CentralCountSquare

namespace ATUF.PC652

noncomputable section

/-- Normalized directed edge flow in the random count kernel. -/
def randomCountEdgeFlow (q Z : ℝ) (a : ℕ) (p r : ℕ × ℕ) : ℝ :=
  (randomCountWeight q a p.1 p.2 / Z) * countTransition q a p r

/-- Joint Gibbs mass of the systematic count edge across the middle cut,
with the same weight and partition convention as the random count kernel. -/
def centralSystematicCountFlow (q Z : ℝ) (m : ℕ) : ℝ :=
  randomCountWeight q (2 * m + 1) m (m + 1) / Z

/-- The exact common flow on the four middle random-count edges. -/
def centralRandomCountFlow (q Z : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * q / (2 * ((2 * m + 1 : ℕ) : ℝ) * (q + 1)) *
    centralSystematicCountFlow q Z m

/-- At the lower middle count, the unfavorable plus probability is
`1 / (q+1)` in the rational odds convention. -/
theorem central_unfavorable_plusProbability {q : ℝ} (hq : 0 < q) (m : ℕ) :
    plusProbability q (2 * m + 1) m = 1 / (q + 1) := by
  unfold plusProbability
  rw [show 2 * m + 1 - m = m + 1 by omega, pow_succ]
  have hFactor : q ^ m + q ^ m * q = q ^ m * (q + 1) := by ring
  rw [hFactor]
  field_simp [hq.ne', pow_ne_zero m hq.ne']

/-- Both binomial multiplicities equal the middle binomial coefficient. -/
theorem centralSystematicCountFlow_eq (q Z : ℝ) (m : ℕ) :
    centralSystematicCountFlow q Z m =
      (((2 * m + 1).choose m : ℕ) : ℝ) ^ 2 * q ^ (2 * m * (m + 1)) / Z := by
  unfold centralSystematicCountFlow randomCountWeight microWeight
  rw [Nat.choose_symm_half, show 2 * m + 1 - m = m + 1 by omega,
    show 2 * m + 1 - (m + 1) = m by omega,
    show m * (m + 1) + (m + 1) * m = 2 * m * (m + 1) by ring]
  ring

/-- The lower corner has one additional power of the odds ratio. -/
theorem central_lower_corner_mass (q Z : ℝ) (m : ℕ) :
    randomCountWeight q (2 * m + 1) m m / Z = q * centralSystematicCountFlow q Z m := by
  rw [centralSystematicCountFlow_eq]
  unfold randomCountWeight microWeight
  rw [show 2 * m + 1 - m = m + 1 by omega,
    show m * m + (m + 1) * (m + 1) = 2 * m * (m + 1) + 1 by ring, pow_succ]
  ring

/-- The left upward edge out of the lower corner, including the choice of
eligible site, has the exact claimed flow. -/
theorem central_lower_leftUp_flow {q : ℝ} (hq : 0 < q) (Z : ℝ) (m : ℕ) :
    randomCountEdgeFlow q Z (2 * m + 1) (m, m) (m + 1, m) = centralRandomCountFlow q Z m := by
  unfold randomCountEdgeFlow centralRandomCountFlow
  rw [countTransition_leftUp, central_lower_corner_mass]
  unfold leftUp
  rw [central_unfavorable_plusProbability hq, show 2 * m + 1 - m = m + 1 by omega]
  have ha : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hq1 : q + 1 ≠ 0 := by positivity
  field_simp [ha, hq1]

/-- Reflecting both spins exchanges the two binomial counts and preserves mass. -/
theorem randomCountWeight_reflect (q : ℝ) {a x y : ℕ} (hx : x ≤ a) (hy : y ≤ a) :
    randomCountWeight q a (a - x) (a - y) = randomCountWeight q a x y := by
  unfold randomCountWeight microWeight
  rw [Nat.choose_symm hx, Nat.choose_symm hy, show a - (a - x) = x by omega,
    show a - (a - y) = y by omega, add_comm ((a - x) * (a - y)) (x * y)]

/-- Reflecting both counts interchanges left upward and downward rates. -/
theorem leftUp_reflect_eq_leftDown {q : ℝ} (hq : 0 < q) {a x y : ℕ} (hx : x ≤ a) (hy : y ≤ a) :
    leftUp q a (a - x) (a - y) = leftDown q a x y := by
  unfold leftUp leftDown
  rw [show a - (a - x) = x by omega, one_sub_plusProbability hq]
  unfold plusProbability
  rw [show a - (a - y) = y by omega, add_comm (q ^ (a - y)) (q ^ y)]

/-- Side interchange on upward edges preserves the normalized flow. -/
theorem randomCountEdgeFlow_up_swap (q Z : ℝ) (a x y : ℕ) :
    randomCountEdgeFlow q Z a (x, y) (x + 1, y) =
      randomCountEdgeFlow q Z a (y, x) (y, x + 1) := by
  unfold randomCountEdgeFlow
  rw [countTransition_leftUp, countTransition_rightUp]
  change (randomCountWeight q a x y / Z) * leftUp q a x y =
    (randomCountWeight q a y x / Z) * leftUp q a x y
  rw [randomCountWeight_swap q a x y]

/-- The upper horizontal edge is the reflection of the reversed lower
edge, and detailed balance preserves its flow. -/
theorem central_upper_leftUp_flow {q : ℝ} (hq : 0 < q) (Z : ℝ) (m : ℕ) :
    randomCountEdgeFlow q Z (2 * m + 1) (m, m + 1) (m + 1, m + 1) =
      centralRandomCountFlow q Z m := by
  let a := 2 * m + 1
  have hLow : a - (m + 1) = m := by dsimp [a]; omega
  have hHigh : a - m = m + 1 := by dsimp [a]; omega
  have hReflMass := randomCountWeight_reflect q (show m + 1 ≤ a by dsimp [a]; omega)
    (show m ≤ a by dsimp [a]; omega)
  have hReflMove := leftUp_reflect_eq_leftDown hq (show m + 1 ≤ a by dsimp [a]; omega)
    (show m ≤ a by dsimp [a]; omega)
  rw [hLow, hHigh] at hReflMass hReflMove
  rw [← central_lower_leftUp_flow hq Z m]
  unfold randomCountEdgeFlow
  rw [countTransition_leftUp, countTransition_leftUp]
  change (randomCountWeight q a m (m + 1) / Z) * leftUp q a m (m + 1) =
    (randomCountWeight q a m m / Z) * leftUp q a m m
  rw [hReflMass, hReflMove]
  calc
    _ = (randomCountWeight q a (m+1) m * leftDown q a (m+1) m) / Z := by ring
    _ = (randomCountWeight q a m m * leftUp q a m m) / Z := by
      rw [← randomCount_left_detailedBalance hq (show m < a by dsimp [a]; omega)]
    _ = _ := by ring

/-- All four edges of the central square have the same normalized flow. -/
theorem central_square_flows_eq {q : ℝ} (hq : 0 < q) (Z : ℝ) (m : ℕ) :
    let a := 2 * m + 1
    let c := centralRandomCountFlow q Z m
    randomCountEdgeFlow q Z a (m, m) (m+1, m) = c ∧
      randomCountEdgeFlow q Z a (m, m) (m, m+1) = c ∧
      randomCountEdgeFlow q Z a (m, m+1) (m+1, m+1) = c ∧
      randomCountEdgeFlow q Z a (m+1, m) (m+1, m+1) = c := by
  have hLower := central_lower_leftUp_flow hq Z m
  have hUpper := central_upper_leftUp_flow hq Z m
  exact ⟨hLower, (randomCountEdgeFlow_up_swap q Z _ m m).symm.trans hLower,
    hUpper, (randomCountEdgeFlow_up_swap q Z _ m (m+1)).symm.trans hUpper⟩

/-- The exact middle square rate relation gives both bounds used in the
finite resistance comparison. -/
theorem centralRandomCountFlow_bounds {q Z : ℝ} (hq : 1 ≤ q) (hZ : 0 < Z) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) / (4 * ((2 * m + 1 : ℕ) : ℝ)) * centralSystematicCountFlow q Z m ≤
      centralRandomCountFlow q Z m ∧ centralRandomCountFlow q Z m ≤ centralSystematicCountFlow q Z m / 2 := by
  let a := 2 * m + 1
  let b : ℝ := (m + 1 : ℕ)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have ha : 0 < (a : ℝ) := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hba : b ≤ (a : ℝ) := by
    dsimp [a, b]
    exact_mod_cast (show m + 1 ≤ 2 * m + 1 by omega)
  have hq1 : 0 < q + 1 := by positivity
  have hCS : 0 ≤ centralSystematicCountFlow q Z m := by
    exact div_nonneg (randomCountWeight_pos hq₀ (by omega) (by omega)).le hZ.le
  have hSplit : b * q / (2 * (a : ℝ) * (q + 1)) = (b / (2 * a)) * (q / (q + 1)) := by
    field_simp [ha.ne', hq1.ne']
  have hHalf : (1 : ℝ) / 2 ≤ q / (q + 1) := by
    apply (le_div_iff₀ hq1).2
    linarith only [hq]
  have hOne : q / (q + 1) ≤ 1 := by
    apply (div_le_iff₀ hq1).2
    linarith
  have hBN : 0 ≤ b / (2 * (a : ℝ)) := by positivity
  have hBHalf : b / (2 * (a : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hba]
  have hLeft : b / (4 * (a : ℝ)) = (b / (2 * a)) * (1 / 2) := by
    field_simp [ha.ne']
    ring
  change b / (4 * (a : ℝ)) * centralSystematicCountFlow q Z m ≤
    (b * q / (2 * (a : ℝ) * (q + 1))) * centralSystematicCountFlow q Z m ∧
    (b * q / (2 * (a : ℝ) * (q + 1))) * centralSystematicCountFlow q Z m ≤ _
  rw [hSplit, hLeft, show centralSystematicCountFlow q Z m / 2 =
    (1 / 2) * centralSystematicCountFlow q Z m by ring]
  refine ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHalf hBN) hCS, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hCS
  calc
    _ ≤ (b / (2 * (a : ℝ))) * 1 := mul_le_mul_of_nonneg_left hOne hBN
    _ ≤ _ := by simpa using hBHalf

#print axioms central_unfavorable_plusProbability
#print axioms centralSystematicCountFlow_eq
#print axioms central_lower_corner_mass
#print axioms central_lower_leftUp_flow
#print axioms randomCountWeight_reflect
#print axioms leftUp_reflect_eq_leftDown
#print axioms randomCountEdgeFlow_up_swap
#print axioms central_upper_leftUp_flow
#print axioms central_square_flows_eq
#print axioms centralRandomCountFlow_bounds

end

end ATUF.PC652

end Portable_ATUF_PC652CentralCountSquare

/- Source ATUF_PC652CountWeightBridge.lean -/
section Portable_ATUF_PC652CountWeightBridge

namespace ATUF.PC652

open scoped BigOperators

/-- Partition sum in the rational odds convention. -/
noncomputable def rationalCountPartition (q : ℝ) (a : ℕ) : ℝ :=
  ∑ i : Fin (a+1), ∑ j : Fin (a+1), randomCountWeight q a i.val j.val

/-- The odds and exponential Gibbs weights differ by a common factor. -/
theorem randomCountWeight_eq_scaled_countJointWeight {a : ℕ} (J : ℝ) (i j : Fin (a+1)) :
    randomCountWeight (Real.exp (2*J)) a i.val j.val =
      Real.exp (J * (a : ℝ)^2) * countJointWeight J i j := by
  have hi : i.val ≤ a := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ a := Nat.le_of_lt_succ j.isLt
  let e := i.val * j.val + (a-i.val) * (a-j.val)
  have he : (e : ℝ) * (2*J) = J * (a : ℝ)^2 + J * countMagnetization i * countMagnetization j := by
    simp only [e, countMagnetization, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_sub hj]
    ring
  unfold randomCountWeight microWeight countJointWeight countOppWeight countChoose
  change (a.choose i.val : ℝ) * (a.choose j.val : ℝ) * (Real.exp (2*J))^e = _
  rw [← Real.exp_nat_mul, he, Real.exp_add]
  ring

/-- Summing the common scaling factor gives the corresponding partition
identity. -/
theorem rationalCountPartition_eq_scaled (J : ℝ) (a : ℕ) :
    rationalCountPartition (Real.exp (2*J)) a =
      Real.exp (J * (a : ℝ)^2) * countPartition (a := a) J := by
  unfold rationalCountPartition
  simp_rw [randomCountWeight_eq_scaled_countJointWeight]
  simp only [countPartition, countRowMass, countJointWeight, Finset.mul_sum]

/-- Both normalizations yield the same stationary joint Gibbs mass and
hence the same systematic count edge conductance. -/
theorem normalizedRandomCountWeight_eq_systematic_countFlow {a : ℕ} (J : ℝ) (i j : Fin (a+1)) :
    randomCountWeight (Real.exp (2*J)) a i.val j.val / rationalCountPartition (Real.exp (2*J)) a =
      countStationary J i * bulkCountConditional J i j := by
  rw [randomCountWeight_eq_scaled_countJointWeight, rationalCountPartition_eq_scaled,
    countConditional_conductance, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- The central square formula uses the actual systematic conductance
under the common normalization. -/
theorem centralRandomCountFlow_eq_scaled_systematic (J : ℝ) (m : ℕ)
    (i j : Fin ((2*m+1) + 1)) (hi : i.val = m) (hj : j.val = m+1) :
    let q := Real.exp (2*J)
    let Z := rationalCountPartition q (2*m+1)
    centralRandomCountFlow q Z m =
      (((m+1 : ℕ) : ℝ) * q / (2 * ((2*m+1 : ℕ) : ℝ) * (q+1))) *
        (countStationary J i * bulkCountConditional J i j) := by
  have hC : centralSystematicCountFlow (Real.exp (2*J)) (rationalCountPartition (Real.exp (2*J)) (2*m+1)) m =
      countStationary J i * bulkCountConditional J i j := by
    simpa only [hi, hj, centralSystematicCountFlow] using normalizedRandomCountWeight_eq_systematic_countFlow J i j
  simp only [centralRandomCountFlow, hC]

#print axioms randomCountWeight_eq_scaled_countJointWeight
#print axioms rationalCountPartition_eq_scaled
#print axioms normalizedRandomCountWeight_eq_systematic_countFlow
#print axioms centralRandomCountFlow_eq_scaled_systematic

end ATUF.PC652

end Portable_ATUF_PC652CountWeightBridge

/- Source ATUF_PC652RandomCountStationary.lean -/
section Portable_ATUF_PC652RandomCountStationary

namespace ATUF.PC652

open scoped BigOperators

/-- Detailed balance on the full finite count square. Edges use the
horizontal and vertical detailed-balance identities, and all other
off-diagonal pairs have zero flow. -/
theorem finiteCountTransition_detailedBalance {a : ℕ} {q : ℝ} (hq : 0 < q)
    (c d : CountState a) :
    randomCountWeight q a c.1.val c.2.val * finiteCountTransition q c d =
      randomCountWeight q a d.1.val d.2.val * finiteCountTransition q d c := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := c
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := d
  change randomCountWeight q a x y * countTransition q a (x,y) (u,v) =
    randomCountWeight q a u v * countTransition q a (u,v) (x,y)
  by_cases h₀ : (x,y) = (u,v)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₀
    rfl
  by_cases h₁ : (x+1,y) = (u,v)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    exact countTransition_left_detailedBalance hq (by omega)
  by_cases h₂ : (u+1,v) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
    exact (countTransition_left_detailedBalance hq (by omega)).symm
  by_cases h₃ : (x,y+1) = (u,v)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₃
    exact countTransition_right_detailedBalance hq (by omega)
  by_cases h₄ : (u,v+1) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₄
    exact (countTransition_right_detailedBalance hq (by omega)).symm
  have hNe := h₀
  simp only [ Prod.mk.injEq] at h₀ h₁ h₂ h₃ h₄
  have hLeft := countTransition_nonadjacent q a x y (u,v)
    (by simpa only [ne_eq, Prod.mk.injEq] using h₁)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (by simpa only [ne_eq, Prod.mk.injEq] using h₃)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)
    hNe
  have hRight := countTransition_nonadjacent q a u v (x,y)
    (by simpa only [ne_eq, Prod.mk.injEq] using h₂)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (by simpa only [ne_eq, Prod.mk.injEq] using h₄)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega)
  simp [hLeft, hRight]

/-- The normalized random count probability mass. -/
noncomputable def randomCountStationary {a : ℕ} (q : ℝ) (c : CountState a) : ℝ :=
  randomCountWeight q a c.1.val c.2.val / rationalCountPartition q a

theorem rationalCountPartition_pos {q : ℝ} (hq : 0 < q) (a : ℕ) :
    0 < rationalCountPartition q a := by
  unfold rationalCountPartition
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  exact randomCountWeight_pos hq (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)

theorem randomCountStationary_pos {a : ℕ} {q : ℝ} (hq : 0 < q) (c : CountState a) :
    0 < randomCountStationary q c :=
  div_pos (randomCountWeight_pos hq (Nat.le_of_lt_succ c.1.isLt) (Nat.le_of_lt_succ c.2.isLt))
    (rationalCountPartition_pos hq a)

theorem randomCountStationary_total {a : ℕ} {q : ℝ} (hq : 0 < q) :
    ∑ c : CountState a, randomCountStationary q c = 1 := by
  unfold randomCountStationary
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  exact mul_inv_cancel₀ (rationalCountPartition_pos hq a).ne'

theorem randomCountStationary_invariant {a : ℕ} {q : ℝ} (hq : 0 < q) (d : CountState a) :
    ∑ c, randomCountStationary q c * finiteCountTransition q c d = randomCountStationary q d := by
  unfold randomCountStationary
  calc
    _ = ∑ c, (randomCountWeight q a d.1.val d.2.val / rationalCountPartition q a) *
        finiteCountTransition q d c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, finiteCountTransition_detailedBalance hq c d]
    _ = _ := by rw [← Finset.mul_sum, finiteCountTransition_row_sum, mul_one]

#print axioms finiteCountTransition_detailedBalance
#print axioms rationalCountPartition_pos
#print axioms randomCountStationary_pos
#print axioms randomCountStationary_total
#print axioms randomCountStationary_invariant

end ATUF.PC652

end Portable_ATUF_PC652RandomCountStationary

/- Source ATUF_PC652PoissonCommute.lean -/
section Portable_ATUF_PC652PoissonCommute

namespace ATUF.PC652

open scoped Matrix BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- The action of `I - P` on a column function. -/
def poissonGenerator (P : Matrix Ω Ω ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  f - P *ᵥ f

/-- The quadratic energy of the discrete Poisson operator. -/
def poissonEnergy (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, π x * f x * poissonGenerator P f x

theorem poissonGenerator_weighted_sum_eq_zero {π : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hStationary : π ᵥ* P = π) (f : Ω → ℝ) :
    (∑ x, π x * poissonGenerator P f x) = 0 := by
  have hMean : (∑ x, π x * (P *ᵥ f) x) = ∑ x, π x * f x := by
    change π ⬝ᵥ (P *ᵥ f) = π ⬝ᵥ f
    rw [Matrix.dotProduct_mulVec, hStationary]
  simp only [poissonGenerator, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hMean, sub_self]

/-- Stationarity and normalization recover the missing Poisson equation
at the target. -/
theorem poissonGenerator_eq_one_sub_target [DecidableEq Ω] {π : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hStationary : π ᵥ* P = π) (hNorm : ∑ x, π x = 1) {v : Ω} (hπ : 0 < π v)
    {h : Ω → ℝ} (hOff : ∀ x ≠ v, poissonGenerator P h x = 1) :
    ∀ x, poissonGenerator P h x = 1 - if x = v then 1 / π v else 0 := by
  have hTerm (x : Ω) : π x * poissonGenerator P h x = π x +
      if x = v then π v * (poissonGenerator P h v - 1) else 0 := by
    by_cases hx : x = v
    · subst x
      simp only [ ite_true]
      ring
    · simp [hx, hOff x hx]
  have hMean := poissonGenerator_weighted_sum_eq_zero hStationary h
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hNorm] at hMean
  have hAt : poissonGenerator P h v - 1 = -1 / π v := by
    apply (eq_div_iff hπ.ne').2
    linarith only [hMean]
  intro x
  by_cases hx : x = v
  · subst x
    simp only [ ite_true]
    rw [neg_div] at hAt
    linarith only [hAt]
  · simp [hx, hOff x hx]

private theorem poissonGenerator_sub (P : Matrix Ω Ω ℝ) (f g : Ω → ℝ) :
    poissonGenerator P (f - g) = poissonGenerator P f - poissonGenerator P g := by
  funext x
  simp only [poissonGenerator, Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- The difference of the two target functions has energy equal to the
sum of the two endpoint values. -/
theorem poisson_commute_energy [DecidableEq Ω] {π : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hStationary : π ᵥ* P = π) (hNorm : ∑ x, π x = 1)
    {u v : Ω} (hπu : 0 < π u) (hπv : 0 < π v)
    {hU hV : Ω → ℝ} (hUzero : hU u = 0) (hVzero : hV v = 0)
    (hUoff : ∀ x ≠ u, poissonGenerator P hU x = 1)
    (hVoff : ∀ x ≠ v, poissonGenerator P hV x = 1) :
    poissonEnergy π P (hV - hU) = hV u + hU v := by
  let g := hV - hU
  have hEq (x : Ω) : poissonGenerator P g x =
      (if x = u then 1 / π u else 0) - (if x = v then 1 / π v else 0) := by
    change poissonGenerator P (hV - hU) x = _
    rw [poissonGenerator_sub, Pi.sub_apply,
      poissonGenerator_eq_one_sub_target hStationary hNorm hπu hUoff x,
      poissonGenerator_eq_one_sub_target hStationary hNorm hπv hVoff x]
    ring
  have hPoint (j : Ω) (hπj : 0 < π j) :
      (∑ x, π x * g x * (if x = j then 1 / π j else 0)) = g j := by
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    field_simp [hπj.ne']
  change (∑ x, π x * g x * poissonGenerator P g x) = _
  simp_rw [hEq, mul_sub, Finset.sum_sub_distrib, hPoint u hπu, hPoint v hπv]
  simp only [g, Pi.sub_apply, hUzero, hVzero, sub_zero, zero_sub, sub_neg_eq_add]

/-- Any resistance upper bound for the difference of the two Poisson
vectors bounds their commute time. The analytic hitting-time realization
of those vectors is supplied separately. -/
theorem poisson_commute_le_of_resistance [DecidableEq Ω] {π : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hStationary : π ᵥ* P = π) (hNorm : ∑ x, π x = 1)
    {u v : Ω} (hπu : 0 < π u) (hπv : 0 < π v)
    {hU hV : Ω → ℝ} (hUzero : hU u = 0) (hVzero : hV v = 0)
    (hUoff : ∀ x ≠ u, poissonGenerator P hU x = 1)
    (hVoff : ∀ x ≠ v, poissonGenerator P hV x = 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hRes : ((hV - hU) u - (hV - hU) v) ^ 2 ≤ R * poissonEnergy π P (hV - hU)) :
    hV u + hU v ≤ R := by
  rw [poisson_commute_energy hStationary hNorm hπu hπv hUzero hVzero hUoff hVoff] at hRes
  simp only [Pi.sub_apply, hUzero, hVzero, sub_zero, zero_sub, sub_neg_eq_add] at hRes
  rcases le_or_gt (hV u + hU v) 0 with hNonpos | hPos
  · exact hNonpos.trans hR
  · apply (mul_le_mul_iff_of_pos_left hPos).mp
    simpa only [pow_two, mul_comm (hV u + hU v) R] using hRes

/-- The Poisson energy of a stationary kernel is half the directed sum
of squared differences. This identity does not require reversibility. -/
theorem poissonEnergy_eq_half_directed {π : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hStationary : π ᵥ* P = π) (hRows : ∀ x, ∑ y, P x y = 1) (f : Ω → ℝ) :
    poissonEnergy π P f = (∑ x, ∑ y, π x * P x y * (f x - f y) ^ 2) / 2 := by
  have hRow : (∑ x, ∑ y, (π x * f x ^ 2) * P x y) = ∑ x, π x * f x ^ 2 := by
    simp_rw [← Finset.mul_sum, hRows, mul_one]
  have hCol : (∑ x, ∑ y, (π x * P x y) * f y ^ 2) = ∑ x, π x * f x ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    change (π ᵥ* P) y * f y ^ 2 = π y * f y ^ 2
    rw [hStationary]
  have hCross : (∑ x, ∑ y, (π x * f x) * (P x y * f y)) =
      ∑ x, π x * f x * (P *ᵥ f) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hEnergy : poissonEnergy π P f = (∑ x, π x * f x ^ 2) - ∑ x, π x * f x * (P *ᵥ f) x := by
    unfold poissonEnergy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [poissonGenerator, Pi.sub_apply]
    ring
  have hExpand (x y : Ω) : π x * P x y * (f x - f y) ^ 2 =
      (π x * f x ^ 2) * P x y + (π x * P x y) * f y ^ 2 - 2 * ((π x * f x) * (P x y * f y)) := by
    ring
  have hDirected : (∑ x, ∑ y, π x * P x y * (f x - f y) ^ 2) =
      (∑ x, ∑ y, (π x * f x ^ 2) * P x y) + (∑ x, ∑ y, (π x * P x y) * f y ^ 2) -
        2 * ∑ x, ∑ y, (π x * f x) * (P x y * f y) := by
    simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hEnergy, hDirected, hRow, hCol, hCross]
  ring

#print axioms poissonGenerator_weighted_sum_eq_zero
#print axioms poissonGenerator_eq_one_sub_target
#print axioms poisson_commute_energy
#print axioms poisson_commute_le_of_resistance
#print axioms poissonEnergy_eq_half_directed

end ATUF.PC652

end Portable_ATUF_PC652PoissonCommute

/- Source ATUF_PC652HittingSurvival.lean -/
section Portable_ATUF_PC652HittingSurvival

namespace ATUF.PC652

open scoped Matrix BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Finite killed-chain survival, including the requirement that the initial
state has avoided the target. -/
def killedSurvival (P : Matrix Ω Ω ℝ) (v : Ω) : ℕ → Ω → ℝ
  | 0, x => if x = v then 0 else 1
  | n + 1, x => if x = v then 0 else ∑ y, P x y * killedSurvival P v n y

@[simp] theorem killedSurvival_target (P : Matrix Ω Ω ℝ) (v : Ω) (n : ℕ) :
    killedSurvival P v n v = 0 := by
  cases n <;> simp [killedSurvival]

theorem killedSurvival_nonneg (P : Matrix Ω Ω ℝ) (hP : ∀ x y, 0 ≤ P x y) (v : Ω)
    (n : ℕ) (x : Ω) : 0 ≤ killedSurvival P v n x := by
  induction n generalizing x with
  | zero => simp only [killedSurvival]; split <;> norm_num
  | succ n ih =>
    simp only [killedSurvival]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih y)

theorem killedSurvival_antitone (P : Matrix Ω Ω ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hRow : ∀ x, ∑ y, P x y = 1) (v x : Ω) : Antitone (fun n => killedSurvival P v n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero =>
    by_cases hx : x = v
    · subst x
      simp
    · simp only [killedSurvival, ite_eq_right hx]
      refine le_trans (Finset.sum_le_sum ?_) (le_of_eq (hRow x))
      intro y _
      apply mul_le_of_le_one_right (hP x y)
      split <;> norm_num
  | succ n ih =>
    by_cases hx : x = v
    · subst x
      simp
    · simp only [killedSurvival, ite_eq_right hx]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP x y)

/-- The tail-sum realization of expected first hitting cost. -/
noncomputable def hittingSurvivalCost (P : Matrix Ω Ω ℝ) (v x : Ω) : ℝ :=
  ∑' n, killedSurvival P v n x

@[simp] theorem hittingSurvivalCost_target (P : Matrix Ω Ω ℝ) (v : Ω) :
    hittingSurvivalCost P v v = 0 := by
  simp [hittingSurvivalCost]

theorem hittingSurvivalCost_poisson (P : Matrix Ω Ω ℝ) {v : Ω}
    (hSummable : ∀ x, Summable (fun n => killedSurvival P v n x)) {x : Ω} (hx : x ≠ v) :
    poissonGenerator P (hittingSurvivalCost P v) x = 1 := by
  have hTail : ∑' n, killedSurvival P v (n + 1) x = ∑ y, P x y * hittingSurvivalCost P v y := by
    simp only [killedSurvival, ite_eq_right hx, hittingSurvivalCost]
    rw [Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun y _ => (hSummable y).tsum_mul_left _
    · exact fun y _ => (hSummable y).mul_left _
  have hCost : hittingSurvivalCost P v x = 1 + ∑ y, P x y * hittingSurvivalCost P v y := by
    unfold hittingSurvivalCost at ⊢
    rw [(hSummable x).tsum_eq_zero_add, hTail]
    simp [killedSurvival, hx, hittingSurvivalCost]
  simp only [poissonGenerator, Pi.sub_apply, Matrix.mulVec, dotProduct]
  linarith

/-- Markov's bound on avoiding the target through time `t`. -/
theorem killedSurvival_le_cost_div (P : Matrix Ω Ω ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y, P x y = 1) (v x : Ω)
    (hSummable : Summable (fun n => killedSurvival P v n x)) (t : ℕ) :
    killedSurvival P v t x ≤ hittingSurvivalCost P v x / ((t : ℝ) + 1) := by
  apply (le_div_iff₀ (by positivity : 0 < (t : ℝ) + 1)).2
  calc
    killedSurvival P v t x * ((t : ℝ) + 1) =
        ∑ _n ∈ Finset.range (t + 1), killedSurvival P v t x := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ Finset.range (t + 1), killedSurvival P v n x := by
      exact Finset.sum_le_sum fun n hn =>
        killedSurvival_antitone P hP hRow v x (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    _ ≤ hittingSurvivalCost P v x :=
      hSummable.sum_le_tsum _ fun n _ => killedSurvival_nonneg P hP v n x

theorem killedSurvival_add_le (P : Matrix Ω Ω ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (v : Ω) (s t : ℕ) (r : ℝ) (hBound : ∀ x, killedSurvival P v t x ≤ r) (x : Ω) :
    killedSurvival P v (s + t) x ≤ r * killedSurvival P v s x := by
  induction s generalizing x with
  | zero =>
    by_cases hx : x = v
    · subst x
      simp
    · simpa [killedSurvival, hx] using hBound x
  | succ s ih =>
    by_cases hx : x = v
    · subst x
      simp
    · simp only [Nat.succ_add, killedSurvival, ite_eq_right hx, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (ih y) (hP x y)

/-- A uniform strict survival bound at one positive time makes the killed
tail summable at every starting state. -/
theorem killedSurvival_summable_of_block (P : Matrix Ω Ω ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y, P x y = 1) (v : Ω)
    {B : ℕ} (hB : 0 < B) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hBound : ∀ x, killedSurvival P v B x ≤ r) (x : Ω) :
    Summable (fun n => killedSurvival P v n x) := by
  have hStep (k : ℕ) : killedSurvival P v (k * B) x ≤ r ^ k := by
    induction k with
    | zero => simp only [zero_mul, pow_zero, killedSurvival]; split <;> norm_num
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (killedSurvival_add_le P hP v (k * B) B r hBound x).trans
        (mul_le_mul_of_nonneg_left ih hr₀)
  have hSums (k : ℕ) :
      (∑ n ∈ Finset.range (k * B), killedSurvival P v n x) ≤
        (B : ℝ) * ∑ j ∈ Finset.range k, r ^ j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      apply add_le_add ih
      calc
        (∑ i ∈ Finset.range B, killedSurvival P v (k * B + i) x) ≤
            ∑ _i ∈ Finset.range B, r ^ k :=
          Finset.sum_le_sum fun i _ =>
            (killedSurvival_antitone P hP hRow v x (Nat.le_add_right _ _)).trans (hStep k)
        _ = (B : ℝ) * r ^ k := by simp [nsmul_eq_mul]
  refine summable_of_sum_range_le (c := (B : ℝ) * ∑' j, r ^ j) (killedSurvival_nonneg P hP v · x) ?_
  intro n
  calc
    (∑ j ∈ Finset.range n, killedSurvival P v j x) ≤
        ∑ j ∈ Finset.range (n * B), killedSurvival P v j x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        exact Nat.le_mul_of_pos_right _ hB
      · exact fun j _ _ => killedSurvival_nonneg P hP v j x
    _ ≤ (B : ℝ) * ∑ j ∈ Finset.range n, r ^ j := hSums n
    _ ≤ (B : ℝ) * ∑' j, r ^ j := by
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum _ fun j _ => pow_nonneg hr₀ j)
        (Nat.cast_nonneg B)

theorem killedSurvival_exists_lt_one (P : Matrix Ω Ω ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y, P x y = 1) {v x : Ω}
    (hReach : Relation.ReflTransGen (fun x y => 0 < P x y) x v) :
    ∃ n, killedSurvival P v n x < 1 := by
  induction hReach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp⟩
  | @head x y hxy _ ih =>
    by_cases hx : x = v
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      have hLe (z : Ω) : killedSurvival P v n z ≤ 1 := by
        apply (killedSurvival_antitone P hP hRow v z (Nat.zero_le _)).trans
        simp only [killedSurvival]
        split <;> norm_num
      have hPos : 0 < ∑ z, P x z * (1 - killedSurvival P v n z) := by
        exact (mul_pos hxy (sub_pos.mpr hn)).trans_le
          (Finset.single_le_sum (fun z _ => mul_nonneg (hP x z) (sub_nonneg.mpr (hLe z)))
            (Finset.mem_univ y))
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hRow x] at hPos
      simpa [killedSurvival, hx] using sub_pos.mp hPos

theorem killedSurvival_summable_of_reachable (P : Matrix Ω Ω ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y, P x y = 1) (v : Ω)
    (hReach : ∀ x, Relation.ReflTransGen (fun x y => 0 < P x y) x v) (x : Ω) :
    Summable (fun n => killedSurvival P v n x) := by
  classical
  choose n hn using fun y => killedSurvival_exists_lt_one P hP hRow (hReach y)
  let B := Finset.univ.sup n + 1
  have hStrict (y : Ω) : killedSurvival P v B y < 1 :=
    (killedSurvival_antitone P hP hRow v y
      ((Finset.le_sup (Finset.mem_univ y)).trans (Nat.le_succ _))).trans_lt (hn y)
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ
    (fun y => killedSurvival P v B y) ⟨v, Finset.mem_univ v⟩
  exact killedSurvival_summable_of_block P hP hRow v (Nat.succ_pos _)
    (killedSurvival_nonneg P hP v B y) (hStrict y) (fun z => hy z (Finset.mem_univ z)) x

#print axioms killedSurvival_antitone
#print axioms killedSurvival_summable_of_reachable
#print axioms killedSurvival_summable_of_block
#print axioms hittingSurvivalCost_target
#print axioms hittingSurvivalCost_poisson
#print axioms killedSurvival_le_cost_div

end ATUF.PC652

end Portable_ATUF_PC652HittingSurvival

/- Source ATUF_PC652CountSpinFlip.lean -/
section Portable_ATUF_PC652CountSpinFlip

namespace ATUF.PC652

open scoped BigOperators Matrix

private theorem leftDown_reflect_eq_leftUp {q : ℝ} (hq : 0 < q) {a x y : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) :
    leftDown q a (a-x) (a-y) = leftUp q a x y := by
  have h := leftUp_reflect_eq_leftDown hq (Nat.sub_le a x) (Nat.sub_le a y)
  rw [show a-(a-x) = x by omega, show a-(a-y) = y by omega] at h
  exact h.symm

private theorem leftUp_reflect_term {q : ℝ} (hq : 0 < q) {a x y u v : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) (hu : u ≤ a) (hv : v ≤ a) :
    leftUp q a (a-x) (a-y) * (if (a-x+1,a-y) = (a-u,a-v) then 1 else 0) =
      leftDown q a x y * (if (x-1,y) = (u,v) then 1 else 0) := by
  rw [leftUp_reflect_eq_leftDown hq hx hy]
  by_cases h : x = 0
  · simp [h, leftDown]
  have hiff : (a-x+1,a-y) = (a-u,a-v) ↔ (x-1,y) = (u,v) := by
    simp only [Prod.mk.injEq]
    omega
  simp only [hiff]

private theorem leftDown_reflect_term {q : ℝ} (hq : 0 < q) {a x y u v : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) (hu : u ≤ a) (hv : v ≤ a) :
    leftDown q a (a-x) (a-y) * (if (a-x-1,a-y) = (a-u,a-v) then 1 else 0) =
      leftUp q a x y * (if (x+1,y) = (u,v) then 1 else 0) := by
  have h := leftUp_reflect_term hq (Nat.sub_le a x) (Nat.sub_le a y)
    (Nat.sub_le a u) (Nat.sub_le a v)
  rwa [show a-(a-x) = x by omega, show a-(a-y) = y by omega,
    show a-(a-u) = u by omega, show a-(a-v) = v by omega, eq_comm] at h

/-- Flipping both counts leaves every transition entry unchanged. -/
theorem countTransition_reflect {q : ℝ} (hq : 0 < q) {a x y u v : ℕ}
    (hx : x ≤ a) (hy : y ≤ a) (hu : u ≤ a) (hv : v ≤ a) :
    countTransition q a (a-x,a-y) (a-u,a-v) = countTransition q a (x,y) (u,v) := by
  have hIff (x₁ x₂ y₁ y₂ : ℕ) : (x₁,x₂) = (y₁,y₂) ↔ (x₂,x₁) = (y₂,y₁) := by
    simp [and_comm]
  have hUpR : rightUp q a (a-x) (a-y) * (if (a-x,a-y+1) = (a-u,a-v) then 1 else 0) =
      rightDown q a x y * (if (x,y-1) = (u,v) then 1 else 0) := by
    unfold rightUp rightDown
    simpa only [(hIff (a-y+1) (a-x) (a-v) (a-u)), (hIff (y-1) x v u)] using
      leftUp_reflect_term hq hy hx hv hu
  have hDownR : rightDown q a (a-x) (a-y) * (if (a-x,a-y-1) = (a-u,a-v) then 1 else 0) =
      rightUp q a x y * (if (x,y+1) = (u,v) then 1 else 0) := by
    unfold rightUp rightDown
    simpa only [(hIff (a-y-1) (a-x) (a-v) (a-u)), (hIff (y+1) x v u)] using
      leftDown_reflect_term hq hy hx hv hu
  have hHold : hold q a (a-x) (a-y) = hold q a x y := by
    unfold hold rightUp rightDown
    rw [leftUp_reflect_eq_leftDown hq hx hy, leftDown_reflect_eq_leftUp hq hx hy,
      leftUp_reflect_eq_leftDown hq hy hx, leftDown_reflect_eq_leftUp hq hy hx]
    ring
  have hEq : (a-x,a-y) = (a-u,a-v) ↔ (x,y) = (u,v) := by
    simp only [Prod.mk.injEq]
    omega
  unfold countTransition
  simp only [countHeatBath]
  rw [leftUp_reflect_term hq hx hy hu hv, leftDown_reflect_term hq hx hy hu hv,
    hUpR, hDownR, hHold]
  simp only [hEq]
  ring

/-- Count-state permutation induced by global spin flip. -/
def countSpinFlip (a : ℕ) : CountState a ≃ CountState a :=
  (Fin.revPerm (n := a+1)).prodCongr (Fin.revPerm (n := a+1))

theorem finiteCountTransition_spinFlip {a : ℕ} {q : ℝ} (hq : 0 < q)
    (c d : CountState a) :
    finiteCountTransition q (countSpinFlip a c) (countSpinFlip a d) =
      finiteCountTransition q c d := by
  change countTransition q a (c.1.rev.val,c.2.rev.val) (d.1.rev.val,d.2.rev.val) =
    countTransition q a (c.1.val,c.2.val) (d.1.val,d.2.val)
  simp only [Fin.val_rev]
  rw [show a+1-(c.1.val+1) = a-c.1.val by omega, show a+1-(c.2.val+1) = a-c.2.val by omega,
    show a+1-(d.1.val+1) = a-d.1.val by omega, show a+1-(d.2.val+1) = a-d.2.val by omega]
  exact countTransition_reflect hq (Nat.le_of_lt_succ c.1.isLt) (Nat.le_of_lt_succ c.2.isLt)
    (Nat.le_of_lt_succ d.1.isLt) (Nat.le_of_lt_succ d.2.isLt)

/-- Transport killed survival under a finite transition symmetry. -/
theorem killedSurvival_equiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (e : Ω ≃ Ω) (hP : ∀ x y, P (e x) (e y) = P x y)
    (v : Ω) (t : ℕ) (x : Ω) :
    killedSurvival P (e v) t (e x) = killedSurvival P v t x := by
  induction t generalizing x with
  | zero => simp [killedSurvival]
  | succ t ih =>
    by_cases hx : x = v
    · subst x
      simp
    · simp only [killedSurvival, EmbeddingLike.apply_eq_iff_eq, ite_eq_right hx]
      rw [← e.sum_comp]
      simp only [hP, ih]

theorem hittingSurvivalCost_equiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (e : Ω ≃ Ω) (hP : ∀ x y, P (e x) (e y) = P x y) (v x : Ω) :
    hittingSurvivalCost P (e v) (e x) = hittingSurvivalCost P v x := by
  simp only [hittingSurvivalCost, killedSurvival_equiv P e hP]

theorem countGround_hittingSurvivalCost_eq {a : ℕ} {q : ℝ} (hq : 0 < q) :
    hittingSurvivalCost (finiteCountTransition q) (Fin.last a, Fin.last a) (0, 0) =
      hittingSurvivalCost (finiteCountTransition q) (0, 0) (Fin.last a, Fin.last a) := by
  have h := hittingSurvivalCost_equiv (finiteCountTransition q) (countSpinFlip a)
    (finiteCountTransition_spinFlip hq) (0, 0) (Fin.last a, Fin.last a)
  simpa [countSpinFlip] using h

#print axioms countTransition_reflect
#print axioms finiteCountTransition_spinFlip
#print axioms killedSurvival_equiv
#print axioms hittingSurvivalCost_equiv
#print axioms countGround_hittingSurvivalCost_eq

end ATUF.PC652

end Portable_ATUF_PC652CountSpinFlip

/- Source ATUF_PC652FiniteWitness.lean -/
section Portable_ATUF_PC652FiniteWitness

/-!
Scalar estimates for the finite-coupling PC-652 witness. The Markov kernels,
Dirichlet-form bounds, and total-variation estimates are proved analytically
in research/PC652-FiniteWitness.md.
-/

namespace ATUF.PC652

theorem bernoulli_sub {u : ℝ} (hu : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  have hneg : (-2 : ℝ) ≤ -u := by linarith
  simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hneg k

theorem inverse_bernoulli {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (k : ℕ) :
    (1 - u) ^ k ≤ 1 / (1 + (k : ℝ) * u) := by
  have hbase : 0 ≤ 1 - u := sub_nonneg.mpr hu₁
  apply (le_div_iff₀ (by positivity)).2
  calc
    (1 - u) ^ k * (1 + (k : ℝ) * u) ≤ (1 - u) ^ k * (1 + u) ^ k :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) k)
        (pow_nonneg hbase k)
    _ = ((1 - u) * (1 + u)) ^ k := (mul_pow _ _ _).symm
    _ ≤ (1 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg u]) k
    _ = 1 := one_pow k

theorem contraction_le_one_ninth {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    {k : ℕ} (hk : 8 ≤ (k : ℝ) * u) :
    (1 - u) ^ k ≤ 1 / 9 := by
  refine (inverse_bernoulli hu₀ hu₁ k).trans ?_
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

theorem systematic_time_lower {gap : ℝ} (hgap₀ : 0 < gap) (hgap₁ : gap ≤ 1)
    (t : ℕ) (ht : (1 - gap) ^ t / 2 ≤ 1 / 4) :
    1 / (2 * gap) ≤ (t : ℝ) := by
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [bernoulli_sub hgap₁ t]

theorem resistance_denominator_le_two {resistanceCorrection errorCorrection : ℝ}
    (hres' : resistanceCorrection ≤ 1 / 16) (herr' : errorCorrection ≤ 1 / 256) :
    (Real.sqrt (1 + resistanceCorrection) + 2 * Real.sqrt errorCorrection) ^ 2 ≤ 2 := by
  have hs : Real.sqrt (1 + resistanceCorrection) ≤ 9 / 8 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 9 / 8)).mpr
    linarith
  have he : Real.sqrt errorCorrection ≤ 1 / 16 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 16)).mpr
    nlinarith
  have hsum : Real.sqrt (1 + resistanceCorrection) + 2 * Real.sqrt errorCorrection ≤ 5 / 4 := by
    linarith
  have hsquare : (Real.sqrt (1 + resistanceCorrection) + 2 * Real.sqrt errorCorrection) ^ 2 ≤
      (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
  linarith

theorem random_startup_and_tail_tv {p gap prefactor : ℝ} {blocks tail : ℕ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hg₀ : 0 ≤ gap) (hg₁ : gap ≤ 1)
    (hblocks : 8 ≤ (blocks : ℝ) * p) (htail : 8 ≤ (tail : ℝ) * gap)
    (hprefactor : prefactor ≤ 1) :
    (1 - p) ^ blocks + prefactor * (1 - gap) ^ tail ≤ 1 / 4 := by
  have hb := contraction_le_one_ninth hp₀ hp₁ hblocks
  have ht := contraction_le_one_ninth hg₀ hg₁ htail
  have hweight : prefactor * (1 - gap) ^ tail ≤ (1 - gap) ^ tail := by
    calc
      _ ≤ 1 * (1 - gap) ^ tail :=
        mul_le_mul_of_nonneg_right hprefactor (pow_nonneg (sub_nonneg.mpr hg₁) tail)
      _ = _ := one_mul _
  linarith

/-- Scale is the common low-temperature factor M² xᴸ. Times use sweeps
for the systematic chain and single updates for the random chain. -/
theorem update_normalized_ratio_ge {a m scale systematicGap systematicTime randomTime : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (hshape : a = 2 * m + 1)
    (hscale : 0 < scale) (hgap : 0 < systematicGap) (hrandom : 0 < randomTime)
    (hgapUpper : systematicGap ≤ 5 * scale)
    (hsystematicTime : 1 / (2 * systematicGap) ≤ systematicTime)
    (hrandomTime : randomTime ≤ 10 / ((m + 1) * scale / (6 * a))) :
    (a + 1) / 600 ≤ 2 * a * systematicTime / randomTime := by
  let gapLower : ℝ := (m + 1) * scale / (6 * a)
  have hgapLower : 0 < gapLower := by dsimp [gapLower]; positivity
  have hsys₀ : 0 ≤ systematicTime := (by positivity : (0 : ℝ) ≤ 1 / (2 * systematicGap)).trans
    hsystematicTime
  have hNum : 2 * a * (1 / (2 * systematicGap)) ≤ 2 * a * systematicTime :=
    mul_le_mul_of_nonneg_left hsystematicTime (by positivity)
  have hRecip : 1 / (10 / gapLower) ≤ 1 / randomTime :=
    one_div_le_one_div_of_le hrandom hrandomTime
  have hRecipGap : 1 / (5 * scale) ≤ 1 / systematicGap :=
    one_div_le_one_div_of_le hgap hgapUpper
  calc
    (a + 1) / 600 = a * gapLower * (1 / (5 * scale)) / 10 := by
      dsimp [gapLower]
      rw [hshape]
      field_simp; ring
    _ ≤ a * gapLower * (1 / systematicGap) / 10 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRecipGap (by positivity)) (by positivity)
    _ = (2 * a * (1 / (2 * systematicGap))) * (1 / (10 / gapLower)) := by
      field_simp
    _ ≤ (2 * a * systematicTime) * (1 / randomTime) :=
      mul_le_mul hNum hRecip (by positivity) (by positivity)
    _ = 2 * a * systematicTime / randomTime := by ring

theorem exists_odd_size_beating (C : ℝ) :
    ∃ a : ℕ, 3 ≤ a ∧ a % 2 = 1 ∧ C < ((a : ℝ) + 1) / 600 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have hN₀ : (0 : ℝ) < N := (le_max_right C 0).trans_lt hN
  have hNpos : 0 < N := by exact_mod_cast hN₀
  refine ⟨600 * N + 1, by omega, by omega, ?_⟩
  have hC : C < N := (le_max_left C 0).trans_lt hN
  push_cast
  linarith

#print axioms bernoulli_sub
#print axioms inverse_bernoulli
#print axioms contraction_le_one_ninth
#print axioms systematic_time_lower
#print axioms resistance_denominator_le_two
#print axioms random_startup_and_tail_tv
#print axioms update_normalized_ratio_ge
#print axioms exists_odd_size_beating

end ATUF.PC652

end Portable_ATUF_PC652FiniteWitness

/- Source ATUF_PC652Resistance.lean -/
section Portable_ATUF_PC652Resistance

open scoped BigOperators

namespace ATUF.PC652

/-- Series Cauchy–Schwarz in the convention that each conductor occurs once. -/
theorem weighted_path_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (conductance drop : ι → ℝ) (hpos : ∀ i ∈ s, 0 < conductance i) :
    (∑ i ∈ s, drop i) ^ 2 ≤
      (∑ i ∈ s, (conductance i)⁻¹) * ∑ i ∈ s, conductance i * (drop i) ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · exact fun i hi => inv_nonneg.mpr (hpos i hi).le
  · exact fun i hi => mul_nonneg (hpos i hi).le (sq_nonneg _)
  · intro i hi
    simpa only [← mul_assoc, inv_mul_cancel₀ (hpos i hi).ne', one_mul] using
      le_refl ((drop i) ^ 2)

/-- Telescope an oriented traversal through an unoriented edge set. Injectivity on
the path prevents counting any energy term twice. The edge drop may have either sign
as long as its square equals the squared traversal drop. -/
theorem path_resistance_le_dirichlet {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (conductance drop : ι → ℝ) (edge : ℕ → ι) (value : ℕ → ℝ) (n : ℕ)
    (hpos : ∀ i ∈ s, 0 < conductance i)
    (hsub : ∀ k < n, edge k ∈ s)
    (hinj : Set.InjOn edge (↑(Finset.range n) : Set ℕ))
    (hdrop : ∀ k < n, (value (k + 1) - value k) ^ 2 = (drop (edge k)) ^ 2) :
    (value n - value 0) ^ 2 ≤
      (∑ k ∈ Finset.range n, (conductance (edge k))⁻¹) *
        ∑ i ∈ s, conductance i * (drop i) ^ 2 := by
  have hpath : (Finset.range n).image edge ⊆ s := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact hsub k (Finset.mem_range.mp hk)
  have hseries := weighted_path_cauchy_schwarz (Finset.range n) (conductance ∘ edge)
    (fun k => value (k + 1) - value k) (fun k hk => hpos (edge k) (hsub k (Finset.mem_range.mp hk)))
  rw [Finset.sum_range_sub value] at hseries
  refine hseries.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · calc
      _ = ∑ k ∈ Finset.range n, conductance (edge k) * (drop (edge k)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Function.comp_apply, hdrop k (Finset.mem_range.mp hk)]
      _ = ∑ i ∈ (Finset.range n).image edge, conductance i * (drop i) ^ 2 := by
        rw [Finset.sum_image hinj]
      _ ≤ ∑ i ∈ s, conductance i * (drop i) ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hpath
          (fun i hi _ => mul_nonneg (hpos i hi).le (sq_nonneg _))
  · refine Finset.sum_nonneg (fun k hk => inv_nonneg.mpr ?_)
    exact (hpos (edge k) (hsub k (Finset.mem_range.mp hk))).le

/-- A lower bound on the conductance of each edge gives a uniform path cost. -/
theorem uniform_edge_resistance_le {ι : Type*} (s : Finset ι) (conductance : ι → ℝ)
    {c : ℝ} (hc : 0 < c) (hconductance : ∀ i ∈ s, c ≤ conductance i) :
    (∑ i ∈ s, (conductance i)⁻¹) ≤ s.card * c⁻¹ := by
  calc
    _ ≤ ∑ _ ∈ s, c⁻¹ := Finset.sum_le_sum (fun i hi => inv_anti₀ hc (hconductance i hi))
    _ = _ := by simp

/-- Three disjoint edge blocks can each spend their own energy term once. -/
theorem disjoint_edge_blocks_energy_le {ι : Type*} [DecidableEq ι]
    (s left middle right : Finset ι) (energy : ι → ℝ)
    (hnonneg : ∀ i ∈ s, 0 ≤ energy i)
    (hsub : left ∪ middle ∪ right ⊆ s)
    (hlm : Disjoint left middle) (hlr : Disjoint left right) (hmr : Disjoint middle right) :
    (∑ i ∈ left, energy i) + (∑ i ∈ middle, energy i) + (∑ i ∈ right, energy i) ≤
      ∑ i ∈ s, energy i := by
  have hdisjoint : Disjoint (left ∪ middle) right := Finset.disjoint_union_left.mpr ⟨hlr, hmr⟩
  rw [← Finset.sum_union hlm, ← Finset.sum_union hdisjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)

/-- Combine blocks whose squared endpoint drops are bounded by resistance times energy. -/
theorem series_of_resistance_bounds {ι : Type*} (s : Finset ι)
    (resistance energy drop : ι → ℝ)
    (hR : ∀ i ∈ s, 0 ≤ resistance i) (hE : ∀ i ∈ s, 0 ≤ energy i)
    (hdrop : ∀ i ∈ s, (drop i) ^ 2 ≤ resistance i * energy i) :
    (∑ i ∈ s, drop i) ^ 2 ≤ (∑ i ∈ s, resistance i) * ∑ i ∈ s, energy i := by
  let bound (i : ι) := Real.sqrt (resistance i * energy i)
  have habs : |∑ i ∈ s, drop i| ≤ ∑ i ∈ s, bound i := by
    refine (Finset.abs_sum_le_sum_abs drop s).trans (Finset.sum_le_sum ?_)
    intro i hi
    apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg (hR i hi) (hE i hi))).2
    simpa only [sq_abs] using hdrop i hi
  have hbound : 0 ≤ ∑ i ∈ s, bound i := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  refine (sq_le_sq.mpr (by rwa [abs_of_nonneg hbound])).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hR hE
    (fun i hi => (Real.sq_sqrt (mul_nonneg (hR i hi) (hE i hi))).le)

/-- The four different edges of a square, each of conductance c. The two
branches are oriented from a to b through p and q. -/
def centralSquareEnergy (c a p q b : ℝ) : ℝ :=
  c * ((p - a) ^ 2 + (b - p) ^ 2 + (q - a) ^ 2 + (b - q) ^ 2)

/-- The minimum energy for fixed opposite vertices is exactly c * (b-a)^2,
attained when both intermediate values are the midpoint. -/
theorem central_square_energy_decomposition (c a p q b : ℝ) :
    centralSquareEnergy c a p q b =
      c * (b - a) ^ 2 + 2 * c * ((p - (a + b) / 2) ^ 2 + (q - (a + b) / 2) ^ 2) := by
  unfold centralSquareEnergy
  ring

theorem central_square_midpoint_energy (c a b : ℝ) :
    centralSquareEnergy c a ((a + b) / 2) ((a + b) / 2) b = c * (b - a) ^ 2 := by
  rw [central_square_energy_decomposition]
  ring

theorem central_square_parallel_resistance {c : ℝ} (hc : 0 < c) (a p q b : ℝ) :
    (b - a) ^ 2 ≤ c⁻¹ * centralSquareEnergy c a p q b := by
  have hmin : c * (b - a) ^ 2 ≤ centralSquareEnergy c a p q b := by
    rw [central_square_energy_decomposition]
    exact le_add_of_nonneg_right (by positivity)
  calc
    (b - a) ^ 2 = c⁻¹ * (c * (b - a) ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * centralSquareEnergy c a p q b := mul_le_mul_of_nonneg_left hmin (by positivity)

/-- Place a path at either end of the square. An ambient energy upper bound
on the sum of the three block energies expresses their edge-disjointness. -/
theorem central_square_with_grounding_paths {c a p q b lower upper leftR rightR leftE rightE E : ℝ}
    (hc : 0 < c) (hleftR : 0 ≤ leftR) (hrightR : 0 ≤ rightR)
    (hleftE : 0 ≤ leftE) (hrightE : 0 ≤ rightE)
    (hleft : (a - lower) ^ 2 ≤ leftR * leftE)
    (hright : (upper - b) ^ 2 ≤ rightR * rightE)
    (hE : leftE + centralSquareEnergy c a p q b + rightE ≤ E) :
    (upper - lower) ^ 2 ≤ (leftR + c⁻¹ + rightR) * E := by
  let R : Fin 3 → ℝ := ![leftR, c⁻¹, rightR]
  let B : Fin 3 → ℝ := ![leftE, centralSquareEnergy c a p q b, rightE]
  let drop : Fin 3 → ℝ := ![a - lower, b - a, upper - b]
  have hcenterE : 0 ≤ centralSquareEnergy c a p q b := by
    unfold centralSquareEnergy
    positivity
  have hR : ∀ i ∈ Finset.univ, 0 ≤ R i := by
    intro i _
    fin_cases i <;> simp [R, hleftR, hrightR, hc.le]
  have hB : ∀ i ∈ Finset.univ, 0 ≤ B i := by
    intro i _
    fin_cases i <;> simp [B, hleftE, hcenterE, hrightE]
  have hD : ∀ i ∈ Finset.univ, (drop i) ^ 2 ≤ R i * B i := by
    have hcenter := central_square_parallel_resistance hc a p q b
    intro i _
    fin_cases i <;> simp [drop, R, B, hleft, hcenter, hright]
  have hblocks := series_of_resistance_bounds Finset.univ R B drop hR hB hD
  have htotal : (a - lower + (b - a) + (upper - b)) = upper - lower := by ring
  have hblocks' : (upper - lower) ^ 2 ≤
      (leftR + c⁻¹ + rightR) * (leftE + centralSquareEnergy c a p q b + rightE) := by
    simpa [Fin.sum_univ_three, R, B, drop, htotal] using hblocks
  exact hblocks'.trans (mul_le_mul_of_nonneg_left hE (by positivity))

/-- Express the total resistance in the same dimensionless correction used
in the finite-coupling Poincaré calculation. -/
theorem grounded_resistance_le_normalized {c leftR rightR correction : ℝ}
    (hc : 0 < c) (hcorrection : c * (leftR + rightR) ≤ correction) :
    leftR + c⁻¹ + rightR ≤ (1 + correction) / c := by
  apply (le_div_iff₀ hc).2
  calc
    (leftR + c⁻¹ + rightR) * c = 1 + c * (leftR + rightR) := by
      field_simp
      ring
    _ ≤ 1 + correction := add_le_add_right hcorrection 1

/-- Arithmetic for the count-lump grounding paths. Here w = exp(-J), C = 4^a,
and the two side paths have already been bounded by the same length and weight. -/
theorem count_lump_grounding_correction {a Z w C c leftR rightR : ℝ}
    (hZ : 0 < Z) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hleft : leftR ≤ 4 * a ^ 2 * Z * w) (hright : rightR ≤ 4 * a ^ 2 * Z * w)
    (hcUpper : c ≤ C * w / (2 * Z)) :
    c * (leftR + rightR) ≤ 4 * a ^ 2 * C * w ^ 2 := by
  calc
    c * (leftR + rightR) ≤ c * (8 * a ^ 2 * Z * w) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ ≤ (C * w / (2 * Z)) * (8 * a ^ 2 * Z * w) :=
      mul_le_mul_of_nonneg_right hcUpper (by positivity)
    _ = _ := by field_simp; ring

/-- Connect the resistance and approximation corrections to the existing
finite-witness denominator estimate. -/
theorem poincare_of_small_resistance_and_error {c variance E resistanceCorrection errorCorrection : ℝ}
    (hc : 0 < c) (hE : 0 ≤ E)
    (hres : resistanceCorrection ≤ 1 / 16) (herr : errorCorrection ≤ 1 / 256)
    (hvariance : variance ≤
      (Real.sqrt (1 + resistanceCorrection) + 2 * Real.sqrt errorCorrection) ^ 2 / (4 * c) * E) :
    2 * c * variance ≤ E := by
  have hdenom := resistance_denominator_le_two hres herr
  have hbound := hvariance.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hdenom (by positivity : 0 ≤ 4 * c)) hE)
  calc
    2 * c * variance ≤ 2 * c * (2 / (4 * c) * E) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = E := by field_simp; ring

#print axioms weighted_path_cauchy_schwarz
#print axioms path_resistance_le_dirichlet
#print axioms uniform_edge_resistance_le
#print axioms disjoint_edge_blocks_energy_le
#print axioms series_of_resistance_bounds
#print axioms central_square_energy_decomposition
#print axioms central_square_midpoint_energy
#print axioms central_square_parallel_resistance
#print axioms central_square_with_grounding_paths
#print axioms grounded_resistance_le_normalized
#print axioms count_lump_grounding_correction
#print axioms poincare_of_small_resistance_and_error

end ATUF.PC652

end Portable_ATUF_PC652Resistance

/- Source ATUF_PC652GroundingEnergy.lean -/
section Portable_ATUF_PC652GroundingEnergy

namespace ATUF.PC652

open scoped BigOperators

noncomputable def countEdgeConductance {a : ℕ} (q : ℝ) (e : CountState a × CountState a) : ℝ :=
  randomCountStationary q e.1 * finiteCountTransition q e.1 e.2

noncomputable def countEdgeEnergy {a : ℕ} (q : ℝ) (f : CountState a → ℝ)
    (e : CountState a × CountState a) : ℝ :=
  countEdgeConductance q e * (f e.2 - f e.1) ^ 2

noncomputable def groundingConductanceBound (q : ℝ) (m : ℕ) : ℝ :=
  q ^ ((oddPartSize m ^ 2 + 1) / 2) /
    (4 * (oddPartSize m : ℝ) * rationalCountPartition q (oddPartSize m))

noncomputable def groundingPathResistance (q : ℝ) (m : ℕ) : ℝ :=
  (2 * m : ℝ) * (groundingConductanceBound q m)⁻¹

theorem groundingConductanceBound_pos {q : ℝ} (hq : 0 < q) (m : ℕ) :
    0 < groundingConductanceBound q m := by
  have hZ := rationalCountPartition_pos hq (oddPartSize m)
  unfold groundingConductanceBound
  have ha : 0 < (oddPartSize m : ℝ) := by unfold oddPartSize; positivity
  exact div_pos (pow_pos hq _) (mul_pos (mul_pos (by norm_num) ha) hZ)

theorem groundingPathResistance_nonneg {q : ℝ} (hq : 0 < q) (m : ℕ) :
    0 ≤ groundingPathResistance q m :=
  mul_nonneg (by positivity) (inv_nonneg.mpr (groundingConductanceBound_pos hq m).le)

theorem lowerGroundingEdges_conductance_ge {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ lowerGroundingEdges m) :
    groundingConductanceBound q m ≤ countEdgeConductance q e := by
  have hZ := rationalCountPartition_pos (zero_lt_one.trans_le hq) (oddPartSize m)
  have hBox (s : CountState (oddPartSize m)) : oddCountBox m (naturalCount s) :=
    ⟨Nat.le_of_lt_succ s.1.isLt, Nat.le_of_lt_succ s.2.isLt⟩
  obtain ⟨hEdge, hEnergy, hPosEnergy⟩ := lowerGroundingEdges_uphill m e he
  have h := positive_energy_uphill_countConductance_ge (m := m) (p := naturalCount e.1)
    (r := naturalCount e.2) hq hZ (hBox e.1) (hBox e.2) hEdge hEnergy hPosEnergy
  simpa only [groundingConductanceBound, countEdgeConductance, randomCountStationary,
    finiteCountTransition, naturalCount] using h

theorem lowerGroundingEdges_energy_bound {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (f : CountState (oddPartSize m) → ℝ) :
    (f (0, 0) - f (lowerGroundingVertex m 0)) ^ 2 ≤
      groundingPathResistance q m * ∑ e ∈ lowerGroundingEdges m, countEdgeEnergy q f e := by
  let E := lowerGroundingEdges m
  have hPos := groundingConductanceBound_pos (zero_lt_one.trans_le hq) m
  have hCond (e) (he : e ∈ E) := lowerGroundingEdges_conductance_ge hq m e he
  have hRes : (∑ e ∈ E, (countEdgeConductance q e)⁻¹) ≤ groundingPathResistance q m := by
    have h := uniform_edge_resistance_le E (countEdgeConductance q) hPos hCond
    simpa [E, lowerGroundingEdges_card, groundingPathResistance] using h
  have hE : 0 ≤ ∑ e ∈ E, countEdgeEnergy q f e := by
    exact Finset.sum_nonneg fun e he =>
      mul_nonneg (hPos.le.trans (hCond e he)) (sq_nonneg _)
  have hCS := weighted_path_cauchy_schwarz E (countEdgeConductance q) (fun e => f e.2 - f e.1)
    (fun e he => hPos.trans_le (hCond e he))
  rw [show (∑ e ∈ E, (f e.2 - f e.1)) = f (0, 0) - f (lowerGroundingVertex m 0) from
    lowerGroundingEdges_telescoping m f] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_right hRes hE)

theorem countEdgeConductance_spinFlip {a : ℕ} {q : ℝ} (hq : 0 < q) (x y : CountState a) :
    countEdgeConductance q (countSpinFlip a x, countSpinFlip a y) = countEdgeConductance q (x, y) := by
  unfold countEdgeConductance
  rw [finiteCountTransition_spinFlip hq]
  congr 1
  unfold randomCountStationary
  congr 1
  change randomCountWeight q a x.1.rev.val x.2.rev.val = randomCountWeight q a x.1.val x.2.val
  simp only [Fin.val_rev]
  rw [show a + 1 - (x.1.val + 1) = a - x.1.val by omega,
    show a + 1 - (x.2.val + 1) = a - x.2.val by omega]
  exact randomCountWeight_reflect q (Nat.le_of_lt_succ x.1.isLt) (Nat.le_of_lt_succ x.2.isLt)

#print axioms groundingConductanceBound_pos
#print axioms lowerGroundingEdges_conductance_ge
#print axioms lowerGroundingEdges_energy_bound
#print axioms countEdgeConductance_spinFlip

end ATUF.PC652

end Portable_ATUF_PC652GroundingEnergy

/- Source ATUF_PC652ReflectedGroundingPath.lean -/
section Portable_ATUF_PC652ReflectedGroundingPath

/-! The reflected upper grounding path and separation of the three edge blocks. -/
namespace ATUF.PC652

open scoped BigOperators

def countSpinFlipEdge (a : ℕ) (e : CountState a × CountState a) :
    CountState a × CountState a :=
  (countSpinFlip a e.1, countSpinFlip a e.2)

theorem countSpinFlipEdge_injective (a : ℕ) : Function.Injective (countSpinFlipEdge a) := by
  intro e d h
  exact Prod.ext ((countSpinFlip a).injective (congrArg Prod.fst h))
    ((countSpinFlip a).injective (congrArg Prod.snd h))

theorem naturalCount_countSpinFlip {a : ℕ} (p : CountState a) :
    naturalCount (countSpinFlip a p) = (a - p.1.val, a - p.2.val) := by
  change (p.1.rev.val, p.2.rev.val) = _
  simp only [Fin.val_rev]
  exact Prod.ext (by omega) (by omega)

private theorem naturalCount_box (m : ℕ) (p : CountState (oddPartSize m)) :
    oddCountBox m (naturalCount p) :=
  ⟨Nat.le_of_lt_succ p.1.isLt, Nat.le_of_lt_succ p.2.isLt⟩

theorem oddCountEnergy_spinFlip (m : ℕ) (p : CountState (oddPartSize m)) :
    oddCountEnergy m (naturalCount (countSpinFlip _ p)) = oddCountEnergy m (naturalCount p) := by
  have hp := naturalCount_box m p
  have hp₁ : p.1.val ≤ oddPartSize m := hp.1
  have hp₂ : p.2.val ≤ oddPartSize m := hp.2
  rw [naturalCount_countSpinFlip]
  change oddCountDeviation m (oddPartSize m - p.1.val) *
    oddCountDeviation m (oddPartSize m - p.2.val) =
      oddCountDeviation m p.1.val * oddCountDeviation m p.2.val
  rw [oddCountDeviation_reflect m p.1.val hp₁, oddCountDeviation_reflect m p.2.val hp₂, neg_mul_neg]

theorem oddCountNeighbor_spinFlip (m : ℕ) (p q : CountState (oddPartSize m))
    (h : oddCountNeighbor (naturalCount p) (naturalCount q)) :
    oddCountNeighbor (naturalCount (countSpinFlip _ p)) (naturalCount (countSpinFlip _ q)) := by
  obtain ⟨hp₁,hp₂⟩ := naturalCount_box m p
  obtain ⟨hq₁,hq₂⟩ := naturalCount_box m q
  change p.1.val ≤ oddPartSize m at hp₁
  change p.2.val ≤ oddPartSize m at hp₂
  change q.1.val ≤ oddPartSize m at hq₁
  change q.2.val ≤ oddPartSize m at hq₂
  rw [naturalCount_countSpinFlip, naturalCount_countSpinFlip]
  simp only [oddCountNeighbor, naturalCount] at h ⊢
  omega

def upperGroundingVertex (m k : ℕ) : CountState (oddPartSize m) :=
  countSpinFlip _ (lowerGroundingVertex m k)

def upperGroundingEdges (m : ℕ) : Finset (CountState (oddPartSize m) × CountState (oddPartSize m)) :=
  (lowerGroundingEdges m).image (countSpinFlipEdge _)

theorem upperGroundingVertex_first (m : ℕ) :
    naturalCount (upperGroundingVertex m 0) = (m + 1, m + 1) := by
  have h := lowerGroundingVertex_first m
  unfold upperGroundingVertex
  rw [naturalCount_countSpinFlip]
  change ((oddPartSize m - (naturalCount (lowerGroundingVertex m 0)).1),
    (oddPartSize m - (naturalCount (lowerGroundingVertex m 0)).2)) = _
  rw [h]
  unfold oddPartSize
  exact Prod.ext (by omega) (by omega)

theorem upperGroundingVertex_last (m : ℕ) :
    upperGroundingVertex m (2 * m) = (Fin.last (oddPartSize m), Fin.last (oddPartSize m)) := by
  unfold upperGroundingVertex
  rw [lowerGroundingVertex_last]
  apply Prod.ext <;> apply Fin.ext <;>
    change (0 : Fin (oddPartSize m + 1)).rev.val = (Fin.last (oddPartSize m)).val <;>
    simp

theorem upperGroundingEdges_card (m : ℕ) :
    (upperGroundingEdges m).card = 2 * m := by
  unfold upperGroundingEdges
  rw [Finset.card_image_of_injOn (countSpinFlipEdge_injective _).injOn, lowerGroundingEdges_card]

theorem upperGroundingEdges_no_reverse (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ upperGroundingEdges m) : e.swap ∉ upperGroundingEdges m := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
  intro hs
  obtain ⟨d, hd, hEq⟩ := Finset.mem_image.mp hs
  have heq : d = l.swap := countSpinFlipEdge_injective _ hEq
  exact lowerGroundingEdges_no_reverse m l hl (heq ▸ hd)

theorem upperGroundingEdges_telescoping (m : ℕ) (f : CountState (oddPartSize m) → ℝ) :
    (∑ e ∈ upperGroundingEdges m, (f e.2 - f e.1)) =
      f (Fin.last (oddPartSize m), Fin.last (oddPartSize m)) - f (upperGroundingVertex m 0) := by
  unfold upperGroundingEdges
  rw [Finset.sum_image (countSpinFlipEdge_injective _).injOn]
  have ht := lowerGroundingEdges_telescoping m (f ∘ countSpinFlip (oddPartSize m))
  simp only [Function.comp_apply] at ht
  have hlast := upperGroundingVertex_last m
  rw [show countSpinFlip (oddPartSize m) (0,0) =
      (Fin.last (oddPartSize m), Fin.last (oddPartSize m)) by
    simpa only [upperGroundingVertex, lowerGroundingVertex_last] using hlast] at ht
  simpa only [countSpinFlipEdge, upperGroundingVertex, Function.comp_apply, Prod.snd, Prod.fst] using ht

private theorem spinFlip_from_lower {m : ℕ} {p : CountState (oddPartSize m)}
    (hp : p.1.val ≤ m ∧ p.2.val ≤ m) :
    m + 1 ≤ (countSpinFlip _ p).1.val ∧ m + 1 ≤ (countSpinFlip _ p).2.val := by
  change oddCountPositive m (naturalCount (countSpinFlip _ p))
  rw [naturalCount_countSpinFlip]
  simp only [oddCountPositive, oddPartSize]
  exact ⟨by have := hp.1; omega, by have := hp.2; omega⟩

theorem upperGroundingEdges_upper_well (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ upperGroundingEdges m) :
    (m + 1 ≤ e.1.1.val ∧ m + 1 ≤ e.1.2.val) ∧
      (m + 1 ≤ e.2.1.val ∧ m + 1 ≤ e.2.2.val) := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
  have h := lowerGroundingEdges_lower_well m l hl
  exact ⟨spinFlip_from_lower h.1, spinFlip_from_lower h.2⟩

theorem upperGroundingEdges_uphill (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ upperGroundingEdges m) :
    oddCountNeighbor (naturalCount e.1) (naturalCount e.2) ∧
      oddCountEnergy m (naturalCount e.1) + 2 ≤ oddCountEnergy m (naturalCount e.2) ∧
      1 ≤ oddCountEnergy m (naturalCount e.1) := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
  have h := lowerGroundingEdges_uphill m l hl
  exact ⟨oddCountNeighbor_spinFlip m l.1 l.2 h.1,
    by simpa only [countSpinFlipEdge, oddCountEnergy_spinFlip] using h.2.1,
    by simpa only [countSpinFlipEdge, oddCountEnergy_spinFlip] using h.2.2⟩

def groundingMiddleLow (m : ℕ) : Fin (oddPartSize m + 1) :=
  ⟨m, by dsimp [oddPartSize]; omega⟩

def groundingMiddleHigh (m : ℕ) : Fin (oddPartSize m + 1) :=
  ⟨m + 1, by dsimp [oddPartSize]; omega⟩

/-- Four central edges oriented from the lower corner through either mixed
corner to the upper corner. -/
def centralGroundingEdges (m : ℕ) : Finset (CountState (oddPartSize m) × CountState (oddPartSize m)) :=
  let l := groundingMiddleLow m
  let h := groundingMiddleHigh m
  {((l,l),(h,l)), ((l,l),(l,h)), ((h,l),(h,h)), ((l,h),(h,h))}

theorem centralGroundingEdges_card (m : ℕ) : (centralGroundingEdges m).card = 4 := by
  have h : groundingMiddleLow m ≠ groundingMiddleHigh m := by
    intro he
    have hev := congrArg Fin.val he
    change m = m + 1 at hev
    omega
  simp [centralGroundingEdges, h, Ne.symm h]

private def mixedGroundingVertex {m : ℕ} (p : CountState (oddPartSize m)) : Prop :=
  (p.1.val ≤ m ∧ m + 1 ≤ p.2.val) ∨ (m + 1 ≤ p.1.val ∧ p.2.val ≤ m)

private theorem centralGroundingEdges_has_mixed (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ centralGroundingEdges m) : mixedGroundingVertex e.1 ∨ mixedGroundingVertex e.2 := by
  simp only [centralGroundingEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he <;> rw [he] <;>
    simp [mixedGroundingVertex, groundingMiddleLow, groundingMiddleHigh]

private theorem centralGroundingEdges_sum_increasing (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ centralGroundingEdges m) :
    e.1.1.val + e.1.2.val < e.2.1.val + e.2.2.val := by
  simp only [centralGroundingEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he <;> rw [he] <;>
    simp only [groundingMiddleLow, groundingMiddleHigh] <;> omega

private theorem lowerWell_not_mixed {m : ℕ} {p : CountState (oddPartSize m)}
    (h : p.1.val ≤ m ∧ p.2.val ≤ m) : ¬ mixedGroundingVertex p := by
  unfold mixedGroundingVertex
  omega

private theorem upperWell_not_mixed {m : ℕ} {p : CountState (oddPartSize m)}
    (h : m + 1 ≤ p.1.val ∧ m + 1 ≤ p.2.val) : ¬ mixedGroundingVertex p := by
  unfold mixedGroundingVertex
  omega

theorem lower_central_grounding_disjoint (m : ℕ) :
    Disjoint (lowerGroundingEdges m) (centralGroundingEdges m) := by
  refine Finset.disjoint_left.mpr fun e hl hc => ?_
  have hL := lowerGroundingEdges_lower_well m e hl
  exact (centralGroundingEdges_has_mixed m e hc).elim
    (lowerWell_not_mixed hL.1) (lowerWell_not_mixed hL.2)

theorem lower_upper_grounding_disjoint (m : ℕ) :
    Disjoint (lowerGroundingEdges m) (upperGroundingEdges m) := by
  refine Finset.disjoint_left.mpr fun e hl hu => ?_
  have hL := (lowerGroundingEdges_lower_well m e hl).1.1
  have hU := (upperGroundingEdges_upper_well m e hu).1.1
  omega

theorem central_upper_grounding_disjoint (m : ℕ) :
    Disjoint (centralGroundingEdges m) (upperGroundingEdges m) := by
  refine Finset.disjoint_left.mpr fun e hc hu => ?_
  have hU := upperGroundingEdges_upper_well m e hu
  exact (centralGroundingEdges_has_mixed m e hc).elim
    (upperWell_not_mixed hU.1) (upperWell_not_mixed hU.2)

/-- Using the three blocks together never selects opposite orientations of
one edge. Each block also remains available separately for its energy sum. -/
theorem grounding_edge_union_no_reverse (m : ℕ)
    (e : CountState (oddPartSize m) × CountState (oddPartSize m))
    (he : e ∈ lowerGroundingEdges m ∪ centralGroundingEdges m ∪ upperGroundingEdges m) :
    e.swap ∉ lowerGroundingEdges m ∪ centralGroundingEdges m ∪ upperGroundingEdges m := by
  intro hr
  simp only [Finset.mem_union] at he hr
  rcases he with (hl | hc) | hu <;> rcases hr with (hl' | hc') | hu'
  · exact lowerGroundingEdges_no_reverse m e hl hl'
  · have hL := lowerGroundingEdges_lower_well m e hl
    exact (centralGroundingEdges_has_mixed m e.swap hc').elim
      (lowerWell_not_mixed hL.2) (lowerWell_not_mixed hL.1)
  · have hL := (lowerGroundingEdges_lower_well m e hl).2.1
    have hU := (upperGroundingEdges_upper_well m e.swap hu').1.1
    change m + 1 ≤ e.2.1.val at hU
    omega
  · have hL := lowerGroundingEdges_lower_well m e.swap hl'
    exact (centralGroundingEdges_has_mixed m e hc).elim
      (lowerWell_not_mixed hL.2) (lowerWell_not_mixed hL.1)
  · have h₁ := centralGroundingEdges_sum_increasing m e hc
    have h₂ := centralGroundingEdges_sum_increasing m e.swap hc'
    simp only [Prod.swap] at h₂
    omega
  · have hU := upperGroundingEdges_upper_well m e.swap hu'
    exact (centralGroundingEdges_has_mixed m e hc).elim
      (upperWell_not_mixed hU.2) (upperWell_not_mixed hU.1)
  · have hL := (lowerGroundingEdges_lower_well m e.swap hl').1.1
    have hU := (upperGroundingEdges_upper_well m e hu).2.1
    change e.2.1.val ≤ m at hL
    omega
  · have hU := upperGroundingEdges_upper_well m e hu
    exact (centralGroundingEdges_has_mixed m e.swap hc').elim
      (upperWell_not_mixed hU.2) (upperWell_not_mixed hU.1)
  · exact upperGroundingEdges_no_reverse m e hu hu'

#print axioms upperGroundingVertex_first
#print axioms upperGroundingVertex_last
#print axioms upperGroundingEdges_card
#print axioms upperGroundingEdges_no_reverse
#print axioms upperGroundingEdges_telescoping
#print axioms upperGroundingEdges_uphill
#print axioms centralGroundingEdges_card
#print axioms lower_central_grounding_disjoint
#print axioms lower_upper_grounding_disjoint
#print axioms central_upper_grounding_disjoint
#print axioms grounding_edge_union_no_reverse

end ATUF.PC652

end Portable_ATUF_PC652ReflectedGroundingPath

/- Source ATUF_PC652UnorientedDirichlet.lean -/
section Portable_ATUF_PC652UnorientedDirichlet

open scoped BigOperators Matrix

namespace ATUF.PC652

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Every selected edge contributes its whole symmetric weight to the
half-directed sum when its reverse is absent from the selection. -/
theorem selected_unoriented_weight_le_half_sum
    (edges : Finset (Ω × Ω)) (weight : Ω × Ω → ℝ)
    (hnonneg : ∀ e, 0 ≤ weight e) (hsymmetric : ∀ e, weight e.swap = weight e)
    (hNoReverse : ∀ e ∈ edges, e.swap ∉ edges) :
    (∑ e ∈ edges, weight e) ≤ (∑ e : Ω × Ω, weight e) / 2 := by
  have hdisjoint : Disjoint edges (edges.image Prod.swap) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hrev
    obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp hrev
    exact hNoReverse original horiginal he
  have hswap : Function.Injective (Prod.swap : Ω × Ω → Ω × Ω) := by
    intro x y h
    simpa using congrArg Prod.swap h
  have hreverse : (∑ e ∈ edges.image Prod.swap, weight e) = ∑ e ∈ edges, weight e := by
    rw [Finset.sum_image hswap.injOn]
    exact Finset.sum_congr rfl (fun e _ => hsymmetric e)
  have hcomparison :
      (∑ e ∈ edges ∪ edges.image Prod.swap, weight e) ≤ ∑ e : Ω × Ω, weight e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => hnonneg e)
  rw [Finset.sum_union hdisjoint, hreverse] at hcomparison
  linarith

/-- The contribution of one directed transition to the squared-difference sum. -/
def poissonEdgeEnergy (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (f : Ω → ℝ) (e : Ω × Ω) : ℝ :=
  π e.1 * P e.1 e.2 * (f e.1 - f e.2) ^ 2

/-- With detailed balance, an unoriented subset can spend the whole conductance
of each selected edge, in the same convention as the resistance bounds. -/
theorem selected_unoriented_energy_le_poissonEnergy
    {π : Ω → ℝ} {P : Matrix Ω Ω ℝ} (f : Ω → ℝ) (edges : Finset (Ω × Ω))
    (hStationary : π ᵥ* P = π) (hRows : ∀ x, ∑ y, P x y = 1)
    (hconductance : ∀ x y, 0 ≤ π x * P x y)
    (hbalance : ∀ x y, π x * P x y = π y * P y x)
    (hNoReverse : ∀ e ∈ edges, e.swap ∉ edges) :
    (∑ e ∈ edges, poissonEdgeEnergy π P f e) ≤ poissonEnergy π P f := by
  have hsymm (e : Ω × Ω) : poissonEdgeEnergy π P f e.swap = poissonEdgeEnergy π P f e := by
    rcases e with ⟨x, y⟩
    change π y * P y x * (f y - f x) ^ 2 = π x * P x y * (f x - f y) ^ 2
    rw [hbalance y x]
    ring
  have hbound := selected_unoriented_weight_le_half_sum edges (poissonEdgeEnergy π P f)
    (fun e => mul_nonneg (hconductance e.1 e.2) (sq_nonneg _)) hsymm hNoReverse
  rw [Fintype.sum_prod_type] at hbound
  rw [poissonEnergy_eq_half_directed hStationary hRows]
  exact hbound

/-- Two grounding paths and a central block may spend their own unoriented
energies together if their selected orientations are pairwise disjoint
and the union contains no reverse duplicates. -/
theorem three_unoriented_blocks_le_poissonEnergy
    {π : Ω → ℝ} {P : Matrix Ω Ω ℝ} (f : Ω → ℝ) (left middle right : Finset (Ω × Ω))
    (hStationary : π ᵥ* P = π) (hRows : ∀ x, ∑ y, P x y = 1)
    (hconductance : ∀ x y, 0 ≤ π x * P x y)
    (hbalance : ∀ x y, π x * P x y = π y * P y x)
    (hlm : Disjoint left middle) (hlr : Disjoint left right) (hmr : Disjoint middle right)
    (hNoReverse : ∀ e ∈ left ∪ middle ∪ right, e.swap ∉ left ∪ middle ∪ right) :
    (∑ e ∈ left, poissonEdgeEnergy π P f e) +
      (∑ e ∈ middle, poissonEdgeEnergy π P f e) +
      (∑ e ∈ right, poissonEdgeEnergy π P f e) ≤ poissonEnergy π P f := by
  have hdisjoint : Disjoint (left ∪ middle) right := Finset.disjoint_union_left.mpr ⟨hlr, hmr⟩
  rw [← Finset.sum_union hlm, ← Finset.sum_union hdisjoint]
  exact selected_unoriented_energy_le_poissonEnergy f _ hStationary hRows hconductance
    hbalance hNoReverse

#print axioms selected_unoriented_weight_le_half_sum
#print axioms selected_unoriented_energy_le_poissonEnergy
#print axioms three_unoriented_blocks_le_poissonEnergy

end ATUF.PC652

end Portable_ATUF_PC652UnorientedDirichlet

/- Source ATUF_PC652ResistanceArithmetic.lean -/
section Portable_ATUF_PC652ResistanceArithmetic

namespace ATUF.PC652

open scoped BigOperators

/-- The exponent threshold for positive energy on the odd count square. -/
theorem oddPartSize_positive_energy_exponent (m : ℕ) :
    (oddPartSize m ^ 2 + 1) / 2 = 2 * m * (m + 1) + 1 := by
  have h : oddPartSize m ^ 2 + 1 = 2 * (2 * m * (m + 1) + 1) := by
    unfold oddPartSize
    ring
  omega

private theorem choose_sq_le_four_pow {a m : ℕ} (hm : m ≤ a) :
    (a.choose m : ℝ) ^ 2 ≤ (4 : ℝ) ^ a := by
  have hNat : a.choose m ≤ 2 ^ a := by
    rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (f := a.choose) (fun j _ => Nat.zero_le (a.choose j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hReal : (a.choose m : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast hNat
  calc
    _ ≤ ((2 : ℝ) ^ a) ^ 2 := pow_le_pow_left₀ (by positivity) hReal 2
    _ = (4 : ℝ) ^ a := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num

theorem centralRandomCountFlow_pos {q Z : ℝ} (hq : 0 < q) (hZ : 0 < Z) (m : ℕ) :
    0 < centralRandomCountFlow q Z m := by
  unfold centralRandomCountFlow centralSystematicCountFlow
  exact mul_pos (by positivity)
    (div_pos (randomCountWeight_pos hq (by omega) (by omega)) hZ)

/-- Bounding each grounding arm by its length divided by the minimum
edge conductance gives a total resistance at most twice the central
square resistance, at the stated odds threshold. -/
theorem central_ground_path_resistance_le {q Z : ℝ} (hZ : 0 < Z) (m : ℕ)
    (hq : 1 ≤ q) (hThreshold : 4 * (oddPartSize m : ℝ) ^ 2 * 4 ^ (oddPartSize m) ≤ q) :
    2 * ((2 * m : ℕ) : ℝ) /
        (q ^ ((oddPartSize m ^ 2 + 1) / 2) / (4 * (oddPartSize m : ℝ) * Z)) +
      (centralRandomCountFlow q Z m)⁻¹ ≤ 2 / centralRandomCountFlow q Z m := by
  let a := oddPartSize m
  let n : ℝ := ((2 * m : ℕ) : ℝ)
  let M : ℝ := (a.choose m : ℝ)
  let k := 2 * m * (m + 1)
  let c := centralRandomCountFlow q Z m
  let g := q ^ (k + 1) / (4 * (a : ℝ) * Z)
  have ha : 0 < (a : ℝ) := by dsimp [a, oddPartSize]; positivity
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hg : 0 < g := by dsimp [g]; positivity
  have hc : 0 < c := centralRandomCountFlow_pos hq₀ hZ m
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hna : n ≤ (a : ℝ) := by
    dsimp [n, a, oddPartSize]
    exact_mod_cast (show 2 * m ≤ 2 * m + 1 by omega)
  have hM : M ^ 2 ≤ 4 ^ a := choose_sq_le_four_pow (by dsimp [a, oddPartSize]; omega)
  have hCUpper : c ≤ (M ^ 2 * q ^ k / Z) / 2 := by
    have h := (centralRandomCountFlow_bounds hq hZ m).2
    rw [centralSystematicCountFlow_eq] at h
    exact h
  have hThreshold' : n * M ^ 2 * (4 * (a : ℝ)) ≤ q := calc
    _ ≤ (a : ℝ) * (4 : ℝ) ^ a * (4 * (a : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hna hM (by positivity) ha.le) (by positivity)
    _ = 4 * (a : ℝ) ^ 2 * 4 ^ a := by ring
    _ ≤ q := hThreshold
  have hGround : (n * M ^ 2) * q ^ k / Z ≤ g := by
    dsimp only [g]
    rw [show 4 * (a : ℝ) * Z = (4 * (a : ℝ)) * Z by rfl, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hZ.le
    apply (le_div_iff₀ (by positivity)).2
    rw [pow_succ]
    calc
      _ = (n * M ^ 2 * (4 * (a : ℝ))) * q ^ k := by ring
      _ ≤ q * q ^ k := mul_le_mul_of_nonneg_right hThreshold' (by positivity)
      _ = _ := by ring
  have hTwo : 2 * n * c ≤ g := calc
    _ ≤ (2 * n) * ((M ^ 2 * q ^ k / Z) / 2) :=
      mul_le_mul_of_nonneg_left hCUpper (by positivity)
    _ = (n * M ^ 2) * q ^ k / Z := by ring
    _ ≤ _ := hGround
  rw [oddPartSize_positive_energy_exponent]
  change 2 * n / g + c⁻¹ ≤ 2 / c
  apply (le_div_iff₀ hc).2
  rw [add_mul, div_mul_eq_mul_div, inv_mul_cancel₀ hc.ne']
  linarith only [(div_le_one hg).2 hTwo]

/-- The normalized central edge carries at most total mass one. -/
theorem centralRandomCountFlow_le_one {q : ℝ} (hq : 0 < q) (m : ℕ) :
    centralRandomCountFlow q (rationalCountPartition q (2 * m + 1)) m ≤ 1 := by
  let a := 2 * m + 1
  let c : CountState a := (⟨m, by dsimp [a]; omega⟩, ⟨m, by dsimp [a]; omega⟩)
  let d : CountState a := (⟨m + 1, by dsimp [a]; omega⟩, ⟨m, by dsimp [a]; omega⟩)
  have ha : 0 < a := by dsimp [a]; omega
  have hRow : finiteCountTransition q c d ≤ 1 := by
    rw [← finiteCountTransition_row_sum q c]
    exact Finset.single_le_sum (fun x _ => finiteCountTransition_nonneg ha hq c x) (Finset.mem_univ d)
  have hMass : randomCountStationary q c ≤ 1 := by
    rw [← randomCountStationary_total (a := a) hq]
    exact Finset.single_le_sum (fun x _ => (randomCountStationary_pos hq x).le) (Finset.mem_univ c)
  rw [← central_lower_leftUp_flow hq]
  change randomCountStationary q c * finiteCountTransition q c d ≤ 1
  simpa only [one_mul] using
    mul_le_mul hMass hRow (finiteCountTransition_nonneg ha hq c d) (zero_le_one : (0 : ℝ) ≤ 1)

#print axioms oddPartSize_positive_energy_exponent
#print axioms centralRandomCountFlow_pos
#print axioms central_ground_path_resistance_le
#print axioms centralRandomCountFlow_le_one

end ATUF.PC652

end Portable_ATUF_PC652ResistanceArithmetic

/- Source ATUF_PC652ConcreteResistance.lean -/
section Portable_ATUF_PC652ConcreteResistance

namespace ATUF.PC652

open scoped BigOperators Matrix

theorem count_grounding_resistance_le {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (hStrength : 4 * (oddPartSize m : ℝ)^2 * 4^(oddPartSize m) ≤ q)
    (f : CountState (oddPartSize m) → ℝ) :
    (f (0,0) - f (Fin.last (oddPartSize m), Fin.last (oddPartSize m))) ^ 2 ≤
      (2 / centralRandomCountFlow q (rationalCountPartition q (oddPartSize m)) m) *
        poissonEnergy (randomCountStationary q) (finiteCountTransition q) f := by
  let a := oddPartSize m
  let Z := rationalCountPartition q a
  let c := centralRandomCountFlow q Z m
  let l := groundingMiddleLow m
  let h := groundingMiddleHigh m
  let R := groundingPathResistance q m
  let L := ∑ e ∈ lowerGroundingEdges m, countEdgeEnergy q f e
  let U := ∑ e ∈ upperGroundingEdges m, countEdgeEnergy q f e
  let C := centralSquareEnergy c (f (l,l)) (f (h,l)) (f (l,h)) (f (h,h))
  let P : Matrix (CountState a) (CountState a) ℝ := finiteCountTransition q
  let π : CountState a → ℝ := randomCountStationary q
  have hqP : 0 < q := zero_lt_one.trans_le hq
  have hZ : 0 < Z := rationalCountPartition_pos hqP a
  have hc : 0 < c := centralRandomCountFlow_pos hqP hZ m
  have ha : 0 < a := by dsimp [a, oddPartSize]; omega
  have hR : 0 ≤ R := groundingPathResistance_nonneg hqP m
  have hP : ∀ x y, 0 ≤ π x * P x y := fun x y =>
    mul_nonneg (randomCountStationary_pos hqP x).le (finiteCountTransition_nonneg ha hqP x y)
  have hE (e : CountState a × CountState a) : 0 ≤ countEdgeEnergy q f e :=
    mul_nonneg (hP e.1 e.2) (sq_nonneg _)
  have hL : 0 ≤ L := Finset.sum_nonneg fun e _ => hE e
  have hU : 0 ≤ U := Finset.sum_nonneg fun e _ => hE e
  have hLStart : lowerGroundingVertex m 0 = (l,l) := by
    have hv := lowerGroundingVertex_first m
    exact Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv))
  have hUStart : upperGroundingVertex m 0 = (h,h) := by
    have hv := upperGroundingVertex_first m
    exact Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv))
  have hLD : (f (l,l) - f (0,0))^2 ≤ R * L := by
    rw [show (f (l,l) - f (0,0))^2 = (f (0,0) - f (l,l))^2 by ring]
    simpa only [hLStart] using lowerGroundingEdges_energy_bound hq m f
  have hUSum :
      (∑ e ∈ lowerGroundingEdges m, countEdgeEnergy q (f ∘ countSpinFlip a) e) = U := by
    unfold U upperGroundingEdges
    rw [Finset.sum_image (countSpinFlipEdge_injective _).injOn]
    apply Finset.sum_congr rfl
    intro e _
    simp [countEdgeEnergy, countSpinFlipEdge, countEdgeConductance_spinFlip hqP, a]
  have hUD : (f (Fin.last a, Fin.last a) - f (h,h))^2 ≤ R * U := by
    have hv := lowerGroundingEdges_energy_bound hq m (f ∘ countSpinFlip a)
    change (f (countSpinFlip a (0,0)) - f (upperGroundingVertex m 0))^2 ≤ _ at hv
    have hFlip : countSpinFlip a (0,0) = (Fin.last a, Fin.last a) := by
      simpa only [upperGroundingVertex, lowerGroundingVertex_last] using upperGroundingVertex_last m
    rwa [hFlip, hUStart, hUSum] at hv
  obtain ⟨hA, hB, hD, hF⟩ := central_square_flows_eq hqP Z m
  have hA' : countEdgeConductance q ((l,l),(h,l)) = c := hA
  have hB' : countEdgeConductance q ((l,l),(l,h)) = c := hB
  have hD' : countEdgeConductance q ((l,h),(h,h)) = c := hD
  have hF' : countEdgeConductance q ((h,l),(h,h)) = c := hF
  have hNE : l ≠ h := by
    intro hh
    have hv := congrArg Fin.val hh
    change m = m + 1 at hv
    omega
  have hC : ∑ e ∈ centralGroundingEdges m, countEdgeEnergy q f e = C := by
    change (∑ e ∈ {((l,l),(h,l)), ((l,l),(l,h)), ((h,l),(h,h)), ((l,h),(h,h))},
      countEdgeEnergy q f e) = _
    simp [Finset.sum_insert, hNE, hNE.symm, countEdgeEnergy, hA', hB', hD', hF',
      C, centralSquareEnergy]
    ring
  have hStat : π ᵥ* P = π := by
    funext d
    exact randomCountStationary_invariant hqP d
  have hBal (x y : CountState a) : π x * P x y = π y * P y x := by
    unfold π P randomCountStationary
    -- Put the partition inverse outside the balanced expression.
    simp only [div_eq_mul_inv, mul_right_comm _ ((rationalCountPartition q a)⁻¹)]
    congr 1
    exact finiteCountTransition_detailedBalance hqP x y
  have hParts := three_unoriented_blocks_le_poissonEnergy f (lowerGroundingEdges m)
    (centralGroundingEdges m) (upperGroundingEdges m) hStat (finiteCountTransition_row_sum q)
    hP hBal (lower_central_grounding_disjoint m) (lower_upper_grounding_disjoint m)
    (central_upper_grounding_disjoint m) (grounding_edge_union_no_reverse m)
  have heq (e : CountState a × CountState a) :
      poissonEdgeEnergy π P f e = countEdgeEnergy q f e := by
    unfold poissonEdgeEnergy countEdgeEnergy countEdgeConductance π P
    ring
  simp_rw [heq] at hParts
  change L + (∑ e ∈ centralGroundingEdges m, countEdgeEnergy q f e) + U ≤
    poissonEnergy π P f at hParts
  rw [hC] at hParts
  have hShape := central_square_with_grounding_paths hc hR hR hL hU hLD hUD hParts
  have hTotal : R + c⁻¹ + R ≤ 2 / c := by
    calc
      _ = 2 * ((2 * m : ℕ) : ℝ) / groundingConductanceBound q m + c⁻¹ := by
        unfold R groundingPathResistance
        push_cast
        ring
      _ ≤ _ := central_ground_path_resistance_le hZ m hq hStrength
  have hCNonneg : 0 ≤ C := by unfold C centralSquareEnergy; positivity
  have hPoisson : 0 ≤ poissonEnergy π P f := by linarith
  rw [show (f (0,0) - f (Fin.last a, Fin.last a))^2 =
    (f (Fin.last a, Fin.last a) - f (0,0))^2 by ring]
  exact hShape.trans (mul_le_mul_of_nonneg_right hTotal hPoisson)

#print axioms count_grounding_resistance_le

end ATUF.PC652

end Portable_ATUF_PC652ConcreteResistance

/- Source ATUF_PC652FiniteCoupling.lean -/
section Portable_ATUF_PC652FiniteCoupling

/-! The coupling inequality for nonnegative finite joint weights. -/

namespace ATUF.PC652

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Joint mass of the event that the two coordinates disagree. -/
noncomputable def couplingOffDiagonalMass (join : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else join x y

theorem finiteTotalVariation_le_coupling (p q : Ω → ℝ) (join : Ω → Ω → ℝ)
    (hNonneg : ∀ x y, 0 ≤ join x y)
    (hLeft : ∀ x, ∑ y, join x y = p x)
    (hRight : ∀ y, ∑ x, join x y = q y) :
    finiteTotalVariation p q ≤ couplingOffDiagonalMass join := by
  let entry (x y : Ω) := if x = y then (0 : ℝ) else join x y
  have hBound (x y : Ω) : |join x y - join y x| ≤ entry x y + entry y x := by
    by_cases h : x = y
    · subst y
      simp [entry]
    · simpa [entry, h, Ne.symm h, abs_of_nonneg (hNonneg x y),
        abs_of_nonneg (hNonneg y x)] using abs_sub_le (join x y) 0 (join y x)
  have hRow (x : Ω) : |p x - q x| ≤ ∑ y, (entry x y + entry y x) := by
    rw [← hLeft x, ← hRight x, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hBound x y)
  unfold finiteTotalVariation
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ ∑ x, ∑ y, (entry x y + entry y x) :=
      Finset.sum_le_sum fun x _ => hRow x
    _ = couplingOffDiagonalMass join * 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun x y => entry y x)]
      unfold couplingOffDiagonalMass
      change (∑ x, ∑ y, entry x y) + ∑ x, ∑ y, entry x y = _
      ring

theorem couplingOffDiagonalMass_add_diagonal (join : Ω → Ω → ℝ) :
    couplingOffDiagonalMass join + ∑ x, join x x = ∑ x, ∑ y, join x y := by
  unfold couplingOffDiagonalMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hDiag : (∑ y, if y = x then join x y else 0) = join x x := by simp
  rw [← hDiag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x = y
  · subst y
    simp
  · simp [h, Ne.symm h]

theorem finiteTotalVariation_le_one_sub_coupling_diagonal (p q : Ω → ℝ)
    (join : Ω → Ω → ℝ) (hNonneg : ∀ x y, 0 ≤ join x y)
    (hLeft : ∀ x, ∑ y, join x y = p x)
    (hRight : ∀ y, ∑ x, join x y = q y) (hMass : ∑ x, p x = 1) :
    finiteTotalVariation p q ≤ 1 - ∑ x, join x x := by
  have hSum := couplingOffDiagonalMass_add_diagonal join
  simp only [hLeft, hMass] at hSum
  exact (finiteTotalVariation_le_coupling p q join hNonneg hLeft hRight).trans
    (le_of_eq (eq_sub_of_add_eq hSum))

#print axioms finiteTotalVariation_le_coupling
#print axioms couplingOffDiagonalMass_add_diagonal
#print axioms finiteTotalVariation_le_one_sub_coupling_diagonal

end ATUF.PC652

end Portable_ATUF_PC652FiniteCoupling

/- Source ATUF_PC652CouplingEvolution.lean -/
section Portable_ATUF_PC652CouplingEvolution

/-! Iterating a finite joint kernel preserves both marginals. -/

namespace ATUF.PC652

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable section

/-- Forward update of a finite mass under a kernel in row orientation. -/
def finiteLawStep (P : Ω → Ω → ℝ) (p : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ z, p z * P z x

/-- Forward update of the joint finite mass under the coupled kernel. -/
def finiteJointStep (K : Ω → Ω → Ω → Ω → ℝ) (γ : Ω → Ω → ℝ)
    (x y : Ω) : ℝ :=
  ∑ u, ∑ v, γ u v * K u v x y

theorem finiteJointStep_left (K : Ω → Ω → Ω → Ω → ℝ) (P : Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (p : Ω → ℝ)
    (hLeft : ∀ u, ∑ v, γ u v = p u)
    (hKernelLeft : ∀ u v x, ∑ y, K u v x y = P u x) (x : Ω) :
    ∑ y, finiteJointStep K γ x y = finiteLawStep P p x := by
  calc
    _ = ∑ u, ∑ v, γ u v * ∑ y, K u v x y := by
      unfold finiteJointStep
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [hKernelLeft, ← Finset.sum_mul, hLeft]
      rfl

theorem finiteJointStep_right (K : Ω → Ω → Ω → Ω → ℝ) (Q : Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (q : Ω → ℝ)
    (hRight : ∀ v, ∑ u, γ u v = q v)
    (hKernelRight : ∀ u v y, ∑ x, K u v x y = Q v y) (y : Ω) :
    ∑ x, finiteJointStep K γ x y = finiteLawStep Q q y := by
  calc
    _ = ∑ u, ∑ v, γ u v * ∑ x, K u v x y := by
      unfold finiteJointStep
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ v, ∑ u, γ u v * Q v y := by
      simp_rw [hKernelRight]
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, hRight]
      rfl

theorem finiteJointStep_nonneg (K : Ω → Ω → Ω → Ω → ℝ) (γ : Ω → Ω → ℝ)
    (hKernel : ∀ u v x y, 0 ≤ K u v x y) (hMass : ∀ u v, 0 ≤ γ u v) (x y : Ω) :
    0 ≤ finiteJointStep K γ x y :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hMass u v) (hKernel u v x y)

theorem finiteJointStep_zero_off_relation (K : Ω → Ω → Ω → Ω → ℝ) (γ : Ω → Ω → ℝ)
    (S : Ω → Ω → Prop) (hInitial : ∀ u v, ¬ S u v → γ u v = 0)
    (hKernel : ∀ u v x y, S u v → ¬ S x y → K u v x y = 0)
    (x y : Ω) (hOff : ¬ S x y) : finiteJointStep K γ x y = 0 := by
  classical
  unfold finiteJointStep
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : S u v
  · rw [hKernel u v x y h hOff, mul_zero]
  · rw [hInitial u v h, zero_mul]

def finiteLawEvolution (P : Ω → Ω → ℝ) (p : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => p
  | t+1 => finiteLawStep P (finiteLawEvolution P p t)

def finiteJointEvolution (K : Ω → Ω → Ω → Ω → ℝ) (γ : Ω → Ω → ℝ) :
    ℕ → Ω → Ω → ℝ
  | 0 => γ
  | t+1 => finiteJointStep K (finiteJointEvolution K γ t)

theorem finiteJointEvolution_left (K : Ω → Ω → Ω → Ω → ℝ) (P : Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (p : Ω → ℝ)
    (hLeft : ∀ u, ∑ v, γ u v = p u)
    (hKernelLeft : ∀ u v x, ∑ y, K u v x y = P u x) (t : ℕ) (x : Ω) :
    ∑ y, finiteJointEvolution K γ t x y = finiteLawEvolution P p t x := by
  induction t generalizing x with
  | zero => exact hLeft x
  | succ t ih => exact finiteJointStep_left K P _ _ ih hKernelLeft x

theorem finiteJointEvolution_right (K : Ω → Ω → Ω → Ω → ℝ) (Q : Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (q : Ω → ℝ)
    (hRight : ∀ v, ∑ u, γ u v = q v)
    (hKernelRight : ∀ u v y, ∑ x, K u v x y = Q v y) (t : ℕ) (y : Ω) :
    ∑ x, finiteJointEvolution K γ t x y = finiteLawEvolution Q q t y := by
  induction t generalizing y with
  | zero => exact hRight y
  | succ t ih => exact finiteJointStep_right K Q _ _ ih hKernelRight y

theorem finiteJointEvolution_nonneg (K : Ω → Ω → Ω → Ω → ℝ) (γ : Ω → Ω → ℝ)
    (hKernel : ∀ u v x y, 0 ≤ K u v x y) (hMass : ∀ u v, 0 ≤ γ u v)
    (t : ℕ) (x y : Ω) : 0 ≤ finiteJointEvolution K γ t x y := by
  induction t generalizing x y with
  | zero => exact hMass x y
  | succ t ih => exact finiteJointStep_nonneg K _ hKernel ih x y

theorem finiteJointEvolution_zero_off_relation (K : Ω → Ω → Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (S : Ω → Ω → Prop)
    (hInitial : ∀ u v, ¬ S u v → γ u v = 0)
    (hKernel : ∀ u v x y, S u v → ¬ S x y → K u v x y = 0)
    (t : ℕ) (x y : Ω) (hOff : ¬ S x y) : finiteJointEvolution K γ t x y = 0 := by
  induction t generalizing x y with
  | zero => exact hInitial x y hOff
  | succ t ih => exact finiteJointStep_zero_off_relation K _ S ih hKernel x y hOff

theorem finiteLawEvolution_tv_le_coupling [DecidableEq Ω]
    (K : Ω → Ω → Ω → Ω → ℝ) (P Q : Ω → Ω → ℝ) (γ : Ω → Ω → ℝ)
    (p q : Ω → ℝ) (hMass : ∀ x y, 0 ≤ γ x y) (hKernel : ∀ u v x y, 0 ≤ K u v x y)
    (hLeft : ∀ x, ∑ y, γ x y = p x) (hRight : ∀ y, ∑ x, γ x y = q y)
    (hKernelLeft : ∀ u v x, ∑ y, K u v x y = P u x)
    (hKernelRight : ∀ u v y, ∑ x, K u v x y = Q v y) (t : ℕ) :
    finiteTotalVariation (finiteLawEvolution P p t) (finiteLawEvolution Q q t) ≤
      couplingOffDiagonalMass (finiteJointEvolution K γ t) :=
  finiteTotalVariation_le_coupling _ _ _
    (finiteJointEvolution_nonneg K γ hKernel hMass t)
    (finiteJointEvolution_left K P γ p hLeft hKernelLeft t)
    (finiteJointEvolution_right K Q γ q hRight hKernelRight t)

end

#print axioms finiteJointStep_left
#print axioms finiteJointStep_right
#print axioms finiteJointStep_nonneg
#print axioms finiteJointStep_zero_off_relation
#print axioms finiteJointEvolution_left
#print axioms finiteJointEvolution_right
#print axioms finiteJointEvolution_nonneg
#print axioms finiteJointEvolution_zero_off_relation
#print axioms finiteLawEvolution_tv_le_coupling

end ATUF.PC652

end Portable_ATUF_PC652CouplingEvolution

/- Source ATUF_PC652RandomMonotone.lean -/
section Portable_ATUF_PC652RandomMonotone

/-!
Order preservation for synchronous single-site heat-bath updates on K_{a,a}.
An update takes a real threshold as input, so the same theorem applies when
the threshold on [0,1] is sampled uniformly for both copies.
-/

namespace ATUF.PC652

open scoped BigOperators

theorem spinBit_mono : Monotone spinBit := by
  intro x y h
  cases x <;> cases y <;> simp_all [spinBit, Bool.le_iff_imp]

theorem plusCount_mono {a : ℕ} : Monotone (@plusCount a) := by
  intro s t h
  exact Finset.sum_le_sum fun i _ => spinBit_mono (h i)

theorem blockCounts_mono {a : ℕ} {s t : SpinConfig a} (h : s ≤ t) :
    (blockCounts s).1 ≤ (blockCounts t).1 ∧ (blockCounts s).2 ≤ (blockCounts t).2 :=
  ⟨plusCount_mono (fun i => h (.inl i)), plusCount_mono (fun i => h (.inr i))⟩

noncomputable section

theorem plusProbability_exp_eq (a m : ℕ) (hm : m ≤ a) (J : ℝ) :
    plusProbability (Real.exp (2*J)) a m =
      Real.exp (2*J*(2*(m : ℝ)-a)) / (1 + Real.exp (2*J*(2*(m : ℝ)-a))) := by
  have hArg : (m : ℝ)*(2*J) - ((a-m : ℕ) : ℝ)*(2*J) = 2*J*(2*(m : ℝ)-a) := by
    rw [Nat.cast_sub hm]
    ring
  unfold plusProbability
  rw [← Real.exp_nat_mul (2*J) m, ← Real.exp_nat_mul (2*J) (a-m),
    ← hArg, Real.exp_sub]
  have hPlus := Real.exp_pos ((m : ℝ)*(2*J))
  have hMinus := Real.exp_pos (((a-m : ℕ) : ℝ)*(2*J))
  have hDenom : 0 < Real.exp ((m : ℝ)*(2*J)) + Real.exp (((a-m : ℕ) : ℝ)*(2*J)) :=
    add_pos hPlus hMinus
  have hOddsDenom : 0 <
      1 + Real.exp ((m : ℝ)*(2*J)) / Real.exp (((a-m : ℕ) : ℝ)*(2*J)) := by positivity
  field_simp
  ring

theorem plusProbability_exp_mono {a m n : ℕ} (hmn : m ≤ n) (hna : n ≤ a)
    {J : ℝ} (hJ : 0 ≤ J) :
    plusProbability (Real.exp (2*J)) a m ≤ plusProbability (Real.exp (2*J)) a n := by
  rw [plusProbability_exp_eq a m (hmn.trans hna), plusProbability_exp_eq a n hna]
  have hCounts : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hArg : 2*J*(2*(m : ℝ)-a) ≤ 2*J*(2*(n : ℝ)-a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hOdds := Real.exp_le_exp.mpr hArg
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [hOdds]

/-- The same conditional plus probability used by `siteHeatBath`. -/
def conditionalPlusProbability {a : ℕ} (J : ℝ) (s : SpinConfig a)
    (i : Fin a ⊕ Fin a) : ℝ :=
  match i with
  | .inl _ => plusProbability (Real.exp (2*J)) a (blockCounts s).2
  | .inr _ => plusProbability (Real.exp (2*J)) a (blockCounts s).1

theorem conditionalPlusProbability_mono {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (i : Fin a ⊕ Fin a) : Monotone (fun s : SpinConfig a => conditionalPlusProbability J s i) := by
  intro s t h
  obtain ⟨hLeft, hRight⟩ := blockCounts_mono h
  cases i
  · exact plusProbability_exp_mono hRight (plusCount_le (rightBlock t)) hJ
  · exact plusProbability_exp_mono hLeft (plusCount_le (leftBlock t)) hJ

def thresholdSpin (threshold p : ℝ) : Bool := decide (threshold ≤ p)

theorem thresholdSpin_mono (threshold : ℝ) : Monotone (thresholdSpin threshold) := by
  intro p r h
  by_cases h' : threshold ≤ p
  · simp [thresholdSpin, h', h'.trans h]
  · simp [thresholdSpin, h']

def updateWithThreshold {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a) (threshold : ℝ)
    (s : SpinConfig a) : SpinConfig a :=
  Function.update s i (thresholdSpin threshold (conditionalPlusProbability J s i))

theorem updateWithThreshold_mono {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (i : Fin a ⊕ Fin a) (threshold : ℝ) :
    Monotone (updateWithThreshold J i threshold) := by
  intro s t h j
  by_cases hj : j = i
  · subst j
    simp only [updateWithThreshold, Function.update_self]
    exact thresholdSpin_mono threshold (conditionalPlusProbability_mono hJ i h)
  · simpa only [updateWithThreshold, Function.update_of_ne hj] using h j

/-- The uniform law on `[0,1]` has mass `p` on the plus event.
Lebesgue measure restricted to the unit interval is already normalized. -/
theorem thresholdSpin_uniform_plus {p : ℝ} (hp : p ≤ 1) :
    MeasureTheory.volume {r : ℝ | r ∈ Set.Icc 0 1 ∧ thresholdSpin r p = true} =
      ENNReal.ofReal p := by
  have hEvent : {r : ℝ | r ∈ Set.Icc 0 1 ∧ thresholdSpin r p = true} = Set.Icc 0 p := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, thresholdSpin, decide_eq_true_eq]
    exact ⟨fun ⟨⟨h0, _⟩, hle⟩ => ⟨h0, hle⟩,
      fun ⟨h0, hle⟩ => ⟨⟨h0, hle.trans hp⟩, hle⟩⟩
  rw [hEvent, Real.volume_Icc, sub_zero]

theorem updateWithThreshold_uniform_plus {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s : SpinConfig a) :
    MeasureTheory.volume {r : ℝ | r ∈ Set.Icc 0 1 ∧ updateWithThreshold J i r s i = true} =
      ENNReal.ofReal (conditionalPlusProbability J s i) := by
  simp only [updateWithThreshold, Function.update_self]
  apply thresholdSpin_uniform_plus
  cases i <;> exact plusProbability_le_one (Real.exp_pos _) _ _

/-- Apply a common sequence of site choices and thresholds, in list order. -/
def applyThresholdTrace {a : ℕ} (J : ℝ) (trace : List ((Fin a ⊕ Fin a) × ℝ))
    (s : SpinConfig a) : SpinConfig a :=
  trace.foldl (fun state step => updateWithThreshold J step.1 step.2 state) s

theorem applyThresholdTrace_mono {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (trace : List ((Fin a ⊕ Fin a) × ℝ)) :
    Monotone (applyThresholdTrace J trace) := by
  induction trace with
  | nil => exact monotone_id
  | cons step rest ih =>
      intro s t h
      exact ih (updateWithThreshold_mono hJ step.1 step.2 h)

theorem applyThresholdTrace_bracket {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (trace : List ((Fin a ⊕ Fin a) × ℝ)) (s : SpinConfig a) :
    applyThresholdTrace J trace (fun _ => false) ≤ applyThresholdTrace J trace s ∧
      applyThresholdTrace J trace s ≤ applyThresholdTrace J trace (fun _ => true) := by
  exact ⟨applyThresholdTrace_mono hJ trace (fun i => by cases s i <;> simp [Bool.le_iff_imp]),
    applyThresholdTrace_mono hJ trace (fun i => by cases s i <;> simp [Bool.le_iff_imp])⟩

theorem applyThresholdTrace_coalesces {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (trace : List ((Fin a ⊕ Fin a) × ℝ))
    (hExtremes : applyThresholdTrace J trace (fun _ => false) =
      applyThresholdTrace J trace (fun _ => true)) (s t : SpinConfig a) :
    applyThresholdTrace J trace s = applyThresholdTrace J trace t := by
  have equalToLower (v : SpinConfig a) :
      applyThresholdTrace J trace (fun _ => false) = applyThresholdTrace J trace v := by
    obtain ⟨hLo, hHi⟩ := applyThresholdTrace_bracket hJ trace v
    apply le_antisymm hLo
    rw [hExtremes]
    exact hHi
  exact (equalToLower s).symm.trans (equalToLower t)

end

#print axioms spinBit_mono
#print axioms plusCount_mono
#print axioms blockCounts_mono
#print axioms plusProbability_exp_eq
#print axioms plusProbability_exp_mono
#print axioms conditionalPlusProbability_mono
#print axioms thresholdSpin_mono
#print axioms updateWithThreshold_mono
#print axioms thresholdSpin_uniform_plus
#print axioms updateWithThreshold_uniform_plus
#print axioms applyThresholdTrace_mono
#print axioms applyThresholdTrace_bracket
#print axioms applyThresholdTrace_coalesces

end ATUF.PC652

end Portable_ATUF_PC652RandomMonotone

/- Source ATUF_PC652RandomCoupling.lean -/
section Portable_ATUF_PC652RandomCoupling

/-!
The common-threshold coupling as a finite kernel. Its two coordinates use
the same uniformly selected site and the same uniform threshold.
-/

namespace ATUF.PC652

open scoped BigOperators

noncomputable section

def bernoulliMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- The four interval lengths for two Bernoulli spins using one threshold. -/
def sharedBernoulliMass (p r : ℝ) : Bool → Bool → ℝ
  | false, false => 1 - max p r
  | false, true => r - min p r
  | true, false => p - min p r
  | true, true => min p r

theorem sharedBernoulliMass_nonneg {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (b c : Bool) :
    0 ≤ sharedBernoulliMass p r b c := by
  cases b <;> cases c
  · exact sub_nonneg.mpr (max_le hp₁ hr₁)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact le_min hp₀ hr₀

theorem sharedBernoulliMass_left (p r : ℝ) (b : Bool) :
    ∑ c : Bool, sharedBernoulliMass p r b c = bernoulliMass p b := by
  cases b <;> simp [ sharedBernoulliMass, bernoulliMass];
    linarith [max_add_min p r]

theorem sharedBernoulliMass_swap (p r : ℝ) (b c : Bool) :
    sharedBernoulliMass p r b c = sharedBernoulliMass r p c b := by
  cases b <;> cases c <;> simp [sharedBernoulliMass, min_comm, max_comm]

theorem sharedBernoulliMass_right (p r : ℝ) (c : Bool) :
    ∑ b : Bool, sharedBernoulliMass p r b c = bernoulliMass r c := by
  calc
    _ = ∑ b : Bool, sharedBernoulliMass r p c b :=
      Finset.sum_congr rfl fun b _ => sharedBernoulliMass_swap p r b c
    _ = _ := sharedBernoulliMass_left r p c

theorem sharedBernoulliMass_zero_of_not_ordered {p r : ℝ} (h : p ≤ r)
    {b c : Bool} (hbc : ¬ b ≤ c) : sharedBernoulliMass p r b c = 0 := by
  cases b <;> cases c <;>
    simp_all [ Bool.le_iff_imp, sharedBernoulliMass]

/-- Couple both heat-bath resamplings at a fixed site. -/
def sharedSitePairKernel {a : ℕ} (J : ℝ) (s t : SpinConfig a)
    (i : Fin a ⊕ Fin a) (u v : SpinConfig a) : ℝ :=
  ∑ b : Bool, ∑ c : Bool,
    if Function.update s i b = u ∧ Function.update t i c = v then
      sharedBernoulliMass (conditionalPlusProbability J s i)
        (conditionalPlusProbability J t i) b c
    else 0

theorem siteHeatBath_eq_binary_sum {a : ℕ} (J : ℝ) (s : SpinConfig a)
    (i : Fin a ⊕ Fin a) (f : SpinConfig a → ℝ) :
    siteHeatBath (Real.exp (2*J)) f s i =
      ∑ b : Bool, bernoulliMass (conditionalPlusProbability J s i) b *
        f (Function.update s i b) := by
  cases i <;>
    simp [siteHeatBath, conditionalPlusProbability, bernoulliMass]

theorem sharedSitePairKernel_nonneg {a : ℕ} (J : ℝ) (s t : SpinConfig a)
    (i : Fin a ⊕ Fin a) (u v : SpinConfig a) :
    0 ≤ sharedSitePairKernel J s t i u v := by
  have hLower (z : SpinConfig a) : 0 ≤ conditionalPlusProbability J z i := by
    cases i <;> exact plusProbability_nonneg (Real.exp_pos _) _ _
  have hUpper (z : SpinConfig a) : conditionalPlusProbability J z i ≤ 1 := by
    cases i <;> exact plusProbability_le_one (Real.exp_pos _) _ _
  unfold sharedSitePairKernel
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact sharedBernoulliMass_nonneg (hLower s) (hUpper s) (hLower t) (hUpper t) b c
  · exact le_rfl

theorem sharedSitePairKernel_swap {a : ℕ} (J : ℝ) (s t : SpinConfig a)
    (i : Fin a ⊕ Fin a) (u v : SpinConfig a) :
    sharedSitePairKernel J s t i u v = sharedSitePairKernel J t s i v u := by
  unfold sharedSitePairKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hs : Function.update s i c = u <;> by_cases ht : Function.update t i b = v <;>
    simp [hs, ht, sharedBernoulliMass_swap (conditionalPlusProbability J s i)
      (conditionalPlusProbability J t i) c b]

theorem sharedSitePairKernel_left {a : ℕ} (J : ℝ) (s t : SpinConfig a)
    (i : Fin a ⊕ Fin a) (u : SpinConfig a) :
    ∑ v, sharedSitePairKernel J s t i u v =
      siteHeatBath (Real.exp (2*J)) (fun w => if w = u then 1 else 0) s i := by
  classical
  rw [siteHeatBath_eq_binary_sum]
  unfold sharedSitePairKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  by_cases h : Function.update s i b = u
  · simpa [h] using sharedBernoulliMass_left (conditionalPlusProbability J s i)
      (conditionalPlusProbability J t i) b
  · simp [h]

theorem sharedSitePairKernel_right {a : ℕ} (J : ℝ) (s t : SpinConfig a)
    (i : Fin a ⊕ Fin a) (v : SpinConfig a) :
    ∑ u, sharedSitePairKernel J s t i u v =
      siteHeatBath (Real.exp (2*J)) (fun w => if w = v then 1 else 0) t i := by
  simp_rw [sharedSitePairKernel_swap J s t i]
  exact sharedSitePairKernel_left J t s i v

theorem sharedSitePairKernel_zero_of_not_ordered {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    {s t : SpinConfig a} (hst : s ≤ t) (i : Fin a ⊕ Fin a) {u v : SpinConfig a}
    (huv : ¬ u ≤ v) : sharedSitePairKernel J s t i u v = 0 := by
  unfold sharedSitePairKernel
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  split_ifs with h
  · have hbc : ¬ b ≤ c := by
      intro hbc
      apply huv
      rw [← h.1, ← h.2]
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hbc
      · simpa only [Function.update_of_ne hj] using hst j
    exact sharedBernoulliMass_zero_of_not_ordered
      (conditionalPlusProbability_mono hJ i hst) hbc
  · rfl

/-- Couple the uniformly selected site as well as the two Bernoulli draws. -/
def sharedRandomPairKernel {a : ℕ} (J : ℝ) (s t u v : SpinConfig a) : ℝ :=
  (∑ i : Fin a ⊕ Fin a, sharedSitePairKernel J s t i u v) / (2*a)

theorem sharedRandomPairKernel_nonneg {a : ℕ} (J : ℝ) (s t u v : SpinConfig a) :
    0 ≤ sharedRandomPairKernel J s t u v := by
  unfold sharedRandomPairKernel
  exact div_nonneg (Finset.sum_nonneg fun i _ => sharedSitePairKernel_nonneg J s t i u v)
    (by positivity)

theorem sharedRandomPairKernel_left {a : ℕ} (J : ℝ) (s t u : SpinConfig a) :
    ∑ v, sharedRandomPairKernel J s t u v =
      randomHeatBath (Real.exp (2*J)) (fun w => if w = u then 1 else 0) s := by
  unfold sharedRandomPairKernel randomHeatBath
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sharedSitePairKernel_left]

theorem sharedRandomPairKernel_right {a : ℕ} (J : ℝ) (s t v : SpinConfig a) :
    ∑ u, sharedRandomPairKernel J s t u v =
      randomHeatBath (Real.exp (2*J)) (fun w => if w = v then 1 else 0) t := by
  unfold sharedRandomPairKernel randomHeatBath
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sharedSitePairKernel_right]

theorem sharedRandomPairKernel_zero_of_not_ordered {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    {s t : SpinConfig a} (hst : s ≤ t) {u v : SpinConfig a} (huv : ¬ u ≤ v) :
    sharedRandomPairKernel J s t u v = 0 := by
  unfold sharedRandomPairKernel
  simp_rw [sharedSitePairKernel_zero_of_not_ordered hJ hst _ huv]
  simp

end

#print axioms sharedBernoulliMass_nonneg
#print axioms sharedBernoulliMass_left
#print axioms sharedBernoulliMass_right
#print axioms sharedBernoulliMass_zero_of_not_ordered
#print axioms siteHeatBath_eq_binary_sum
#print axioms sharedSitePairKernel_left
#print axioms sharedSitePairKernel_right
#print axioms sharedRandomPairKernel_nonneg
#print axioms sharedRandomPairKernel_left
#print axioms sharedRandomPairKernel_right
#print axioms sharedRandomPairKernel_zero_of_not_ordered

end ATUF.PC652

end Portable_ATUF_PC652RandomCoupling

/- Source ATUF_PC652CouplingKilled.lean -/
section Portable_ATUF_PC652CouplingKilled

/-!
An ordered, diagonally absorbing coupling is off-diagonal only while
the lower coordinate survives killing at the top state.
-/

namespace ATUF.PC652

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def maskTopKernel (P : Ω → Ω → ℝ) (topState : Ω) (u x : Ω) : ℝ :=
  if x = topState then 0 else P u x

def maskTopJointKernel (K : Ω → Ω → Ω → Ω → ℝ) (topState : Ω)
    (u v x y : Ω) : ℝ :=
  if x = topState then 0 else K u v x y

theorem maskTopJointKernel_left (K : Ω → Ω → Ω → Ω → ℝ) (P : Ω → Ω → ℝ)
    (topState : Ω) (hLeft : ∀ u v x, ∑ y, K u v x y = P u x) (u v x : Ω) :
    ∑ y, maskTopJointKernel K topState u v x y = maskTopKernel P topState u x := by
  by_cases h : x = topState <;> simp [maskTopJointKernel, maskTopKernel, h, hLeft]

omit [Fintype Ω] in
private theorem maskTopJointKernel_nonneg (K : Ω → Ω → Ω → Ω → ℝ) (topState : Ω)
    (hK : ∀ u v x y, 0 ≤ K u v x y) (u v x y : Ω) :
    0 ≤ maskTopJointKernel K topState u v x y := by
  unfold maskTopJointKernel
  split_ifs
  · exact le_rfl
  · exact hK u v x y

theorem finiteJointEvolution_offDiagonal_le_maskTop (K : Ω → Ω → Ω → Ω → ℝ)
    (γ : Ω → Ω → ℝ) (S : Ω → Ω → Prop) (topState : Ω)
    (hTop : ∀ y, S topState y → topState = y)
    (hMass : ∀ u v, 0 ≤ γ u v) (hK : ∀ u v x y, 0 ≤ K u v x y)
    (hInitial : ∀ u v, ¬ S u v → γ u v = 0)
    (hPreserve : ∀ u v x y, S u v → ¬ S x y → K u v x y = 0)
    (hAbsorb : ∀ u x y, x ≠ y → K u u x y = 0)
    (t : ℕ) (x y : Ω) (hne : x ≠ y) :
    finiteJointEvolution K γ t x y ≤
      finiteJointEvolution (maskTopJointKernel K topState) γ t x y := by
  induction t generalizing x y with
  | zero => exact le_rfl
  | succ t ih =>
      by_cases hAtTop : x = topState
      · subst x
        have hOutside : ¬ S topState y := fun h => hne (hTop y h)
        rw [finiteJointEvolution_zero_off_relation K γ S hInitial hPreserve _ _ _ hOutside]
        exact finiteJointEvolution_nonneg _ _ (maskTopJointKernel_nonneg K topState hK)
          hMass _ _ _
      · change finiteJointStep K (finiteJointEvolution K γ t) x y ≤
          finiteJointStep (maskTopJointKernel K topState)
            (finiteJointEvolution (maskTopJointKernel K topState) γ t) x y
        unfold finiteJointStep
        simp only [maskTopJointKernel, hAtTop, ite_false]
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : u = v
        · subst v
          rw [hAbsorb u x y hne, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (ih u v hv) (hK u v x y)

theorem finiteLawEvolution_tv_le_maskTop_survival (K : Ω → Ω → Ω → Ω → ℝ)
    (P Q : Ω → Ω → ℝ) (γ : Ω → Ω → ℝ) (p q : Ω → ℝ)
    (S : Ω → Ω → Prop) (topState : Ω)
    (hTop : ∀ y, S topState y → topState = y)
    (hMass : ∀ u v, 0 ≤ γ u v) (hK : ∀ u v x y, 0 ≤ K u v x y)
    (hLeft : ∀ x, ∑ y, γ x y = p x) (hRight : ∀ y, ∑ x, γ x y = q y)
    (hKernelLeft : ∀ u v x, ∑ y, K u v x y = P u x)
    (hKernelRight : ∀ u v y, ∑ x, K u v x y = Q v y)
    (hInitial : ∀ u v, ¬ S u v → γ u v = 0)
    (hPreserve : ∀ u v x y, S u v → ¬ S x y → K u v x y = 0)
    (hAbsorb : ∀ u x y, x ≠ y → K u u x y = 0) (t : ℕ) :
    finiteTotalVariation (finiteLawEvolution P p t) (finiteLawEvolution Q q t) ≤
      ∑ x, finiteLawEvolution (maskTopKernel P topState) p t x := by
  calc
    _ ≤ couplingOffDiagonalMass (finiteJointEvolution K γ t) :=
      finiteLawEvolution_tv_le_coupling K P Q γ p q hMass hK hLeft hRight
        hKernelLeft hKernelRight t
    _ ≤ ∑ x, ∑ y, finiteJointEvolution (maskTopJointKernel K topState) γ t x y := by
      unfold couplingOffDiagonalMass
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases h : x = y
      · simp only [h, ite_true]
        exact finiteJointEvolution_nonneg _ _ (maskTopJointKernel_nonneg K topState hK)
          hMass _ _ _
      · simp only [h, ite_false]
        exact finiteJointEvolution_offDiagonal_le_maskTop K γ S topState hTop hMass hK
          hInitial hPreserve hAbsorb t x y h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact finiteJointEvolution_left _ _ γ p hLeft
        (maskTopJointKernel_left K P topState hKernelLeft) t x

theorem sharedRandomPairKernel_diagonal_absorbs {a : ℕ} (J : ℝ)
    (s u v : SpinConfig a) (huv : u ≠ v) :
    sharedRandomPairKernel J s s u v = 0 := by
  have hSite (i : Fin a ⊕ Fin a) : sharedSitePairKernel J s s i u v = 0 := by
    unfold sharedSitePairKernel
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with h
    · have hbc : b ≠ c := by
        intro hbc
        subst c
        exact huv (h.1.symm.trans h.2)
      cases b <;> cases c <;> simp_all [sharedBernoulliMass]
    · rfl
  simp [sharedRandomPairKernel, hSite]

omit [DecidableEq Ω] in
theorem finiteTV_triangle (p q r : Ω → ℝ) :
    finiteTotalVariation p r ≤ finiteTotalVariation p q + finiteTotalVariation q r := by
  have h : (∑ x, |p x - r x|) ≤ (∑ x, |p x - q x|) + ∑ x, |q x - r x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x)
  unfold finiteTotalVariation
  linarith

omit [DecidableEq Ω] in
theorem finiteTV_symm (p q : Ω → ℝ) :
    finiteTotalVariation p q = finiteTotalVariation q p := by
  unfold finiteTotalVariation
  simp_rw [abs_sub_comm (p _) (q _)]

/-- The actual single-site microstate transition matrix. -/
def randomMicroKernel {a : ℕ} (J : ℝ) (s u : SpinConfig a) : ℝ :=
  randomHeatBath (Real.exp (2*J)) (fun w => if w = u then 1 else 0) s

def allMinusMass {a : ℕ} (s : SpinConfig a) : ℝ :=
  if s = (fun _ => false) then 1 else 0

def allPlus {a : ℕ} : SpinConfig a := fun _ => true

theorem randomMicro_tv_from_bottom_le_survival {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (p : SpinConfig a → ℝ) (hp : ∀ s, 0 ≤ p s) (hpTotal : ∑ s, p s = 1)
    (t : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) allMinusMass t)
      (finiteLawEvolution (randomMicroKernel J) p t) ≤
      ∑ x : SpinConfig a, finiteLawEvolution (maskTopKernel (randomMicroKernel J) allPlus) allMinusMass t x := by
  let γ (u v : SpinConfig a) := if u = (fun _ => false) then p v else 0
  apply finiteLawEvolution_tv_le_maskTop_survival (sharedRandomPairKernel J) _ _ γ _ _
    (· ≤ ·) allPlus
  · intro v hv
    funext i
    exact (Bool.le_iff_imp.mp (hv i) rfl).symm
  · intro u v
    dsimp [γ]
    split_ifs
    · exact hp v
    · exact le_rfl
  · exact sharedRandomPairKernel_nonneg J
  · intro u
    by_cases hu : u = fun _ => false <;> simp [γ, allMinusMass, hu, hpTotal]
  · intro v
    simp [γ]
  · exact sharedRandomPairKernel_left J
  · exact sharedRandomPairKernel_right J
  · intro u v h
    dsimp [γ]
    split_ifs with hu
    · exact False.elim (h (fun i => by simp [hu, Bool.le_iff_imp]))
    · rfl
  · exact fun _ _ _ _ hst huv => sharedRandomPairKernel_zero_of_not_ordered hJ hst huv
  · exact sharedRandomPairKernel_diagonal_absorbs J

theorem randomMicro_tv_le_twice_bottom_survival {a : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (p q : SpinConfig a → ℝ) (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hpTotal : ∑ s, p s = 1) (hqTotal : ∑ s, q s = 1) (t : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) p t)
      (finiteLawEvolution (randomMicroKernel J) q t) ≤
      2 * ∑ x : SpinConfig a, finiteLawEvolution (maskTopKernel (randomMicroKernel J) allPlus) allMinusMass t x := by
  have hP := randomMicro_tv_from_bottom_le_survival hJ p hp hpTotal t
  have hQ := randomMicro_tv_from_bottom_le_survival hJ q hq hqTotal t
  have hTri := finiteTV_triangle (finiteLawEvolution (randomMicroKernel J) p t)
    (finiteLawEvolution (randomMicroKernel J) allMinusMass t)
    (finiteLawEvolution (randomMicroKernel J) q t)
  rw [finiteTV_symm (finiteLawEvolution (randomMicroKernel J) p t)
    (finiteLawEvolution (randomMicroKernel J) allMinusMass t)] at hTri
  linarith

end

#print axioms finiteJointEvolution_offDiagonal_le_maskTop
#print axioms finiteLawEvolution_tv_le_maskTop_survival
#print axioms sharedRandomPairKernel_diagonal_absorbs
#print axioms randomMicro_tv_le_twice_bottom_survival

end ATUF.PC652

end Portable_ATUF_PC652CouplingKilled

/- Source ATUF_PC652KilledSurvivalBridge.lean -/
section Portable_ATUF_PC652KilledSurvivalBridge

/-! The forward killed law and the backwards survival function count the same mass. -/

namespace ATUF.PC652

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private theorem finiteLawEvolution_maskTop_target_zero (P : Matrix Ω Ω ℝ)
    (topState : Ω) (p : Ω → ℝ) (hp : p topState = 0) (t : ℕ) :
    finiteLawEvolution (maskTopKernel P topState) p t topState = 0 := by
  cases t
  · exact hp
  · simp [finiteLawEvolution, finiteLawStep, maskTopKernel]

private theorem finiteLawStep_killedSurvival_duality (P : Matrix Ω Ω ℝ)
    (topState : Ω) (p : Ω → ℝ) (hp : p topState = 0) (n : ℕ) :
    (∑ y, finiteLawStep (maskTopKernel P topState) p y *
      killedSurvival P topState n y) = ∑ x, p x * killedSurvival P topState (n+1) x := by
  unfold finiteLawStep
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = topState
  · subst x
    simp [hp]
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    simp only [killedSurvival, hx, ite_false]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = topState
    · subst y
      simp [maskTopKernel]
    · simp [maskTopKernel, hy]

theorem finiteLawEvolution_maskTop_duality (P : Matrix Ω Ω ℝ)
    (topState : Ω) (p : Ω → ℝ) (hp : p topState = 0) (t n : ℕ) :
    (∑ y, finiteLawEvolution (maskTopKernel P topState) p t y *
      killedSurvival P topState n y) = ∑ x, p x * killedSurvival P topState (n+t) x := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    calc
      _ = ∑ y, finiteLawEvolution (maskTopKernel P topState) p t y *
          killedSurvival P topState (n+1) y :=
        finiteLawStep_killedSurvival_duality P topState _
          (finiteLawEvolution_maskTop_target_zero P topState p hp t) n
      _ = ∑ x, p x * killedSurvival P topState (n+1+t) x := ih (n+1)
      _ = _ := by rw [show n+1+t = n+(t+1) by omega]

/-- Starting with no mass at the target, the total forward killed mass equals
the initial-law average of the backwards survival probabilities. -/
theorem finiteLawEvolution_maskTop_mass_eq_killedSurvival (P : Matrix Ω Ω ℝ)
    (topState : Ω) (p : Ω → ℝ) (hp : p topState = 0) (t : ℕ) :
    (∑ y, finiteLawEvolution (maskTopKernel P topState) p t y) =
      ∑ x, p x * killedSurvival P topState t x := by
  calc
    _ = ∑ y, finiteLawEvolution (maskTopKernel P topState) p t y *
          killedSurvival P topState 0 y := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y = topState
      · subst y
        simp [finiteLawEvolution_maskTop_target_zero P topState p hp t]
      · simp [killedSurvival, hy]
    _ = _ := by simpa only [zero_add] using finiteLawEvolution_maskTop_duality P topState p hp t 0

theorem allMinusMass_top_zero {a : ℕ} (ha : 0 < a) :
    allMinusMass (allPlus : SpinConfig a) = 0 := by
  have h : (allPlus : SpinConfig a) ≠ fun _ => false := by
    intro he
    exact Bool.noConfusion (congrFun he (.inl ⟨0,ha⟩))
  simp [allMinusMass, h]

theorem randomMicro_maskTop_mass_eq_killedSurvival {a : ℕ} (ha : 0 < a) (J : ℝ) (t : ℕ) :
    (∑ x : SpinConfig a,
      finiteLawEvolution (maskTopKernel (randomMicroKernel J) allPlus) allMinusMass t x) =
    killedSurvival (randomMicroKernel J) allPlus t (fun _ : Fin a ⊕ Fin a => false) := by
  let P : Matrix (SpinConfig a) (SpinConfig a) ℝ := Matrix.of (randomMicroKernel J)
  change (∑ x : SpinConfig a, finiteLawEvolution (maskTopKernel P allPlus) allMinusMass t x) =
    killedSurvival P allPlus t (fun _ : Fin a ⊕ Fin a => false)
  rw [finiteLawEvolution_maskTop_mass_eq_killedSurvival _ _ _ (allMinusMass_top_zero ha)]
  simp_rw [allMinusMass, ite_mul, zero_mul, one_mul]
  simp

theorem randomMicro_tv_le_twice_killedSurvival {a : ℕ} (ha : 0 < a) {J : ℝ} (hJ : 0 ≤ J)
    (p q : SpinConfig a → ℝ) (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hpTotal : ∑ s, p s = 1) (hqTotal : ∑ s, q s = 1) (t : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) p t)
      (finiteLawEvolution (randomMicroKernel J) q t) ≤
      2 * killedSurvival (randomMicroKernel J) allPlus t
        (fun _ : Fin a ⊕ Fin a => false) := by
  rw [← randomMicro_maskTop_mass_eq_killedSurvival ha]
  exact randomMicro_tv_le_twice_bottom_survival hJ p q hp hq hpTotal hqTotal t

end

#print axioms finiteLawEvolution_maskTop_duality
#print axioms finiteLawEvolution_maskTop_mass_eq_killedSurvival
#print axioms randomMicro_maskTop_mass_eq_killedSurvival
#print axioms randomMicro_tv_le_twice_killedSurvival

end ATUF.PC652

end Portable_ATUF_PC652KilledSurvivalBridge

/- Source ATUF_PC652CountReachability.lean -/
section Portable_ATUF_PC652CountReachability

/-! Positive-transition reachability for the finite two-count random scan. -/
namespace ATUF.PC652

private theorem countPlusChoice_pos {q : ℝ} (hq : 0 < q) (a k : ℕ) :
    0 < plusProbability q a k := by
  unfold plusProbability
  positivity

private theorem countMinusChoice_pos {q : ℝ} (hq : 0 < q) (a k : ℕ) :
    0 < 1 - plusProbability q a k := by
  rw [one_sub_plusProbability hq a k]
  positivity

/-- Both orientations of a horizontal nearest-neighbor edge are positive. -/
theorem finiteCountTransition_horizontal_pos {a : ℕ} {q : ℝ} (hq : 0 < q)
    (i k j : Fin (a + 1)) (h : k.val = i.val + 1) :
    0 < finiteCountTransition q (i, j) (k, j) ∧
      0 < finiteCountTransition q (k, j) (i, j) := by
  have hk := k.isLt
  have ha : 0 < a := by omega
  have hDen : 0 < 2 * (a : ℝ) := by positivity
  constructor
  · change 0 < countTransition q a (i.val, j.val) (k.val, j.val)
    rw [h, countTransition_leftUp]
    unfold leftUp
    exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (countPlusChoice_pos hq _ _)) hDen
  · change 0 < countTransition q a (k.val, j.val) (i.val, j.val)
    rw [← show k.val - 1 = i.val by omega, countTransition_leftDown q a _ _ (by omega)]
    unfold leftDown
    exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (countMinusChoice_pos hq _ _)) hDen

/-- Both orientations of a vertical nearest-neighbor edge are positive. -/
theorem finiteCountTransition_vertical_pos {a : ℕ} {q : ℝ} (hq : 0 < q)
    (i j k : Fin (a + 1)) (h : k.val = j.val + 1) :
    0 < finiteCountTransition q (i, j) (i, k) ∧
      0 < finiteCountTransition q (i, k) (i, j) := by
  have hk := k.isLt
  have ha : 0 < a := by omega
  have hDen : 0 < 2 * (a : ℝ) := by positivity
  constructor
  · change 0 < countTransition q a (i.val, j.val) (i.val, k.val)
    rw [h, countTransition_rightUp]
    unfold rightUp leftUp
    exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (countPlusChoice_pos hq _ _)) hDen
  · change 0 < countTransition q a (i.val, k.val) (i.val, j.val)
    rw [← show k.val - 1 = j.val by omega, countTransition_rightDown q a _ _ (by omega)]
    unfold rightDown leftDown
    exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (countMinusChoice_pos hq _ _)) hDen

private theorem fin_line_reachable {Ω : Type*} {R : Ω → Ω → Prop} {a : ℕ}
    (f : Fin (a + 1) → Ω)
    (hStep : ∀ i j : Fin (a + 1), j.val = i.val + 1 → R (f i) (f j) ∧ R (f j) (f i))
    (i j : Fin (a + 1)) : Relation.ReflTransGen R (f i) (f j) := by
  have hZero (n : ℕ) (hn : n < a + 1) :
      Relation.ReflTransGen R (f 0) (f ⟨n, hn⟩) ∧
        Relation.ReflTransGen R (f ⟨n, hn⟩) (f 0) := by
    induction n with
    | zero => exact ⟨.refl, .refl⟩
    | succ n ih =>
      let x : Fin (a + 1) := ⟨n, by omega⟩
      let y : Fin (a + 1) := ⟨n + 1, hn⟩
      obtain ⟨hx, hx'⟩ := ih x.isLt
      obtain ⟨hxy, hyx⟩ := hStep x y rfl
      exact ⟨hx.tail hxy, Relation.ReflTransGen.head hyx hx'⟩
  exact (hZero i.val i.isLt).2.trans (hZero j.val j.isLt).1

/-- Positive random-count transitions connect every ordered pair of count states. -/
theorem finiteCountTransition_reachable {a : ℕ} {q : ℝ} (hq : 0 < q)
    (s t : CountState a) :
    Relation.ReflTransGen (fun u v => 0 < finiteCountTransition q u v) s t := by
  have hx : Relation.ReflTransGen (fun u v => 0 < finiteCountTransition q u v)
      s (t.1, s.2) :=
    fin_line_reachable (fun i => (i, s.2))
      (fun i k h => finiteCountTransition_horizontal_pos hq i k s.2 h) s.1 t.1
  have hy : Relation.ReflTransGen (fun u v => 0 < finiteCountTransition q u v)
      (t.1, s.2) t :=
    fin_line_reachable (fun j => (t.1, j))
      (fun j k h => finiteCountTransition_vertical_pos hq t.1 j k h) s.2 t.2
  exact hx.trans hy

#print axioms finiteCountTransition_horizontal_pos
#print axioms finiteCountTransition_vertical_pos
#print axioms finiteCountTransition_reachable

end ATUF.PC652

end Portable_ATUF_PC652CountReachability

/- Source ATUF_PC652CountSurvivalBridge.lean -/
section Portable_ATUF_PC652CountSurvivalBridge

/-! The top count fiber is a singleton, and killed survival lumps exactly. -/

namespace ATUF.PC652

open scoped BigOperators

noncomputable section

theorem randomMicroKernel_test {a : ℕ} (J : ℝ) (s : SpinConfig a) (f : SpinConfig a → ℝ) :
    ∑ v, randomMicroKernel J s v * f v = randomHeatBath (Real.exp (2*J)) f s := by
  unfold randomMicroKernel randomHeatBath
  simp_rw [siteHeatBath_eq_binary_sum, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  simp [ite_mul]

theorem randomMicroKernel_count_test {a : ℕ} (ha : 0 < a) (J : ℝ) (s : SpinConfig a)
    (f : CountState a → ℝ) :
    (∑ v, randomMicroKernel J s v * f (finiteBlockCounts v)) =
      ∑ c', finiteCountTransition (Real.exp (2*J)) (finiteBlockCounts s) c' * f c' := by
  have hExpand (v : SpinConfig a) :
      f (finiteBlockCounts v) =
        ∑ c', (if finiteBlockCounts v = c' then 1 else 0) * f c' := by
    simp [ite_mul, eq_comm]
  simp_rw [hExpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c' _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [randomMicroKernel_test, finiteCountTransition_is_pushforward ha]

def topCountState (a : ℕ) : CountState a :=
  (⟨a, Nat.lt_succ_self a⟩, ⟨a, Nat.lt_succ_self a⟩)

def bottomCountState (a : ℕ) : CountState a :=
  (⟨0, Nat.zero_lt_succ a⟩, ⟨0, Nat.zero_lt_succ a⟩)

theorem finiteBlockCounts_allPlus (a : ℕ) :
    finiteBlockCounts (allPlus : SpinConfig a) = topCountState a := by
  apply Prod.ext
  · apply Fin.ext
    simp [finiteBlockCounts, blockCounts, topCountState, leftBlock, allPlus, plusCount, spinBit]
  · apply Fin.ext
    simp [finiteBlockCounts, blockCounts, topCountState, rightBlock, allPlus, plusCount, spinBit]

theorem finiteBlockCounts_allMinus (a : ℕ) :
    finiteBlockCounts (fun _ : Fin a ⊕ Fin a => false) = bottomCountState a := by
  apply Prod.ext
  · apply Fin.ext
    simp [finiteBlockCounts, blockCounts, bottomCountState, leftBlock, plusCount, spinBit]
  · apply Fin.ext
    simp [finiteBlockCounts, blockCounts, bottomCountState, rightBlock, plusCount, spinBit]

private theorem plusCount_full {a : ℕ} (v : Fin a → Bool) (hv : plusCount v = a) :
    ∀ i, v i = true := by
  have hFull : ((Finset.univ : Finset (Fin a)).filter (fun i => v i = true)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [← plusCount_eq_card_filter, hv]
    simp
  intro i
  have hmem : i ∈ ((Finset.univ : Finset (Fin a)).filter (fun i => v i = true)) := by simp [hFull]
  exact (Finset.mem_filter.mp hmem).2

theorem finiteBlockCounts_eq_top_iff {a : ℕ} (s : SpinConfig a) :
    finiteBlockCounts s = topCountState a ↔ s = allPlus := by
  constructor
  · intro hs
    have hc : blockCounts s = (a,a) := congrArg naturalCount hs
    funext i
    cases i with
    | inl i => exact plusCount_full _ (congrArg Prod.fst hc) i
    | inr i => exact plusCount_full _ (congrArg Prod.snd hc) i
  · rintro rfl
    exact finiteBlockCounts_allPlus a

/-- Killed survival for the all-plus microstate agrees with killed survival
for the top count state at every finite time. -/
theorem randomMicro_killedSurvival_eq_count {a : ℕ} (ha : 0 < a) (J : ℝ) (t : ℕ)
    (s : SpinConfig a) :
    killedSurvival (randomMicroKernel J) allPlus t s =
      killedSurvival (finiteCountTransition (Real.exp (2*J))) (topCountState a)
        t (finiteBlockCounts s) := by
  induction t generalizing s with
  | zero => simp [killedSurvival, finiteBlockCounts_eq_top_iff]
  | succ t ih =>
    by_cases h : s = allPlus
    · subst s
      simp [killedSurvival, finiteBlockCounts_allPlus]
    · have hc : finiteBlockCounts s ≠ topCountState a := fun h' =>
        h ((finiteBlockCounts_eq_top_iff s).1 h')
      simp only [killedSurvival, h, hc, ite_false]
      simp_rw [ih]
      exact randomMicroKernel_count_test ha J s
        (killedSurvival (finiteCountTransition (Real.exp (2*J))) (topCountState a) t)

theorem randomMicro_tv_le_twice_count_killedSurvival {a : ℕ} (ha : 0 < a)
    {J : ℝ} (hJ : 0 ≤ J) (p q : SpinConfig a → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hpTotal : ∑ s, p s = 1) (hqTotal : ∑ s, q s = 1) (t : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) p t)
      (finiteLawEvolution (randomMicroKernel J) q t) ≤
      2 * killedSurvival (finiteCountTransition (Real.exp (2*J)))
        (topCountState a) t (bottomCountState a) := by
  have h := randomMicro_tv_le_twice_killedSurvival ha hJ p q hp hq hpTotal hqTotal t
  rwa [randomMicro_killedSurvival_eq_count ha, finiteBlockCounts_allMinus] at h

/-- The actual single-site microstate chain has a TV bound from the
first-passage cost on the finite count grid. -/
theorem randomMicro_tv_le_count_hittingCost {a : ℕ} (ha : 0 < a)
    {J : ℝ} (hJ : 0 ≤ J) (p q : SpinConfig a → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hpTotal : ∑ s, p s = 1) (hqTotal : ∑ s, q s = 1) (t : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) p t)
      (finiteLawEvolution (randomMicroKernel J) q t) ≤
      2 * hittingSurvivalCost (finiteCountTransition (Real.exp (2 * J)))
        (topCountState a) (bottomCountState a) / ((t : ℝ) + 1) := by
  let strength := Real.exp (2 * J)
  let P : Matrix (CountState a) (CountState a) ℝ := finiteCountTransition strength
  have hPos : 0 < strength := Real.exp_pos _
  have hP : ∀ x y, 0 ≤ P x y := finiteCountTransition_nonneg ha hPos
  have hRows : ∀ x, ∑ y, P x y = 1 := finiteCountTransition_row_sum strength
  have hReach (x : CountState a) : Relation.ReflTransGen (fun x y => 0 < P x y) x
      (topCountState a) := finiteCountTransition_reachable hPos x _
  have hSummable := killedSurvival_summable_of_reachable P hP hRows
    (topCountState a) hReach (bottomCountState a)
  have hTV := randomMicro_tv_le_twice_count_killedSurvival ha hJ p q hp hq hpTotal hqTotal t
  have hTail := killedSurvival_le_cost_div P hP hRows
    (topCountState a) (bottomCountState a) hSummable t
  rw [mul_div_assoc]
  exact hTV.trans (mul_le_mul_of_nonneg_left hTail (by norm_num))

#print axioms randomMicroKernel_count_test
#print axioms finiteBlockCounts_eq_top_iff
#print axioms randomMicro_killedSurvival_eq_count
#print axioms randomMicro_tv_le_twice_count_killedSurvival
#print axioms randomMicro_tv_le_count_hittingCost

end

end ATUF.PC652

end Portable_ATUF_PC652CountSurvivalBridge

/- Source ATUF_PC652MicroStationary.lean -/
section Portable_ATUF_PC652MicroStationary

/-! The actual microstate heat-bath scan fixes the normalized Gibbs law. -/

namespace ATUF.PC652

open scoped BigOperators

noncomputable section

def microGibbsWeight {a : ℕ} (J : ℝ) (s : SpinConfig a) : ℝ :=
  microWeight (Real.exp (2*J)) a (blockCounts s).1 (blockCounts s).2

def microGibbsPartition (a : ℕ) (J : ℝ) : ℝ :=
  ∑ s : SpinConfig a, microGibbsWeight J s

def microGibbsLaw {a : ℕ} (J : ℝ) (s : SpinConfig a) : ℝ :=
  microGibbsWeight J s / microGibbsPartition a J

theorem microGibbsWeight_pos {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    0 < microGibbsWeight J s := by
  unfold microGibbsWeight microWeight
  positivity

theorem microGibbsPartition_pos (a : ℕ) (J : ℝ) : 0 < microGibbsPartition a J := by
  unfold microGibbsPartition
  exact (microGibbsWeight_pos J (fun _ : Fin a ⊕ Fin a => false)).trans_le
    (Finset.single_le_sum (fun s _ => (microGibbsWeight_pos J s).le) (Finset.mem_univ _))

theorem microGibbsLaw_nonneg {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    0 ≤ microGibbsLaw J s :=
  div_nonneg (microGibbsWeight_pos J s).le (microGibbsPartition_pos a J).le

theorem microGibbsLaw_mass (a : ℕ) (J : ℝ) :
    ∑ s : SpinConfig a, microGibbsLaw J s = 1 := by
  unfold microGibbsLaw
  rw [← Finset.sum_div]
  change microGibbsPartition a J / microGibbsPartition a J = 1
  exact div_self (microGibbsPartition_pos a J).ne'

theorem microGibbsLaw_eq_energy {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    microGibbsLaw J s =
      Real.exp (J * isingEnergy s) / ∑ w : SpinConfig a, Real.exp (J * isingEnergy w) := by
  unfold microGibbsLaw microGibbsPartition microGibbsWeight
  simp_rw [microWeight_exp_eq_ising, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero _)]

def microSiteKernel {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a) (s t : SpinConfig a) : ℝ :=
  siteHeatBath (Real.exp (2*J)) (fun w => if w = t then 1 else 0) s i

def microSiteFiberDenominator {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a) (s : SpinConfig a) : ℝ :=
  microGibbsWeight J (Function.update s i true) +
    microGibbsWeight J (Function.update s i false)

theorem microSiteFiberDenominator_pos {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s : SpinConfig a) : 0 < microSiteFiberDenominator J i s :=
  add_pos (microGibbsWeight_pos J _) (microGibbsWeight_pos J _)

theorem conditionalPlusProbability_eq_microWeight {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s : SpinConfig a) :
    conditionalPlusProbability J s i =
      microGibbsWeight J (Function.update s i true) / microSiteFiberDenominator J i s := by
  exact site_plusProbability_eq_conditional (Real.exp_pos _) s i

theorem conditionalMinusProbability_eq_microWeight {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s : SpinConfig a) :
    1 - conditionalPlusProbability J s i =
      microGibbsWeight J (Function.update s i false) / microSiteFiberDenominator J i s := by
  rw [conditionalPlusProbability_eq_microWeight]
  have hDen := (microSiteFiberDenominator_pos J i s).ne'
  field_simp
  simp [microSiteFiberDenominator]

private theorem same_update_of_agree_off_site {a : ℕ} {i : Fin a ⊕ Fin a}
    {s t : SpinConfig a} (h : ∀ j, j ≠ i → s j = t j) (b : Bool) :
    Function.update s i b = Function.update t i b := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj, h j hj]

/-- Exact normalized Gibbs probability in the site fiber, and zero outside it. -/
theorem microSiteKernel_eq_conditional {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s t : SpinConfig a) :
    letI := Classical.propDecidable
    microSiteKernel J i s t =
      if ∀ j, j ≠ i → s j = t j then
        microGibbsWeight J t / microSiteFiberDenominator J i s else 0 := by
  classical
  unfold microSiteKernel
  rw [siteHeatBath_eq_binary_sum, Fintype.sum_bool]
  simp only [bernoulliMass, ite_true, Bool.false_eq_true, ite_false]
  by_cases h : ∀ j, j ≠ i → s j = t j
  · rw [ite_eq_left h]
    have hUp : Function.update s i (t i) = t := by
      rw [same_update_of_agree_off_site h]
      exact Function.update_eq_self i t
    cases hSpin : t i
    · have hTrue : Function.update s i true ≠ t := by
        intro hEq
        have hAt := congrFun hEq i
        simp [hSpin] at hAt
      rw [hSpin] at hUp
      simp [hTrue, hUp, conditionalMinusProbability_eq_microWeight]
    · have hFalse : Function.update s i false ≠ t := by
        intro hEq
        have hAt := congrFun hEq i
        simp [hSpin] at hAt
      rw [hSpin] at hUp
      simp [hFalse, hUp, conditionalPlusProbability_eq_microWeight]
  · have hNe (b : Bool) : Function.update s i b ≠ t := by
      intro hEq
      apply h
      intro j hj
      simpa only [Function.update_of_ne hj] using congrFun hEq j
    simp only [ite_eq_right h, ite_eq_right (hNe true), ite_eq_right (hNe false), mul_zero, zero_add]

theorem microSiteKernel_detailedBalance {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s t : SpinConfig a) :
    microGibbsWeight J s * microSiteKernel J i s t =
      microGibbsWeight J t * microSiteKernel J i t s := by
  classical
  rw [microSiteKernel_eq_conditional, microSiteKernel_eq_conditional]
  by_cases h : ∀ j, j ≠ i → s j = t j
  · have hSymm (j) (hj : j ≠ i) : t j = s j := (h j hj).symm
    have hDen : microSiteFiberDenominator J i s = microSiteFiberDenominator J i t := by
      unfold microSiteFiberDenominator
      rw [same_update_of_agree_off_site h true, same_update_of_agree_off_site h false]
    rw [ite_eq_left h, ite_eq_left hSymm, hDen]
    ring
  · have hSymm : ¬ ∀ j, j ≠ i → t j = s j := fun hs => h (fun j hj => (hs j hj).symm)
    rw [ite_eq_right h, ite_eq_right hSymm, mul_zero, mul_zero]

theorem randomMicroKernel_detailedBalance_weight {a : ℕ} (J : ℝ) (s t : SpinConfig a) :
    microGibbsWeight J s * randomMicroKernel J s t =
      microGibbsWeight J t * randomMicroKernel J t s := by
  change microGibbsWeight J s * ((∑ i, microSiteKernel J i s t) / (2*a)) =
    microGibbsWeight J t * ((∑ i, microSiteKernel J i t s) / (2*a))
  simp_rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => microSiteKernel_detailedBalance J i s t

theorem randomMicroKernel_detailedBalance_gibbs {a : ℕ} (J : ℝ) (s t : SpinConfig a) :
    microGibbsLaw J s * randomMicroKernel J s t =
      microGibbsLaw J t * randomMicroKernel J t s := by
  unfold microGibbsLaw
  calc
    _ = microGibbsWeight J s * randomMicroKernel J s t / microGibbsPartition a J := by ring
    _ = microGibbsWeight J t * randomMicroKernel J t s / microGibbsPartition a J := by
      rw [randomMicroKernel_detailedBalance_weight]
    _ = _ := by ring

theorem randomMicroKernel_nonneg {a : ℕ} (J : ℝ) (s t : SpinConfig a) :
    0 ≤ randomMicroKernel J s t := by
  unfold randomMicroKernel
  rw [← sharedRandomPairKernel_left J s s t]
  exact Finset.sum_nonneg fun v _ => sharedRandomPairKernel_nonneg J s s t v

theorem randomMicroKernel_row_sum {a : ℕ} (ha : 0 < a) (J : ℝ) (s : SpinConfig a) :
    ∑ u, randomMicroKernel J s u = 1 := by
  have hRow := randomMicroKernel_test J s (fun _ => 1)
  simp only [mul_one] at hRow
  rw [hRow]
  have hSite (i : Fin a ⊕ Fin a) :
      siteHeatBath (Real.exp (2*J)) (fun _ => 1) s i = 1 := by
    rw [siteHeatBath_eq_binary_sum, Fintype.sum_bool]
    simp [bernoulliMass]
  unfold randomHeatBath
  simp_rw [hSite]
  have hDen : (2 : ℝ) * (a : ℝ) ≠ 0 := by positivity
  simpa [Fintype.card_sum, two_mul] using div_self hDen

theorem randomMicroKernel_preserves_microGibbs {a : ℕ} (ha : 0 < a) (J : ℝ) :
    finiteLawStep (randomMicroKernel J) (@microGibbsLaw a J) = microGibbsLaw J := by
  funext t
  unfold finiteLawStep
  simp_rw [randomMicroKernel_detailedBalance_gibbs J _ t]
  rw [← Finset.mul_sum, randomMicroKernel_row_sum ha J, mul_one]

theorem randomMicroKernel_evolution_microGibbs {a : ℕ} (ha : 0 < a) (J : ℝ) (n : ℕ) :
    finiteLawEvolution (randomMicroKernel J) (@microGibbsLaw a J) n = microGibbsLaw J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteLawEvolution, ih, randomMicroKernel_preserves_microGibbs ha J]

theorem randomMicro_tv_to_microGibbs_le_twice_count_survival
    {a : ℕ} (ha : 0 < a) {J : ℝ} (hJ : 0 ≤ J) (s : SpinConfig a) (n : ℕ) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) (fun w => if w = s then 1 else 0) n)
      (microGibbsLaw J) ≤
      2 * killedSurvival (finiteCountTransition (Real.exp (2*J)))
        (topCountState a) n (bottomCountState a) := by
  let δ (w : SpinConfig a) : ℝ := if w = s then 1 else 0
  have hδ (w : SpinConfig a) : 0 ≤ δ w := by unfold δ; split <;> norm_num
  have hδMass : ∑ w, δ w = 1 := by simp [δ]
  have hTV := randomMicro_tv_le_twice_count_killedSurvival ha hJ
    δ (microGibbsLaw J) hδ (microGibbsLaw_nonneg J) hδMass (microGibbsLaw_mass a J) n
  rwa [randomMicroKernel_evolution_microGibbs ha J n] at hTV

end

#print axioms microGibbsLaw_mass
#print axioms microGibbsLaw_eq_energy
#print axioms microSiteKernel_eq_conditional
#print axioms randomMicroKernel_detailedBalance_gibbs
#print axioms randomMicroKernel_nonneg
#print axioms randomMicroKernel_row_sum
#print axioms randomMicroKernel_preserves_microGibbs
#print axioms randomMicroKernel_evolution_microGibbs
#print axioms randomMicro_tv_to_microGibbs_le_twice_count_survival

end ATUF.PC652

end Portable_ATUF_PC652MicroStationary

/- Source ATUF_PC652CountCommuteBound.lean -/
section Portable_ATUF_PC652CountCommuteBound

namespace ATUF.PC652

open scoped Matrix BigOperators

/-- A resistance bound for the physical count chain controls the sum
of its two first-passage costs. -/
theorem countHittingCost_commute_le {a : ℕ} (ha : 0 < a)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) (u v : CountState a)
    (hResistance : ∀ f : CountState a → ℝ,
      (f u - f v) ^ 2 ≤ R * poissonEnergy (randomCountStationary q) (finiteCountTransition q) f) :
    hittingSurvivalCost (finiteCountTransition q) v u +
      hittingSurvivalCost (finiteCountTransition q) u v ≤ R := by
  let P : Matrix (CountState a) (CountState a) ℝ := finiteCountTransition q
  let π : CountState a → ℝ := randomCountStationary q
  have hStat : π ᵥ* P = π := by
    funext d
    exact randomCountStationary_invariant hq d
  have hSummable (target x : CountState a) : Summable (fun n => killedSurvival P target n x) :=
    killedSurvival_summable_of_reachable P (finiteCountTransition_nonneg ha hq)
      (finiteCountTransition_row_sum q) target (fun start => finiteCountTransition_reachable hq start target) x
  exact poisson_commute_le_of_resistance hStat (randomCountStationary_total hq)
    (randomCountStationary_pos hq u) (randomCountStationary_pos hq v)
    (hittingSurvivalCost_target P u) (hittingSurvivalCost_target P v)
    (fun _ hx => hittingSurvivalCost_poisson P (hSummable u) hx)
    (fun _ hx => hittingSurvivalCost_poisson P (hSummable v) hx) hR (hResistance _)

/-- At the deadline from a resistance bound and spin-flip equality,
every two normalized initial laws are within a quarter in total variation. -/
theorem randomMicro_tv_le_quarter_of_count_resistance {a : ℕ} (ha : 0 < a)
    {J R : ℝ} (hJ : 0 ≤ J) (hR : 0 ≤ R) (t : ℕ) (hDeadline : 4 * R ≤ (t : ℝ) + 1)
    (hResistance : ∀ f : CountState a → ℝ,
      (f (bottomCountState a) - f (topCountState a)) ^ 2 ≤ R *
        poissonEnergy (randomCountStationary (Real.exp (2 * J)))
          (finiteCountTransition (Real.exp (2 * J))) f)
    (p q : SpinConfig a → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpTotal : ∑ x, p x = 1) (hqTotal : ∑ x, q x = 1) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) p t)
      (finiteLawEvolution (randomMicroKernel J) q t) ≤ 1 / 4 := by
  have hCommute := countHittingCost_commute_le ha (Real.exp_pos (2 * J)) hR
    (bottomCountState a) (topCountState a) hResistance
  have hFlip : hittingSurvivalCost (finiteCountTransition (Real.exp (2 * J)))
      (bottomCountState a) (topCountState a) =
      hittingSurvivalCost (finiteCountTransition (Real.exp (2 * J)))
        (topCountState a) (bottomCountState a) := by
    change hittingSurvivalCost (finiteCountTransition (Real.exp (2 * J)))
      (0, 0) (Fin.last a, Fin.last a) = _
    exact (countGround_hittingSurvivalCost_eq (a := a) (Real.exp_pos (2 * J))).symm
  rw [hFlip] at hCommute
  apply (randomMicro_tv_le_count_hittingCost ha hJ p q hp hq hpTotal hqTotal t).trans
  apply (div_le_iff₀ (by positivity : 0 < (t : ℝ) + 1)).2
  linarith


/-- The same deadline bounds worst-start TV from the genuine stationary
Gibbs distribution of the single-site heat bath. -/
theorem randomMicro_tv_to_gibbs_le_quarter_of_count_resistance {a : ℕ} (ha : 0 < a)
    {J R : ℝ} (hJ : 0 ≤ J) (hR : 0 ≤ R) (t : ℕ) (hDeadline : 4 * R ≤ (t : ℝ) + 1)
    (hResistance : ∀ f : CountState a → ℝ,
      (f (bottomCountState a) - f (topCountState a)) ^ 2 ≤ R *
        poissonEnergy (randomCountStationary (Real.exp (2 * J)))
          (finiteCountTransition (Real.exp (2 * J))) f)
    (s : SpinConfig a) :
    finiteTotalVariation
      (finiteLawEvolution (randomMicroKernel J) (fun w => if w = s then 1 else 0) t)
      (microGibbsLaw J) ≤ 1 / 4 := by
  let δ (w : SpinConfig a) : ℝ := if w = s then 1 else 0
  have hδ (w : SpinConfig a) : 0 ≤ δ w := by unfold δ; split <;> norm_num
  have hδMass : ∑ w, δ w = 1 := by simp [δ]
  have hTV := randomMicro_tv_le_quarter_of_count_resistance ha hJ hR t hDeadline hResistance
    δ (microGibbsLaw J) hδ (microGibbsLaw_nonneg J) hδMass (microGibbsLaw_mass a J)
  rwa [randomMicroKernel_evolution_microGibbs ha J t] at hTV

#print axioms countHittingCost_commute_le
#print axioms randomMicro_tv_le_quarter_of_count_resistance
#print axioms randomMicro_tv_to_gibbs_le_quarter_of_count_resistance

end ATUF.PC652

end Portable_ATUF_PC652CountCommuteBound

/- Source ATUF_PC652CountHalfMass.lean -/
section Portable_ATUF_PC652CountHalfMass

/-! Spin-flip symmetry and the exact half mass of the odd count cut. -/
namespace ATUF.PC652

open scoped BigOperators

theorem countStationary_rev_eq {a : ℕ} (J : ℝ) (i : Fin (a + 1)) :
    countStationary J i.rev = countStationary J i := by
  have hi : i.val ≤ a := Nat.le_of_lt_succ i.isLt
  have hRev : i.rev.val = a - i.val := by
    rw [Fin.val_rev]
    omega
  have hChoose : countChoose i.rev = countChoose i := by
    unfold countChoose
    rw [hRev, Nat.choose_symm hi]
  have hMag : countMagnetization i.rev = -countMagnetization i := by
    unfold countMagnetization
    rw [hRev, Nat.cast_sub hi]
    ring
  simp only [countStationary, countRowMass_eq_power, hChoose, hMag, mul_neg, neg_neg]
  rw [add_comm (Real.exp (-(J * countMagnetization i)))]

/-- For an odd part size, count reversal pairs the lower half with its
complement, preserving each normalized stationary weight. -/
theorem countStationary_odd_lower_half_mass (m : ℕ) (J : ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin ((2 * m + 1) + 1))).filter (fun i => i.val ≤ m),
      countStationary J i) = 1 / 2 := by
  let H := (Finset.univ : Finset (Fin ((2 * m + 1) + 1))).filter (fun i => i.val ≤ m)
  let C := Finset.univ \ H
  have hRev (i : Fin ((2 * m + 1) + 1)) : i.rev ∈ C ↔ i ∈ H := by
    simp only [C, H, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
    have hi := i.isLt
    omega
  have hPair : (∑ i ∈ H, countStationary J i) = ∑ i ∈ C, countStationary J i := by
    refine Finset.sum_bij (fun i _ => i.rev) (fun i hi => (hRev i).2 hi)
      (fun _ _ _ _ h => Fin.rev_injective h) ?_ (fun i _ => (countStationary_rev_eq J i).symm)
    intro i hi
    refine ⟨i.rev, (hRev i.rev).1 (by simpa only [Fin.rev_rev] using hi), Fin.rev_rev i⟩
  have hSplit : (∑ i ∈ C, countStationary J i) + (∑ i ∈ H, countStationary J i) = 1 :=
    (Finset.sum_sdiff (Finset.subset_univ H)).trans (countStationary_sum (2 * m + 1) J)
  change (∑ i ∈ H, countStationary J i) = 1 / 2
  linarith only [hPair, hSplit]

#print axioms countStationary_rev_eq
#print axioms countStationary_odd_lower_half_mass

end ATUF.PC652

end Portable_ATUF_PC652CountHalfMass

/- Source ATUF_PC652GibbsCutBound.lean -/
section Portable_ATUF_PC652GibbsCutBound

namespace ATUF.PC652

open scoped BigOperators

theorem countChoose_sum (a : ℕ) : (∑ i : Fin (a + 1), countChoose i) = (2 : ℝ) ^ a := by
  have h : (∑ i : Fin (a + 1), a.choose i.val) = 2 ^ a := by
    rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
  unfold countChoose
  exact_mod_cast h

/-- The normalized flow across the negative-to-positive count cut is bounded
by its central edge plus the uniformly smaller contributions of other edges. -/
theorem gibbs_odd_lower_half_flow_le (m : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    let a := 2 * m + 1
    let H := Finset.univ.filter (fun i : Fin (a + 1) => i.val ≤ m)
    let i₀ : Fin (a + 1) := ⟨m, by omega⟩
    let j₀ : Fin (a + 1) := ⟨m + 1, by omega⟩
    stationaryCutFlow (Matrix.of (bulkCountConditional J)) (countStationary J) H ≤
      countJointWeight J i₀ j₀ / countPartition (a := a) J +
        4 ^ a * Real.exp (-3 * J) / countPartition (a := a) J := by
  classical
  intro a H i₀ j₀
  let Z := countPartition (a := a) J
  let w := fun i j : Fin (a + 1) => countJointWeight J i j / Z
  let b := fun i j : Fin (a + 1) => countChoose i * countChoose j * Real.exp (-3 * J) / Z
  have hZ : 0 < Z := countPartition_pos a J
  have hb (i j : Fin (a + 1)) : 0 ≤ b i j :=
    div_nonneg (mul_nonneg (mul_nonneg (countChoose_pos i).le (countChoose_pos j).le)
      (Real.exp_pos _).le) hZ.le
  have hi₀ : i₀ ∈ H := by simp [H, i₀]
  have hj₀ : j₀ ∈ Finset.univ \ H := by simp [H, j₀]
  have hBound (i j : Fin (a + 1)) (hi : i ∈ H) (hj : j ∈ Finset.univ \ H) :
      w i j ≤ (if i = i₀ ∧ j = j₀ then w i₀ j₀ else 0) + b i j := by
    by_cases h : i = i₀ ∧ j = j₀
    · rcases h with ⟨rfl, rfl⟩
      simp [hb]
    · have hin : i.val ≤ m := by simpa [H] using hi
      have hjn : m + 1 ≤ j.val := by
        have : ¬j.val ≤ m := by simpa [H] using hj
        omega
      have hne : ¬(i.val = m ∧ j.val = m + 1) := by
        intro heq
        exact h ⟨Fin.ext heq.1, Fin.ext heq.2⟩
      have hEnergyInt := (oddCountEnergy_cross_quadrants m i.val j.val hin hjn).2.2 hne
      have hEnergy : countMagnetization i * countMagnetization j ≤ -3 := by
        unfold oddCountEnergy oddCountDeviation at hEnergyInt
        unfold countMagnetization
        dsimp [a]
        push_cast
        exact_mod_cast hEnergyInt
      have hExp : Real.exp (J * countMagnetization i * countMagnetization j) ≤
          Real.exp (-3 * J) := by
        apply Real.exp_le_exp.mpr
        rw [mul_assoc, mul_comm (-3 : ℝ) J]
        exact mul_le_mul_of_nonneg_left hEnergy hJ
      rw [ite_eq_right h, zero_add]
      dsimp [w, b, countJointWeight, countOppWeight]
      apply div_le_div_of_nonneg_right _ hZ.le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hExp
        (mul_nonneg (countChoose_pos i).le (countChoose_pos j).le)
  have hCut : stationaryCutFlow (Matrix.of (bulkCountConditional J)) (countStationary J) H =
      ∑ i ∈ H, ∑ j ∈ Finset.univ \ H, w i j := by
    simp only [stationaryCutFlow, Matrix.of_apply, countConditional_conductance, w, Z]
  have hSmall : (∑ i ∈ H, ∑ j ∈ Finset.univ \ H, b i j) ≤
      ∑ i, ∑ j, b i j := by
    calc
      _ ≤ ∑ i ∈ H, ∑ j, b i j := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ => hb i j
      _ ≤ _ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => hb i j
  have hInner (i : Fin (a + 1)) :
      (∑ j, b i j) = countChoose i * (2 ^ a * Real.exp (-3 * J) / Z) := by
    simp only [b, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, countChoose_sum]
    ring
  have hTotal : (∑ i, ∑ j, b i j) = 4 ^ a * Real.exp (-3 * J) / Z := by
    simp_rw [hInner]
    rw [← Finset.sum_mul, countChoose_sum, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [hCut]
  apply le_trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hBound i j hi hj)
  simp only [Finset.sum_add_distrib]
  have hCentral :
      (∑ i ∈ H, ∑ j ∈ Finset.univ \ H, if i = i₀ ∧ j = j₀ then w i₀ j₀ else 0) = w i₀ j₀ := by
    simp_rw [ite_and]
    simp [Finset.sum_ite_eq', hi₀, hj₀]
  rw [hCentral]
  exact add_le_add_right (hSmall.trans_eq hTotal) _

theorem gibbs_odd_lower_half_flow_le_five_quarters (m : ℕ) {J : ℝ} (hJ : 0 ≤ J)
    (hStrength : 4 * (4 : ℝ) ^ (2 * m + 1) ≤ Real.exp (2 * J)) :
    let a := 2 * m + 1
    let H := Finset.univ.filter (fun i : Fin (a + 1) => i.val ≤ m)
    let i₀ : Fin (a + 1) := ⟨m, by omega⟩
    let j₀ : Fin (a + 1) := ⟨m + 1, by omega⟩
    stationaryCutFlow (Matrix.of (bulkCountConditional J)) (countStationary J) H ≤
      5 / 4 * (countJointWeight J i₀ j₀ / countPartition (a := a) J) := by
  intro a H i₀ j₀
  let Z := countPartition (a := a) J
  let q := Real.exp (2 * J)
  have hq : 0 < q := Real.exp_pos _
  have hZ : 0 < Z := countPartition_pos a J
  have hChoose (i : Fin (a + 1)) : (1 : ℝ) ≤ countChoose i := by
    unfold countChoose
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
  have hi : countMagnetization i₀ = -1 := by
    simp only [countMagnetization, i₀, a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hj : countMagnetization j₀ = 1 := by
    simp only [countMagnetization, j₀, a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hProd : (1 : ℝ) ≤ countChoose i₀ * countChoose j₀ := by
    simpa only [one_mul] using mul_le_mul (hChoose i₀) (hChoose j₀) zero_le_one
      (countChoose_pos i₀).le
  have hCentral : countJointWeight J i₀ j₀ =
      countChoose i₀ * countChoose j₀ * Real.exp (-J) := by
    simp only [countJointWeight, countOppWeight, hi, hj, mul_one, mul_neg, ← mul_assoc]
  have hTail : 4 ^ a * Real.exp (-3 * J) / Z ≤
      (countJointWeight J i₀ j₀ / Z) / 4 := by
    have hExp : Real.exp (-3 * J) = Real.exp (-J) / q := by
      dsimp [q]
      rw [← Real.exp_sub]
      congr 1
      ring
    have hRatio : (4 : ℝ) ^ a / q ≤ 1 / 4 :=
      (div_le_iff₀ hq).2 (by dsimp [q, a]; linarith)
    rw [hExp, hCentral, div_right_comm (countChoose i₀ * countChoose j₀ * Real.exp (-J)) Z 4]
    apply div_le_div_of_nonneg_right _ hZ.le
    calc
      4 ^ a * (Real.exp (-J) / q) = (4 ^ a / q) * Real.exp (-J) := by ring
      _ ≤ (1 / 4) * Real.exp (-J) := mul_le_mul_of_nonneg_right hRatio (Real.exp_pos _).le
      _ ≤ (countChoose i₀ * countChoose j₀ * Real.exp (-J)) / 4 := by
        linarith [mul_le_mul_of_nonneg_right hProd (Real.exp_pos (-J)).le]
  have hRaw := gibbs_odd_lower_half_flow_le m hJ
  dsimp only at hRaw
  exact hRaw.trans (by linarith)

#print axioms countChoose_sum
#print axioms gibbs_odd_lower_half_flow_le_five_quarters
#print axioms gibbs_odd_lower_half_flow_le

end ATUF.PC652

end Portable_ATUF_PC652GibbsCutBound

/- Source ATUF_PC652GibbsSweepTimeLower.lean -/
section Portable_ATUF_PC652GibbsSweepTimeLower

open scoped BigOperators Matrix

namespace ATUF.PC652

/-- The physical Gibbs law is normalized on pairs of block labelings.
The time-zero row is a point mass regardless of the sweep kernel. -/
theorem exists_bipartite_initial_totalVariation_ge_half (a : ℕ) (ha : 0 < a) (J : ℝ)
    (S : Matrix ((Fin a → Bool) × (Fin a → Bool)) ((Fin a → Bool) × (Fin a → Bool)) ℝ) :
    ∃ x, (1 / 2 : ℝ) ≤ finiteTotalVariation ((S ^ 0) x)
      (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) := by
  classical
  let π : (Fin a → Bool) × (Fin a → Bool) → ℝ :=
    fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hZ : 0 < bipartitePartition a J := by
    rw [bipartitePartition_eq_countPartition]
    exact countPartition_pos a J
  have hπpos (y : (Fin a → Bool) × (Fin a → Bool)) : 0 ≤ π y := by
    dsimp [π]
    rw [bipartiteWeight_eq_magnetization]
    exact div_nonneg (Real.exp_pos _).le hZ.le
  have hπmass : ∑ y, π y = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [π, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  obtain ⟨x, hx⟩ := exists_pointMass_totalVariation_ge_half π hπpos hπmass
  refine ⟨x, ?_⟩
  have hzero : (S ^ 0) x = fun y => if y = x then 1 else 0 := by
    funext y
    simp [Matrix.one_apply, eq_comm]
  rw [hzero]
  exact hx

/-- For an odd part size and the stated coupling, every time at which all
physical starts mix to threshold 1/4 is positive and at least 1/(20 cS). -/
theorem gibbs_twoBlockSweep_mixing_time_ge (m : ℕ) {J : ℝ} (hJ : 0 ≤ J)
    (hStrength : 4 * (4 : ℝ) ^ (2 * m + 1) ≤ Real.exp (2 * J)) (t : ℕ) :
    let a := 2 * m + 1
    let i₀ : Fin (a + 1) := ⟨m, by omega⟩
    let j₀ : Fin (a + 1) := ⟨m + 1, by omega⟩
    let cS := countJointWeight J i₀ j₀ / countPartition (a := a) J
    (∀ x, finiteTotalVariation
      (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ t) x)
      (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) ≤ 1 / 4) →
    0 < t ∧ 1 / (20 * cS) ≤ (t : ℝ) := by
  intro a i₀ j₀ cS hMixed
  let H := Finset.univ.filter (fun i : Fin (a + 1) => i.val ≤ m)
  have ha : 0 < a := by dsimp [a]; omega
  have ht : 0 < t := Nat.pos_of_ne_zero fun hzero => by
    subst t
    obtain ⟨x, hx⟩ := exists_bipartite_initial_totalVariation_ge_half a ha J
      (firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J))
    linarith only [hx, hMixed x]
  have hHalf : finiteEventMass (countStationary J) H = 1 / 2 :=
    countStationary_odd_lower_half_mass m J
  have hSlow := gibbs_twoBlockSweep_time_ge_of_half_cut a J H hHalf ht hMixed
  have hCut :
      stationaryCutFlow (Matrix.of (bulkCountConditional J)) (countStationary J) H ≤ 5 / 4 * cS :=
    gibbs_odd_lower_half_flow_le_five_quarters m hJ hStrength
  have hcS : 0 < cS := by
    change 0 < countJointWeight J i₀ j₀ / countPartition (a := a) J
    rw [← countConditional_conductance]
    exact mul_pos (countStationary_pos J i₀) (bulkCountConditional_pos J i₀ j₀)
  have hScaled := hSlow.trans (mul_le_mul_of_nonneg_left hCut (by positivity))
  have hOddSteps : (((2 * t - 1 : ℕ) : ℝ)) ≤ 2 * (t : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * t) 1
  have hComparison :
      2 * ((2 * t - 1 : ℕ) : ℝ) * (5 / 4 * cS) ≤ 2 * (2 * (t : ℝ)) * (5 / 4 * cS) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOddSteps (by norm_num)) (by positivity)
  refine ⟨ht, (div_le_iff₀ (by positivity : 0 < 20 * cS)).2 ?_⟩
  nlinarith only [hScaled.trans hComparison]

/-- The cS of the sweep lower bound is the central flow in the odds normalization. -/
theorem gibbs_middle_flow_eq_centralSystematicCountFlow (m : ℕ) (J : ℝ) :
    let a := 2 * m + 1
    let i₀ : Fin (a + 1) := ⟨m, by omega⟩
    let j₀ : Fin (a + 1) := ⟨m + 1, by omega⟩
    countJointWeight J i₀ j₀ / countPartition (a := a) J =
      centralSystematicCountFlow (Real.exp (2 * J))
        (rationalCountPartition (Real.exp (2 * J)) a) m := by
  intro a i₀ j₀
  rw [← countConditional_conductance]
  symm
  exact normalizedRandomCountWeight_eq_systematic_countFlow J i₀ j₀

#print axioms exists_bipartite_initial_totalVariation_ge_half
#print axioms gibbs_twoBlockSweep_mixing_time_ge
#print axioms gibbs_middle_flow_eq_centralSystematicCountFlow

end ATUF.PC652

end Portable_ATUF_PC652GibbsSweepTimeLower

/- Source ATUF_PC652FiniteDeadlines.lean -/
section Portable_ATUF_PC652FiniteDeadlines

namespace ATUF.PC652

/-- At a positive edge flow of at most one, ceiling the random deadline
costs at most one additional inverse conductance. -/
theorem exists_randomDeadline {c : ℝ} (hc : 0 < c) (hcOne : c ≤ 1) :
    ∃ t : ℕ, 0 < t ∧ 4 * (2 / c) ≤ (t : ℝ) + 1 ∧ (t : ℝ) ≤ 9 / c := by
  have hEight : 0 < 8 / c := by positivity
  have hOne : 1 ≤ 1 / c := (one_le_div hc).2 hcOne
  refine ⟨Nat.ceil (8 / c), Nat.ceil_pos.mpr hEight, ?_, ?_⟩
  · rw [show 4 * (2 / c) = 8 / c by ring]
    linarith only [Nat.le_ceil (8 / c)]
  · have hCeil := Nat.ceil_lt_add_one hEight.le
    rw [show (9 : ℝ) / c = 8 / c + 1 / c by ring]
    linarith only [hCeil, hOne]

/-- A finite coupling simultaneously enforces the stationary cut and
grounding resistance bounds at any selected odd size. -/
theorem exists_finiteOddCoupling (C : ℝ) :
    ∃ (m : ℕ) (J : ℝ), 0 < m ∧ 0 < J ∧
      4 * (4 : ℝ) ^ (2 * m + 1) ≤ Real.exp (2 * J) ∧
      4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4 ^ (2 * m + 1) ≤ Real.exp (2 * J) ∧
      C < (((2 * m + 1 : ℕ) : ℝ) + 1) / 720 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (360 * C) 1)
  have hM : (1 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hSize : 360 * C < (m : ℝ) := (le_max_left _ _).trans_lt hm
  let a := 2 * m + 1
  let Q : ℝ := 1 + 4 * 4 ^ a + 4 * (a : ℝ) ^ 2 * 4 ^ a
  have hQ : 1 < Q := by
    dsimp [Q]
    have h1 : 0 < (4 : ℝ) * 4 ^ a := by positivity
    have h2 : 0 ≤ (4 : ℝ) * (a : ℝ) ^ 2 * 4 ^ a := by positivity
    linarith
  have hQPos : 0 < Q := zero_lt_one.trans hQ
  let J := Real.log Q / 2
  have hExp : Real.exp (2 * J) = Q := by
    rw [show 2 * J = Real.log Q by dsimp [J]; ring, Real.exp_log hQPos]
  refine ⟨m, J, Nat.cast_pos.mp (zero_lt_one.trans hM), ?_, ?_, ?_, ?_⟩
  · exact div_pos (Real.log_pos hQ) (by norm_num)
  · rw [hExp]
    dsimp [Q, a]
    have h : 0 ≤ 4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * 4 ^ (2 * m + 1) := by positivity
    linarith
  · rw [hExp]
    dsimp [Q, a]
    have h : 0 ≤ 4 * (4 : ℝ) ^ (2 * m + 1) := by positivity
    linarith
  · push_cast
    linarith only [hSize]

#print axioms exists_randomDeadline
#print axioms exists_finiteOddCoupling

end ATUF.PC652

end Portable_ATUF_PC652FiniteDeadlines

/- Source ATUF_PC652CommuteWitness.lean -/
section Portable_ATUF_PC652CommuteWitness

namespace ATUF.PC652

/-- The count-chain cut lower bound transfers from odd count times to
the systematic-sweep mixing threshold. -/
theorem sweep_time_lower_of_cut_leakage (cross : ℝ) (hcross : 0 < cross)
    (t : ℕ) (ht : 0 < t) (distance : ℝ)
    (hleakage : 1 / 2 - 2 * ((2 * t - 1 : ℕ) : ℝ) * cross ≤ distance)
    (hmixed : distance ≤ 1 / 4) :
    1 / (16 * cross) ≤ (t : ℝ) := by
  have hsub : 1 ≤ 2 * t := by omega
  rw [Nat.cast_sub hsub] at hleakage
  push_cast at hleakage
  apply (div_le_iff₀ (by positivity : 0 < 16 * cross)).2
  nlinarith

/-- Combine a cut-flow lower bound for the sweep with a commute-time
upper bound for random updates. The constants allow a rounding step in
the random mixing time. -/
theorem commute_cut_update_ratio_ge (a m : ℕ) (ha : 0 < a) (hOdd : a = 2 * m + 1)
    {cross cSweep cRandom sweepTime randomTime : ℝ}
    (hCross : 0 < cross) (hcRandom : 0 < cRandom) (hRandomTime : 0 < randomTime)
    (hCrossBound : cross ≤ (5 / 4) * cSweep)
    (hRandomCond : (m + 1 : ℝ) / (4 * a) * cSweep ≤ cRandom)
    (hSweepTime : 1 / (16 * cross) ≤ sweepTime)
    (hRandomBound : randomTime ≤ 5 / cRandom) :
    ((a : ℝ) + 1) / 400 ≤ 2 * (a : ℝ) * sweepTime / randomTime := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hm : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
  have haN : (a : ℝ) ≠ 0 := ne_of_gt haR
  have hOddR : (a : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hOdd
  have hCondRatio : (m + 1 : ℝ) / (5 * a) ≤ cRandom / cross := by
    apply (le_div_iff₀ hCross).2
    calc
      (m + 1 : ℝ) / (5 * a) * cross
          ≤ (m + 1 : ℝ) / (5 * a) * ((5 / 4) * cSweep) :=
        mul_le_mul_of_nonneg_left hCrossBound (by positivity)
      _ = (m + 1 : ℝ) / (4 * a) * cSweep := by
        field_simp [haN]
      _ ≤ cRandom := hRandomCond
  have hTimeRatio :
      2 * (a : ℝ) / 80 * (cRandom / cross) ≤ 2 * (a : ℝ) * sweepTime / randomTime := by
    apply (le_div_iff₀ hRandomTime).2
    calc
      2 * (a : ℝ) / 80 * (cRandom / cross) * randomTime
          ≤ 2 * (a : ℝ) / 80 * (cRandom / cross) * (5 / cRandom) :=
        mul_le_mul_of_nonneg_left hRandomBound (by positivity)
      _ = 2 * (a : ℝ) * (1 / (16 * cross)) := by
        field_simp [ne_of_gt hCross, ne_of_gt hcRandom]
        ring
      _ ≤ 2 * (a : ℝ) * sweepTime := mul_le_mul_of_nonneg_left hSweepTime (by positivity)
  calc
    ((a : ℝ) + 1) / 400 = 2 * (a : ℝ) / 80 * ((m + 1 : ℝ) / (5 * a)) := by
      field_simp [haN]
      nlinarith [hOddR]
    _ ≤ 2 * (a : ℝ) / 80 * (cRandom / cross) :=
      mul_le_mul_of_nonneg_left hCondRatio (by positivity)
    _ ≤ _ := hTimeRatio

/-- The pairwise coupling uses a larger deadline after the triangle
inequality, while retaining a ratio that grows linearly with part size. -/
theorem pair_commute_cut_update_ratio_ge (a m : ℕ) (ha : 0 < a) (hOdd : a = 2 * m + 1)
    {cross cSweep cRandom sweepTime randomTime : ℝ}
    (hCross : 0 < cross) (hcRandom : 0 < cRandom) (hRandomTime : 0 < randomTime)
    (hCrossBound : cross ≤ (5 / 4) * cSweep)
    (hRandomCond : (m + 1 : ℝ) / (4 * a) * cSweep ≤ cRandom)
    (hSweepTime : 1 / (16 * cross) ≤ sweepTime)
    (hRandomBound : randomTime ≤ 9 / cRandom) :
    ((a : ℝ) + 1) / 720 ≤ 2 * (a : ℝ) * sweepTime / randomTime := by
  have hScaled : (5 / 9 : ℝ) * randomTime ≤ 5 / cRandom := by
    calc
      (5 / 9 : ℝ) * randomTime ≤ (5 / 9 : ℝ) * (9 / cRandom) :=
        mul_le_mul_of_nonneg_left hRandomBound (by norm_num)
      _ = _ := by ring
  have hRatio := commute_cut_update_ratio_ge a m ha hOdd hCross hcRandom
    (show 0 < (5 / 9 : ℝ) * randomTime by positivity)
    hCrossBound hRandomCond hSweepTime hScaled
  calc
    ((a : ℝ) + 1) / 720 = (5 / 9 : ℝ) * (((a : ℝ) + 1) / 400) := by ring
    _ ≤ (5 / 9 : ℝ) * (2 * (a : ℝ) * sweepTime / ((5 / 9 : ℝ) * randomTime)) :=
      mul_le_mul_of_nonneg_left hRatio (by norm_num)
    _ = _ := by
      field_simp

#print axioms sweep_time_lower_of_cut_leakage
#print axioms commute_cut_update_ratio_ge
#print axioms pair_commute_cut_update_ratio_ge

end ATUF.PC652

end Portable_ATUF_PC652CommuteWitness

/- Source ATUF_PC652FiniteMixingSeparation.lean -/
section Portable_ATUF_PC652FiniteMixingSeparation

namespace ATUF.PC652

open scoped Matrix BigOperators

/-- Worst-start total variation at the quarter cutoff for the physical
single-site heat bath. -/
def randomSiteMixed (a : ℕ) (J : ℝ) (t : ℕ) : Prop :=
  ∀ s : SpinConfig a, finiteTotalVariation
    (finiteLawEvolution (randomMicroKernel J) (fun w => if w = s then 1 else 0) t)
    (microGibbsLaw J) ≤ 1 / 4

/-- Worst-start total variation at the quarter cutoff for sweeps that
resample the first and then the second block. -/
def systematicSweepMixed (a : ℕ) (J : ℝ) (t : ℕ) : Prop :=
  ∀ x, finiteTotalVariation
    (((firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
      secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)) ^ t) x)
    (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) ≤ 1 / 4

/-- A finite positive-coupling complete bipartite Ising heat bath refutes
every proposed uniform normalized comparison of sweep and random
worst-start TV mixing times. -/
theorem finite_bipartite_mixing_separation (C : ℝ) :
    ∃ (m : ℕ) (J : ℝ) (tRandom : ℕ),
      0 < m ∧ 0 < J ∧ 0 < tRandom ∧ randomSiteMixed (oddPartSize m) J tRandom ∧
        ∀ tSweep : ℕ, systematicSweepMixed (oddPartSize m) J tSweep →
          C < 2 * (oddPartSize m : ℝ) * tSweep / tRandom := by
  obtain ⟨m, J, hm, hJpos, hCut, hGround, hSize⟩ := exists_finiteOddCoupling C
  have hJ := hJpos.le
  let a := oddPartSize m
  let q := Real.exp (2 * J)
  let Z := rationalCountPartition q a
  let cR := centralRandomCountFlow q Z m
  let cS := centralSystematicCountFlow q Z m
  have ha : 0 < a := by dsimp [a, oddPartSize]; omega
  have hq : 1 ≤ q := (Real.one_le_exp_iff).2 (by linarith)
  have hqP : 0 < q := Real.exp_pos _
  have hZ : 0 < Z := rationalCountPartition_pos hqP a
  have hcR : 0 < cR := centralRandomCountFlow_pos hqP hZ m
  have hcS : 0 < cS := by
    unfold cS centralSystematicCountFlow
    exact div_pos (randomCountWeight_pos hqP (by omega) (by omega)) hZ
  have hRatio : (m + 1 : ℝ) / (4 * a) * cS ≤ cR := by
    exact_mod_cast (centralRandomCountFlow_bounds hq hZ m).1
  obtain ⟨t, ht, hDeadline, htBound⟩ :=
    exists_randomDeadline hcR (centralRandomCountFlow_le_one hqP m)
  have hGrounding : ∀ f : CountState a → ℝ,
      (f (bottomCountState a) - f (topCountState a)) ^ 2 ≤ (2 / cR) *
        poissonEnergy (randomCountStationary q) (finiteCountTransition q) f := by
    intro f
    exact count_grounding_resistance_le hq m hGround f
  refine ⟨m, J, t, hm, hJpos, ht, ?_, ?_⟩
  · intro s
    exact randomMicro_tv_to_gibbs_le_quarter_of_count_resistance ha hJ
      (by positivity : 0 ≤ 2 / cR) t hDeadline hGrounding s
  · intro tS hMixed
    have hSweep := (gibbs_twoBlockSweep_mixing_time_ge m hJ hCut tS hMixed).2
    rw [gibbs_middle_flow_eq_centralSystematicCountFlow m J] at hSweep
    change 1 / (20 * cS) ≤ (tS : ℝ) at hSweep
    have hSweep' : 1 / (16 * ((5 / 4) * cS)) ≤ (tS : ℝ) := by
      rw [show 16 * ((5 / 4) * cS) = 20 * cS by ring]
      exact hSweep
    have hBig := pair_commute_cut_update_ratio_ge a m ha (by rfl)
      (show 0 < (5 / 4) * cS by positivity) hcR (Nat.cast_pos.mpr ht)
      (le_refl ((5 / 4) * cS)) hRatio hSweep' htBound
    exact hSize.trans_le hBig

#print axioms finite_bipartite_mixing_separation

end ATUF.PC652

end Portable_ATUF_PC652FiniteMixingSeparation

/- Source ATUF_PC652MixingTimes.lean -/
section Portable_ATUF_PC652MixingTimes

namespace ATUF.PC652

open scoped Matrix BigOperators

/-- The cutoff sets of both physical chains have least times, and their
normalized ratio exceeds any prescribed real constant at a finite coupling. -/
theorem finite_bipartite_mixing_times_separation (C : ℝ) :
    ∃ (m : ℕ) (J : ℝ) (tRandom tSweep : ℕ),
      0 < m ∧ 0 < J ∧ 0 < tRandom ∧ 0 < tSweep ∧
        IsLeast {t | randomSiteMixed (oddPartSize m) J t} tRandom ∧
        IsLeast {t | systematicSweepMixed (oddPartSize m) J t} tSweep ∧
        C < 2 * (oddPartSize m : ℝ) * tSweep / tRandom := by
  classical
  obtain ⟨m, J, t, hm, hJ, _, htMixed, hRatio⟩ := finite_bipartite_mixing_separation C
  let a := oddPartSize m
  have ha : 0 < a := by dsimp [a, oddPartSize]; omega
  have hRandom : ∃ n, randomSiteMixed a J n := ⟨t, htMixed⟩
  have hSweep : ∃ n, systematicSweepMixed a J n := by
    obtain ⟨n, _, hn⟩ := gibbs_twoBlockSweep_exists_mixed a J
    exact ⟨n, hn⟩
  let tRandom := Nat.find hRandom
  let tSweep := Nat.find hSweep
  have hr : randomSiteMixed a J tRandom := Nat.find_spec hRandom
  have hs : systematicSweepMixed a J tSweep := Nat.find_spec hSweep
  have hrPos : 0 < tRandom := by
    apply Nat.pos_of_ne_zero
    intro hZero
    let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    obtain ⟨s, hStart⟩ := exists_pointMass_totalVariation_ge_half (microGibbsLaw (a := a) J)
      (microGibbsLaw_nonneg J) (microGibbsLaw_mass a J)
    rw [hZero] at hr
    have hMixed := hr s
    rw [finiteLawEvolution] at hMixed
    linarith only [hStart, hMixed]
  have hsPos : 0 < tSweep := by
    apply Nat.pos_of_ne_zero
    intro hZero
    obtain ⟨s, hStart⟩ := exists_bipartite_initial_totalVariation_ge_half a ha J
      (firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
        secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J))
    rw [hZero] at hs
    linarith only [hStart, hs s]
  refine ⟨m, J, tRandom, tSweep, hm, hJ, hrPos, hsPos, ⟨hr, ?_⟩, ⟨hs, ?_⟩, ?_⟩
  · exact fun _ hn => Nat.find_min' hRandom hn
  · exact fun _ hn => Nat.find_min' hSweep hn
  have hTime : (tRandom : ℝ) ≤ t := by exact_mod_cast Nat.find_min' hRandom htMixed
  exact (hRatio tSweep hs).trans_le
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hrPos) hTime)

#print axioms finite_bipartite_mixing_times_separation

end ATUF.PC652

end Portable_ATUF_PC652MixingTimes

end Combined_PortablePC652

section Combined_ATUF_PC652CoordinateScan


/-! Distinct-site scans within a block resample the block independently,
conditional on the unchanged opposite block. -/

namespace ATUF.PC652

open scoped BigOperators Matrix

noncomputable section

variable {I J S T : Type*}

private def agreesOff [DecidableEq I] (sites : Finset I)
    (x y : (I → S) × T) : Prop :=
  y.2 = x.2 ∧ ∀ i, i ∉ sites → y.1 i = x.1 i

/-- Update the indicated first-side coordinates independently and retain every
other coordinate. The weights depend only on the fixed second side. -/
def leftCoordinateBlock [DecidableEq I] (p : T → I → S → ℝ) (sites : Finset I) :
    Matrix ((I → S) × T) ((I → S) × T) ℝ := by
  classical
  exact fun x y => if agreesOff sites x y then ∏ i ∈ sites, p x.2 i (y.1 i) else 0

/-- The single-coordinate heat-bath kernel in the first side. -/
def leftCoordinateKernel [DecidableEq I] (p : T → I → S → ℝ) (i : I) :
    Matrix ((I → S) × T) ((I → S) × T) ℝ := leftCoordinateBlock p {i}

theorem leftCoordinateKernel_apply [DecidableEq I] (p : T → I → S → ℝ) (i : I)
    (x y : (I → S) × T) :
    letI := Classical.propDecidable
    leftCoordinateKernel p i x y =
      if y.2 = x.2 ∧ ∀ j, j ≠ i → y.1 j = x.1 j then p x.2 i (y.1 i) else 0 := by
  classical
  simp [leftCoordinateKernel, leftCoordinateBlock, agreesOff]

private theorem leftCoordinateBlock_empty [DecidableEq I] [DecidableEq S] [DecidableEq T]
    [Fintype I] (p : T → I → S → ℝ) : leftCoordinateBlock p ∅ = 1 := by
  classical
  ext x y
  have h : agreesOff ∅ x y ↔ x = y := by
    constructor
    · rintro ⟨h₂,h₁⟩
      exact Prod.ext (funext fun i => (h₁ i (Finset.notMem_empty i)).symm) h₂.symm
    · rintro rfl
      simp [agreesOff]
  rw [leftCoordinateBlock, h, Matrix.one_apply, Finset.prod_empty]
  by_cases hxy : x = y <;> simp [hxy]

/-- The intermediate state is forced by the prescribed final value of `i`
and the original values at every other coordinate. -/
theorem leftCoordinateKernel_mul_block [DecidableEq I] [Fintype I] [Fintype S] [Fintype T]
    (p : T → I → S → ℝ) {i : I} {sites : Finset I} (hi : i ∉ sites) :
    leftCoordinateKernel p i * leftCoordinateBlock p sites = leftCoordinateBlock p (insert i sites) := by
  classical
  ext x y
  let mid : (I → S) × T := (Function.update x.1 i (y.1 i), x.2)
  have hLeft : agreesOff {i} x mid := by
    refine ⟨rfl, fun j hj => ?_⟩
    have hji : j ≠ i := by simpa using hj
    simp [mid, Function.update_of_ne hji]
  have hRight : agreesOff sites mid y ↔ agreesOff (insert i sites) x y := by
    constructor
    · rintro ⟨h₂,h₁⟩
      refine ⟨h₂, fun j hj => ?_⟩
      have hout : j ≠ i ∧ j ∉ sites := by simpa using hj
      simpa [mid, Function.update_of_ne hout.1] using h₁ j hout.2
    · rintro ⟨h₂,h₁⟩
      refine ⟨h₂, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst j
        simp [mid]
      · simpa [mid, Function.update_of_ne hji] using h₁ j (by simp [hji, hj])
  rw [Matrix.mul_apply, Finset.sum_eq_single mid]
  · unfold leftCoordinateKernel leftCoordinateBlock
    rw [ite_eq_left hLeft, hRight, Finset.prod_singleton, Finset.prod_insert hi]
    simp [mid, mul_ite]
  · intro z _ hz
    unfold leftCoordinateKernel leftCoordinateBlock
    by_cases h₁ : agreesOff {i} x z
    · by_cases h₂ : agreesOff sites z y
      · exfalso
        apply hz
        refine Prod.ext (funext fun j => ?_) h₁.1
        by_cases hji : j = i
        · subst j
          simpa [mid] using (h₂.2 i hi).symm
        · simpa [mid, Function.update_of_ne hji] using h₁.2 j (by simpa using hji)
      · simp [h₂]
    · simp [h₁]
  · simp

/-- A distinct-site list resamples its set of coordinates in any order. -/
theorem leftCoordinateScan_eq_block [DecidableEq I] [Fintype I]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (p : T → I → S → ℝ) (sites : List I) (h : sites.Nodup) :
    (sites.map (leftCoordinateKernel p)).prod = leftCoordinateBlock p sites.toFinset := by
  classical
  induction sites with
  | nil => simpa using (leftCoordinateBlock_empty p).symm
  | cons i sites ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.prod_cons, ih hs, List.toFinset_cons]
    apply leftCoordinateKernel_mul_block
    simpa using hi

/-- A complete first-side resampling keeps the old second side. -/
def firstCoordinateResampling [Fintype I] (p : T → I → S → ℝ) :
    Matrix ((I → S) × T) ((I → S) × T) ℝ := by
  classical
  exact fun x y => if y.2 = x.2 then ∏ i, p x.2 i (y.1 i) else 0

theorem leftCoordinateScan_eq_resampling [DecidableEq I] [Fintype I]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (p : T → I → S → ℝ) (sites : List I) (h : sites.Nodup) (hCover : ∀ i, i ∈ sites) :
    (sites.map (leftCoordinateKernel p)).prod = firstCoordinateResampling p := by
  classical
  rw [leftCoordinateScan_eq_block p sites h,
    show sites.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simpa using hCover)]
  ext x y
  simp [leftCoordinateBlock, firstCoordinateResampling, agreesOff]

#print axioms leftCoordinateKernel_mul_block
#print axioms leftCoordinateScan_eq_resampling

end
end ATUF.PC652

end Combined_ATUF_PC652CoordinateScan

section Combined_ATUF_PC652OrderedBlockScan


/-! Transport and concatenate the two complete independent coordinate blocks. -/

namespace ATUF.PC652

open scoped BigOperators Matrix

noncomputable section

variable {I J S T Ω Ξ : Type*}

/-- Conjugating every kernel by the same state equivalence preserves a list product. -/
theorem matrixReindex_list_prod [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ]
    (e : Ω ≃ Ξ) (kernels : List (Matrix Ω Ω ℝ)) :
    Matrix.reindex e e kernels.prod = (kernels.map (Matrix.reindex e e)).prod :=
  map_list_prod (Matrix.reindexAlgEquiv ℝ ℝ e) kernels

/-- The single-coordinate heat-bath kernel in the second side. -/
def rightCoordinateKernel [DecidableEq J] (q : (I → S) → J → T → ℝ) (j : J) :
    Matrix ((I → S) × (J → T)) ((I → S) × (J → T)) ℝ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (leftCoordinateKernel q j)

theorem rightCoordinateKernel_apply [DecidableEq J] (q : (I → S) → J → T → ℝ) (j : J)
    (x y : (I → S) × (J → T)) :
    letI := Classical.propDecidable
    rightCoordinateKernel q j x y =
      if y.1 = x.1 ∧ ∀ k, k ≠ j → y.2 k = x.2 k then q x.1 j (y.2 j) else 0 := by
  classical
  exact leftCoordinateKernel_apply q j x.swap y.swap

/-- A complete second-side resampling keeps the first side. -/
def secondCoordinateResampling [Fintype J] (q : (I → S) → J → T → ℝ) :
    Matrix ((I → S) × (J → T)) ((I → S) × (J → T)) ℝ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (firstCoordinateResampling q)

theorem secondCoordinateResampling_apply [Fintype J] (q : (I → S) → J → T → ℝ)
    (x y : (I → S) × (J → T)) :
    letI := Classical.propDecidable
    secondCoordinateResampling q x y = if y.1 = x.1 then ∏ j, q x.1 j (y.2 j) else 0 := by
  classical
  rfl

theorem rightCoordinateScan_eq_resampling [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] (q : (I → S) → J → T → ℝ)
    (sites : List J) (h : sites.Nodup) (hCover : ∀ j, j ∈ sites) :
    (sites.map (rightCoordinateKernel q)).prod = secondCoordinateResampling q := by
  classical
  have hLeft := leftCoordinateScan_eq_resampling q sites h hCover
  have hReindex := congrArg
    (Matrix.reindex (Equiv.prodComm (J → T) (I → S)) (Equiv.prodComm _ _)) hLeft
  rw [matrixReindex_list_prod, List.map_map] at hReindex
  exact hReindex

/-- After the first side is sampled, its new value is the conditioning state for the
second side. Thus the ordered sweep is the product of these two resampling weights. -/
theorem coordinateResampling_mul_apply [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [Fintype S] [Fintype T]
    (p : (J → T) → I → S → ℝ) (q : (I → S) → J → T → ℝ)
    (x y : (I → S) × (J → T)) :
    (firstCoordinateResampling p * secondCoordinateResampling q) x y =
      (∏ i, p x.2 i (y.1 i)) * ∏ j, q y.1 j (y.2 j) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [firstCoordinateResampling, secondCoordinateResampling_apply,
    ite_mul, mul_ite, Finset.sum_ite_eq']

/-- The canonical enumeration of a disjoint sum lists all first-side sites
before all second-side sites. -/
def leftThenRightOrder (m n : ℕ) : Fin (Fintype.card (Fin m ⊕ Fin n)) ≃ Fin m ⊕ Fin n :=
  (finCongr (by simp)).trans finSumFinEquiv.symm

/-- Split the frozen `List.ofFn` scan into the two consecutive coordinate lists. -/
theorem leftThenRightOrder_list_prod [Monoid Ω] {m n : ℕ} (kernels : Fin m ⊕ Fin n → Ω) :
    (List.ofFn fun i => kernels (leftThenRightOrder m n i)).prod =
      (List.ofFn fun i => kernels (Sum.inl i)).prod *
        (List.ofFn fun j => kernels (Sum.inr j)).prod := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m+n := by simp
  rw [List.ofFn_congr hcard, List.ofFn_add, List.prod_append]
  have hCast (i : Fin m) : (Fin.castLE (Nat.le_add_right m n) i : Fin (m + n)) =
      Fin.castAdd n i := rfl
  simp [leftThenRightOrder, finCongr_apply, hCast]

/-- An exact frozen left-then-right ordered scan of product-conditional coordinate
kernels samples the full first block and then the full second block. -/
theorem orderedCoordinateScan_eq_resampling {m n : ℕ} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T]
    (p : (Fin n → T) → Fin m → S → ℝ) (q : (Fin m → S) → Fin n → T → ℝ) :
    (List.ofFn fun i => Sum.elim (leftCoordinateKernel p) (rightCoordinateKernel q)
      (leftThenRightOrder m n i)).prod = firstCoordinateResampling p * secondCoordinateResampling q := by
  classical
  rw [leftThenRightOrder_list_prod]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · have hComp : leftCoordinateKernel p ∘ id = leftCoordinateKernel p := rfl
    simpa only [List.map_ofFn, hComp] using
      leftCoordinateScan_eq_resampling p (List.ofFn id) (List.nodup_ofFn.mpr fun _ _ h => h)
        (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩)
  · have hComp : rightCoordinateKernel q ∘ id = rightCoordinateKernel q := rfl
    simpa only [List.map_ofFn, hComp] using
      rightCoordinateScan_eq_resampling q (List.ofFn id) (List.nodup_ofFn.mpr fun _ _ h => h)
        (fun j => List.mem_ofFn.mpr ⟨j, rfl⟩)

#print axioms matrixReindex_list_prod
#print axioms leftThenRightOrder_list_prod
#print axioms orderedCoordinateScan_eq_resampling
#print axioms coordinateResampling_mul_apply

end
end ATUF.PC652

end Combined_ATUF_PC652OrderedBlockScan

section Combined_PC652Model


namespace ATUF.PC652.OfficialAdapter

open scoped BigOperators Matrix

noncomputable section

abbrev Vertices (a : ℕ) := Fin a ⊕ Fin a

abbrev frozenGraph (a : ℕ) : SimpleGraph (Vertices a) :=
  completeBipartiteGraph (Fin a) (Fin a)

instance frozenGraphDecidable (a : ℕ) : DecidableRel (frozenGraph a).Adj :=
  fun s t => inferInstanceAs (Decidable (s.isLeft ∧ t.isRight ∨ s.isRight ∧ t.isLeft))

abbrev constantCoupling (a : ℕ) (J : ℝ) : Sym2 (Vertices a) → ℝ := fun _ => J

def toBlocks (a : ℕ) : SpinConfig a ≃ ((Fin a → Bool) × (Fin a → Bool)) where
  toFun s := ((fun i => s (.inl i)), (fun j => s (.inr j)))
  invFun p := Sum.elim p.1 p.2
  left_inv s := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

@[simp] theorem toBlocks_left {a : ℕ} (s : SpinConfig a) (i : Fin a) :
    (toBlocks a s).1 i = s (.inl i) := rfl
@[simp] theorem toBlocks_right {a : ℕ} (s : SpinConfig a) (i : Fin a) :
    (toBlocks a s).2 i = s (.inr i) := rfl

def crossEdgeEmbedding (a : ℕ) : Fin a × Fin a ↪ Sym2 (Vertices a) where
  toFun ij := Sym2.mk (Sum.inl ij.1) (Sum.inr ij.2)
  inj' := by
    intro ij kl h
    change s((Sum.inl ij.1 : Vertices a), Sum.inr ij.2) =
      s(Sum.inl kl.1, Sum.inr kl.2) at h
    rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hcross, _⟩
    · exact Prod.ext (Sum.inl.inj hl) (Sum.inr.inj hr)
    · exact (Sum.inl_ne_inr hcross).elim

theorem frozenGraph_edgeFinset (a : ℕ) :
    (frozenGraph a).edgeFinset = Finset.univ.map (crossEdgeEmbedding a) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_map]
    change (frozenGraph a).Adj u v ↔
      ∃ ij ∈ (Finset.univ : Finset (Fin a × Fin a)),
        s((Sum.inl ij.1 : Vertices a), Sum.inr ij.2) = s(u, v)
    cases u <;> cases v <;> simp [frozenGraph, completeBipartiteGraph]

theorem frozen_weight_eq_energy {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    isingWeight (frozenGraph a) (constantCoupling a J) s =
      Real.exp (J * ATUF.PC652.isingEnergy s) := by
  unfold isingWeight
  rw [frozenGraph_edgeFinset, Finset.sum_map, Fintype.sum_prod_type]
  change Real.exp (∑ i : Fin a, ∑ j : Fin a,
      J * (isingSpin (s (.inl i)) * isingSpin (s (.inr j)))) =
    Real.exp (J * ∑ i : Fin a, ∑ j : Fin a,
      isingSpin (s (.inl i)) * isingSpin (s (.inr j)))
  simp_rw [Finset.mul_sum]

theorem frozen_gibbs_eq_micro {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    isingGibbs (frozenGraph a) (constantCoupling a J) s = microGibbsLaw J s := by
  rw [microGibbsLaw_eq_energy]
  simp only [isingGibbs, isingPartition, frozen_weight_eq_energy]

theorem frozen_gibbs_eq_blocks {a : ℕ} (J : ℝ) (s : SpinConfig a) :
    isingGibbs (frozenGraph a) (constantCoupling a J) s =
      bipartiteWeight J (toBlocks a s).1 (toBlocks a s).2 / bipartitePartition a J := by
  rw [frozen_gibbs_eq_micro, microGibbsLaw_eq_energy]
  have hw (u : SpinConfig a) : Real.exp (J * ATUF.PC652.isingEnergy u) =
      bipartiteWeight J (toBlocks a u).1 (toBlocks a u).2 := by
    unfold ATUF.PC652.isingEnergy bipartiteWeight
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [toBlocks_left, toBlocks_right]
    ring
  rw [hw]
  congr 1
  simp_rw [hw]
  rw [(toBlocks a).sum_comp (fun p => bipartiteWeight J p.1 p.2)]
  rw [Fintype.sum_prod_type]
  rfl

theorem frozen_site_fiber_iff {a : ℕ} (s t : SpinConfig a) (i : Vertices a) :
    (t = s ∨ t = isingFlip s i) ↔ ∀ j, j ≠ i → s j = t j := by
  constructor
  · rintro (rfl | rfl) j hj
    · rfl
    · simp [isingFlip, Function.update_of_ne hj]
  · intro h
    by_cases hi : t i = s i
    · left
      funext j
      by_cases hj : j = i
      · rwa [hj]
      · exact (h j hj).symm
    · right
      funext j
      by_cases hj : j = i
      · subst j
        unfold isingFlip
        rw [Function.update_self]
        cases hs : s i <;> cases ht : t i <;> simp_all
      · simp [isingFlip, Function.update_of_ne hj, (h j hj).symm]

theorem frozen_fiber_denominator {a : ℕ} (J : ℝ) (s : SpinConfig a) (i : Vertices a) :
    microGibbsWeight J s + microGibbsWeight J (isingFlip s i) =
      microSiteFiberDenominator J i s := by
  have hup := Function.update_eq_self i s
  cases h : s i
  · rw [h] at hup
    simp [isingFlip, h, microSiteFiberDenominator, hup, add_comm]
  · rw [h] at hup
    simp [isingFlip, h, microSiteFiberDenominator, hup]

theorem frozen_site_eq_micro {a : ℕ} (J : ℝ) (i : Vertices a) (s t : SpinConfig a) :
    isingSiteKernel (frozenGraph a) (constantCoupling a J) i s t = microSiteKernel J i s t := by
  classical
  rw [microSiteKernel_eq_conditional]
  unfold isingSiteKernel
  by_cases h : ∀ j, j ≠ i → s j = t j
  · rw [ite_eq_left ((frozen_site_fiber_iff s t i).2 h), ite_eq_left h]
    simp only [frozen_gibbs_eq_micro, microGibbsLaw, ← add_div, frozen_fiber_denominator]
    field_simp [(microSiteFiberDenominator_pos J i s).ne', (microGibbsPartition_pos a J).ne']
  · rw [ite_eq_right (fun hst => h ((frozen_site_fiber_iff s t i).1 hst)), ite_eq_right h]

theorem frozen_random_eq_micro {a : ℕ} (J : ℝ) (s t : SpinConfig a) :
    isingRandomScan (frozenGraph a) (constantCoupling a J) s t = randomMicroKernel J s t := by
  unfold isingRandomScan randomMicroKernel randomHeatBath
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, frozen_site_eq_micro,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add, div_eq_inv_mul, two_mul, microSiteKernel]

theorem finiteLawEvolution_point_eq_pow {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (Q : Matrix Ω Ω ℝ) (s : Ω) (n : ℕ) :
    finiteLawEvolution Q (fun x => if x = s then 1 else 0) n = (Q ^ n) s := by
  induction n with
  | zero =>
    funext x
    simp [finiteLawEvolution, Matrix.one_apply, eq_comm]
  | succ n ih =>
    have hPrev : finiteLawEvolution (fun u v => Q u v)
        (fun x => if x = s then 1 else 0) n = (Q ^ n) s := ih
    calc
      _ = finiteLawStep (fun u v => Q u v)
          (finiteLawEvolution (fun u v => Q u v) (fun x => if x = s then 1 else 0) n) := rfl
      _ = finiteLawStep (fun u v => Q u v) ((Q ^ n) s) :=
        congrArg (finiteLawStep (fun u v => Q u v)) hPrev
      _ = ((Q ^ n) * Q) s := rfl
      _ = _ := congrArg (fun M : Matrix Ω Ω ℝ => M s) (pow_succ Q n).symm

theorem frozen_random_mixed_iff {a : ℕ} (J : ℝ) (n : ℕ) :
    (∀ s : SpinConfig a, totalVariationDist
      ((isingRandomScan (frozenGraph a) (constantCoupling a J) ^ n) s)
      (isingGibbs (frozenGraph a) (constantCoupling a J)) ≤ (1/4 : ℝ)) ↔
      randomSiteMixed a J n := by
  let R : Matrix (SpinConfig a) (SpinConfig a) ℝ := Matrix.of (randomMicroKernel (a := a) J)
  have hr : isingRandomScan (frozenGraph a) (constantCoupling a J) = R := by
    exact Matrix.ext (frozen_random_eq_micro J)
  have hg : isingGibbs (frozenGraph a) (constantCoupling a J) = microGibbsLaw J :=
    funext (frozen_gibbs_eq_micro J)
  have hLaw (s : SpinConfig a) :
      finiteLawEvolution (randomMicroKernel J) (fun x => if x = s then 1 else 0) n =
        (R ^ n) s :=
    finiteLawEvolution_point_eq_pow R s n
  have hTV (s : SpinConfig a) :
      totalVariationDist ((isingRandomScan (frozenGraph a) (constantCoupling a J) ^ n) s)
        (isingGibbs (frozenGraph a) (constantCoupling a J)) =
      finiteTotalVariation
        (finiteLawEvolution (randomMicroKernel J) (fun x => if x = s then 1 else 0) n)
        (microGibbsLaw J) := by
    rw [hr, hg, hLaw]
    unfold totalVariationDist finiteTotalVariation
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  unfold randomSiteMixed
  simp_rw [hTV]

#print axioms frozen_gibbs_eq_micro
#print axioms frozen_gibbs_eq_blocks
#print axioms frozen_site_eq_micro
#print axioms frozen_random_mixed_iff

end

end ATUF.PC652.OfficialAdapter

end Combined_PC652Model

section Combined_PC652Negative


namespace ATUF.PC652.OfficialAdapter

open scoped BigOperators Matrix

noncomputable section

/-- Entrywise transport of powers along a bijection of configuration types. -/
theorem matrix_power_entry_equiv {S T : Type} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (e : S ≃ T)
    (P : Matrix S S ℝ) (Q : Matrix T T ℝ)
    (h : ∀ x y, P x y = Q (e x) (e y)) (n : ℕ) (x y : S) :
    (P ^ n) x y = (Q ^ n) (e x) (e y) := by
  induction n generalizing x y with
  | zero =>
    simp [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih, h]

abbrev BlockStates (a : ℕ) := (Fin a → Bool) × (Fin a → Bool)

def portableSweep (a : ℕ) (J : ℝ) : Matrix (BlockStates a) (BlockStates a) ℝ :=
  firstBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J) *
    secondBlockUpdate (blockPlusCount (a := a)) (countDrivenBlockSample a J)

/-- A concrete sweep entry identity implies the exact frozen TV cutoff equivalence. -/
theorem frozen_sweep_mixed_iff_of_entrywise {a : ℕ} (J : ℝ)
    (order : Fin (Fintype.card (Vertices a)) ≃ Vertices a)
    (h : ∀ s t : SpinConfig a,
      isingSystematicScan (frozenGraph a) (constantCoupling a J) order s t =
        portableSweep a J (toBlocks a s) (toBlocks a t))
    (n : ℕ) :
    (∀ s : SpinConfig a, totalVariationDist
      ((isingSystematicScan (frozenGraph a) (constantCoupling a J) order ^ n) s)
      (isingGibbs (frozenGraph a) (constantCoupling a J)) ≤ (1 / 4 : ℝ)) ↔
      systematicSweepMixed a J n := by
  classical
  have hTV (s : SpinConfig a) : totalVariationDist
      ((isingSystematicScan (frozenGraph a) (constantCoupling a J) order ^ n) s)
      (isingGibbs (frozenGraph a) (constantCoupling a J)) =
      finiteTotalVariation ((portableSweep a J ^ n) (toBlocks a s))
        (fun y => bipartiteWeight J y.1 y.2 / bipartitePartition a J) := by
    unfold totalVariationDist finiteTotalVariation
    rw [← (toBlocks a).sum_comp]
    simp_rw [matrix_power_entry_equiv (toBlocks a) _ _ h n s, frozen_gibbs_eq_blocks]
    ring
  simp_rw [hTV]
  change _ ↔ ∀ y : BlockStates a, finiteTotalVariation ((portableSweep a J ^ n) y)
    (fun z => bipartiteWeight J z.1 z.2 / bipartitePartition a J) ≤ (1 / 4 : ℝ)
  constructor
  · intro ha t
    simpa only [Equiv.apply_symm_apply] using ha ((toBlocks a).symm t)
  · intro ha s
    exact ha (toBlocks a s)

/-- The precise remaining adapter obligation is identification of the frozen
ordered product with the two-block sweep. The registered affirmative statement
has the opposite polarity to the portable counterexample. -/
theorem frozen_negative_of_sweep_bridge
    (order : ∀ a : ℕ, Fin (Fintype.card (Vertices a)) ≃ Vertices a)
    (hSweep : ∀ (a : ℕ) (J : ℝ) (n : ℕ),
      (∀ s : SpinConfig a, totalVariationDist
        ((isingSystematicScan (frozenGraph a) (constantCoupling a J) (order a) ^ n) s)
        (isingGibbs (frozenGraph a) (constantCoupling a J)) ≤ (1/4 : ℝ)) ↔
        systematicSweepMixed a J n) :
    ¬ pc652Comparison := by
  classical
  intro hAll
  obtain ⟨C, _, hAll⟩ := hAll
  obtain ⟨m, J, tR, tS, _, hJ, htR, _, hR, hS, hRatio⟩ :=
    finite_bipartite_mixing_times_separation C
  let a := oddPartSize m
  have ha : 0 < a := by dsimp [a, oddPartSize]; omega
  let : Nonempty (Vertices a) := ⟨Sum.inl ⟨0, ha⟩⟩
  have hOfficial := hAll (Vertices a) (frozenGraph a) (constantCoupling a J)
    (fun _ _ => hJ.le) (order a)
  have hRset :
      {n : ℕ | ∀ s : SpinConfig a, totalVariationDist
        ((isingRandomScan (frozenGraph a) (constantCoupling a J) ^ n) s)
        (isingGibbs (frozenGraph a) (constantCoupling a J)) ≤ (1/4 : ℝ)} =
        {n : ℕ | randomSiteMixed a J n} := by
    ext n
    exact frozen_random_mixed_iff J n
  have hSset :
      {n : ℕ | ∀ s : SpinConfig a, totalVariationDist
        ((isingSystematicScan (frozenGraph a) (constantCoupling a J) (order a) ^ n) s)
        (isingGibbs (frozenGraph a) (constantCoupling a J)) ≤ (1/4 : ℝ)} =
        {n : ℕ | systematicSweepMixed a J n} := by
    ext n
    exact hSweep a J n
  unfold isingMixingTime at hOfficial
  rw [hRset, hSset, hR.csInf_eq, hS.csInf_eq] at hOfficial
  have hCard : (Fintype.card (Vertices a) : ℝ) = 2 * (a : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_fin, two_mul]
  have htR' : 0 < (tR : ℝ) := by exact_mod_cast htR
  have hStrict := (lt_div_iff₀ htR').mp hRatio
  rw [hCard] at hOfficial
  exact (not_le_of_gt hStrict) hOfficial

#print axioms frozen_negative_of_sweep_bridge

end

end ATUF.PC652.OfficialAdapter

end Combined_PC652Negative

section Combined_PC652FrozenBlockScan


/-! Identify the frozen ordered update with the physical block sweep. -/

namespace ATUF.PC652

open scoped BigOperators Matrix

noncomputable section

/-- View a spin configuration as its first- and second-side coordinates. -/
def coordinateBlocks (a : ℕ) : SpinConfig a ≃ (Fin a → Bool) × (Fin a → Bool) :=
  Equiv.sumArrowEquivProdArrow (Fin a) (Fin a) Bool

private theorem blockBernoulli_eq_singleProbability {a : ℕ} (J : ℝ) (s : Fin a → Bool)
    (bit : Bool) : bernoulliMass (plusProbability (Real.exp (2*J)) a (plusCount s)) bit =
      blockSingleProbability (J * blockMagnetization s) bit := by
  have hCount : (blockPlusCount s).val = plusCount s := by
    rw [plusCount_eq_card_filter]
    rfl
  have hPlus : plusProbability (Real.exp (2*J)) a (plusCount s) =
      blockSingleProbability (J * blockMagnetization s) true := by
    rw [plusProbability_exp_eq a (plusCount s) (plusCount_le s) J,
      blockSingleProbability_true, blockMagnetization_eq_count, countMagnetization, hCount]
    have hArg : -2 * (J * (2 * (plusCount s : ℝ) - a)) =
        -(2 * J * (2 * (plusCount s : ℝ) - a)) := by ring
    rw [hArg, Real.exp_neg]
    have hp : 0 < Real.exp (2 * J * (2 * (plusCount s : ℝ) - a)) := Real.exp_pos _
    field_simp [hp.ne']
    exact add_comm _ _
  cases bit
  · rw [blockSingleProbability_false]
    simp [bernoulliMass, hPlus]
  · simpa [bernoulliMass] using hPlus

private theorem microSiteKernel_eq_coordinateFiber {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a)
    (s t : SpinConfig a) :
    letI := Classical.propDecidable
    microSiteKernel J i s t = if ∀ j, j ≠ i → t j = s j then
      bernoulliMass (conditionalPlusProbability J s i) (t i) else 0 := by
  classical
  have hUpdate (b : Bool) : Function.update s i b = t ↔ (∀ j, j ≠ i → t j = s j) ∧ b = t i := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [← h, Function.update_of_ne hj]
      · rw [← h, Function.update_self]
    · rintro ⟨h, hb⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hb
      · rw [Function.update_of_ne hj, h j hj]
  unfold microSiteKernel
  rw [siteHeatBath_eq_binary_sum, Fintype.sum_bool]
  simp_rw [hUpdate]
  by_cases h : ∀ j, j ≠ i → t j = s j
  · cases hi : t i <;> simp
  · simp only [h, false_and, ite_false, mul_zero, add_zero]

private def portableSiteWeight {a : ℕ} (J : ℝ) (opposite : Fin a → Bool)
    (_ : Fin a) (bit : Bool) : ℝ := blockSingleProbability (J * blockMagnetization opposite) bit

private theorem leftFiber_iff {a : ℕ} (i : Fin a)
    (x y : (Fin a → Bool) × (Fin a → Bool)) :
    (∀ j, j ≠ Sum.inl i → (coordinateBlocks a).symm y j = (coordinateBlocks a).symm x j) ↔
      y.2 = x.2 ∧ ∀ j, j ≠ i → y.1 j = x.1 j := by
  constructor
  · intro h
    exact ⟨funext fun j => h (Sum.inr j) (by simp), fun j hj => h (Sum.inl j) (by simpa using hj)⟩
  · rintro ⟨hRight,hLeft⟩ (j | j) hj
    · exact hLeft j (by simpa using hj)
    · exact congrFun hRight j

private theorem rightFiber_iff {a : ℕ} (i : Fin a)
    (x y : (Fin a → Bool) × (Fin a → Bool)) :
    (∀ j, j ≠ Sum.inr i → (coordinateBlocks a).symm y j = (coordinateBlocks a).symm x j) ↔
      y.1 = x.1 ∧ ∀ j, j ≠ i → y.2 j = x.2 j := by
  constructor
  · intro h
    exact ⟨funext fun j => h (Sum.inl j) (by simp), fun j hj => h (Sum.inr j) (by simpa using hj)⟩
  · rintro ⟨hLeft,hRight⟩ (j | j) hj
    · exact congrFun hLeft j
    · exact hRight j (by simpa using hj)

/-- The portable single-site kernel has exactly a product-conditional update on
one side, with its probability determined by the unchanged opposite side. -/
theorem reindex_microSiteKernel_eq_coordinate {a : ℕ} (J : ℝ) (i : Fin a ⊕ Fin a) :
    Matrix.reindex (coordinateBlocks a) (coordinateBlocks a) (Matrix.of (microSiteKernel J i)) =
      Sum.elim (leftCoordinateKernel (portableSiteWeight J))
        (rightCoordinateKernel (portableSiteWeight J)) i := by
  classical
  ext x y
  change microSiteKernel J i ((coordinateBlocks a).symm x) ((coordinateBlocks a).symm y) = _
  rw [microSiteKernel_eq_coordinateFiber]
  cases i with
  | inl i =>
    simp only [Sum.elim_inl, leftFiber_iff]
    change (if y.2 = x.2 ∧ ∀ j, j ≠ i → y.1 j = x.1 j then
      bernoulliMass (plusProbability (Real.exp (2*J)) a (plusCount x.2)) (y.1 i) else 0) = _
    rw [blockBernoulli_eq_singleProbability]
    have hKernel := leftCoordinateKernel_apply (portableSiteWeight (a := a) J) i x y
    by_cases h : y.2 = x.2 ∧ ∀ j, j ≠ i → y.1 j = x.1 j
    · rw [ite_eq_left h] at hKernel ⊢
      exact hKernel.symm
    · rw [ite_eq_right h] at hKernel ⊢
      exact hKernel.symm
  | inr i =>
    simp only [Sum.elim_inr, rightFiber_iff]
    change (if y.1 = x.1 ∧ ∀ j, j ≠ i → y.2 j = x.2 j then
      bernoulliMass (plusProbability (Real.exp (2*J)) a (plusCount x.1)) (y.2 i) else 0) = _
    rw [blockBernoulli_eq_singleProbability]
    have hKernel := rightCoordinateKernel_apply (portableSiteWeight (a := a) J) i x y
    by_cases h : y.1 = x.1 ∧ ∀ j, j ≠ i → y.2 j = x.2 j
    · rw [ite_eq_left h] at hKernel ⊢
      exact hKernel.symm
    · rw [ite_eq_right h] at hKernel ⊢
      exact hKernel.symm

private theorem firstCoordinateResampling_eq_countBlock (a : ℕ) (J : ℝ) :
    firstCoordinateResampling (portableSiteWeight (a := a) J) =
      firstBlockUpdate blockPlusCount (countDrivenBlockSample a J) := by
  classical
  ext x y
  unfold firstCoordinateResampling firstBlockUpdate
  simp only [Matrix.of_apply]
  rw [countDrivenBlockSample_eq_gibbs, blockGibbsConditional_eq_prod]
  rfl

private theorem secondCoordinateResampling_eq_countBlock (a : ℕ) (J : ℝ) :
    secondCoordinateResampling (portableSiteWeight (a := a) J) =
      secondBlockUpdate blockPlusCount (countDrivenBlockSample a J) := by
  classical
  ext x y
  rw [secondCoordinateResampling_apply]
  unfold secondBlockUpdate
  simp only [Matrix.of_apply]
  rw [countDrivenBlockSample_eq_gibbs, blockGibbsConditional_eq_prod]
  rfl

/-- Once each frozen site transition is identified, the frozen systematic scan
in left-then-right order is exactly the sweep used by the portable proof. -/
theorem officialSystematicScan_eq_portableSweep {a : ℕ} (G : SimpleGraph (Fin a ⊕ Fin a))
    [DecidableRel G.Adj] (W : Sym2 (Fin a ⊕ Fin a) → ℝ) (J : ℝ)
    (hSite : ∀ i (s t : SpinConfig a), _root_.isingSiteKernel G W i s t = microSiteKernel J i s t) :
    Matrix.reindex (coordinateBlocks a) (coordinateBlocks a)
        (_root_.isingSystematicScan G W (leftThenRightOrder a a)) =
      firstBlockUpdate blockPlusCount (countDrivenBlockSample a J) *
        secondBlockUpdate blockPlusCount (countDrivenBlockSample a J) := by
  classical
  have hKernel (i : Fin a ⊕ Fin a) : _root_.isingSiteKernel G W i = Matrix.of (microSiteKernel J i) :=
    Matrix.ext (hSite i)
  unfold _root_.isingSystematicScan
  rw [matrixReindex_list_prod, List.map_ofFn]
  change (List.ofFn fun i => Matrix.reindex (coordinateBlocks a) (coordinateBlocks a)
    (_root_.isingSiteKernel G W (leftThenRightOrder a a i))).prod = _
  simp_rw [hKernel, reindex_microSiteKernel_eq_coordinate]
  rw [orderedCoordinateScan_eq_resampling, firstCoordinateResampling_eq_countBlock,
    secondCoordinateResampling_eq_countBlock]

#print axioms reindex_microSiteKernel_eq_coordinate
#print axioms officialSystematicScan_eq_portableSweep

end
end ATUF.PC652

end Combined_PC652FrozenBlockScan

section Combined_PC652ExactNegative


open ATUF.PC652 ATUF.PC652.OfficialAdapter

/-- Negation of the precise official PC-652 declaration type. The witness
uses a finite positive-coupling K_{a,a} and the left-then-right scan. -/
theorem not_ising_systematic_scan_mixing_comparison : ¬ pc652Comparison := by
  classical
  apply frozen_negative_of_sweep_bridge (fun a => leftThenRightOrder a a)
  intro a J n
  apply frozen_sweep_mixed_iff_of_entrywise J (leftThenRightOrder a a) _ n
  intro s t
  have h := officialSystematicScan_eq_portableSweep (frozenGraph a)
    (constantCoupling a J) J (frozen_site_eq_micro J)
  have hBlocks : coordinateBlocks a = toBlocks a := Equiv.ext fun _ => rfl
  rw [hBlocks] at h
  have hst := congrFun (congrFun h (toBlocks a s)) (toBlocks a t)
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, portableSweep] using hst

#print axioms not_ising_systematic_scan_mixing_comparison

end Combined_PC652ExactNegative
