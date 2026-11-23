import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite self-similar scale partitions

A word records one branch per layer. Partition functions multiply across
independent layers. The finite exponential-family identity identifies the
log-partition Hessian with its normalized statistic variance. No properties
of an infinite spacetime or of a physical likelihood are assumed.
-/
namespace ATUF.FractalExtension

open Finset

section Words
variable {ι : Type*} [Fintype ι]

theorem word_partition {R : Type*} [CommSemiring R] (f : ι → R) (L : ℕ) :
    (∑ w : Fin L → ι, ∏ j, f (w j)) = (∑ i, f i)^L :=
  (Fintype.sum_pow f L).symm

theorem word_likelihood_factorization (f : ι → ℝ) (L : ℕ) (w : Fin L → ι) :
    (∏ j, f (w j)) / (∑ v : Fin L → ι, ∏ j, f (v j)) =
      ∏ j, f (w j) / (∑ i, f i) := by
  rw [word_partition, Finset.prod_div_distrib]
  simp

theorem word_likelihood_normalized (f : ι → ℝ) (L : ℕ) (hf : (∑ i, f i) ≠ 0) :
    (∑ w : Fin L → ι, ∏ j, f (w j) / (∑ i, f i)) = 1 := by
  let g (i : ι) := f i / (∑ j, f j)
  have h : (∑ i, g i) = 1 := by
    simp only [g, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hf]
  change (∑ w : Fin L → ι, ∏ j, g (w j)) = 1
  rw [word_partition g L, h, one_pow]

theorem equal_branch_level (b L : ℕ) (q : ℝ) :
    (∑ _w : Fin L → Fin b, ∏ _j : Fin L, q) = ((b : ℝ) * q)^L := by
  simpa using (word_partition (fun _ : Fin b => q) L)

end Words

noncomputable def depthPartition (L : ℕ) (q : ℝ) : ℝ := ∑ n ∈ range (L+1), q^n

theorem depth_partition_mul (L : ℕ) (q : ℝ) :
    depthPartition L q * (1-q) = 1-q^(L+1) :=
  geom_sum_mul_neg q (L+1)

theorem depth_partition_at_one (L : ℕ) : depthPartition L 1 = (L : ℝ) + 1 := by
  simp [depthPartition]

theorem depth_one_branching (q : ℝ) : depthPartition 1 q = 1 + q := by
  norm_num [depthPartition, Finset.sum_range_succ]

theorem tilted_depth_partition (L : ℕ) (q u : ℝ) :
    depthPartition L (q * Real.exp u) =
      ∑ n ∈ range (L+1), q^n * Real.exp (u * (n : ℝ)) := by
  unfold depthPartition
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow, mul_comm u (n : ℝ), Real.exp_nat_mul]

/-- The paired depth statistic has two independent tilted normalizers. -/
noncomputable def pairedDepth (L : ℕ) (q u : ℝ) : ℝ :=
  depthPartition L (q * Real.exp u) * depthPartition L (q * Real.exp (-u)) /
    (depthPartition L q)^2

theorem paired_depth_even (L : ℕ) (q u : ℝ) :
    pairedDepth L q (-u) = pairedDepth L q u := by
  simp [pairedDepth, mul_comm]

/-- One retained level gives the original reciprocal pair of Bernoulli factors. -/
theorem paired_depth_recovers_reciprocal (q u : ℝ) :
    pairedDepth 1 q u =
      ((1 + q * Real.exp u) * (1 + q * Real.exp (-u))) / (1 + q)^2 := by
  simp only [pairedDepth, depth_one_branching]

section Independent
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem separable_sum (f : ι → ℝ) (g : κ → ℝ) :
    (∑ z : ι × κ, f z.1 * g z.2) = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

noncomputable def mean (p x : ι → ℝ) : ℝ := ∑ i, p i * x i
noncomputable def variance (p x : ι → ℝ) : ℝ := (∑ i, p i * (x i)^2) - (mean p x)^2

/-- For two normalized finite weights, independence adds the variances of the
sum. In a probability model the supplied weights are also nonnegative. -/
theorem independent_variance_add (p x : ι → ℝ) (q y : κ → ℝ)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1) :
    variance (fun z : ι × κ => p z.1 * q z.2) (fun z => x z.1 + y z.2) =
      variance p x + variance q y := by
  have hf : mean (fun z : ι × κ => p z.1 * q z.2) (fun z => x z.1 + y z.2) =
      mean p x + mean q y := by
    unfold mean
    calc
      _ = ∑ z : ι × κ, ((p z.1 * x z.1) * q z.2 + p z.1 * (q z.2 * y z.2)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, separable_sum (fun i => p i * x i) q,
          separable_sum p (fun j => q j * y j), hp, hq, mul_one, one_mul]
  have hs : (∑ z : ι × κ, p z.1 * q z.2 * (x z.1 + y z.2)^2) =
      (∑ i, p i * (x i)^2) + 2 * mean p x * mean q y + ∑ j, q j * (y j)^2 := by
    unfold mean
    calc
      _ = ∑ z : ι × κ, ((p z.1 * (x z.1)^2)*q z.2 +
          2 * ((p z.1 * x z.1) * (q z.2 * y z.2)) + p z.1 * (q z.2 * (y z.2)^2)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          separable_sum (fun i => p i * (x i)^2) q, separable_sum (fun i => p i * x i) (fun j => q j * y j),
          separable_sum p (fun j => q j * (y j)^2), hp, hq, mul_one, one_mul]
        ring
  unfold variance
  rw [hs, hf]
  ring

end Independent

section FiniteFisher
variable {ι : Type*} [Fintype ι]

noncomputable def moment (base stat : ι → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ i, base i * (stat i)^k * Real.exp (s * stat i)

private theorem moment_derivative (base stat : ι → ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (moment base stat k) (moment base stat (k+1) s) s := by
  unfold moment
  apply HasDerivAt.sum
  intro i _
  have hlin : HasDerivAt (fun t : ℝ => t * stat i) (stat i) s := by
    simpa using (hasDerivAt_id s).mul_const (stat i)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * stat i))
      (Real.exp (s * stat i) * stat i) s := by
    exact (Real.hasDerivAt_exp (s * stat i)).comp s hlin
  convert hexp.const_mul (base i * (stat i)^k) using 1
  rw [pow_succ]
  ring

/-- The Hessian of the finite cumulant function equals the variance of the
statistic in the normalized exponential tilt. -/
theorem finite_log_partition_variance (base stat : ι → ℝ)
    (hpos : ∀ s, 0 < moment base stat 0 s) (s : ℝ) :
    deriv (deriv (fun t => Real.log (moment base stat 0 t))) s =
      variance (fun i => base i * Real.exp (s * stat i) / moment base stat 0 s) stat := by
  have hfirst : deriv (fun t => Real.log (moment base stat 0 t)) =
      fun t => moment base stat 1 t / moment base stat 0 t := by
    funext t
    exact ((moment_derivative base stat 0 t).log (hpos t).ne').deriv
  rw [hfirst, ((moment_derivative base stat 1 s).div (moment_derivative base stat 0 s) (hpos s).ne').deriv]
  have hmean : mean (fun i => base i * Real.exp (s * stat i) / moment base stat 0 s) stat =
      moment base stat 1 s / moment base stat 0 s := by
    unfold mean
    change _ = (∑ i, base i * (stat i)^1 * Real.exp (s * stat i)) / moment base stat 0 s
    simp only [div_eq_mul_inv, Finset.sum_mul, pow_one]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsecond : (∑ i, (base i * Real.exp (s * stat i) / moment base stat 0 s) * (stat i)^2) =
      moment base stat 2 s / moment base stat 0 s := by
    change _ = (∑ i, base i * (stat i)^2 * Real.exp (s * stat i)) / moment base stat 0 s
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold variance
  rw [hmean, hsecond]
  field_simp [(hpos s).ne']
  ring

end FiniteFisher

#print axioms word_partition
#print axioms word_likelihood_factorization
#print axioms word_likelihood_normalized
#print axioms equal_branch_level
#print axioms depth_partition_mul
#print axioms depth_partition_at_one
#print axioms depth_one_branching
#print axioms tilted_depth_partition
#print axioms paired_depth_even
#print axioms paired_depth_recovers_reciprocal
#print axioms separable_sum
#print axioms independent_variance_add
#print axioms finite_log_partition_variance

end ATUF.FractalExtension
