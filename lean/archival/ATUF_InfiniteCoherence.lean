import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Infinite coherence from summable spectral weights

The index type records each occurrence of an ordinate separately. Thus a complex
factor can be repeated to account for its multiplicity. The proof concerns a
summable sequence of weights, independently of their number-theoretic origin.
-/

namespace ATUF.InfiniteCoherence

open Filter Topology
open scoped BigOperators

variable {ι : Type*}

/-- The reciprocal of the complex factor at normalized weight `x`. -/
noncomputable def factor (x : ℝ) : ℂ := (1 + (x : ℂ) * Complex.I)⁻¹

/-- One contribution to the negative logarithm of the modulus. -/
noncomputable def attenuation (x : ℝ) : ℝ := Real.log (1 + x ^ 2) / 2

private theorem denominator_nonzero (x : ℝ) : (1 + (x : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  simp at hRe

private theorem denominator_norm_sq (x : ℝ) :
    ‖1 + (x : ℂ) * Complex.I‖ ^ 2 = 1 + x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

private theorem log_norm_denominator (x : ℝ) :
    Real.log ‖1 + (x : ℂ) * Complex.I‖ = attenuation x := by
  have h := Real.log_pow ‖1 + (x : ℂ) * Complex.I‖ 2
  rw [denominator_norm_sq] at h
  simp only [Nat.cast_ofNat] at h
  unfold attenuation
  linarith

private theorem attenuation_nonneg (x : ℝ) : 0 ≤ attenuation x :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg x))) (by norm_num)

private theorem attenuation_le (x : ℝ) : attenuation x ≤ x ^ 2 / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 2 by positivity)
  unfold attenuation
  linarith

theorem summable_attenuation (w : ι → ℝ) (hw : Summable fun i => w i ^ 2) :
    Summable fun i => attenuation (w i) :=
  Summable.of_nonneg_of_le (fun i => attenuation_nonneg (w i))
    (fun i => attenuation_le (w i)) (hw.div_const 2)

private theorem norm_factor (x : ℝ) : ‖factor x‖ = Real.exp (-attenuation x) := by
  rw [factor, norm_inv, Real.exp_neg, ← log_norm_denominator, Real.exp_log]
  exact norm_pos_iff.mpr (denominator_nonzero x)

/-- The product of moduli converges even if only the squared weights are summable. -/
theorem hasProd_norm_factor (w : ι → ℝ) (hw : Summable fun i => w i ^ 2) :
    HasProd (fun i => ‖factor (w i)‖) (Real.exp (-(∑' i, attenuation (w i)))) := by
  exact (summable_attenuation w hw).hasSum.neg.rexp.congr_fun (fun i => norm_factor (w i))

/-- The limiting modulus is at least the Gaussian lower bound. -/
theorem modulus_lower_bound (w : ι → ℝ) (hw : Summable fun i => w i ^ 2) :
    Real.exp (-(∑' i, w i ^ 2) / 2) ≤ ∏' i, ‖factor (w i)‖ := by
  rw [(hasProd_norm_factor w hw).tprod_eq, Real.exp_le_exp]
  have h := (summable_attenuation w hw).tsum_le_tsum
    (fun i => attenuation_le (w i)) (hw.div_const 2)
  rw [tsum_div_const] at h
  linarith

private theorem summable_sq (w : ι → ℝ) (hw : Summable w) :
    Summable fun i => w i ^ 2 := by
  refine hw.norm.of_norm_bounded_eventually (fun i => ‖w i‖) ?_
  filter_upwards [hw.norm.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with i hi
  rw [norm_pow]
  calc
    ‖w i‖ ^ 2 = ‖w i‖ * ‖w i‖ := pow_two _
    _ ≤ ‖w i‖ * 1 := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = ‖w i‖ := mul_one _

/-- A complex product, with its phase retained, converges for summable weights. -/
theorem hasProd_factor (w : ι → ℝ) (hw : Summable w) :
    HasProd (fun i => factor (w i))
      (Complex.exp (-(∑' i, Complex.log (1 + (w i : ℂ) * Complex.I)))) := by
  have hs : Summable (fun i => Complex.log (1 + (w i : ℂ) * Complex.I)) :=
    Complex.summable_log_one_add_of_summable ((Complex.summable_ofReal.mpr hw).mul_right _)
  refine hs.hasSum.neg.cexp.congr (fun i => ?_)
  simp [Function.comp_apply, Complex.exp_neg, Complex.exp_log, denominator_nonzero, factor]

/-- The limiting complex product has the stated coherence modulus. -/
theorem coherence_modulus (w : ι → ℝ) (hw : Summable w) :
    ‖∏' i, factor (w i)‖ = Real.exp (-(∑' i, attenuation (w i))) := by
  calc
    ‖∏' i, factor (w i)‖ = ∏' i, ‖factor (w i)‖ :=
      (hasProd_factor w hw).multipliable.norm_tprod
    _ = _ := (hasProd_norm_factor w (summable_sq w hw)).tprod_eq

/-- The limiting coherence cannot vanish when the weights are summable. -/
theorem coherence_ne_zero (w : ι → ℝ) (hw : Summable w) :
    (∏' i, factor (w i)) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [coherence_modulus w hw]
  exact Real.exp_pos _

/-- Weight specialization for an ordinate sequence enumerated with multiplicities. A physical
spectrum uses strictly positive ordinates. The theorem uses Lean’s totalized division. -/
theorem spectral_coherence (γ : ι → ℝ) (δ : ℝ)
    (hγ : Summable fun i => 1 / γ i ^ 2) :
    Multipliable (fun i => factor (δ / γ i ^ 2)) ∧
      Real.exp (-(∑' i, 1 / γ i ^ 4) * δ ^ 2 / 2) ≤
        ‖∏' i, factor (δ / γ i ^ 2)‖ := by
  let w (i : ι) := δ / γ i ^ 2
  have hw : Summable w := by
    simpa only [w, mul_one_div] using hγ.mul_left δ
  have h4 : Summable (fun i => 1 / γ i ^ 4) := by
    convert summable_sq (fun i => 1 / γ i ^ 2) hγ using 1
    ext i
    rw [div_pow, one_pow, ← pow_mul]
  refine ⟨(hasProd_factor w hw).multipliable, ?_⟩
  have h := modulus_lower_bound w (summable_sq w hw)
  rw [← (hasProd_factor w hw).multipliable.norm_tprod] at h
  have hsum : (∑' i, w i ^ 2) = (∑' i, 1 / γ i ^ 4) * δ ^ 2 := by
    rw [← h4.tsum_mul_right]
    congr with i
    change (δ / γ i ^ 2) ^ 2 = 1 / γ i ^ 4 * δ ^ 2
    rw [div_pow, ← pow_mul]
    simp [div_eq_mul_inv, mul_comm]
  rw [hsum] at h
  simpa [w] using h

/-- The natural truncations recover the infinite complex product. -/
theorem tendsto_coherence (w : ℕ → ℝ) (hw : Summable w) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, factor (w i)) atTop
      (𝓝 (∏' i, factor (w i))) :=
  (hasProd_factor w hw).multipliable.hasProd.tendsto_prod_nat

/-- Even when only squared weights are summable, the norms of the natural cutoffs converge. -/
theorem tendsto_modulus (w : ℕ → ℝ) (hw : Summable fun i => w i ^ 2) :
    Tendsto (fun n => ‖∏ i ∈ Finset.range n, factor (w i)‖) atTop
      (𝓝 (Real.exp (-(∑' i, attenuation (w i))))) := by
  simpa only [norm_prod] using (hasProd_norm_factor w hw).tendsto_prod_nat

/-- A counting envelope of order `r < 2` for an enumeration of positive ordinates
implies summability of their inverse squares. -/
theorem spectral_summable_of_count_envelope (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n)
    (C r : ℝ) (hC : 0 < C) (hr : 0 < r) (hr2 : r < 2)
    (hcount : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ C * γ n ^ r) :
    Summable fun n => 1 / γ n ^ 2 := by
  let p : ℝ := 2 / r
  have hp : 1 < p := (lt_div_iff₀ hr).mpr (by simpa only [one_mul] using hr2)
  have hrp : r * p = 2 := by
    dsimp [p]
    field_simp [ne_of_gt hr]
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  refine (hs.mul_left (C ^ p)).of_norm_bounded_eventually_nat _ ?_
  filter_upwards [hcount, eventually_ge_atTop (1 : ℕ)] with n hn hfirst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfirst)
  have hn_le : (n : ℝ) ≤ C * γ n ^ r := (le_add_of_nonneg_right zero_le_one).trans hn
  have hgrowth : (n : ℝ) ^ p ≤ C ^ p * γ n ^ 2 := calc
    _ ≤ (C * γ n ^ r) ^ p := Real.rpow_le_rpow hn_pos.le hn_le (by linarith)
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (hγ n).le _),
        ← Real.rpow_mul (hγ n).le, hrp, Real.rpow_two]
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (sq_nonneg _)), ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (pow_pos (hγ n) _) (Real.rpow_pos_of_pos hn_pos p)).2
    (by simpa only [one_mul] using hgrowth)

/-- A logarithmic counting envelope, as supplied by an `O(T log T)` zero count
for sorted ordinates with multiplicities, implies the spectral summability. -/
theorem spectral_summable_of_log_count (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n)
    (C : ℝ) (hC : 0 < C)
    (hcount : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ C * γ n * Real.log (γ n)) :
    Summable fun n => 1 / γ n ^ 2 := by
  refine spectral_summable_of_count_envelope γ hγ (2 * C) (3 / 2)
    (by positivity) (by norm_num) (by norm_num) ?_
  filter_upwards [hcount] with n hn
  have hlog : Real.log (γ n) ≤ 2 * γ n ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_self (Real.rpow_nonneg (hγ n).le (1 / 2 : ℝ))
    rw [Real.log_rpow (hγ n)] at h
    linarith
  calc
    (n : ℝ) + 1 ≤ C * γ n * Real.log (γ n) := hn
    _ ≤ C * γ n * (2 * γ n ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hC.le (hγ n).le)
    _ = (2 * C) * γ n ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (hγ n), Real.rpow_one]
      ring

#print axioms spectral_summable_of_count_envelope
#print axioms spectral_summable_of_log_count
#print axioms factor
#print axioms attenuation
#print axioms summable_attenuation
#print axioms hasProd_norm_factor
#print axioms modulus_lower_bound
#print axioms hasProd_factor
#print axioms coherence_modulus
#print axioms coherence_ne_zero
#print axioms spectral_coherence
#print axioms tendsto_coherence
#print axioms tendsto_modulus

end ATUF.InfiniteCoherence
