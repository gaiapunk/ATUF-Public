import Mathlib

-- Standalone Lean Web entry point generated from the five current Empirical modules.

-- ATUF_Heliosphere.lean
set_option warningAsError true

namespace ATUF.Heliosphere

-- contraction and invariant denote the identical metric contraction F_ab F^ab.
theorem maxwell_trace_zero (contraction invariant : ℝ)
    (h : contraction = invariant) : contraction - (4 : ℝ) * (invariant / 4) = 0 := by
  rw [h]
  ring

-- An additive trace source is unchanged by adding a traceless Maxwell contribution.
theorem trace_source_unchanged (matterTrace emTrace coupling : ℝ)
    (h : emTrace = 0) : coupling * (matterTrace + emTrace) = coupling * matterTrace := by
  simp [h]

-- 3.4e-13 nm is a rounded upper estimate for the characteristic one-magneton shift.
theorem diffuse_resolution_gap : (10 : ℚ)^13 * (34 / 10^14) < 38 / 10 := by
  norm_num

end ATUF.Heliosphere
#print axioms ATUF.Heliosphere.maxwell_trace_zero
#print axioms ATUF.Heliosphere.trace_source_unchanged
#print axioms ATUF.Heliosphere.diffuse_resolution_gap

-- ATUF_SolarSystem.lean
set_option warningAsError true

namespace ATUF.SolarSystem

-- The flat-background scalar mass is f′(0) / (3 f″(0)).
theorem scalar_mass_mapping (a k w coupling : ℝ) (hk : k ≠ 0)
    (hw : w ≠ 0) (hc : coupling ≠ 0) :
    a / (3 * (coupling^2 / (k * w))) = a * k * w / (3 * coupling^2) := by
  field_simp [hk, hw, hc]

-- If the unscreened model and the published long-range bound apply,
-- their coupling conditions are incompatible.
theorem unscreened_long_range_excluded (alpha : ℚ)
    (model : alpha = 1 / 3) (bound : alpha ≤ 1 / 80000) : False := by
  rw [model] at bound
  norm_num at bound

end ATUF.SolarSystem
#print axioms ATUF.SolarSystem.scalar_mass_mapping
#print axioms ATUF.SolarSystem.unscreened_long_range_excluded

-- ATUF_Voyager_WeakField.lean
set_option warningAsError true
noncomputable section

namespace ATUF.Voyager

def balance (c x : ℝ) : ℝ :=
  (1 + c * x) * (1 + c / x) / (1 + c)^2

theorem balance_rewrite (c x : ℝ) (hx : x ≠ 0) (hc : 1 + c ≠ 0) :
    balance c x = 1 + (c / (1 + c)^2) * ((x - 1)^2 / x) := by
  unfold balance
  field_simp [hx, hc]; ring

theorem equal_linear_response_different_products (t : ℝ) :
    (1 + t / 8)^2 - (1 + t / 4) = t^2 / 64 := by
  ring

def stiffness (weights : List ℝ) : ℝ := 2 * weights.sum

theorem equal_stiffness :
    stiffness [1 / 4] = stiffness [1 / 8, 1 / 8] := by
  norm_num [stiffness, List.sum_cons]

def potential (gm alpha lambda r : ℝ) : ℝ :=
  -gm * (1 + alpha * Real.exp (-r / lambda)) / r

def acceleration (gm alpha lambda r : ℝ) : ℝ :=
  -(gm / r^2) * (1 + alpha * (1 + r / lambda) * Real.exp (-r / lambda))

theorem negative_potential_derivative (gm alpha lambda r : ℝ)
    (hr : r ≠ 0) (hl : lambda ≠ 0) :
    HasDerivAt (potential gm alpha lambda)
      (-acceleration gm alpha lambda r) r := by
  have he := (((hasDerivAt_id r).neg).div_const lambda).exp
  have hn := ((he.const_mul alpha).const_add 1).const_mul (-gm)
  have h := hn.div (hasDerivAt_id r) hr
  unfold potential acceleration
  convert h using 1
  all_goals try (funext x; rfl)
  simp only [Pi.neg_apply, id_eq]
  field_simp [hr, hl]; ring_nf

theorem newtonian_when_decoupled (gm lambda r : ℝ) :
    acceleration gm 0 lambda r = -(gm / r^2) := by
  simp [acceleration]

end ATUF.Voyager
#print axioms ATUF.Voyager.balance_rewrite
#print axioms ATUF.Voyager.equal_linear_response_different_products
#print axioms ATUF.Voyager.equal_stiffness
#print axioms ATUF.Voyager.negative_potential_derivative
#print axioms ATUF.Voyager.newtonian_when_decoupled

-- ATUF_Winding_Uniform_Saddle.lean
set_option warningAsError true

namespace ATUF.Winding

theorem polynomial_gaussian_envelope (k : ℕ) (q : ℝ) (hk : 0 < k) (hq : 0 ≤ q) :
    (q + 1)^k * Real.exp (-q) ≤ (2*(k : ℝ))^k * Real.exp (-q/2) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let c : ℝ := 2*(k : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hce : 1 ≤ c := by
    have hkn : (1 : ℕ) ≤ k := by omega
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    dsimp [c]
    linarith
  have hbase : q + 1 ≤ c * Real.exp (q/c) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q/c)) hc.le
    have hid : c * (q/c + 1) = q + c := by field_simp [ne_of_gt hc]
    rw [hid] at he
    linarith
  have hp : (q + 1)^k ≤ (c * Real.exp (q/c))^k := by gcongr
  calc
    _ ≤ (c * Real.exp (q/c))^k * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2
      dsimp [c]
      field_simp [ne_of_gt hkR]; ring

theorem summable_polynomial_heat_shells (k : ℕ) (hk : 0 < k) :
    Summable (fun n : ℕ => ((n : ℝ) + 1)^k * Real.exp (-(n : ℝ))) := by
  have hr : Real.exp (-(1/2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(1/2 : ℝ))).le hr
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (hs.mul_left ((2*(k : ℝ))^k))
  intro n
  rw [← Real.exp_natCast_mul]
  have he : (n : ℝ) * (-(1/2 : ℝ)) = -(n : ℝ)/2 := by ring
  rw [he]
  exact polynomial_gaussian_envelope k n hk (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.polynomial_gaussian_envelope
#print axioms ATUF.Winding.summable_polynomial_heat_shells

namespace ATUF.Winding

theorem summable_integer_gaussian (t : ℝ) (ht : 0 < t) :
    Summable (fun z : ℤ => Real.exp (-t*(z : ℝ)^2)) := by
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-t)).le hr
  have hn : Summable (fun n : ℕ => Real.exp (-t*(n : ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ hg
    intro n
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hs : n ≤ n^2 := by
      rw [pow_two]
      cases n with
      | zero => simp
      | succ n => simp
    have hsr : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_left hsr ht.le]
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.cast_natCast, Int.cast_neg, neg_sq] using hn

theorem summable_lattice_gaussian (t : ℝ) (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ => Real.exp (-t*((p.1 : ℝ)^2+(p.2 : ℝ)^2))) := by
  have h := summable_integer_gaussian t ht
  have hp := h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  convert hp using 1
  ext p
  rw [← Real.exp_add]
  congr 1
  ring

theorem summable_of_lattice_gaussian_bound (a : ℤ × ℤ → ℝ) (C t : ℝ) (ht : 0 < t)
    (h : ∀ p, |a p| ≤ C * Real.exp (-t*((p.1 : ℝ)^2+(p.2 : ℝ)^2))) :
    Summable a := by
  have hs := (summable_lattice_gaussian t ht).mul_left C
  have ha : Summable (fun p => |a p|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h hs
  exact ha.of_abs

end ATUF.Winding
#print axioms ATUF.Winding.summable_integer_gaussian
#print axioms ATUF.Winding.summable_lattice_gaussian
#print axioms ATUF.Winding.summable_of_lattice_gaussian_bound

namespace ATUF.Winding

theorem scaled_polynomial_envelope (k : ℕ) (q t : ℝ) (hk : 0 < k)
    (hq : 0 ≤ q) (ht : 0 < t) :
    (q+1)^k * Real.exp (-t*q) ≤
      ((max 1 (1/t))^k * (2*(k : ℝ))^k) * Real.exp (-(t/2)*q) := by
  let c : ℝ := max 1 (1/t)
  have hc : 1 ≤ c := le_max_left _ _
  have hct : 1 ≤ c*t := (div_le_iff₀ ht).mp (le_max_right 1 (1/t))
  have hqbase : q+1 ≤ c*(t*q+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hct) hq]
  have hp : (q+1)^k ≤ (c*(t*q+1))^k := by gcongr
  have hem := polynomial_gaussian_envelope k (t*q) hk (mul_nonneg ht.le hq)
  calc
    _ ≤ (c*(t*q+1))^k * Real.exp (-t*q) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = c^k * ((t*q+1)^k * Real.exp (-(t*q))) := by
      rw [mul_pow]
      ring_nf
    _ ≤ c^k * ((2*(k : ℝ))^k * Real.exp (-(t*q)/2)) := by
      exact mul_le_mul_of_nonneg_left hem (pow_nonneg (by linarith) _)
    _ = _ := by
      rw [← mul_assoc]
      congr 2
      ring

noncomputable def latticeQ (p : ℤ × ℤ) : ℝ := (p.1 : ℝ)^2+(p.2 : ℝ)^2

theorem summable_lattice_polynomial_heat (a : ℤ × ℤ → ℝ) (C t : ℝ) (k : ℕ)
    (ht : 0 < t) (hk : 0 < k) (hc : 0 ≤ C)
    (h : ∀ p, |a p| ≤ C*(latticeQ p+1)^k) :
    Summable (fun p => a p * Real.exp (-t*latticeQ p)) := by
  apply summable_of_lattice_gaussian_bound _
    (C*((max 1 (1/t))^k*(2*(k : ℝ))^k)) (t/2) (by positivity)
  intro p
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  change |a p| * Real.exp (-t*latticeQ p) ≤
    (C*((max 1 (1/t))^k*(2*(k : ℝ))^k)) * Real.exp (-(t/2)*latticeQ p)
  calc
    _ ≤ (C*(latticeQ p+1)^k) * Real.exp (-t*latticeQ p) :=
      mul_le_mul_of_nonneg_right (h p) (Real.exp_pos _).le
    _ = C*((latticeQ p+1)^k*Real.exp (-t*latticeQ p)) := by ring
    _ ≤ C*(((max 1 (1/t))^k*(2*(k : ℝ))^k)*Real.exp (-(t/2)*latticeQ p)) :=
      mul_le_mul_of_nonneg_left (scaled_polynomial_envelope k (latticeQ p) t hk
        (by unfold latticeQ; positivity) ht) hc
    _ = _ := by ring

end ATUF.Winding
#print axioms ATUF.Winding.scaled_polynomial_envelope
#print axioms ATUF.Winding.summable_lattice_polynomial_heat

namespace ATUF.Winding

theorem log_winding_le_latticeQ (p : ℤ × ℤ) :
    |Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ)| ≤ latticeQ p := by
  let g := Nat.gcd p.1.natAbs p.2.natAbs
  change |Real.log (g : ℝ)| ≤ latticeQ p
  by_cases hg : g = 0
  · rw [hg]
    simp [latticeQ]
    positivity
  have hg1 : 1 ≤ g := by omega
  have hr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  rw [abs_of_nonneg (Real.log_nonneg hr)]
  have hl := Real.log_le_sub_one_of_pos (show 0 < (g : ℝ) by linarith)
  have coord (z : ℤ) (hz : 0 < z.natAbs) (hd : g ∣ z.natAbs) :
      (g : ℝ) ≤ (z : ℝ)^2 := by
    have hle := Nat.le_of_dvd hz hd
    have hsq : z.natAbs ≤ z.natAbs^2 := by
      rw [pow_two]
      cases hza : z.natAbs with
      | zero => simp
      | succ n => simp
    have hc : (g : ℝ) ≤ (z.natAbs : ℝ)^2 := by exact_mod_cast hle.trans hsq
    have he : (z.natAbs : ℝ)^2 = (z : ℝ)^2 := by
      simpa only [Int.cast_pow, Int.cast_natCast] using
        congrArg (fun v : ℤ => (v : ℝ)) (Int.natAbs_sq z)
    linarith
  by_cases h : 0 < p.1.natAbs
  · have hm := coord p.1 h (Nat.gcd_dvd_left _ _)
    unfold latticeQ
    nlinarith [sq_nonneg (p.2 : ℝ)]
  · have hzero : p.1.natAbs = 0 := by omega
    have hn : 0 < p.2.natAbs := by
      by_contra hh
      have hz : p.2.natAbs = 0 := by omega
      exact hg (by simp [g, hzero, hz])
    have hm := coord p.2 hn (Nat.gcd_dvd_right _ _)
    unfold latticeQ
    nlinarith [sq_nonneg (p.1 : ℝ)]

end ATUF.Winding
#print axioms ATUF.Winding.log_winding_le_latticeQ

namespace ATUF.Winding

theorem summable_winding_second_envelope (β : ℝ) (hb : 0 < β) :
    Summable (fun p : ℤ × ℤ =>
      (4*β^2*(latticeQ p)^2+2*β*latticeQ p) *
      |Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ)| *
      Real.exp (-(β/2)*latticeQ p)) := by
  apply summable_lattice_polynomial_heat _ (4*β^2+2*β) (β/2) 3
    (by positivity) (by decide) (by positivity)
  intro p
  let q := latticeQ p
  have hq : 0 ≤ q := by unfold q latticeQ; positivity
  have hl := log_winding_le_latticeQ p
  change abs ((4*β^2*q^2+2*β*q) * abs (Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ))) ≤ _
  rw [abs_of_nonneg (by positivity)]
  have hq2 : q^2 ≤ (q+1)^2 := by gcongr; linarith
  have hq1 : q ≤ (q+1)^2 := by nlinarith [sq_nonneg q]
  have hp : 4*β^2*q^2+2*β*q ≤ (4*β^2+2*β)*(q+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 4*β^2 by positivity),
      mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 2*β by positivity)]
  calc
    _ ≤ ((4*β^2+2*β)*(q+1)^2)*(q+1) :=
      mul_le_mul hp (show |Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ)| ≤ q+1 by linarith)
        (abs_nonneg _) (by positivity)
    _ = _ := by change _ = (4*β^2+2*β)*(q+1)^3; ring

end ATUF.Winding
#print axioms ATUF.Winding.summable_winding_second_envelope

namespace ATUF.Winding

-- This coarser envelope suffices for the rational saddle enclosures.
theorem cubic_heat_tail_envelope (q : ℝ) (hq : 1 ≤ q) :
    q^3 * Real.exp (-(3/10 : ℝ)*q) ≤
      8000 * Real.exp (-(3/20 : ℝ)*q) := by
  have h := Real.add_one_le_exp (q/20)
  have h₁ : q ≤ 20*Real.exp (q/20) := by linarith
  have hq0 : 0 ≤ q := by linarith
  have h₃ := pow_le_pow_left₀ hq0 h₁ 3
  calc
    _ ≤ (20*Real.exp (q/20))^3 * Real.exp (-(3/10 : ℝ)*q) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
      ring

theorem cutoff_gaussian_small : Real.exp (-(3/20 : ℝ)*25^2) ≤ (1/2 : ℝ)^93 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  calc
    _ ≤ Real.exp (-93) := Real.exp_le_exp.mpr (by norm_num)
    _ = Real.exp (-1)^93 := by rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ (1/2 : ℝ)^93 := pow_le_pow_left₀ (Real.exp_pos _).le hinv 93

theorem cutoff_tail_constants :
    (4 : ℝ)*8000*2*15*(1/2 : ℝ)^93 < 1/10^20 := by norm_num

theorem cutoff_axis_tail :
    (∑' n : ℕ, Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2)) ≤ 2*(1/2 : ℝ)^93 := by
  have hr : (1/2 : ℝ) < 1 := by norm_num
  have hgeo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) hr
  have hs := hgeo.mul_left ((1/2 : ℝ)^93)
  have hle (n : ℕ) : Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2) ≤
      (1/2 : ℝ)^93*(1/2 : ℝ)^n := by
    have hpow : Real.exp (-(n : ℝ)) ≤ (1/2 : ℝ)^n := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hh : Real.exp (-1) ≤ (1/2 : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h
      rw [show -(n : ℝ) = (n : ℝ)*(-1) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh n
    calc
      _ ≤ Real.exp (-(3/20 : ℝ)*25^2) * Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul cutoff_gaussian_small hpow (Real.exp_pos _).le (by positivity)
  have hl := Summable.of_nonneg_of_le (fun n : ℕ => (Real.exp_pos (-(3/20 : ℝ)*(25+(n : ℝ))^2)).le) hle hs
  calc
    _ ≤ ∑' n : ℕ, (1/2 : ℝ)^93*(1/2 : ℝ)^n := hl.tsum_le_tsum hle hs
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) hr]
      norm_num

end ATUF.Winding
#print axioms ATUF.Winding.cubic_heat_tail_envelope
#print axioms ATUF.Winding.cutoff_gaussian_small
#print axioms ATUF.Winding.cutoff_tail_constants
#print axioms ATUF.Winding.cutoff_axis_tail

namespace ATUF.Winding

theorem nonneg_product_tsum {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ)
    (ha : Summable a) (hb : Summable b) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j) :
    (∑' p : ι × κ, a p.1*b p.2) = (∑' i, a i)*(∑' j, b j) := by
  rw [(ha.mul_of_nonneg hb ha₀ hb₀).tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

theorem square_tail_union {ι : Type*} (a : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (ha : Summable a) (ha₀ : ∀ i, 0 ≤ a i) :
    (∑' p : ι × ι, if P p.1 ∨ P p.2 then a p.1*a p.2 else 0) ≤
      2*(∑' i, if P i then a i else 0)*(∑' i, a i) := by
  let b := fun i => if P i then a i else 0
  have hb₀ (i : ι) : 0 ≤ b i := by dsimp [b]; split <;> simp_all
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le hb₀ _ ha
    intro i
    dsimp [b]
    split <;> simp_all
  let f := fun p : ι × ι => if P p.1 ∨ P p.2 then a p.1*a p.2 else 0
  have hsum₁ := hb.mul_of_nonneg ha hb₀ ha₀
  have hsum₂ := ha.mul_of_nonneg hb ha₀ hb₀
  have hf₀ (p : ι × ι) : 0 ≤ f p := by
    dsimp [f]
    split
    · exact mul_nonneg (ha₀ p.1) (ha₀ p.2)
    · exact le_rfl
  have hle (p : ι × ι) : f p ≤ b p.1*a p.2+a p.1*b p.2 := by
    by_cases h₁ : P p.1 <;> by_cases h₂ : P p.2 <;>
      simp [f,b,h₁,h₂, mul_nonneg (ha₀ p.1) (ha₀ p.2)]
  have hf := Summable.of_nonneg_of_le hf₀ hle (hsum₁.add hsum₂)
  calc
    _ ≤ (∑' p : ι × ι, (b p.1*a p.2+a p.1*b p.2)) :=
      hf.tsum_le_tsum hle (hsum₁.add hsum₂)
    _ = _ := by
      rw [hsum₁.tsum_add hsum₂, nonneg_product_tsum b a hb ha hb₀ ha₀,
        nonneg_product_tsum a b ha hb ha₀ hb₀]
      change _ = 2*(∑' i, b i)*(∑' i, a i)
      ring

end ATUF.Winding
#print axioms ATUF.Winding.nonneg_product_tsum
#print axioms ATUF.Winding.square_tail_union

namespace ATUF.Winding

theorem int_tsum_axis_halves (f : ℤ → ℝ) (hf : Summable f) :
    (∑' z : ℤ, f z) = (∑' n : ℕ, f (Int.ofNat n)) + ∑' n : ℕ, f (Int.negSucc n) := by
  let e := Equiv.intEquivNatSumNat.symm
  have hl := hf.comp_injective (e.injective.comp Sum.inl_injective)
  have hr := hf.comp_injective (e.injective.comp Sum.inr_injective)
  calc
    _ = ∑' j : ℕ ⊕ ℕ, f (e j) := (e.tsum_eq f).symm
    _ = _ := Summable.tsum_sum hl hr

theorem nat_tsum_cutoff (f : ℕ → ℝ) (hf : Summable f) (K : ℕ)
    (h : ∀ i < K, f i = 0) :
    (∑' i, f i) = ∑' i, f (i+K) := by
  have hz : ∑ i ∈ Finset.range K, f i = 0 :=
    Finset.sum_eq_zero (fun i hi => h i (Finset.mem_range.mp hi))
  have hs := hf.sum_add_tsum_nat_add K
  rw [hz, zero_add] at hs
  exact hs.symm

noncomputable def axisGaussian (z : ℤ) : ℝ := Real.exp (-(3/20 : ℝ)*(z : ℝ)^2)

theorem integer_gaussian_two_sided_tail :
    (∑' z : ℤ, if 25 ≤ z ∨ z ≤ -25 then axisGaussian z else 0) ≤ 4*(1/2 : ℝ)^93 := by
  let f := fun z : ℤ => if 25 ≤ z ∨ z ≤ -25 then axisGaussian z else 0
  have hg : Summable axisGaussian := summable_integer_gaussian _ (by norm_num)
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ _ hg
    · intro z
      dsimp [f]
      split <;> simp [axisGaussian, Real.exp_nonneg]
    · intro z
      dsimp [f]
      split
      · exact le_rfl
      · unfold axisGaussian
        positivity
  have hl : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (show Function.Injective Int.ofNat from Int.ofNat_injective)
  have hr : Summable (fun n : ℕ => f (Int.negSucc n)) :=
    hf.comp_injective (show Function.Injective Int.negSucc from fun _ _ h => Int.negSucc.inj h)
  have left : (∑' n : ℕ, f (n : ℤ)) =
      ∑' n : ℕ, Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2) := by
    rw [nat_tsum_cutoff _ hl 25 (fun n hn => by
      have hp : ¬ (25 ≤ (n : ℤ) ∨ (n : ℤ) ≤ -25) := by omega
      simp only [f,hp,ite_false])]
    apply tsum_congr
    intro n
    unfold f
    split
    · unfold axisGaussian
      congr 1
      push_cast
      ring
    · omega
  have right : (∑' n : ℕ, f (Int.negSucc n)) =
      ∑' n : ℕ, Real.exp (-(3/20 : ℝ)*(25+(n : ℝ))^2) := by
    rw [nat_tsum_cutoff _ hr 24 (fun n hn => by
      have hp : ¬ (25 ≤ Int.negSucc n ∨ Int.negSucc n ≤ -25) := by omega
      simp only [f,hp,ite_false])]
    apply tsum_congr
    intro n
    have hp : 25 ≤ Int.negSucc (n+24) ∨ Int.negSucc (n+24) ≤ -25 := by omega
    simp only [f,hp,ite_true,axisGaussian,Int.cast_negSucc,Nat.cast_add,Nat.cast_ofNat]
    congr 1
    ring
  change (∑' z, f z) ≤ _
  rw [int_tsum_axis_halves f hf]
  change (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) ≤ _
  rw [left,right]
  linarith [cutoff_axis_tail]

theorem integer_gaussian_axis_total : (∑' z : ℤ, axisGaussian z) ≤ 15 := by
  let r : ℝ := 20/23
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hrate : Real.exp (-(3/20 : ℝ)) ≤ r := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hh : (23/20 : ℝ) ≤ Real.exp (3/20) := by
      linarith [Real.add_one_le_exp (3/20 : ℝ)]
    calc
      _ ≤ 1/(23/20 : ℝ) := one_div_le_one_div_of_le (by norm_num) hh
      _ = _ := by norm_num [r]
  have hnat (n : ℕ) : Real.exp (-(3/20 : ℝ)*(n : ℝ)^2) ≤ r^n := by
    have hs : n ≤ n^2 := by
      rw [pow_two]
      cases n with
      | zero => simp
      | succ n => simp
    have ht : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hs
    calc
      _ ≤ Real.exp ((n : ℝ)*(-(3/20 : ℝ))) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = Real.exp (-(3/20 : ℝ))^n := Real.exp_natCast_mul _ _
      _ ≤ r^n := pow_le_pow_left₀ (Real.exp_pos _).le hrate _
  have hg : Summable axisGaussian := summable_integer_gaussian _ (by norm_num)
  have hl : Summable (fun n : ℕ => axisGaussian (Int.ofNat n)) :=
    hg.comp_injective (show Function.Injective Int.ofNat from Int.ofNat_injective)
  have hs : Summable (fun n : ℕ => axisGaussian (Int.negSucc n)) :=
    hg.comp_injective (show Function.Injective Int.negSucc from fun _ _ h => Int.negSucc.inj h)
  have hleft (n : ℕ) : axisGaussian (Int.ofNat n) ≤ r^n := hnat n
  have hright (n : ℕ) : axisGaussian (Int.negSucc n) ≤ r^n*r := by
    unfold axisGaussian
    rw [Int.cast_negSucc]
    rw [show (-((n+1 : ℕ) : ℝ))^2 = ((n+1 : ℕ) : ℝ)^2 by ring]
    simpa only [pow_succ] using hnat (n+1)
  rw [int_tsum_axis_halves axisGaussian hg]
  have lb := hl.tsum_le_tsum hleft hgeo
  have rb := hs.tsum_le_tsum hright (hgeo.mul_right r)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1] at rb
  rw [tsum_geometric_of_lt_one hr0 hr1] at lb
  norm_num [r] at lb rb
  change (∑' n : ℕ, axisGaussian (n : ℤ)) + (∑' n : ℕ, axisGaussian (Int.negSucc n)) ≤ 15
  linarith

set_option maxRecDepth 4000 in
theorem weighted_gaussian_box_tail :
    8000 * (∑' p : ℤ × ℤ,
      if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25)
      then axisGaussian p.1*axisGaussian p.2 else 0) < (1/10^20 : ℝ) := by
  let P := fun z : ℤ => 25 ≤ z ∨ z ≤ -25
  have hsum : Summable axisGaussian := summable_integer_gaussian _ (by norm_num)
  have hnon (z : ℤ) : 0 ≤ axisGaussian z := by unfold axisGaussian; positivity
  have h := square_tail_union axisGaussian P hsum hnon
  have hA : 0 ≤ ∑' z : ℤ, axisGaussian z := tsum_nonneg hnon
  have hle := mul_le_mul integer_gaussian_two_sided_tail integer_gaussian_axis_total hA
    (show 0 ≤ 4*(1/2 : ℝ)^93 by positivity)
  change 8000 * (∑' p : ℤ × ℤ, if P p.1 ∨ P p.2 then axisGaussian p.1*axisGaussian p.2 else 0) < _
  let B := ∑' z : ℤ, if P z then axisGaussian z else 0
  let A := ∑' z : ℤ, axisGaussian z
  change B*A ≤ _ at hle
  calc
    _ ≤ 8000*(2*B*A) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16000*(B*A) := by ring
    _ ≤ 16000*(4*(1/2 : ℝ)^93*15) := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ < _ := by norm_num

end ATUF.Winding
#print axioms ATUF.Winding.int_tsum_axis_halves
#print axioms ATUF.Winding.nat_tsum_cutoff
#print axioms ATUF.Winding.integer_gaussian_two_sided_tail
#print axioms ATUF.Winding.integer_gaussian_axis_total
#print axioms ATUF.Winding.weighted_gaussian_box_tail

namespace ATUF.Winding

def outsideWindingBox (p : ℤ × ℤ) : Prop :=
  (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25)

instance (p : ℤ × ℤ) : Decidable (outsideWindingBox p) := by
  unfold outsideWindingBox
  infer_instance

theorem outside_latticeQ_lower (p : ℤ × ℤ) (h : outsideWindingBox p) : 625 ≤ latticeQ p := by
  have force (z : ℤ) (hz : 25 ≤ z ∨ z ≤ -25) : 625 ≤ (z : ℝ)^2 := by
    rcases hz with h | h
    · have hr : (25 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (z : ℝ)+25 by linarith)]
    · have hr : (z : ℝ) ≤ -25 := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 25-(z : ℝ) by linarith)]
  unfold outsideWindingBox at h
  unfold latticeQ
  rcases h with h | h
  · linarith [force p.1 h, sq_nonneg (p.2 : ℝ)]
  · linarith [force p.2 h, sq_nonneg (p.1 : ℝ)]

theorem weighted_moment_box_tail (a w : ℤ × ℤ → ℝ)
    (ha0 : ∀ p, 0 ≤ a p) (hw0 : ∀ p, 0 ≤ w p)
    (ha : ∀ p, outsideWindingBox p → a p ≤ (latticeQ p)^2)
    (hw : ∀ p, outsideWindingBox p → w p ≤ latticeQ p) :
    (∑' p, if outsideWindingBox p then
      w p*a p*Real.exp (-(3/10 : ℝ)*latticeQ p) else 0) < (1/10^20 : ℝ) := by
  let f := fun p => if outsideWindingBox p then
    w p*a p*Real.exp (-(3/10 : ℝ)*latticeQ p) else 0
  let g := fun p : ℤ × ℤ => if outsideWindingBox p then
    8000*(axisGaussian p.1*axisGaussian p.2) else 0
  have hf0 (p : ℤ × ℤ) : 0 ≤ f p := by
    unfold f
    split
    · exact mul_nonneg (mul_nonneg (hw0 p) (ha0 p)) (Real.exp_pos _).le
    · exact le_rfl
  have hg : Summable g := by
    have gs := summable_integer_gaussian (3/20 : ℝ) (by norm_num)
    have hn (z : ℤ) : 0 ≤ axisGaussian z := by unfold axisGaussian; positivity
    have hp := (gs.mul_of_nonneg gs hn hn).mul_left (8000 : ℝ)
    apply Summable.of_nonneg_of_le _ _ hp
    · intro p
      unfold g
      split
      · exact mul_nonneg (by norm_num) (mul_nonneg (hn p.1) (hn p.2))
      · exact le_rfl
    · intro p
      unfold g
      split
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (mul_nonneg (hn p.1) (hn p.2))
  have hle (p : ℤ × ℤ) : f p ≤ g p := by
    by_cases h : outsideWindingBox p
    · simp only [f,g,h,ite_true]
      have hq : 1 ≤ latticeQ p := by linarith [outside_latticeQ_lower p h]
      calc
        _ ≤ (latticeQ p)^3 * Real.exp (-(3/10 : ℝ)*latticeQ p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hh := mul_le_mul (hw p h) (ha p h) (ha0 p) (show 0 ≤ latticeQ p by linarith)
          nlinarith
        _ ≤ 8000 * Real.exp (-(3/20 : ℝ)*latticeQ p) := cubic_heat_tail_envelope _ hq
        _ = _ := by
          unfold axisGaussian latticeQ
          rw [← Real.exp_add]
          congr 2
          ring
    · simp [f,g,h]
  have hf := Summable.of_nonneg_of_le hf0 hle hg
  apply (hf.tsum_le_tsum hle hg).trans_lt
  have heq : (∑' p, g p) = 8000*(∑' p : ℤ × ℤ,
    if outsideWindingBox p then axisGaussian p.1*axisGaussian p.2 else 0) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    by_cases h : outsideWindingBox p <;> simp [g,h]
  rw [heq]
  exact weighted_gaussian_box_tail

inductive SaddleMoment where
  | mass | shearSquare | shearSecond | stretchSquare | stretchSecond

noncomputable def saddleFactor (k : SaddleMoment) (p : ℤ × ℤ) : ℝ :=
  match k with
  | .mass => 1
  | .shearSquare => (2*(p.1 : ℝ)*(p.2 : ℝ))^2
  | .shearSecond => 2*(p.2 : ℝ)^2
  | .stretchSquare => ((p.2 : ℝ)^2-(p.1 : ℝ)^2)^2
  | .stretchSecond => latticeQ p

noncomputable def saddleWeight (withWinding : Bool) (p : ℤ × ℤ) : ℝ :=
  if withWinding then |Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ)| else 1

theorem saddle_moment_explicit_tail (k : SaddleMoment) (withWinding : Bool) :
    (∑' p, if outsideWindingBox p then saddleWeight withWinding p*saddleFactor k p*
      Real.exp (-(3/10 : ℝ)*latticeQ p) else 0) < (1/10^20 : ℝ) := by
  apply weighted_moment_box_tail
  · intro p
    cases k <;> simp only [saddleFactor, latticeQ] <;> positivity
  · intro p
    cases withWinding <;> simp only [saddleWeight, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  · intro p hp
    have hl := outside_latticeQ_lower p hp
    have hq : 0 ≤ latticeQ p := by linarith
    have hsq : latticeQ p ≤ (latticeQ p)^2 := by
      nlinarith [mul_nonneg hq (show 0 ≤ latticeQ p-1 by linarith)]
    cases k
    · simp only [saddleFactor]
      linarith
    · simp only [saddleFactor]
      have hh : |2*(p.1 : ℝ)*(p.2 : ℝ)| ≤ latticeQ p := by
        apply abs_le.mpr
        unfold latticeQ
        constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ)+(p.2 : ℝ)), sq_nonneg ((p.1 : ℝ)-(p.2 : ℝ))]
      rw [← sq_abs (2*(p.1 : ℝ)*(p.2 : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    · simp only [saddleFactor]
      have h : (p.2 : ℝ)^2 ≤ latticeQ p := by unfold latticeQ; nlinarith [sq_nonneg (p.1 : ℝ)]
      nlinarith [mul_nonneg hq (show 0 ≤ latticeQ p-2 by linarith)]
    · simp only [saddleFactor]
      have hh : |(p.2 : ℝ)^2-(p.1 : ℝ)^2| ≤ latticeQ p := by
        apply abs_le.mpr
        unfold latticeQ
        constructor <;> nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      rw [← sq_abs ((p.2 : ℝ)^2-(p.1 : ℝ)^2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    · exact hsq
  · intro p hp
    cases withWinding
    · simp only [saddleWeight, Bool.false_eq_true, ite_false]
      linarith [outside_latticeQ_lower p hp]
    · exact log_winding_le_latticeQ p

end ATUF.Winding
#print axioms ATUF.Winding.outside_latticeQ_lower
#print axioms ATUF.Winding.weighted_moment_box_tail
#print axioms ATUF.Winding.saddle_moment_explicit_tail

namespace ATUF.Winding

def heatFixedLo : ℕ → ℕ
  | 0 => 1000000000000
  | n+1 => heatFixedLo n * 7408182206 / 10000000000

def heatFixedHi : ℕ → ℕ
  | 0 => 1000000000000
  | n+1 => (heatFixedHi n * 7408182208 + 9999999999) / 10000000000

theorem heatFixedLo_sound (n : ℕ) :
    (heatFixedLo n : ℝ) / 1000000000000 ≤ (0.7408182206 : ℝ)^n := by
  induction n with
  | zero => norm_num [heatFixedLo]
  | succ n ih =>
    have hi := Nat.div_mul_le_self (heatFixedLo n * 7408182206) 10000000000
    have hr : (heatFixedLo (n+1) : ℝ) * 10000000000 ≤
        (heatFixedLo n : ℝ) * 7408182206 := by
      exact_mod_cast hi
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ (0.7408182206 : ℝ) by norm_num)
    linarith

theorem heatFixedHi_sound (n : ℕ) :
    (0.7408182208 : ℝ)^n ≤ (heatFixedHi n : ℝ) / 1000000000000 := by
  induction n with
  | zero => norm_num [heatFixedHi]
  | succ n ih =>
    have ceil (a : ℕ) : a ≤ ((a + 9999999999) / 10000000000) * 10000000000 := by omega
    have hr : (heatFixedHi n : ℝ) * 7408182208 ≤
        (heatFixedHi (n+1) : ℝ) * 10000000000 := by
      exact_mod_cast ceil (heatFixedHi n * 7408182208)
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ (0.7408182208 : ℝ) by norm_num)
    linarith

end ATUF.Winding
#print axioms ATUF.Winding.heatFixedLo_sound
#print axioms ATUF.Winding.heatFixedHi_sound

namespace ATUF.Winding

def fixedLogLo : Array ℕ := #[0, 0, 693146, 1098611, 1386293, 1609436, 1791758, 1945909, 2079440, 2197223, 2302584, 2397894, 2484905, 2564948, 2639056, 2708049, 2772587, 2833212, 2890370, 2944437, 2995731, 3044521, 3091041, 3135493, 3178052]

def fixedLogWeight (upper weighted : Bool) (g : ℕ) : ℕ :=
  if !weighted then 1000000 else
  if g < 2 then 0 else fixedLogLo[g]! + (if upper then 3 else 0)

def fixedMomentFactor (k m n : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => (2*m*n)^2
  | 2 => 2*n^2
  | 3 => (m^2-n^2)^2+(n^2-m^2)^2
  | _ => m^2+n^2

def fixedBoxTerm (heat : ℕ → ℕ) (upper weighted : Bool) (k i j : ℕ) : ℕ :=
  let m := ((i : ℤ)-24).natAbs
  let n := ((j : ℤ)-24).natAbs
  let q := m^2+n^2
  if q = 0 then 0 else
    fixedMomentFactor k m n * heat q * fixedLogWeight upper weighted (m.gcd n)

def fixedBoxSum (heat : ℕ → ℕ) (upper weighted : Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, fixedBoxTerm heat upper weighted k i j

def fixedBoxEndpoints : List (ℕ × ℕ) :=
  (List.range 10).map fun k =>
    let w := k%2 == 1
    (fixedBoxSum heatFixedLo false w (k/2), fixedBoxSum heatFixedHi true w (k/2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixedBoxEndpoints_exact : fixedBoxEndpoints =
    [(9471975507584000000,9471975524420000000),
     (1465303252433533608,1465308988750666940),
     (116355282532448000000,116356435723344000000),
     (26473848016424145216,26474667407123549904),
     (34906584988532000000,34906587944624000000),
     (9481346712732418892,9481382786135387180),
     (116355282569956000000,116355743662280000000),
     (53411939420295505100,53412369426716557556),
     (34906584988532000000,34906587944624000000),
     (9481346712732418892,9481382786135387180)] := by
  decide +native

end ATUF.Winding
#print axioms ATUF.Winding.fixedBoxEndpoints_exact

namespace ATUF.Winding

set_option maxRecDepth 4000 in
theorem heat_base_enclosure :
    (0.7408182206 : ℝ) ≤ Real.exp (-(3/10 : ℝ)) ∧
      Real.exp (-(3/10 : ℝ)) ≤ 0.7408182208 := by
  have h := abs_le.mp (Real.exp_bound (x := -(3/10 : ℝ)) (by norm_num)
    (n := 10) (by norm_num))
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1,h.2]

theorem heat_weight_enclosure (q : ℕ) :
    (0.7408182206 : ℝ)^q ≤ Real.exp (-(3/10 : ℝ)*(q : ℝ)) ∧
      Real.exp (-(3/10 : ℝ)*(q : ℝ)) ≤ (0.7408182208 : ℝ)^q := by
  rw [mul_comm, Real.exp_natCast_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) heat_base_enclosure.1 q,
    pow_le_pow_left₀ (Real.exp_pos _).le heat_base_enclosure.2 q⟩

theorem log_enclosure_from_quarters (g l u a b : ℝ) (hg : 0 < g)
    (_ha0 : 0 ≤ a) (hl : Real.exp (l/4) ≤ a) (hu : b ≤ Real.exp (u/4))
    (hb0 : 0 ≤ b) (ha : a^4 ≤ g) (hb : g ≤ b^4) :
    l ≤ Real.log g ∧ Real.log g ≤ u := by
  have exp4 (x : ℝ) : Real.exp x = Real.exp (x/4)^4 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  refine ⟨(Real.le_log_iff_exp_le hg).mpr ?_, (Real.log_le_iff_le_exp hg).mpr ?_⟩
  · rw [exp4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hl 4).trans ha
  · rw [exp4]
    exact hb.trans (pow_le_pow_left₀ hb0 hu 4)

set_option maxRecDepth 4000 in
theorem log_2_enclosure : (0.693146 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693149 := by
  apply log_enclosure_from_quarters 2 0.693146 0.693149 1.189206940 1.189207385 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (0.693146 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (0.693149 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_3_enclosure : (1.098611 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098614 := by
  apply log_enclosure_from_quarters 3 1.098611 1.098614 1.316073801 1.316074294 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (1.098611 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (1.098614 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_4_enclosure : (1.386293 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 1.386296 := by
  apply log_enclosure_from_quarters 4 1.386293 1.386296 1.414213322 1.414213852 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (1.386293 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (1.386296 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_5_enclosure : (1.609436 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609439 := by
  apply log_enclosure_from_quarters 5 1.609436 1.609439 1.495348424 1.495348985 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (1.609436 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (1.609439 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_6_enclosure : (1.791758 : ℝ) ≤ Real.log 6 ∧ Real.log 6 ≤ 1.791761 := by
  apply log_enclosure_from_quarters 6 1.791758 1.791761 1.565084293 1.565084880 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (1.791758 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (1.791761 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_7_enclosure : (1.945909 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1.945912 := by
  apply log_enclosure_from_quarters 7 1.945909 1.945912 1.626576328 1.626576938 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (1.945909 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (1.945912 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_8_enclosure : (2.079440 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ 2.079443 := by
  apply log_enclosure_from_quarters 8 2.079440 2.079443 1.681792506 1.681793137 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.079440 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.079443 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_9_enclosure : (2.197223 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ 2.197226 := by
  apply log_enclosure_from_quarters 9 2.197223 2.197226 1.732050466 1.732051116 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.197223 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.197226 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_10_enclosure : (2.302584 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302587 := by
  apply log_enclosure_from_quarters 10 2.302584 2.302587 1.778279167 1.778279834 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.302584 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.302587 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_11_enclosure : (2.397894 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2.397897 := by
  apply log_enclosure_from_quarters 11 2.397894 2.397897 1.821159997 1.821160680 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.397894 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.397897 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_12_enclosure : (2.484905 : ℝ) ≤ Real.log 12 ∧ Real.log 12 ≤ 2.484908 := by
  apply log_enclosure_from_quarters 12 2.484905 2.484908 1.861209334 1.861210032 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.484905 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.484908 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_13_enclosure : (2.564948 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 2.564951 := by
  apply log_enclosure_from_quarters 13 2.564948 2.564951 1.898828600 1.898829312 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.564948 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.564951 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_14_enclosure : (2.639056 : ℝ) ≤ Real.log 14 ∧ Real.log 14 ≤ 2.639059 := by
  apply log_enclosure_from_quarters 14 2.639056 2.639059 1.934336099 1.934336824 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.639056 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.639059 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_15_enclosure : (2.708049 : ℝ) ≤ Real.log 15 ∧ Real.log 15 ≤ 2.708052 := by
  apply log_enclosure_from_quarters 15 2.708049 2.708052 1.967989376 1.967990114 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.708049 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.708052 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_16_enclosure : (2.772587 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ 2.772590 := by
  apply log_enclosure_from_quarters 16 2.772587 2.772590 1.999999569 2.000000319 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.772587 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.772590 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_17_enclosure : (2.833212 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 2.833215 := by
  apply log_enclosure_from_quarters 17 2.833212 2.833215 2.030542844 2.030543605 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.833212 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.833215 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_18_enclosure : (2.890370 : ℝ) ≤ Real.log 18 ∧ Real.log 18 ≤ 2.890373 := by
  apply log_enclosure_from_quarters 18 2.890370 2.890373 2.059766691 2.059767464 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.890370 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.890373 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_19_enclosure : (2.944437 : ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ 2.944440 := by
  apply log_enclosure_from_quarters 19 2.944437 2.944440 2.087797113 2.087797896 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.944437 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.944440 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_20_enclosure : (2.995731 : ℝ) ≤ Real.log 20 ∧ Real.log 20 ≤ 2.995734 := by
  apply log_enclosure_from_quarters 20 2.995731 2.995734 2.114742190 2.114742983 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (2.995731 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (2.995734 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_21_enclosure : (3.044521 : ℝ) ≤ Real.log 21 ∧ Real.log 21 ≤ 3.044524 := by
  apply log_enclosure_from_quarters 21 3.044521 3.044524 2.140694758 2.140695561 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (3.044521 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (3.044524 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_22_enclosure : (3.091041 : ℝ) ≤ Real.log 22 ∧ Real.log 22 ≤ 3.091044 := by
  apply log_enclosure_from_quarters 22 3.091041 3.091044 2.165736377 2.165737189 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (3.091041 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (3.091044 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_23_enclosure : (3.135493 : ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ 3.135496 := by
  apply log_enclosure_from_quarters 23 3.135493 3.135496 2.189938370 2.189939191 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (3.135493 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (3.135496 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

set_option maxRecDepth 4000 in
theorem log_24_enclosure : (3.178052 : ℝ) ≤ Real.log 24 ∧ Real.log 24 ≤ 3.178055 := by
  apply log_enclosure_from_quarters 24 3.178052 3.178055 2.213363333 2.213364163 <;> norm_num
  · have h := abs_le.mp (Real.exp_bound (x := (3.178052 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.2]
  · have h := abs_le.mp (Real.exp_bound (x := (3.178055 : ℝ)/4) (by norm_num) (n := 12) (by norm_num))
    norm_num [Finset.sum_range_succ] at h
    linarith [h.1]

end ATUF.Winding
#print axioms ATUF.Winding.heat_base_enclosure
#print axioms ATUF.Winding.heat_weight_enclosure
#print axioms ATUF.Winding.log_enclosure_from_quarters
#print axioms ATUF.Winding.log_2_enclosure
#print axioms ATUF.Winding.log_3_enclosure
#print axioms ATUF.Winding.log_4_enclosure
#print axioms ATUF.Winding.log_5_enclosure
#print axioms ATUF.Winding.log_6_enclosure
#print axioms ATUF.Winding.log_7_enclosure
#print axioms ATUF.Winding.log_8_enclosure
#print axioms ATUF.Winding.log_9_enclosure
#print axioms ATUF.Winding.log_10_enclosure
#print axioms ATUF.Winding.log_11_enclosure
#print axioms ATUF.Winding.log_12_enclosure
#print axioms ATUF.Winding.log_13_enclosure
#print axioms ATUF.Winding.log_14_enclosure
#print axioms ATUF.Winding.log_15_enclosure
#print axioms ATUF.Winding.log_16_enclosure
#print axioms ATUF.Winding.log_17_enclosure
#print axioms ATUF.Winding.log_18_enclosure
#print axioms ATUF.Winding.log_19_enclosure
#print axioms ATUF.Winding.log_20_enclosure
#print axioms ATUF.Winding.log_21_enclosure
#print axioms ATUF.Winding.log_22_enclosure
#print axioms ATUF.Winding.log_23_enclosure
#print axioms ATUF.Winding.log_24_enclosure

namespace ATUF.Winding

set_option maxHeartbeats 800000 in
theorem fixed_log_sound (g : ℕ) (hg : 1 ≤ g) (hg' : g ≤ 24) :
    (fixedLogWeight false true g : ℝ)/1000000 ≤ Real.log (g : ℝ) ∧
    Real.log (g : ℝ) ≤ (fixedLogWeight true true g : ℝ)/1000000 := by
  interval_cases g <;> norm_num [fixedLogWeight, fixedLogLo] <;> first
  | (have h := log_2_enclosure; norm_num at h; exact h)
  | (have h := log_3_enclosure; norm_num at h; exact h)
  | (have h := log_4_enclosure; norm_num at h; exact h)
  | (have h := log_5_enclosure; norm_num at h; exact h)
  | (have h := log_6_enclosure; norm_num at h; exact h)
  | (have h := log_7_enclosure; norm_num at h; exact h)
  | (have h := log_8_enclosure; norm_num at h; exact h)
  | (have h := log_9_enclosure; norm_num at h; exact h)
  | (have h := log_10_enclosure; norm_num at h; exact h)
  | (have h := log_11_enclosure; norm_num at h; exact h)
  | (have h := log_12_enclosure; norm_num at h; exact h)
  | (have h := log_13_enclosure; norm_num at h; exact h)
  | (have h := log_14_enclosure; norm_num at h; exact h)
  | (have h := log_15_enclosure; norm_num at h; exact h)
  | (have h := log_16_enclosure; norm_num at h; exact h)
  | (have h := log_17_enclosure; norm_num at h; exact h)
  | (have h := log_18_enclosure; norm_num at h; exact h)
  | (have h := log_19_enclosure; norm_num at h; exact h)
  | (have h := log_20_enclosure; norm_num at h; exact h)
  | (have h := log_21_enclosure; norm_num at h; exact h)
  | (have h := log_22_enclosure; norm_num at h; exact h)
  | (have h := log_23_enclosure; norm_num at h; exact h)
  | (have h := log_24_enclosure; norm_num at h; exact h)

theorem box_coordinate_natAbs_le (i : ℕ) (hi : i < 49) : ((i : ℤ)-24).natAbs ≤ 24 := by
  omega

theorem box_nonzero_gcd_bounds (m n : ℕ) (hm : m ≤ 24) (hn : n ≤ 24)
    (hq : m^2+n^2 ≠ 0) : 1 ≤ m.gcd n ∧ m.gcd n ≤ 24 := by
  have hp : m ≠ 0 ∨ n ≠ 0 := by
    by_cases hz : m = 0
    · right
      intro hn0
      exact hq (by simp [hz,hn0])
    · exact Or.inl hz
  have hg0 : m.gcd n ≠ 0 := by
    intro h
    have hm0 : m = 0 := by simpa [h] using Nat.gcd_dvd_left m n
    have hn0 : n = 0 := by simpa [h] using Nat.gcd_dvd_right m n
    exact hq (by simp [hm0,hn0])
  have hpos : 0 < m.gcd n := by omega
  refine ⟨hpos, ?_⟩
  by_cases hs : 0 < m
  · exact (Nat.le_of_dvd hs (Nat.gcd_dvd_left m n)).trans hm
  · have hs' : 0 < n := by omega
    exact (Nat.le_of_dvd hs' (Nat.gcd_dvd_right m n)).trans hn

noncomputable def realBoxTerm (weighted : Bool) (k i j : ℕ) : ℝ :=
  let m := ((i : ℤ)-24).natAbs
  let n := ((j : ℤ)-24).natAbs
  let q := m^2+n^2
  if q = 0 then 0 else
    (fixedMomentFactor k m n : ℝ) * (if weighted then Real.log (m.gcd n : ℝ) else 1) *
      Real.exp (-(3/10 : ℝ)*(q : ℝ))

theorem fixedBoxTerm_sound (weighted : Bool) (k i j : ℕ) (hi : i < 49) (hj : j < 49) :
    (fixedBoxTerm heatFixedLo false weighted k i j : ℝ)/1000000000000000000 ≤
      realBoxTerm weighted k i j ∧
    realBoxTerm weighted k i j ≤
      (fixedBoxTerm heatFixedHi true weighted k i j : ℝ)/1000000000000000000 := by
  let m := ((i : ℤ)-24).natAbs
  let n := ((j : ℤ)-24).natAbs
  let q := m^2+n^2
  let a := (fixedMomentFactor k m n : ℝ)
  let W := if weighted then Real.log (m.gcd n : ℝ) else 1
  have ha : 0 ≤ a := by unfold a; positivity
  by_cases hq : q = 0
  · norm_num [fixedBoxTerm,realBoxTerm,show ((i : ℤ)-24).natAbs^2+((j : ℤ)-24).natAbs^2 = 0 from hq]
  have hg := box_nonzero_gcd_bounds m n (box_coordinate_natAbs_le i hi) (box_coordinate_natAbs_le j hj) hq
  have hW : (fixedLogWeight false weighted (m.gcd n) : ℝ)/1000000 ≤ W ∧
      W ≤ (fixedLogWeight true weighted (m.gcd n) : ℝ)/1000000 := by
    cases weighted
    · norm_num [W,fixedLogWeight]
    · exact fixed_log_sound _ hg.1 hg.2
  have hl := (heatFixedLo_sound q).trans (heat_weight_enclosure q).1
  have hu := (heat_weight_enclosure q).2.trans (heatFixedHi_sound q)
  have h0 : 0 ≤ W := le_trans (by positivity) hW.1
  have l := mul_le_mul (mul_le_mul_of_nonneg_left hW.1 ha) hl (by positivity) (mul_nonneg ha h0)
  have u := mul_le_mul (mul_le_mul_of_nonneg_left hW.2 ha) hu (Real.exp_pos _).le (by positivity)
  simp only [fixedBoxTerm,realBoxTerm,show ((i : ℤ)-24).natAbs^2+((j : ℤ)-24).natAbs^2 ≠ 0 from hq,ite_false,Nat.cast_mul]
  constructor <;> dsimp [a,W,q,m,n] at l u ⊢ <;> nlinarith only [l,u]

theorem fixedBoxSum_sound (weighted : Bool) (k : ℕ) :
    (fixedBoxSum heatFixedLo false weighted k : ℝ)/1000000000000000000 ≤
      (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, realBoxTerm weighted k i j) ∧
    (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, realBoxTerm weighted k i j) ≤
      (fixedBoxSum heatFixedHi true weighted k : ℝ)/1000000000000000000 := by
  simp only [fixedBoxSum, Nat.cast_sum, Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact (fixedBoxTerm_sound weighted k i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).1
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact (fixedBoxTerm_sound weighted k i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).2

end ATUF.Winding
#print axioms ATUF.Winding.fixed_log_sound
#print axioms ATUF.Winding.box_coordinate_natAbs_le
#print axioms ATUF.Winding.box_nonzero_gcd_bounds
#print axioms ATUF.Winding.fixedBoxTerm_sound
#print axioms ATUF.Winding.fixedBoxSum_sound

namespace ATUF.Winding

theorem sum_integer_axis_box (f : ℤ → ℝ) :
    (∑ i ∈ Finset.range 49, f ((i : ℤ)-24)) = ∑ z ∈ Finset.Icc (-24 : ℤ) 24, f z := by
  apply Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)-24)
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    omega
  · intro z hz
    have h := Finset.mem_Icc.mp hz
    refine ⟨(z+24).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro i _
    rfl

theorem sum_integer_square_box (f : ℤ × ℤ → ℝ) :
    (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) =
      ∑ p ∈ (Finset.Icc (-24 : ℤ) 24 ×ˢ Finset.Icc (-24 : ℤ) 24), f p := by
  rw [Finset.sum_product]
  calc
    _ = ∑ i ∈ Finset.range 49, ∑ z ∈ Finset.Icc (-24 : ℤ) 24, f ((i : ℤ)-24,z) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_integer_axis_box (fun z => f ((i : ℤ)-24,z))
    _ = _ := sum_integer_axis_box (fun z => ∑ w ∈ Finset.Icc (-24 : ℤ) 24, f (z,w))

theorem real_lattice_box_plus_tail (f : ℤ × ℤ → ℝ) (hs : Summable f) :
    (∑' p, f p) =
      (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) +
      ∑' p : ℤ × ℤ,
        if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0 := by
  let s := Finset.Icc (-24 : ℤ) 24 ×ˢ Finset.Icc (-24 : ℤ) 24
  have hmem (p : ℤ × ℤ) : p ∉ s ↔
      (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) := by
    simp only [s, Finset.mem_product, Finset.mem_Icc]
    omega
  rw [sum_integer_square_box]
  have h := (hs.sum_add_tsum_compl (s := s)).symm
  rw [tsum_subtype] at h
  simpa only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, hmem] using h

set_option maxRecDepth 4000 in
theorem full_moment_enclosed_by_box {f : ℤ × ℤ → ℝ} (hs : Summable f)
    (lo hi δ : ℝ)
    (hlo : lo ≤ ∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24))
    (hhi : (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, f ((i : ℤ)-24,(j : ℤ)-24)) ≤ hi)
    (hf : ∀ p, 0 ≤ f p)
    (htail : (∑' p : ℤ × ℤ,
        if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0) < δ) :
    lo ≤ (∑' p, f p) ∧ (∑' p, f p) < hi+δ := by
  have hnon : 0 ≤ ∑' p : ℤ × ℤ,
      if (25 ≤ p.1 ∨ p.1 ≤ -25) ∨ (25 ≤ p.2 ∨ p.2 ≤ -25) then f p else 0 := by
    apply tsum_nonneg
    intro p
    split
    · exact hf p
    · exact le_rfl
  rw [real_lattice_box_plus_tail f hs]
  constructor
  · simpa only [add_zero] using add_le_add hlo hnon
  · exact add_lt_add_of_le_of_lt hhi htail

end ATUF.Winding
#print axioms ATUF.Winding.sum_integer_axis_box
#print axioms ATUF.Winding.sum_integer_square_box
#print axioms ATUF.Winding.real_lattice_box_plus_tail
#print axioms ATUF.Winding.full_moment_enclosed_by_box

namespace ATUF.Winding

def saddleMomentIndex : SaddleMoment → ℕ
  | .mass => 0
  | .shearSquare => 1
  | .shearSecond => 2
  | .stretchSquare => 3
  | .stretchSecond => 4

theorem int_natAbs_sq_real (z : ℤ) : (z.natAbs : ℝ)^2 = (z : ℝ)^2 := by
  simpa only [Int.cast_pow, Int.cast_natCast] using
    congrArg (fun v : ℤ => (v : ℝ)) (Int.natAbs_sq z)

theorem nat_sub_square_real (a b : ℕ) :
    (((a-b)^2+(b-a)^2 : ℕ) : ℝ) = ((a : ℝ)-(b : ℝ))^2 := by
  rcases le_total a b with h | h
  · simp only [Nat.sub_eq_zero_of_le h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      Nat.cast_pow, Nat.cast_sub h]
    ring
  · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

theorem fixed_factor_matches (k : SaddleMoment) (p : ℤ × ℤ) :
    (fixedMomentFactor (saddleMomentIndex k) p.1.natAbs p.2.natAbs : ℝ) = saddleFactor k p := by
  cases k
  · norm_num [fixedMomentFactor,saddleMomentIndex,saddleFactor]
  · simp only [fixedMomentFactor,saddleMomentIndex,saddleFactor, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 4*(p.1.natAbs : ℝ)^2*(p.2.natAbs : ℝ)^2 := by ring
      _ = _ := by rw [int_natAbs_sq_real, int_natAbs_sq_real]; ring
  · simp only [fixedMomentFactor,saddleMomentIndex,saddleFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [int_natAbs_sq_real]
  · simp only [fixedMomentFactor,saddleMomentIndex,saddleFactor]
    rw [nat_sub_square_real]
    push_cast
    rw [int_natAbs_sq_real, int_natAbs_sq_real]
    ring
  · simp only [fixedMomentFactor,saddleMomentIndex,saddleFactor,latticeQ,Nat.cast_add,Nat.cast_pow]
    rw [int_natAbs_sq_real, int_natAbs_sq_real]

theorem log_nat_abs (n : ℕ) : |Real.log (n : ℝ)| = Real.log (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n => apply abs_of_nonneg; apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

noncomputable def concreteMoment (k : SaddleMoment) (weighted : Bool) (p : ℤ × ℤ) : ℝ :=
  if p=(0,0) then 0 else
    saddleWeight weighted p*saddleFactor k p*Real.exp (-(3/10 : ℝ)*latticeQ p)

theorem realBoxTerm_matches (k : SaddleMoment) (weighted : Bool) (i j : ℕ) :
    realBoxTerm weighted (saddleMomentIndex k) i j = concreteMoment k weighted ((i : ℤ)-24,(j : ℤ)-24) := by
  let p : ℤ × ℤ := ((i : ℤ)-24,(j : ℤ)-24)
  have hq : ((p.1.natAbs^2 + p.2.natAbs^2 : ℕ) : ℝ) = latticeQ p := by
    simp only [Nat.cast_add,Nat.cast_pow,int_natAbs_sq_real,latticeQ]
  have hz : p.1.natAbs^2+p.2.natAbs^2=0 ↔ p=(0,0) := by
    simp [Nat.add_eq_zero_iff, Prod.ext_iff]
  change (if p.1.natAbs^2+p.2.natAbs^2=0 then 0 else
    (fixedMomentFactor (saddleMomentIndex k) p.1.natAbs p.2.natAbs : ℝ) *
      (if weighted then Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ) else 1) *
      Real.exp (-(3/10 : ℝ)*((p.1.natAbs^2+p.2.natAbs^2 : ℕ) : ℝ))) = concreteMoment k weighted p
  simp only [hz,hq,fixed_factor_matches,concreteMoment,saddleWeight,log_nat_abs]
  split
  · rfl
  · ring

theorem saddleFactor_bounds (k : SaddleMoment) (p : ℤ × ℤ) :
    0 ≤ saddleFactor k p ∧ saddleFactor k p ≤ 2*(latticeQ p+1)^2 := by
  let q := latticeQ p
  have hq : 0 ≤ q := by unfold q latticeQ; positivity
  have hq₂ : q ≤ (q+1)^2 := by nlinarith [sq_nonneg q]
  have hqs : q^2 ≤ (q+1)^2 := by gcongr; linarith
  cases k
  · change 0 ≤ (1 : ℝ) ∧ 1 ≤ 2*(q+1)^2
    constructor <;> nlinarith [sq_nonneg q]
  · have hh : |2*(p.1 : ℝ)*(p.2 : ℝ)| ≤ q := by
      apply abs_le.mpr
      unfold q latticeQ
      constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ)+(p.2 : ℝ)), sq_nonneg ((p.1 : ℝ)-(p.2 : ℝ))]
    have h : (2*(p.1 : ℝ)*(p.2 : ℝ))^2 ≤ q^2 := by
      rw [← sq_abs (2*(p.1 : ℝ)*(p.2 : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    exact ⟨sq_nonneg _, by change (2*(p.1 : ℝ)*(p.2 : ℝ))^2 ≤ 2*(q+1)^2; nlinarith⟩
  · have h : (p.2 : ℝ)^2 ≤ q := by unfold q latticeQ; nlinarith [sq_nonneg (p.1 : ℝ)]
    change 0 ≤ 2*(p.2 : ℝ)^2 ∧ 2*(p.2 : ℝ)^2 ≤ 2*(q+1)^2
    constructor <;> nlinarith [sq_nonneg (p.2 : ℝ)]
  · have hh : |(p.2 : ℝ)^2-(p.1 : ℝ)^2| ≤ q := by
      apply abs_le.mpr
      unfold q latticeQ
      constructor <;> nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    have h : ((p.2 : ℝ)^2-(p.1 : ℝ)^2)^2 ≤ q^2 := by
      rw [← sq_abs ((p.2 : ℝ)^2-(p.1 : ℝ)^2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    exact ⟨sq_nonneg _, by change ((p.2 : ℝ)^2-(p.1 : ℝ)^2)^2 ≤ 2*(q+1)^2; nlinarith⟩
  · exact ⟨hq, by change q ≤ 2*(q+1)^2; nlinarith⟩

theorem saddleWeight_bounds (weighted : Bool) (p : ℤ × ℤ) :
    0 ≤ saddleWeight weighted p ∧ saddleWeight weighted p ≤ latticeQ p+1 := by
  cases weighted
  · change 0 ≤ (1 : ℝ) ∧ 1 ≤ latticeQ p+1
    unfold latticeQ
    constructor <;> nlinarith [sq_nonneg (p.1 : ℝ),sq_nonneg (p.2 : ℝ)]
  · refine ⟨abs_nonneg _, ?_⟩
    have h := log_winding_le_latticeQ p
    unfold saddleWeight
    simp only [ite_true]
    linarith

theorem concreteMoment_nonnegative (k : SaddleMoment) (weighted : Bool) (p : ℤ × ℤ) :
    0 ≤ concreteMoment k weighted p := by
  unfold concreteMoment
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (saddleWeight_bounds weighted p).1 (saddleFactor_bounds k p).1)
      (Real.exp_pos _).le

theorem concreteMoment_summable (k : SaddleMoment) (weighted : Bool) :
    Summable (concreteMoment k weighted) := by
  let a := fun p => if p=(0,0) then 0 else saddleWeight weighted p*saddleFactor k p
  have ha (p : ℤ × ℤ) : |a p| ≤ 2*(latticeQ p+1)^3 := by
    unfold a
    split
    · have hq : 0 ≤ latticeQ p := by unfold latticeQ; positivity
      simp only [abs_zero]
      positivity
    · have hw := saddleWeight_bounds weighted p
      have hf := saddleFactor_bounds k p
      rw [abs_of_nonneg (mul_nonneg hw.1 hf.1)]
      calc
        _ ≤ (latticeQ p+1)*(2*(latticeQ p+1)^2) :=
          mul_le_mul hw.2 hf.2 hf.1 (by unfold latticeQ; positivity)
        _ = _ := by ring
  have hs := summable_lattice_polynomial_heat a 2 (3/10) 3 (by norm_num) (by decide) (by norm_num) ha
  apply hs.congr
  intro p
  by_cases h : p=(0,0) <;> simp [a,concreteMoment,h]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem concreteMoment_enclosure (k : SaddleMoment) (weighted : Bool) :
    (fixedBoxSum heatFixedLo false weighted (saddleMomentIndex k) : ℝ)/1000000000000000000 ≤
      (∑' p, concreteMoment k weighted p) ∧
    (∑' p, concreteMoment k weighted p) <
      (fixedBoxSum heatFixedHi true weighted (saddleMomentIndex k) : ℝ)/1000000000000000000+1/10^20 := by
  have hfin := fixedBoxSum_sound weighted (saddleMomentIndex k)
  simp only [realBoxTerm_matches k weighted] at hfin
  have ht : (∑' p : ℤ × ℤ, if outsideWindingBox p then concreteMoment k weighted p else 0) < (1/10^20 : ℝ) := by
    convert saddle_moment_explicit_tail k weighted using 1
    apply tsum_congr
    intro p
    by_cases h : outsideWindingBox p
    · have hn : p ≠ (0,0) := by
        rintro rfl
        norm_num [outsideWindingBox] at h
      simp only [h,ite_true,concreteMoment,hn,ite_false]
    · simp [h]
  exact full_moment_enclosed_by_box (concreteMoment_summable k weighted) _ _ _ hfin.1 hfin.2
    (concreteMoment_nonnegative k weighted) ht

end ATUF.Winding
#print axioms ATUF.Winding.fixed_factor_matches
#print axioms ATUF.Winding.realBoxTerm_matches
#print axioms ATUF.Winding.concreteMoment_enclosure

namespace ATUF.Winding

noncomputable def momentTotal (k : SaddleMoment) (w : Bool) : ℝ := ∑' p, concreteMoment k w p

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem mass_plain_enclosed : (9 : ℝ) ≤ momentTotal .mass false ∧ momentTotal .mass false ≤ 10 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[0]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false false 0, fixedBoxSum heatFixedHi true false 0) =
    some ((9471975507584000000 : ℕ),(9471975524420000000 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false false 0 = 9471975507584000000 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true false 0 = 9471975524420000000 at hu
  have h := concreteMoment_enclosure .mass false
  change (fixedBoxSum heatFixedLo false false 0 : ℝ)/1000000000000000000 ≤ momentTotal .mass false ∧
    momentTotal .mass false < (fixedBoxSum heatFixedHi true false 0 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem mass_weighted_enclosed : (1.46 : ℝ) ≤ momentTotal .mass true ∧ momentTotal .mass true ≤ 1.47 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[1]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false true 0, fixedBoxSum heatFixedHi true true 0) =
    some ((1465303252433533608 : ℕ),(1465308988750666940 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false true 0 = 1465303252433533608 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true true 0 = 1465308988750666940 at hu
  have h := concreteMoment_enclosure .mass true
  change (fixedBoxSum heatFixedLo false true 0 : ℝ)/1000000000000000000 ≤ momentTotal .mass true ∧
    momentTotal .mass true < (fixedBoxSum heatFixedHi true true 0 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem shearSquare_plain_enclosed : (116.35 : ℝ) ≤ momentTotal .shearSquare false ∧ momentTotal .shearSquare false ≤ 116.36 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[2]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false false 1, fixedBoxSum heatFixedHi true false 1) =
    some ((116355282532448000000 : ℕ),(116356435723344000000 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false false 1 = 116355282532448000000 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true false 1 = 116356435723344000000 at hu
  have h := concreteMoment_enclosure .shearSquare false
  change (fixedBoxSum heatFixedLo false false 1 : ℝ)/1000000000000000000 ≤ momentTotal .shearSquare false ∧
    momentTotal .shearSquare false < (fixedBoxSum heatFixedHi true false 1 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem shearSquare_weighted_enclosed : (26.47 : ℝ) ≤ momentTotal .shearSquare true ∧ momentTotal .shearSquare true ≤ 26.48 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[3]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false true 1, fixedBoxSum heatFixedHi true true 1) =
    some ((26473848016424145216 : ℕ),(26474667407123549904 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false true 1 = 26473848016424145216 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true true 1 = 26474667407123549904 at hu
  have h := concreteMoment_enclosure .shearSquare true
  change (fixedBoxSum heatFixedLo false true 1 : ℝ)/1000000000000000000 ≤ momentTotal .shearSquare true ∧
    momentTotal .shearSquare true < (fixedBoxSum heatFixedHi true true 1 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem shearSecond_plain_enclosed : (34.90 : ℝ) ≤ momentTotal .shearSecond false ∧ momentTotal .shearSecond false ≤ 34.91 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[4]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false false 2, fixedBoxSum heatFixedHi true false 2) =
    some ((34906584988532000000 : ℕ),(34906587944624000000 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false false 2 = 34906584988532000000 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true false 2 = 34906587944624000000 at hu
  have h := concreteMoment_enclosure .shearSecond false
  change (fixedBoxSum heatFixedLo false false 2 : ℝ)/1000000000000000000 ≤ momentTotal .shearSecond false ∧
    momentTotal .shearSecond false < (fixedBoxSum heatFixedHi true false 2 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem shearSecond_weighted_enclosed : (9.48 : ℝ) ≤ momentTotal .shearSecond true ∧ momentTotal .shearSecond true ≤ 9.49 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[5]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false true 2, fixedBoxSum heatFixedHi true true 2) =
    some ((9481346712732418892 : ℕ),(9481382786135387180 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false true 2 = 9481346712732418892 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true true 2 = 9481382786135387180 at hu
  have h := concreteMoment_enclosure .shearSecond true
  change (fixedBoxSum heatFixedLo false true 2 : ℝ)/1000000000000000000 ≤ momentTotal .shearSecond true ∧
    momentTotal .shearSecond true < (fixedBoxSum heatFixedHi true true 2 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem stretchSquare_plain_enclosed : (116.35 : ℝ) ≤ momentTotal .stretchSquare false ∧ momentTotal .stretchSquare false ≤ 116.36 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[6]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false false 3, fixedBoxSum heatFixedHi true false 3) =
    some ((116355282569956000000 : ℕ),(116355743662280000000 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false false 3 = 116355282569956000000 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true false 3 = 116355743662280000000 at hu
  have h := concreteMoment_enclosure .stretchSquare false
  change (fixedBoxSum heatFixedLo false false 3 : ℝ)/1000000000000000000 ≤ momentTotal .stretchSquare false ∧
    momentTotal .stretchSquare false < (fixedBoxSum heatFixedHi true false 3 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem stretchSquare_weighted_enclosed : (53.41 : ℝ) ≤ momentTotal .stretchSquare true ∧ momentTotal .stretchSquare true ≤ 53.42 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[7]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false true 3, fixedBoxSum heatFixedHi true true 3) =
    some ((53411939420295505100 : ℕ),(53412369426716557556 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false true 3 = 53411939420295505100 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true true 3 = 53412369426716557556 at hu
  have h := concreteMoment_enclosure .stretchSquare true
  change (fixedBoxSum heatFixedLo false true 3 : ℝ)/1000000000000000000 ≤ momentTotal .stretchSquare true ∧
    momentTotal .stretchSquare true < (fixedBoxSum heatFixedHi true true 3 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem stretchSecond_plain_enclosed : (34.90 : ℝ) ≤ momentTotal .stretchSecond false ∧ momentTotal .stretchSecond false ≤ 34.91 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[8]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false false 4, fixedBoxSum heatFixedHi true false 4) =
    some ((34906584988532000000 : ℕ),(34906587944624000000 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false false 4 = 34906584988532000000 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true false 4 = 34906587944624000000 at hu
  have h := concreteMoment_enclosure .stretchSecond false
  change (fixedBoxSum heatFixedLo false false 4 : ℝ)/1000000000000000000 ≤ momentTotal .stretchSecond false ∧
    momentTotal .stretchSecond false < (fixedBoxSum heatFixedHi true false 4 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem stretchSecond_weighted_enclosed : (9.48 : ℝ) ≤ momentTotal .stretchSecond true ∧ momentTotal .stretchSecond true ≤ 9.49 := by
  have ht := congrArg (fun xs : List (ℕ × ℕ) => xs[9]?) fixedBoxEndpoints_exact
  change some (fixedBoxSum heatFixedLo false true 4, fixedBoxSum heatFixedHi true true 4) =
    some ((9481346712732418892 : ℕ),(9481382786135387180 : ℕ)) at ht
  have hp := Option.some.inj ht
  have hl := congrArg (fun p : ℕ × ℕ => p.1) hp
  change fixedBoxSum heatFixedLo false true 4 = 9481346712732418892 at hl
  have hu := congrArg (fun p : ℕ × ℕ => p.2) hp
  change fixedBoxSum heatFixedHi true true 4 = 9481382786135387180 at hu
  have h := concreteMoment_enclosure .stretchSecond true
  change (fixedBoxSum heatFixedLo false true 4 : ℝ)/1000000000000000000 ≤ momentTotal .stretchSecond true ∧
    momentTotal .stretchSecond true < (fixedBoxSum heatFixedHi true true 4 : ℝ)/1000000000000000000+1/10^20 at h
  rw [hl,hu] at h
  exact ⟨le_trans (by norm_num) h.1, le_trans h.2.le (by norm_num)⟩

end ATUF.Winding
#print axioms ATUF.Winding.mass_plain_enclosed
#print axioms ATUF.Winding.mass_weighted_enclosed
#print axioms ATUF.Winding.shearSquare_plain_enclosed
#print axioms ATUF.Winding.shearSquare_weighted_enclosed
#print axioms ATUF.Winding.shearSecond_plain_enclosed
#print axioms ATUF.Winding.shearSecond_weighted_enclosed
#print axioms ATUF.Winding.stretchSquare_plain_enclosed
#print axioms ATUF.Winding.stretchSquare_weighted_enclosed
#print axioms ATUF.Winding.stretchSecond_plain_enclosed
#print axioms ATUF.Winding.stretchSecond_weighted_enclosed

namespace ATUF.Winding

-- Z is the partition sum, L the log-winding sum, D and LD the
-- squared shape-derivative sums, H and LH the second-derivative sums.
theorem covariance_numerator (Z L D LD H LH : ℝ) (hz : 0 < Z) :
    (3 / 10 : ℝ)^2 * (LD / Z - (L / Z) * (D / Z)) -
      (3 / 10 : ℝ) * (LH / Z - (L / Z) * (H / Z)) =
    (Z * (9 * LD - 30 * LH) + L * (30 * H - 9 * D)) / (100 * Z^2) := by
  field_simp [ne_of_gt hz]; ring

theorem saddle_from_enclosures
    (Z L Dₓ Dᵤ LDₓ LDᵤ H LH : ℝ)
    (hz : 9 ≤ Z) (hl0 : 0 ≤ L) (hl2 : L ≤ 2)
    (hdx : 116.35 ≤ Dₓ ∧ Dₓ ≤ 116.36)
    (hdu : 116.35 ≤ Dᵤ ∧ Dᵤ ≤ 116.36)
    (hldx : LDₓ ≤ 26.48) (hldu : 53.41 ≤ LDᵤ)
    (hh : 34.90 ≤ H ∧ H ≤ 34.91)
    (hlh : 9.48 ≤ LH ∧ LH ≤ 9.49) :
    (Z * (9 * LDₓ - 30 * LH) + L * (30 * H - 9 * Dₓ)) / (100 * Z^2) < 0 ∧
    0 < (Z * (9 * LDᵤ - 30 * LH) + L * (30 * H - 9 * Dᵤ)) / (100 * Z^2) := by
  have hz0 : 0 < Z := by linarith
  have den : 0 < 100 * Z^2 := by positivity
  have ax : 9 * LDₓ - 30 * LH ≤ -40 := by linarith [hlh.1]
  have au : 180 ≤ 9 * LDᵤ - 30 * LH := by linarith [hlh.2]
  have bx : 30 * H - 9 * Dₓ ≤ 2 := by linarith [hh.2, hdx.1]
  have bu : -2 ≤ 30 * H - 9 * Dᵤ := by linarith [hh.1, hdu.2]
  constructor
  · apply div_neg_of_neg_of_pos _ den
    linarith [mul_le_mul_of_nonneg_left ax hz0.le, mul_le_mul_of_nonneg_left bx hl0]
  · apply div_pos _ den
    linarith [mul_le_mul_of_nonneg_left au hz0.le, mul_le_mul_of_nonneg_left bu hl0]

end ATUF.Winding
#print axioms ATUF.Winding.covariance_numerator
#print axioms ATUF.Winding.saddle_from_enclosures

namespace ATUF.Winding

noncomputable def curvatureFromMoments (D H : SaddleMoment) : ℝ :=
  let Z := momentTotal .mass false
  let N := momentTotal .mass true
  ((3/10 : ℝ)^2*momentTotal D true-(3/10 : ℝ)*momentTotal H true)/Z -
    (N/Z)*(((3/10 : ℝ)^2*momentTotal D false-(3/10 : ℝ)*momentTotal H false)/Z)

theorem moment_curvature_as_fraction (D H : SaddleMoment)
    (hz : momentTotal .mass false ≠ 0) :
    curvatureFromMoments D H =
      (momentTotal .mass false * (9*momentTotal D true-30*momentTotal H true) +
        momentTotal .mass true * (30*momentTotal H false-9*momentTotal D false)) /
        (100*(momentTotal .mass false)^2) := by
  unfold curvatureFromMoments
  field_simp [hz]; ring

theorem moment_curvature_signs : curvatureFromMoments .shearSquare .shearSecond < 0 ∧
    0 < curvatureFromMoments .stretchSquare .stretchSecond := by
  have hZ := mass_plain_enclosed.1
  have hne : momentTotal .mass false ≠ 0 := by linarith
  have hL0 : 0 ≤ momentTotal .mass true := by linarith [mass_weighted_enclosed.1]
  have hL2 : momentTotal .mass true ≤ 2 := by linarith [mass_weighted_enclosed.2]
  rw [moment_curvature_as_fraction _ _ hne, moment_curvature_as_fraction _ _ hne]
  exact ⟨(saddle_from_enclosures _ _ _ _ _ _ _ _ hZ hL0 hL2
      shearSquare_plain_enclosed stretchSquare_plain_enclosed shearSquare_weighted_enclosed.2
      stretchSquare_weighted_enclosed.1 shearSecond_plain_enclosed shearSecond_weighted_enclosed).1,
    (saddle_from_enclosures _ _ _ _ _ _ _ _ hZ hL0 hL2
      shearSquare_plain_enclosed stretchSquare_plain_enclosed shearSquare_weighted_enclosed.2
      stretchSquare_weighted_enclosed.1 stretchSecond_plain_enclosed stretchSecond_weighted_enclosed).2⟩

end ATUF.Winding
#print axioms ATUF.Winding.moment_curvature_signs

namespace ATUF.Winding

-- The two applications use the same open neighborhood, with distinct bounds.
theorem heat_series_two_derivatives {ι : Type*} {s : Set ℝ} {x : ℝ}
    (f f₁ f₂ : ι → ℝ → ℝ) (a b : ι → ℝ)
    (hs : IsOpen s) (hsc : IsPreconnected s) (hx : x ∈ s)
    (ha : Summable a) (hb : Summable b)
    (hf : ∀ i y, y ∈ s → HasDerivAt (f i) (f₁ i y) y)
    (hf₁ : ∀ i y, y ∈ s → HasDerivAt (f₁ i) (f₂ i y) y)
    (hba : ∀ i y, y ∈ s → ‖f₁ i y‖ ≤ a i)
    (hbb : ∀ i y, y ∈ s → ‖f₂ i y‖ ≤ b i)
    (hf0 : Summable (fun i => f i x)) (hf₁0 : Summable (fun i => f₁ i x)) :
    HasDerivAt (fun y => deriv (fun z => ∑' i, f i z) y) (∑' i, f₂ i x) x := by
  have first (y : ℝ) (hy : y ∈ s) :
      HasDerivAt (fun z => ∑' i, f i z) (∑' i, f₁ i y) y :=
    hasDerivAt_tsum_of_isPreconnected ha hs hsc hf hba hx hf0 hy
  have second : HasDerivAt (fun y => ∑' i, f₁ i y) (∑' i, f₂ i x) x :=
    hasDerivAt_tsum_of_isPreconnected hb hs hsc hf₁ hbb hx hf₁0 hx
  apply second.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (first y hy).deriv

theorem stationary_quotient_curvature_identity (N Z N₂ Z₂ : ℝ) (hZ : Z ≠ 0) :
    (N₂*Z-N*Z₂)/Z^2 = N₂/Z - (N/Z)*(Z₂/Z) := by
  field_simp [hZ]

theorem stationary_quotient_second {s : Set ℝ} {x : ℝ}
    (N Z N₁ Z₁ : ℝ → ℝ) (n₂ z₂ : ℝ) (hs : IsOpen s) (hx : x ∈ s)
    (hN : ∀ y ∈ s, HasDerivAt N (N₁ y) y)
    (hZ : ∀ y ∈ s, HasDerivAt Z (Z₁ y) y)
    (hNZ : ∀ y ∈ s, Z y ≠ 0) (hNx : N₁ x = 0) (hZx : Z₁ x = 0)
    (hN₂ : HasDerivAt N₁ n₂ x) (hZ₂ : HasDerivAt Z₁ z₂ x) :
    HasDerivAt (fun y => deriv (fun z => N z / Z z) y)
      (n₂ / Z x - (N x / Z x)*(z₂ / Z x)) x := by
  have top : HasDerivAt (fun y => N₁ y * Z y - N y * Z₁ y)
      (n₂*Z x-N x*z₂) x := by
    change HasDerivAt (N₁ * Z - N * Z₁) (n₂*Z x-N x*z₂) x
    simpa [hNx, hZx] using (hN₂.mul (hZ x hx)).sub ((hN x hx).mul hZ₂)
  have bot : HasDerivAt (fun y => (Z y)^2) 0 x := by
    change HasDerivAt (Z^2) 0 x
    simpa [hZx] using (hZ x hx).pow 2
  have frac := top.div bot (pow_ne_zero 2 (hNZ x hx))
  have hf : HasDerivAt (fun y => (N₁ y*Z y-N y*Z₁ y)/(Z y)^2)
      (n₂ / Z x - (N x / Z x)*(z₂ / Z x)) x := by
    convert frac using 1
    field_simp [hNZ x hx]; ring
  apply hf.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hx] with y hy
  exact ((hN y hy).div (hZ y hy) (hNZ y hy)).deriv

end ATUF.Winding
#print axioms ATUF.Winding.heat_series_two_derivatives
#print axioms ATUF.Winding.stationary_quotient_curvature_identity
#print axioms ATUF.Winding.stationary_quotient_second

namespace ATUF.Winding

theorem heat_term_first (q : ℝ → ℝ) (β w x d : ℝ)
    (h : HasDerivAt q d x) :
    HasDerivAt (fun y => w * Real.exp (-β*q y))
      (w*(-β*d)*Real.exp (-β*q x)) x := by
  convert ((h.const_mul (-β)).exp).const_mul w using 1
  ring

theorem heat_term_second (q q₁ : ℝ → ℝ) (β w x r : ℝ)
    (h : HasDerivAt q (q₁ x) x) (h₁ : HasDerivAt q₁ r x) :
    HasDerivAt (fun y => w*(-β*q₁ y)*Real.exp (-β*q y))
      (w*(β^2*(q₁ x)^2-β*r)*Real.exp (-β*q x)) x := by
  have hd := (h₁.const_mul (-β)).const_mul w
  have he := (h.const_mul (-β)).exp
  convert hd.mul he using 1
  ring

theorem shear_length_derivatives (m n x : ℝ) :
    HasDerivAt (fun y => (m+n*y)^2+n^2) (2*n*(m+n*x)) x ∧
    HasDerivAt (fun y => 2*n*(m+n*y)) (2*n^2) x := by
  have h := ((hasDerivAt_id x).const_mul n).const_add m
  constructor
  · convert (h.pow 2).add_const (n^2) using 1
    · funext y
      rfl
    · simp only [id_eq]
      ring
  · convert h.const_mul (2*n) using 1
    · funext y
      rfl
    · simp only [mul_one]
      ring

theorem stretch_length_derivatives (m n x : ℝ) :
    HasDerivAt (fun y => Real.exp (-y)*m^2+Real.exp y*n^2)
      (Real.exp x*n^2-Real.exp (-x)*m^2) x ∧
    HasDerivAt (fun y => Real.exp y*n^2-Real.exp (-y)*m^2)
      (Real.exp (-x)*m^2+Real.exp x*n^2) x := by
  have hₘ := ((hasDerivAt_id x).neg.exp).mul_const (m^2)
  have hₙ := (hasDerivAt_id x).exp.mul_const (n^2)
  constructor
  · convert hₘ.add hₙ using 1
    · funext y
      rfl
    · simp only [id_eq, Pi.neg_apply]
      ring
  · convert hₙ.sub hₘ using 1
    · funext y
      rfl
    · simp only [id_eq, Pi.neg_apply]
      ring

end ATUF.Winding
#print axioms ATUF.Winding.heat_term_first
#print axioms ATUF.Winding.heat_term_second
#print axioms ATUF.Winding.shear_length_derivatives
#print axioms ATUF.Winding.stretch_length_derivatives

namespace ATUF.Winding

theorem shear_length_lower (x m n : ℝ) (hx : |x| ≤ 1/2) :
    (m^2+n^2)/2 ≤ (m+n*x)^2+n^2 := by
  have hb := abs_le.mp hx
  have hxx : x^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ x + 1/2 by linarith [hb.1])
      (show 0 ≤ 1/2 - x by linarith [hb.2])]
  nlinarith [sq_nonneg (m+2*n*x),
    mul_nonneg (show 0 ≤ 1/2-x^2 by linarith) (sq_nonneg n)]

theorem shear_first_factor_bound (x m n : ℝ) (hx : |x| ≤ 1/2) :
    |2*n*(m+n*x)| ≤ 2*(m^2+n^2) := by
  have hp := abs_le.mp hx
  have hlo := mul_le_mul_of_nonneg_right hp.1 (sq_nonneg n)
  have hhi := mul_le_mul_of_nonneg_right hp.2 (sq_nonneg n)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (m+n), sq_nonneg (m-n)]

theorem shear_second_factor_bound (m n : ℝ) :
    0 ≤ 2*n^2 ∧ 2*n^2 ≤ 2*(m^2+n^2) := by
  constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]

theorem shear_heat_uniform (β x m n : ℝ) (hb : 0 ≤ β) (hx : |x| ≤ 1/2) :
    Real.exp (-β*((m+n*x)^2+n^2)) ≤ Real.exp (-β*((m^2+n^2)/2)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (shear_length_lower x m n hx) (neg_nonpos.mpr hb)

theorem shear_second_heat_bound (β x m n : ℝ) (hb : 0 ≤ β) (hx : |x| ≤ 1/2) :
    |(β^2 * (2*n*(m+n*x))^2 - β*(2*n^2)) *
      Real.exp (-β*((m+n*x)^2+n^2))| ≤
      (β^2 * (2*(m^2+n^2))^2 + β*(2*(m^2+n^2))) *
        Real.exp (-β*((m^2+n^2)/2)) := by
  have hD := shear_first_factor_bound x m n hx
  have hD2 : (2*n*(m+n*x))^2 ≤ (2*(m^2+n^2))^2 := by
    rw [← sq_abs (2*n*(m+n*x))]
    gcongr
  have hH := shear_second_factor_bound m n
  have h1 := mul_le_mul_of_nonneg_left hD2 (sq_nonneg β)
  have h2 := mul_le_mul_of_nonneg_left hH.2 hb
  have hpoly : |β^2 * (2*n*(m+n*x))^2 - β*(2*n^2)| ≤
      β^2 * (2*(m^2+n^2))^2 + β*(2*(m^2+n^2)) := by
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (sq_nonneg β) (sq_nonneg (2*n*(m+n*x))),
      mul_nonneg hb hH.1, mul_nonneg hb (show 0 ≤ 2*(m^2+n^2) by positivity),
      mul_nonneg (sq_nonneg β) (sq_nonneg (2*(m^2+n^2)))]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hpoly (shear_heat_uniform β x m n hb hx) (Real.exp_pos _).le (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.shear_length_lower
#print axioms ATUF.Winding.shear_first_factor_bound
#print axioms ATUF.Winding.shear_second_factor_bound
#print axioms ATUF.Winding.shear_heat_uniform
#print axioms ATUF.Winding.shear_second_heat_bound

namespace ATUF.Winding

theorem exp_bounds_for_stretch (u : ℝ) (hu : |u| ≤ Real.log 2) :
    1/2 ≤ Real.exp u ∧ Real.exp u ≤ 2 := by
  have h := abs_le.mp hu
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hhalf : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, h2]
    norm_num
  exact ⟨hhalf ▸ Real.exp_le_exp.mpr h.1, h2 ▸ Real.exp_le_exp.mpr h.2⟩

theorem rectangular_length_bounds (u m n : ℝ) (hu : |u| ≤ Real.log 2) :
    (m^2+n^2)/2 ≤ Real.exp (-u)*m^2+Real.exp u*n^2 ∧
    Real.exp (-u)*m^2+Real.exp u*n^2 ≤ 2*(m^2+n^2) := by
  have a := exp_bounds_for_stretch (-u) (by simpa only [abs_neg] using hu)
  have b := exp_bounds_for_stretch u hu
  constructor <;> linarith [mul_le_mul_of_nonneg_right a.1 (sq_nonneg m),
    mul_le_mul_of_nonneg_right a.2 (sq_nonneg m),
    mul_le_mul_of_nonneg_right b.1 (sq_nonneg n),
    mul_le_mul_of_nonneg_right b.2 (sq_nonneg n)]

theorem rectangular_first_factor_bound (u m n : ℝ) (hu : |u| ≤ Real.log 2) :
    |Real.exp u*n^2-Real.exp (-u)*m^2| ≤ 2*(m^2+n^2) := by
  have h := rectangular_length_bounds u m n hu
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg (Real.exp_pos u).le (sq_nonneg n),
    mul_nonneg (Real.exp_pos (-u)).le (sq_nonneg m)]

theorem rectangular_heat_uniform (β u m n : ℝ) (hb : 0 ≤ β)
    (hu : |u| ≤ Real.log 2) :
    Real.exp (-β*(Real.exp (-u)*m^2+Real.exp u*n^2)) ≤
      Real.exp (-β*((m^2+n^2)/2)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (rectangular_length_bounds u m n hu).1 (neg_nonpos.mpr hb)

theorem rectangular_second_heat_bound (β u m n : ℝ) (hb : 0 ≤ β)
    (hu : |u| ≤ Real.log 2) :
    |(β^2*(Real.exp u*n^2-Real.exp (-u)*m^2)^2 -
      β*(Real.exp (-u)*m^2+Real.exp u*n^2)) *
        Real.exp (-β*(Real.exp (-u)*m^2+Real.exp u*n^2))| ≤
      (β^2*(2*(m^2+n^2))^2+β*(2*(m^2+n^2))) *
        Real.exp (-β*((m^2+n^2)/2)) := by
  let H := Real.exp (-u)*m^2+Real.exp u*n^2
  let D := Real.exp u*n^2-Real.exp (-u)*m^2
  have hH := rectangular_length_bounds u m n hu
  have hD := rectangular_first_factor_bound u m n hu
  have hD2 : D^2 ≤ (2*(m^2+n^2))^2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg D) hD 2
  have h1 := mul_le_mul_of_nonneg_left hD2 (sq_nonneg β)
  have h2 := mul_le_mul_of_nonneg_left hH.2 hb
  have hpoly : |β^2*D^2-β*H| ≤ β^2*(2*(m^2+n^2))^2+β*(2*(m^2+n^2)) := by
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (sq_nonneg β) (sq_nonneg D),
      mul_nonneg hb (show 0 ≤ H by dsimp [H]; positivity),
      mul_nonneg hb (show 0 ≤ 2*(m^2+n^2) by positivity),
      mul_nonneg (sq_nonneg β) (sq_nonneg (2*(m^2+n^2)))]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hpoly (rectangular_heat_uniform β u m n hb hu) (Real.exp_pos _).le (by positivity)

end ATUF.Winding
#print axioms ATUF.Winding.exp_bounds_for_stretch
#print axioms ATUF.Winding.rectangular_length_bounds
#print axioms ATUF.Winding.rectangular_first_factor_bound
#print axioms ATUF.Winding.rectangular_heat_uniform
#print axioms ATUF.Winding.rectangular_second_heat_bound

namespace ATUF.Winding

noncomputable def heatTerm (β w Q : ℝ) : ℝ := w * Real.exp (-β*Q)

-- Both actual deformation families satisfy these three local lattice bounds.
set_option maxHeartbeats 1200000 in
theorem heat_family_derivatives (β : ℝ) (hb : 0 < β)
    (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1)
    (Q D H : (ℤ × ℤ) → ℝ → ℝ) (s : Set ℝ) (x : ℝ)
    (hs : IsOpen s) (hsc : IsPreconnected s) (hx : x ∈ s)
    (hQ : ∀ p y, y ∈ s → HasDerivAt (Q p) (D p y) y)
    (hD : ∀ p y, y ∈ s → HasDerivAt (D p) (H p y) y)
    (hlo : ∀ p y, y ∈ s → latticeQ p/2 ≤ Q p y)
    (hDb : ∀ p y, y ∈ s → |D p y| ≤ 2*latticeQ p)
    (hHb : ∀ p y, y ∈ s → |H p y| ≤ 2*latticeQ p) :
    HasDerivAt (fun z => ∑' p, heatTerm β (w p) (Q p z))
      (∑' p, w p*(-β*D p x)*Real.exp (-β*Q p x)) x ∧
    HasDerivAt (fun y => deriv (fun z => ∑' p, heatTerm β (w p) (Q p z)) y)
      (∑' p, w p*(β^2*(D p x)^2-β*H p x)*Real.exp (-β*Q p x)) x := by
  let C := 1+2*β+4*β^2
  let B := fun p => (C*(latticeQ p+1)^3)*Real.exp (-(β/2)*latticeQ p)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg β]
  have hB : Summable B := by
    apply summable_lattice_polynomial_heat _ C (β/2) 3 (by positivity) (by decide) (by linarith)
    intro p
    rw [abs_of_nonneg (by unfold latticeQ; positivity)]
  let f := fun p y => heatTerm β (w p) (Q p y)
  let f₁ := fun p y => w p*(-β*D p y)*Real.exp (-β*Q p y)
  let f₂ := fun p y => w p*(β^2*(D p y)^2-β*H p y)*Real.exp (-β*Q p y)
  have bounds (p : ℤ × ℤ) (y : ℝ) (hy : y ∈ s) :
      |f p y| ≤ B p ∧ |f₁ p y| ≤ B p ∧ |f₂ p y| ≤ B p := by
    let q := latticeQ p
    have hq : 0 ≤ q := by unfold q latticeQ; positivity
    have hq1 : 1 ≤ q+1 := by linarith
    have hsq : q^2 ≤ (q+1)^2 := by gcongr; linarith
    have hq2 : q ≤ (q+1)^2 := by nlinarith [sq_nonneg q]
    have hE : Real.exp (-β*Q p y) ≤ Real.exp (-(β/2)*q) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonpos_left (hlo p y hy) (neg_nonpos.mpr hb.le)]
    have hd := hDb p y hy
    have hh := hHb p y hy
    have hd2 : (D p y)^2 ≤ (2*q)^2 := by
      rw [← sq_abs (D p y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hfirst : |-β*D p y| ≤ C*(q+1)^2 := by
      rw [abs_mul, abs_neg, abs_of_pos hb]
      have h₁ := mul_le_mul_of_nonneg_left hd hb.le
      have h₂ := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2*β by positivity)
      have h₃ := mul_le_mul_of_nonneg_right (show 2*β ≤ C by dsimp [C]; nlinarith [sq_nonneg β]) (sq_nonneg (q+1))
      linarith
    have hsecond : |β^2*(D p y)^2-β*H p y| ≤ C*(q+1)^2 := by
      calc
        _ ≤ |β^2*(D p y)^2|+|β*H p y| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (β^2*(D p y)^2) (-(β*H p y))
        _ ≤ C*(q+1)^2 := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos hb]
          have h₁ := mul_le_mul_of_nonneg_left hd2 (sq_nonneg β)
          have h₂ := mul_le_mul_of_nonneg_left hh hb.le
          have h₃ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*β^2 by positivity)
          have h₄ := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2*β by positivity)
          have h₅ := mul_le_mul_of_nonneg_right (show 4*β^2+2*β ≤ C by dsimp [C]; linarith) (sq_nonneg (q+1))
          linarith
    have hone : 1 ≤ C*(q+1)^2 := by
      have hn : 1 ≤ (q+1)^2 := by nlinarith [sq_nonneg q]
      nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (q+1))]
    have lift (a : ℝ) (ha : |a| ≤ C*(q+1)^2) :
        |w p*a*Real.exp (-β*Q p y)| ≤ B p := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm := mul_le_mul (hw p) ha (abs_nonneg a) (by positivity : 0 ≤ q+1)
      calc
        _ ≤ ((q+1)*(C*(q+1)^2))*Real.exp (-(β/2)*q) :=
          mul_le_mul hm hE (Real.exp_pos _).le (by positivity)
        _ = _ := by change _ = (C*(q+1)^3)*Real.exp (-(β/2)*q); ring
    refine ⟨?_, lift _ hfirst, lift _ hsecond⟩
    simpa [f, heatTerm] using lift 1 (by simpa using hone)
  have atBase (g : (ℤ × ℤ) → ℝ) (hg : ∀ p, |g p| ≤ B p) : Summable g :=
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hg hB).of_abs
  constructor
  · exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f₁) hB hs hsc
      (fun p y hy => heat_term_first (Q p) β (w p) y (D p y) (hQ p y hy))
      (fun p y hy => by simpa only [Real.norm_eq_abs] using (bounds p y hy).2.1)
      hx (atBase _ (fun p => (bounds p x hx).1)) hx
  · apply heat_series_two_derivatives f f₁ f₂ B B hs hsc hx hB hB
    · intro p y hy
      exact heat_term_first (Q p) β (w p) y (D p y) (hQ p y hy)
    · intro p y hy
      exact heat_term_second (Q p) (D p) β (w p) y (H p y) (hQ p y hy) (hD p y hy)
    · intro p y hy
      simpa only [Real.norm_eq_abs] using (bounds p y hy).2.1
    · intro p y hy
      simpa only [Real.norm_eq_abs] using (bounds p y hy).2.2
    · exact atBase _ (fun p => (bounds p x hx).1)
    · exact atBase _ (fun p => (bounds p x hx).2.1)

set_option maxHeartbeats 1200000 in
theorem shear_heat_series_derivatives (β x : ℝ) (hb : 0 < β)
    (hx : x ∈ Set.Ioo (-(1/2 : ℝ)) (1/2))
    (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
    HasDerivAt (fun z => ∑' p : ℤ × ℤ,
      heatTerm β (w p) (((p.1 : ℝ)+(p.2 : ℝ)*z)^2+(p.2 : ℝ)^2))
      (∑' p : ℤ × ℤ, w p*(-β*(2*(p.2 : ℝ)*((p.1 : ℝ)+(p.2 : ℝ)*x)))*
        Real.exp (-β*(((p.1 : ℝ)+(p.2 : ℝ)*x)^2+(p.2 : ℝ)^2))) x ∧
    HasDerivAt (fun y => deriv (fun z => ∑' p : ℤ × ℤ,
      heatTerm β (w p) (((p.1 : ℝ)+(p.2 : ℝ)*z)^2+(p.2 : ℝ)^2)) y)
      (∑' p : ℤ × ℤ, w p*(β^2*(2*(p.2 : ℝ)*((p.1 : ℝ)+(p.2 : ℝ)*x))^2-
        β*(2*(p.2 : ℝ)^2))*Real.exp (-β*(((p.1 : ℝ)+(p.2 : ℝ)*x)^2+(p.2 : ℝ)^2))) x := by
  apply heat_family_derivatives β hb w hw _ _ _ _ x isOpen_Ioo (convex_Ioo _ _).isPreconnected hx
  · intro p y _
    exact (shear_length_derivatives p.1 p.2 y).1
  · intro p y _
    exact (shear_length_derivatives p.1 p.2 y).2
  · intro p y hy
    exact shear_length_lower y p.1 p.2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  · intro p y hy
    exact shear_first_factor_bound y p.1 p.2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  · intro p y _
    rw [abs_of_nonneg (by positivity)]
    exact (shear_second_factor_bound p.1 p.2).2

noncomputable def stretchQ (p : ℤ × ℤ) (x : ℝ) : ℝ :=
  Real.exp (-x)*(p.1 : ℝ)^2+Real.exp x*(p.2 : ℝ)^2
noncomputable def stretchD (p : ℤ × ℤ) (x : ℝ) : ℝ :=
  Real.exp x*(p.2 : ℝ)^2-Real.exp (-x)*(p.1 : ℝ)^2

set_option maxHeartbeats 1200000 in
theorem stretch_heat_series_derivatives (β x : ℝ) (hb : 0 < β)
    (hx : x ∈ Set.Ioo (-Real.log 2) (Real.log 2))
    (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
    HasDerivAt (fun z => ∑' p, heatTerm β (w p) (stretchQ p z))
      (∑' p, w p*(-β*stretchD p x)*Real.exp (-β*stretchQ p x)) x ∧
    HasDerivAt (fun y => deriv (fun z => ∑' p, heatTerm β (w p) (stretchQ p z)) y)
      (∑' p, w p*(β^2*(stretchD p x)^2-β*stretchQ p x)*Real.exp (-β*stretchQ p x)) x := by
  apply heat_family_derivatives β hb w hw stretchQ stretchD stretchQ _ x
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hx
  · intro p y _
    exact (stretch_length_derivatives p.1 p.2 y).1
  · intro p y _
    exact (stretch_length_derivatives p.1 p.2 y).2
  · intro p y hy
    exact (rectangular_length_bounds y p.1 p.2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)).1
  · intro p y hy
    exact rectangular_first_factor_bound y p.1 p.2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  · intro p y hy
    rw [abs_of_nonneg (by unfold stretchQ; positivity)]
    exact (rectangular_length_bounds y p.1 p.2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)).2

end ATUF.Winding
#print axioms ATUF.Winding.heat_family_derivatives
#print axioms ATUF.Winding.shear_heat_series_derivatives
#print axioms ATUF.Winding.stretch_heat_series_derivatives

namespace ATUF.Winding

noncomputable def cycleLength (x y m n : ℝ) : ℝ :=
  (m + n * x)^2 / y + n^2 * y

theorem cycle_length_reflection (x y m n : ℝ) :
    cycleLength (-x) y (-m) n = cycleLength x y m n := by
  unfold cycleLength
  ring

theorem rectangular_axis_exchange (u m n : ℝ) :
    cycleLength 0 (Real.exp (-u)) n m = cycleLength 0 (Real.exp u) m n := by
  simp [cycleLength, Real.exp_neg, div_eq_mul_inv, add_comm]

theorem derivative_zero_of_reflection (f : ℝ → ℝ) (a : ℝ)
    (he : ∀ x, f (-x) = f x) (h : HasDerivAt f a 0) : a = 0 := by
  have h₀ : HasDerivAt f a (-(0 : ℝ)) := by simpa only [neg_zero] using h
  have hg : HasDerivAt (fun x : ℝ => f (-x)) (-a) 0 := by
    simpa [Function.comp_def] using h₀.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have heq : (fun x : ℝ => f (-x)) = f := funext he
  rw [heq] at hg
  have same := h.unique hg
  linarith

-- Reflecting the shape coordinate also reflects the derivative along
-- an independent coordinate, so the mixed derivative vanishes at zero.
theorem mixed_zero_of_reflection (F : ℝ → ℝ → ℝ) (a : ℝ)
    (he : ∀ x y, F (-x) y = F x y)
    (h : HasDerivAt (fun x => deriv (F x) 0) a 0) : a = 0 := by
  apply derivative_zero_of_reflection _ _ _ h
  intro x
  rw [show F (-x) = F x from funext (he x)]

-- Reindexing the entire lattice works for the partition and weighted sums.
theorem lattice_sum_reindex (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (h : ∀ p, a p = b (e p)) :
    (∑' p, a p) = ∑' p, b p := by
  calc
    (∑' p, a p) = ∑' p, b (e p) := tsum_congr h
    _ = ∑' p, b p := e.tsum_eq b

noncomputable def windingWeight (p : ℤ × ℤ) : ℝ :=
  Real.log (Nat.gcd p.1.natAbs p.2.natAbs : ℝ)

noncomputable def heatSum (β x y : ℝ) (w : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p, if p = (0, 0) then 0 else
    w p * Real.exp (-β * cycleLength x y (p.1 : ℝ) (p.2 : ℝ))

def reflectCycle : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem heatSum_reflection (β x y : ℝ) (w : ℤ × ℤ → ℝ)
    (hw : ∀ p, w (reflectCycle p) = w p) :
    heatSum β x y w = heatSum β (-x) y w := by
  unfold heatSum
  apply lattice_sum_reindex reflectCycle
  intro p
  have hz : reflectCycle p = (0, 0) ↔ p = (0, 0) := by
    change (-p.1, p.2) = (0, 0) ↔ p = (0, 0)
    simp [Prod.ext_iff]
  simp only [hz, hw]
  change (if p = (0, 0) then 0 else w p * Real.exp (-β * cycleLength x y (p.1 : ℝ) (p.2 : ℝ))) =
    (if p = (0, 0) then 0 else w p * Real.exp (-β * cycleLength (-x) y ((-p.1 : ℤ) : ℝ) (p.2 : ℝ)))
  rw [Int.cast_neg, cycle_length_reflection]

theorem windingWeight_reflection (p : ℤ × ℤ) :
    windingWeight (reflectCycle p) = windingWeight p := by
  simp [windingWeight, reflectCycle]

noncomputable def meanWinding (β x y : ℝ) : ℝ :=
  heatSum β x y windingWeight / heatSum β x y (fun _ => 1)

theorem meanWinding_reflection (β x y : ℝ) :
    meanWinding β (-x) y = meanWinding β x y := by
  unfold meanWinding
  rw [← heatSum_reflection β x y windingWeight windingWeight_reflection,
      ← heatSum_reflection β x y (fun _ => 1) (fun _ => rfl)]

end ATUF.Winding
#print axioms ATUF.Winding.cycle_length_reflection
#print axioms ATUF.Winding.rectangular_axis_exchange
#print axioms ATUF.Winding.derivative_zero_of_reflection
#print axioms ATUF.Winding.mixed_zero_of_reflection
#print axioms ATUF.Winding.lattice_sum_reindex
#print axioms ATUF.Winding.heatSum_reflection
#print axioms ATUF.Winding.windingWeight_reflection
#print axioms ATUF.Winding.meanWinding_reflection

namespace ATUF.Winding

noncomputable def partitionWeight (p : ℤ × ℤ) : ℝ := if p = (0,0) then 0 else 1

theorem partitionWeight_bound (p : ℤ × ℤ) : |partitionWeight p| ≤ latticeQ p+1 := by
  have hq : 0 ≤ latticeQ p := by unfold latticeQ; positivity
  unfold partitionWeight
  split <;> simp <;> linarith

theorem heat_partition_positive (β : ℝ) (Q : ℤ × ℤ → ℝ) (hb : 0 < β)
    (hQ : ∀ p, latticeQ p/2 ≤ Q p) :
    0 < ∑' p, heatTerm β (partitionWeight p) (Q p) := by
  let f := fun p => heatTerm β (partitionWeight p) (Q p)
  have hp (p : ℤ × ℤ) : 0 ≤ f p := by
    simp only [f, heatTerm, partitionWeight]
    split <;> positivity
  have he (p : ℤ × ℤ) : Real.exp (-β*Q p) ≤ Real.exp (-(β/2)*latticeQ p) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonpos_left (hQ p) (neg_nonpos.mpr hb.le)]
  have hs : Summable f := by
    apply summable_of_lattice_gaussian_bound f 1 (β/2) (by positivity)
    intro p
    rw [abs_of_nonneg (hp p), one_mul]
    simp only [f, heatTerm, partitionWeight]
    split
    · simp only [zero_mul]
      positivity
    · simpa only [one_mul, latticeQ] using he p
  have h₁ : 0 < f (1,0) := by
    simp only [f, heatTerm, partitionWeight, Prod.mk.injEq, one_ne_zero, false_and, ite_false, one_mul]
    positivity
  exact h₁.trans_le (hs.le_tsum (1,0) (fun p _ => hp p))

theorem shear_partition_positive (β x : ℝ) (hb : 0 < β) (hx : |x| ≤ 1/2) :
    0 < ∑' p : ℤ × ℤ, heatTerm β (partitionWeight p)
      (((p.1 : ℝ)+(p.2 : ℝ)*x)^2+(p.2 : ℝ)^2) :=
  heat_partition_positive β _ hb (fun p => shear_length_lower x p.1 p.2 hx)

theorem stretch_partition_positive (β x : ℝ) (hb : 0 < β) (hx : |x| ≤ Real.log 2) :
    0 < ∑' p, heatTerm β (partitionWeight p) (stretchQ p x) :=
  heat_partition_positive β _ hb (fun p => (rectangular_length_bounds x p.1 p.2 hx).1)

theorem heatSum_axis_swap (β u : ℝ) (w : ℤ × ℤ → ℝ)
    (hw : ∀ p : ℤ × ℤ, w (p.2,p.1) = w p) :
    heatSum β 0 (Real.exp u) w = heatSum β 0 (Real.exp (-u)) w := by
  unfold heatSum
  apply lattice_sum_reindex (Equiv.prodComm ℤ ℤ)
  intro p
  have hz : (p.2,p.1) = ((0 : ℤ),0) ↔ p = (0,0) := by
    simp [Prod.ext_iff, and_comm]
  change (if p = (0,0) then 0 else w p * Real.exp (-β * cycleLength 0 (Real.exp u) (p.1 : ℝ) (p.2 : ℝ))) =
    (if (p.2,p.1) = (0,0) then 0 else w (p.2,p.1) * Real.exp (-β * cycleLength 0 (Real.exp (-u)) (p.2 : ℝ) (p.1 : ℝ)))
  simp only [hz, hw, rectangular_axis_exchange]

theorem meanWinding_axis_even (β u : ℝ) :
    meanWinding β 0 (Real.exp (-u)) = meanWinding β 0 (Real.exp u) := by
  have hw (p : ℤ × ℤ) : windingWeight (p.2,p.1) = windingWeight p := by
    simp [windingWeight, Nat.gcd_comm]
  unfold meanWinding
  rw [← heatSum_axis_swap β u windingWeight hw,
      ← heatSum_axis_swap β u (fun _ => 1) (fun _ => rfl)]

end ATUF.Winding
#print axioms ATUF.Winding.partitionWeight_bound
#print axioms ATUF.Winding.heat_partition_positive
#print axioms ATUF.Winding.shear_partition_positive
#print axioms ATUF.Winding.stretch_partition_positive
#print axioms ATUF.Winding.heatSum_axis_swap
#print axioms ATUF.Winding.meanWinding_axis_even

namespace ATUF.Winding

theorem even_series_quotient_second {s : Set ℝ} (hs : IsOpen s) (h0 : 0 ∈ s)
    (N Z : ℝ → ℝ) (n₂ z₂ : ℝ)
    (hn : ∀ x, N (-x) = N x) (hz : ∀ x, Z (-x) = Z x)
    (hN : ∀ x ∈ s, DifferentiableAt ℝ N x)
    (hZ : ∀ x ∈ s, DifferentiableAt ℝ Z x)
    (hpos : ∀ x ∈ s, Z x ≠ 0)
    (hN₂ : HasDerivAt (deriv N) n₂ 0) (hZ₂ : HasDerivAt (deriv Z) z₂ 0) :
    HasDerivAt (fun y => deriv (fun z => N z / Z z) y)
      (n₂/Z 0-(N 0/Z 0)*(z₂/Z 0)) 0 := by
  exact stationary_quotient_second N Z (deriv N) (deriv Z) n₂ z₂ hs h0
    (fun x hx => (hN x hx).hasDerivAt) (fun x hx => (hZ x hx).hasDerivAt) hpos
    (derivative_zero_of_reflection N _ hn (hN 0 h0).hasDerivAt)
    (derivative_zero_of_reflection Z _ hz (hZ 0 h0).hasDerivAt) hN₂ hZ₂

end ATUF.Winding
#print axioms ATUF.Winding.even_series_quotient_second

namespace ATUF.Winding

noncomputable def shearSecondSum (β : ℝ) (w : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (if p=(0,0) then 0 else w p) *
    (β^2*(2*(p.2 : ℝ)*(p.1 : ℝ))^2-β*(2*(p.2 : ℝ)^2)) *
    Real.exp (-β*latticeQ p)

theorem shear_heatSum_series (β x : ℝ) (w : ℤ × ℤ → ℝ) :
    heatSum β x 1 w = ∑' p : ℤ × ℤ,
      heatTerm β (if p=(0,0) then 0 else w p)
        (((p.1 : ℝ)+(p.2 : ℝ)*x)^2+(p.2 : ℝ)^2) := by
  unfold heatSum
  apply tsum_congr
  intro p
  by_cases h : p=(0,0) <;> simp [h, cycleLength, heatTerm]

theorem normalized_shear_second (β : ℝ) (hb : 0 < β) :
    HasDerivAt (fun x => deriv (fun y => meanWinding β y 1) x)
      (shearSecondSum β windingWeight / heatSum β 0 1 (fun _ => 1) -
        meanWinding β 0 1 * (shearSecondSum β (fun _ => 1) / heatSum β 0 1 (fun _ => 1))) 0 := by
  let s := Set.Ioo (-(1/2 : ℝ)) (1/2)
  have h0 : (0 : ℝ) ∈ s := by change -(1/2 : ℝ) < 0 ∧ 0 < 1/2; norm_num
  have hDer (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
      (∀ x ∈ s, DifferentiableAt ℝ (fun y => heatSum β y 1 w) x) ∧
      HasDerivAt (fun x => deriv (fun y => heatSum β y 1 w) x) (shearSecondSum β w) 0 := by
    let w₀ := fun p : ℤ × ℤ => if p=(0,0) then 0 else w p
    have hw₀ (p : ℤ × ℤ) : |w₀ p| ≤ latticeQ p+1 := by
      by_cases h : p=(0,0)
      · norm_num [w₀,h,latticeQ]
      · simpa [w₀,h] using hw p
    constructor
    · intro x hx
      simpa only [shear_heatSum_series] using
        (shear_heat_series_derivatives β x hb hx w₀ hw₀).1.differentiableAt
    · have h := (shear_heat_series_derivatives β 0 hb h0 w₀ hw₀).2
      simpa only [shear_heatSum_series, shearSecondSum, latticeQ, w₀, mul_zero, add_zero] using h
  have hW := hDer windingWeight (fun p => by
    have h := log_winding_le_latticeQ p
    unfold windingWeight
    linarith)
  have hOne := hDer (fun _ => 1) (fun p => by
    have hp : 0 ≤ latticeQ p := by unfold latticeQ; positivity
    simpa using hp)
  exact even_series_quotient_second isOpen_Ioo h0
    (fun y => heatSum β y 1 windingWeight) (fun y => heatSum β y 1 (fun _ => 1))
    (shearSecondSum β windingWeight) (shearSecondSum β (fun _ => 1))
    (fun x => (heatSum_reflection β x 1 windingWeight windingWeight_reflection).symm)
    (fun x => (heatSum_reflection β x 1 (fun _ => 1) (fun _ => rfl)).symm)
    hW.1 hOne.1 (fun x hx => by
      rw [shear_heatSum_series]
      exact (shear_partition_positive β x hb (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)).ne') hW.2 hOne.2

end ATUF.Winding
#print axioms ATUF.Winding.normalized_shear_second

namespace ATUF.Winding

noncomputable def stretchSecondSum (β : ℝ) (w : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (if p=(0,0) then 0 else w p) *
    (β^2*((p.2 : ℝ)^2-(p.1 : ℝ)^2)^2-β*latticeQ p) *
    Real.exp (-β*latticeQ p)

theorem stretch_heatSum_series (β x : ℝ) (w : ℤ × ℤ → ℝ) :
    heatSum β 0 (Real.exp x) w = ∑' p : ℤ × ℤ,
      heatTerm β (if p=(0,0) then 0 else w p)
        (stretchQ p x) := by
  unfold heatSum
  apply tsum_congr
  intro p
  by_cases h : p=(0,0) <;> simp [h, cycleLength, heatTerm, stretchQ, Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem normalized_stretch_second (β : ℝ) (hb : 0 < β) :
    HasDerivAt (fun x => deriv (fun y => meanWinding β 0 (Real.exp y)) x)
      (stretchSecondSum β windingWeight / heatSum β 0 (Real.exp 0) (fun _ => 1) -
        meanWinding β 0 (Real.exp 0) * (stretchSecondSum β (fun _ => 1) / heatSum β 0 (Real.exp 0) (fun _ => 1))) 0 := by
  let s := Set.Ioo (-Real.log 2) (Real.log 2)
  have h0 : (0 : ℝ) ∈ s := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ⟨neg_neg_of_pos hlog,hlog⟩
  have hDer (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
      (∀ x ∈ s, DifferentiableAt ℝ (fun y => heatSum β 0 (Real.exp y) w) x) ∧
      HasDerivAt (fun x => deriv (fun y => heatSum β 0 (Real.exp y) w) x) (stretchSecondSum β w) 0 := by
    let w₀ := fun p : ℤ × ℤ => if p=(0,0) then 0 else w p
    have hw₀ (p : ℤ × ℤ) : |w₀ p| ≤ latticeQ p+1 := by
      by_cases h : p=(0,0)
      · norm_num [w₀,h,latticeQ]
      · simpa [w₀,h] using hw p
    constructor
    · intro x hx
      simpa only [stretch_heatSum_series] using
        (stretch_heat_series_derivatives β x hb hx w₀ hw₀).1.differentiableAt
    · have h := (stretch_heat_series_derivatives β 0 hb h0 w₀ hw₀).2
      simpa only [stretch_heatSum_series, stretchSecondSum, latticeQ, w₀, stretchQ, stretchD, neg_zero, Real.exp_zero, one_mul] using h
  have hW := hDer windingWeight (fun p => by
    have h := log_winding_le_latticeQ p
    unfold windingWeight
    linarith)
  have hOne := hDer (fun _ => 1) (fun p => by
    have hp : 0 ≤ latticeQ p := by unfold latticeQ; positivity
    simpa using hp)
  exact even_series_quotient_second isOpen_Ioo h0
    (fun y => heatSum β 0 (Real.exp y) windingWeight) (fun y => heatSum β 0 (Real.exp y) (fun _ => 1))
    (stretchSecondSum β windingWeight) (stretchSecondSum β (fun _ => 1))
    (fun x => (heatSum_axis_swap β x windingWeight (fun p => by simp [windingWeight, Nat.gcd_comm])).symm)
    (fun x => (heatSum_axis_swap β x (fun _ => 1) (fun _ => rfl)).symm)
    hW.1 hOne.1 (fun x hx => by
      rw [stretch_heatSum_series]
      exact (stretch_partition_positive β x hb (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)).ne') hW.2 hOne.2

end ATUF.Winding
#print axioms ATUF.Winding.normalized_stretch_second

namespace ATUF.Winding

noncomputable def momentWeight (w : Bool) : (ℤ × ℤ) → ℝ :=
  if w then windingWeight else fun _ => 1

theorem saddleWeight_eq_momentWeight (w : Bool) (p : ℤ × ℤ) :
    saddleWeight w p = momentWeight w p := by
  cases w <;> simp [saddleWeight,momentWeight,windingWeight,log_nat_abs]

theorem moment_mass_matches (w : Bool) :
    heatSum (3/10) 0 1 (momentWeight w) = momentTotal .mass w := by
  unfold heatSum momentTotal
  apply tsum_congr
  intro p
  by_cases h : p=(0,0) <;>
    simp [concreteMoment,h,saddleFactor,cycleLength,latticeQ,saddleWeight_eq_momentWeight]

noncomputable def momentSecondTerm (D H : SaddleMoment) (w : Bool) (p : ℤ × ℤ) : ℝ :=
  if p=(0,0) then 0 else momentWeight w p *
    ((3/10 : ℝ)^2*saddleFactor D p-(3/10 : ℝ)*saddleFactor H p)*
    Real.exp (-(3/10 : ℝ)*latticeQ p)

theorem momentSecondTerm_sum (D H : SaddleMoment) (w : Bool) :
    (∑' p, momentSecondTerm D H w p) =
      (3/10 : ℝ)^2*momentTotal D w-(3/10 : ℝ)*momentTotal H w := by
  have hD := (concreteMoment_summable D w).mul_left ((3/10 : ℝ)^2)
  have hH := (concreteMoment_summable H w).mul_left (3/10 : ℝ)
  unfold momentTotal
  rw [← tsum_mul_left, ← tsum_mul_left, ← hD.tsum_sub hH]
  apply tsum_congr
  intro p
  by_cases h : p=(0,0)
  · simp [momentSecondTerm,concreteMoment,h]
  · simp only [momentSecondTerm,concreteMoment,h,ite_false,saddleWeight_eq_momentWeight]
    ring

theorem shearSecond_at_certificate_scale (w : Bool) :
    shearSecondSum (3/10) (momentWeight w) =
      (3/10 : ℝ)^2*momentTotal .shearSquare w-(3/10 : ℝ)*momentTotal .shearSecond w := by
  rw [← momentSecondTerm_sum]
  unfold shearSecondSum
  apply tsum_congr
  intro p
  by_cases h : p=(0,0)
  · simp [momentSecondTerm,h]
  · simp only [momentSecondTerm,h,ite_false,saddleFactor]
    ring

theorem stretchSecond_at_certificate_scale (w : Bool) :
    stretchSecondSum (3/10) (momentWeight w) =
      (3/10 : ℝ)^2*momentTotal .stretchSquare w-(3/10 : ℝ)*momentTotal .stretchSecond w := by
  rw [← momentSecondTerm_sum]
  unfold stretchSecondSum
  apply tsum_congr
  intro p
  by_cases h : p=(0,0) <;> simp [momentSecondTerm,h,saddleFactor]

set_option maxHeartbeats 1000000 in
theorem square_torus_winding_directional_saddle :
    deriv (deriv (fun x => meanWinding (3/10) x 1)) 0 < 0 ∧
    0 < deriv (deriv (fun u => meanWinding (3/10) 0 (Real.exp u))) 0 := by
  have hZ : heatSum (3/10) 0 1 (fun _ => 1) = momentTotal .mass false := moment_mass_matches false
  have hN : heatSum (3/10) 0 1 windingWeight = momentTotal .mass true := moment_mass_matches true
  have hsW := shearSecond_at_certificate_scale true
  have hsP := shearSecond_at_certificate_scale false
  have htW := stretchSecond_at_certificate_scale true
  have htP := stretchSecond_at_certificate_scale false
  change shearSecondSum (3/10) windingWeight = _ at hsW
  change shearSecondSum (3/10) (fun _ => 1) = _ at hsP
  change stretchSecondSum (3/10) windingWeight = _ at htW
  change stretchSecondSum (3/10) (fun _ => 1) = _ at htP
  have hs : deriv (deriv (fun x => meanWinding (3/10) x 1)) 0 =
      curvatureFromMoments .shearSquare .shearSecond := by
    simpa only [meanWinding, hZ, hN, hsW, hsP, curvatureFromMoments] using
      (normalized_shear_second (3/10) (by norm_num)).deriv
  have ht : deriv (deriv (fun u => meanWinding (3/10) 0 (Real.exp u))) 0 =
      curvatureFromMoments .stretchSquare .stretchSecond := by
    simpa only [Real.exp_zero, meanWinding, hZ, hN, htW, htP, curvatureFromMoments] using
      (normalized_stretch_second (3/10) (by norm_num)).deriv
  rw [hs,ht]
  exact moment_curvature_signs

end ATUF.Winding
#print axioms ATUF.Winding.square_torus_winding_directional_saddle

open Filter
open scoped Topology
namespace ATUF.Winding
theorem nearby_value_differs (f : ℝ → ℝ) (a ε : ℝ)
    (h₂ : HasDerivAt (deriv f) a 0) (ha : a ≠ 0) (hε : 0 < ε) :
    ∃ y, |y| < ε ∧ f y ≠ f 0 := by
  by_contra h
  have eq_on (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) ε) : f y = f 0 := by
    by_contra hne
    exact h ⟨y, by simpa [Metric.mem_ball, Real.dist_eq] using hy, hne⟩
  have hz : deriv f =ᶠ[𝓝 0] (fun _ : ℝ => 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
    have hnear : f =ᶠ[𝓝 y] (fun _ : ℝ => f 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact eq_on z hz
    exact ((hasDerivAt_const y (f 0)).congr_of_eventuallyEq hnear).deriv
  have hzero : HasDerivAt (deriv f) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
  exact ha (h₂.unique hzero)
theorem nearby_strict_increase (f : ℝ → ℝ) (a ε : ℝ)
    (hmin : IsLocalMin f 0) (h₂ : HasDerivAt (deriv f) a 0)
    (ha : a ≠ 0) (hε : 0 < ε) : ∃ y, |y| < ε ∧ f 0 < f y := by
  have hm : ∀ᶠ y in 𝓝 (0 : ℝ), f 0 ≤ f y := hmin
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨y, hy, hne⟩ := nearby_value_differs f a (min r ε) h₂ ha (lt_min hr hε)
  have hle := hball (by simpa [Real.dist_eq] using hy.trans_le (min_le_left r ε))
  exact ⟨y, hy.trans_le (min_le_right r ε), lt_of_le_of_ne hle (Ne.symm hne)⟩
theorem nearby_strict_decrease (f : ℝ → ℝ) (a ε : ℝ)
    (hmax : IsLocalMax f 0) (h₂ : HasDerivAt (deriv f) a 0)
    (ha : a ≠ 0) (hε : 0 < ε) : ∃ y, |y| < ε ∧ f y < f 0 := by
  have hm : ∀ᶠ y in 𝓝 (0 : ℝ), f y ≤ f 0 := hmax
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨y, hy, hne⟩ := nearby_value_differs f a (min r ε) h₂ ha (lt_min hr hε)
  have hle := hball (by simpa [Real.dist_eq] using hy.trans_le (min_le_left r ε))
  exact ⟨y, hy.trans_le (min_le_right r ε), lt_of_le_of_ne hle hne⟩
end ATUF.Winding
#print axioms ATUF.Winding.nearby_value_differs
#print axioms ATUF.Winding.nearby_strict_increase
#print axioms ATUF.Winding.nearby_strict_decrease

namespace ATUF.Winding

theorem shear_mean_diff_at_zero (β : ℝ) (hb : 0 < β) :
    DifferentiableAt ℝ (fun x => meanWinding β x 1) 0 := by
  have hδ : (0 : ℝ) ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) := by
    constructor <;> norm_num
  have h (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
      DifferentiableAt ℝ (fun y => heatSum β y 1 w) 0 := by
    let w₀ := fun p : ℤ × ℤ => if p=(0,0) then 0 else w p
    have hw₀ (p : ℤ × ℤ) : |w₀ p| ≤ latticeQ p+1 := by
      by_cases h : p=(0,0)
      · norm_num [w₀,h,latticeQ]
      · simpa [w₀,h] using hw p
    simpa only [shear_heatSum_series] using
      (shear_heat_series_derivatives β 0 hb hδ w₀ hw₀).1.differentiableAt
  have hW := h windingWeight (fun p => by
    have hl := log_winding_le_latticeQ p
    unfold windingWeight
    linarith)
  have hP := h (fun _ => 1) (fun p => by
    have hp : 0 ≤ latticeQ p := by unfold latticeQ; positivity
    simpa using hp)
  have hz : heatSum β 0 1 (fun _ => 1) ≠ 0 := by
    rw [shear_heatSum_series]
    exact (shear_partition_positive β 0 hb (by norm_num)).ne'
  exact hW.div hP hz

theorem stretch_mean_diff_at_zero (β : ℝ) (hb : 0 < β) :
    DifferentiableAt ℝ (fun u => meanWinding β 0 (Real.exp u)) 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : (0 : ℝ) ∈ Set.Ioo (-Real.log 2) (Real.log 2) := ⟨neg_neg_of_pos hlog,hlog⟩
  have h (w : ℤ × ℤ → ℝ) (hw : ∀ p, |w p| ≤ latticeQ p+1) :
      DifferentiableAt ℝ (fun y => heatSum β 0 (Real.exp y) w) 0 := by
    let w₀ := fun p : ℤ × ℤ => if p=(0,0) then 0 else w p
    have hw₀ (p : ℤ × ℤ) : |w₀ p| ≤ latticeQ p+1 := by
      by_cases h : p=(0,0)
      · norm_num [w₀,h,latticeQ]
      · simpa [w₀,h] using hw p
    simpa only [stretch_heatSum_series] using
      (stretch_heat_series_derivatives β 0 hb hδ w₀ hw₀).1.differentiableAt
  have hW := h windingWeight (fun p => by
    have hl := log_winding_le_latticeQ p
    unfold windingWeight
    linarith)
  have hP := h (fun _ => 1) (fun p => by
    have hp : 0 ≤ latticeQ p := by unfold latticeQ; positivity
    simpa using hp)
  have hz : heatSum β 0 (Real.exp 0) (fun _ => 1) ≠ 0 := by
    rw [stretch_heatSum_series]
    exact (stretch_partition_positive β 0 hb (by simpa using hlog.le)).ne'
  exact hW.div hP hz

/-- The square is neither a local minimum nor a local maximum of mean winding.
Arbitrarily small pure shears and rectangular stretches give opposite changes. -/
theorem square_torus_winding_local_saddle (ε : ℝ) (hε : 0 < ε) :
    ∃ x u : ℝ, |x| < ε ∧ |u| < ε ∧
      meanWinding (3/10) x 1 < meanWinding (3/10) 0 1 ∧
      meanWinding (3/10) 0 1 < meanWinding (3/10) 0 (Real.exp u) := by
  let f : ℝ → ℝ := fun x => meanWinding (3/10) x 1
  let g : ℝ → ℝ := fun u => meanWinding (3/10) 0 (Real.exp u)
  have hfd : DifferentiableAt ℝ f 0 := shear_mean_diff_at_zero _ (by norm_num)
  have hgd : DifferentiableAt ℝ g 0 := stretch_mean_diff_at_zero _ (by norm_num)
  have hf : deriv f 0 = 0 := derivative_zero_of_reflection f _
    (fun x => meanWinding_reflection (3/10) x 1) hfd.hasDerivAt
  have hg : deriv g 0 = 0 := derivative_zero_of_reflection g _
    (meanWinding_axis_even (3/10)) hgd.hasDerivAt
  have hs : deriv (deriv f) 0 < 0 := square_torus_winding_directional_saddle.1
  have ht : 0 < deriv (deriv g) 0 := square_torus_winding_directional_saddle.2
  have hmax := isLocalMax_of_deriv_deriv_neg hs hf hfd.continuousAt
  have hmin := isLocalMin_of_deriv_deriv_pos ht hg hgd.continuousAt
  have hf₂ : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (normalized_shear_second (3/10) (by norm_num)).differentiableAt.hasDerivAt
  have hg₂ : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (normalized_stretch_second (3/10) (by norm_num)).differentiableAt.hasDerivAt
  obtain ⟨x,hx,hlt⟩ := nearby_strict_decrease f _ ε hmax hf₂ (ne_of_lt hs) hε
  obtain ⟨u,hu,hgt⟩ := nearby_strict_increase g _ ε hmin hg₂ (ne_of_gt ht) hε
  exact ⟨x,u,hx,hu,hlt,by simpa [g,Real.exp_zero] using hgt⟩

end ATUF.Winding
#print axioms ATUF.Winding.square_torus_winding_local_saddle

namespace ATUF.Winding

open Filter Set
open scoped Topology

/-- Positive second derivative at a stationary point forces strict increase to its right. -/
theorem strictMonoOn_right_of_second_pos {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f 0) (h₀ : deriv f 0 = 0)
    (h₂ : HasDerivAt (deriv f) a 0) (ha : 0 < a) :
    ∃ r > 0, StrictMonoOn f (Icc 0 r) := by
  have hs : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < slope (deriv f) 0 x :=
    h₂.tendsto_slope.eventually (lt_mem_nhds ha)
  have hs' : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → 0 < slope (deriv f) 0 x := by
    simpa using (eventually_nhdsWithin_iff.mp hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hs'
  have hpos (x : ℝ) (hx : 0 < x) (hxr : x ≤ δ / 2) : 0 < deriv f x := by
    have hxδ : x < δ := by linarith
    have hsl := hball (by simpa [Real.dist_eq, abs_of_pos hx] using hxδ) (ne_of_gt hx)
    rw [slope_def_field, h₀, sub_zero, sub_zero] at hsl
    exact (div_pos_iff.mp hsl).resolve_right (by simp [hx.not_gt]) |>.1
  have hr : 0 < δ / 2 := by positivity
  refine ⟨δ / 2, hr, strictMonoOn_of_deriv_pos (convex_Icc 0 _) ?_ ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst x
      exact hc.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (hpos x h hx.2).ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hpos x hx.1 hx.2.le

end ATUF.Winding
#print axioms ATUF.Winding.strictMonoOn_right_of_second_pos

namespace ATUF.Winding

/-- At the certified heat scale, mean winding strictly decreases with shear magnitude
and strictly increases with log stretch magnitude, up to a common positive radius. -/
theorem square_torus_winding_strict_directions :
    ∃ r > 0,
      StrictAntiOn (fun x => meanWinding (3/10) x 1) (Set.Icc 0 r) ∧
      StrictMonoOn (fun u => meanWinding (3/10) 0 (Real.exp u)) (Set.Icc 0 r) := by
  let f : ℝ → ℝ := fun x => meanWinding (3/10) x 1
  let g : ℝ → ℝ := fun u => meanWinding (3/10) 0 (Real.exp u)
  have hfd : DifferentiableAt ℝ f 0 := shear_mean_diff_at_zero _ (by norm_num)
  have hgd : DifferentiableAt ℝ g 0 := stretch_mean_diff_at_zero _ (by norm_num)
  have hf : deriv f 0 = 0 := derivative_zero_of_reflection f _
    (fun x => meanWinding_reflection (3/10) x 1) hfd.hasDerivAt
  have hg : deriv g 0 = 0 := derivative_zero_of_reflection g _
    (meanWinding_axis_even (3/10)) hgd.hasDerivAt
  have hs : deriv (deriv f) 0 < 0 := square_torus_winding_directional_saddle.1
  have ht : 0 < deriv (deriv g) 0 := square_torus_winding_directional_saddle.2
  have hf₂ : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (normalized_shear_second (3/10) (by norm_num)).differentiableAt.hasDerivAt
  have hg₂ : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (normalized_stretch_second (3/10) (by norm_num)).differentiableAt.hasDerivAt
  have hneg : deriv (fun x => -f x) = fun x => -deriv f x := by
    funext x
    exact deriv.fun_neg
  have hfn₂ : HasDerivAt (deriv (fun x => -f x)) (-deriv (deriv f) 0) 0 := by
    rw [hneg]
    exact hf₂.neg
  obtain ⟨s, hs₀, hsant⟩ := strictMonoOn_right_of_second_pos hfd.continuousAt.neg
    (by simp [hf]) hfn₂ (neg_pos.mpr hs)
  obtain ⟨t, ht₀, htmon⟩ := strictMonoOn_right_of_second_pos hgd.continuousAt hg hg₂ ht
  refine ⟨min s t, lt_min hs₀ ht₀, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxs : x ∈ Set.Icc 0 s := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    have hys : y ∈ Set.Icc 0 s := ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    exact neg_lt_neg_iff.mp (hsant hxs hys hxy)
  · apply htmon.mono
    intro x hx
    exact ⟨hx.1, hx.2.trans (min_le_right _ _)⟩

/-- Every nonzero pure deformation of sufficiently small magnitude changes the observable
strictly in the indicated direction, for either sign of the deformation. -/
theorem square_torus_winding_uniform_saddle :
    ∃ r > 0,
      (∀ x : ℝ, x ≠ 0 → |x| ≤ r → meanWinding (3/10) x 1 < meanWinding (3/10) 0 1) ∧
      (∀ u : ℝ, u ≠ 0 → |u| ≤ r →
        meanWinding (3/10) 0 1 < meanWinding (3/10) 0 (Real.exp u)) := by
  obtain ⟨r, hr, hs, ht⟩ := square_torus_winding_strict_directions
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr.le⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx hxr
    have h := hs h₀ (show |x| ∈ Set.Icc 0 r from ⟨abs_nonneg _, hxr⟩) (abs_pos.mpr hx)
    rcases le_total 0 x with hx₀ | hx₀
    · simpa only [abs_of_nonneg hx₀] using h
    · simpa only [abs_of_nonpos hx₀, meanWinding_reflection] using h
  · intro u hu hur
    have h := ht h₀ (show |u| ∈ Set.Icc 0 r from ⟨abs_nonneg _, hur⟩) (abs_pos.mpr hu)
    rcases le_total 0 u with hu₀ | hu₀
    · simpa only [abs_of_nonneg hu₀, Real.exp_zero] using h
    · simpa only [abs_of_nonpos hu₀, meanWinding_axis_even, Real.exp_zero] using h

end ATUF.Winding
#print axioms ATUF.Winding.square_torus_winding_strict_directions
#print axioms ATUF.Winding.square_torus_winding_uniform_saddle

-- ATUF_Winding_Radius_Transfer.lean

set_option warningAsError true

namespace ATUF.Winding

/-- The scalar estimate that transfers the heat-sum enclosures to the signed
derivative of normalized mean winding. The analytic heat-sum bounds are hypotheses. -/
theorem explicit_radius_quotient_slope
    (t J J' Z Z' k K : ℝ) (ht : 0 < t) (htr : t ≤ 1 / 50)
    (hk : 46 / 100 ≤ k) (hK : K ≤ 197 / 100)
    (hd : (k - 1100 * t^2 / 6) * t ≤ J')
    (hj : |J| ≤ (K / 2 + 1100 * t^2 / 24) * t^2)
    (hz : 2 ≤ Z) (hz' : |Z'| ≤ 100 * t) :
    0 < (J' * Z - J * Z') / Z^2 := by
  have ht₂ : t^2 ≤ 1 / 2500 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htr) (show 0 ≤ (1 / 50 : ℝ) + t by positivity)]
  have hd' : (3 / 8 : ℝ) * t ≤ J' :=
    (mul_le_mul_of_nonneg_right (by linarith) ht.le).trans hd
  have hj' : |J| ≤ 2 * t^2 :=
    hj.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))
  have hmain : (3 / 4 : ℝ) * t ≤ J' * Z := by
    calc
      (3 / 4 : ℝ) * t = ((3 / 8 : ℝ) * t) * 2 := by ring
      _ ≤ J' * Z := mul_le_mul hd' hz (by norm_num) ((by positivity : 0 ≤ (3 / 8 : ℝ) * t).trans hd')
  have herror : J * Z' ≤ (2 / 25 : ℝ) * t := by
    calc
      J * Z' ≤ |J * Z'| := le_abs_self _
      _ = |J| * |Z'| := abs_mul _ _
      _ ≤ (2 * t^2) * (100 * t) := mul_le_mul hj' hz' (abs_nonneg _) (by positivity)
      _ = (200 * t^2) * t := by ring
      _ ≤ (2 / 25 : ℝ) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

/-- On the certified interval, the signed quotient is strictly increasing
whenever the pointwise Taylor and partition bounds hold. -/
theorem explicit_radius_strictMono_quotient
    (J Z : ℝ → ℝ) (k K : ℝ) (hk : 46 / 100 ≤ k) (hK : K ≤ 197 / 100)
    (hcJ : ContinuousOn J (Set.Icc 0 (1 / 50)))
    (hcZ : ContinuousOn Z (Set.Icc 0 (1 / 50)))
    (hz : ∀ t ∈ Set.Icc 0 (1 / 50 : ℝ), 2 ≤ Z t)
    (h : ∀ t ∈ Set.Ioo 0 (1 / 50 : ℝ),
      DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ Z t ∧
      (k - 1100 * t^2 / 6) * t ≤ deriv J t ∧
      |J t| ≤ (K / 2 + 1100 * t^2 / 24) * t^2 ∧ |deriv Z t| ≤ 100 * t) :
    StrictMonoOn (fun t => J t / Z t) (Set.Icc 0 (1 / 50)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact hcJ.div hcZ (fun t ht => by linarith [hz t ht])
  · intro t ht
    rw [interior_Icc] at ht
    have hz₂ := hz t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hJ, hZ, hD, hB, hZ'⟩ := h t ht
    have hn : Z t ≠ 0 := by linarith
    have hquot : HasDerivAt (fun x => J x / Z x)
        ((deriv J t * Z t - J t * deriv Z t) / Z t^2) t :=
      hJ.hasDerivAt.div hZ.hasDerivAt hn
    rw [hquot.deriv]
    exact explicit_radius_quotient_slope t (J t) (deriv J t) (Z t) (deriv Z t) k K
      ht.1 ht.2.le hk hK hD hB hz₂ hZ'

end ATUF.Winding

#print axioms ATUF.Winding.explicit_radius_quotient_slope
#print axioms ATUF.Winding.explicit_radius_strictMono_quotient

namespace ATUF.Winding

/-- Integrate a monomial bound on a derivative along a nonnegative interval. -/
theorem integrate_power_bound (f g : ℝ → ℝ) (r C : ℝ) (n : ℕ)
    (hf₀ : f 0 = 0) (hd : ∀ x ∈ Set.Icc 0 r, HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Set.Icc 0 r, |g x| ≤ C * ((n : ℝ) + 1) * x^n) :
    ∀ x ∈ Set.Icc 0 r, |f x| ≤ C * x^(n+1) := by
  let p : ℝ → ℝ := fun x => C * x^(n+1)
  let q : ℝ → ℝ := fun x => C * ((n : ℝ) + 1) * x^n
  have hp (x : ℝ) : HasDerivAt p (q x) x := by
    simpa [p, q, Nat.cast_succ, mul_assoc] using
      (hasDerivAt_pow (n+1) x).const_mul C
  have hp₀ : p 0 = 0 := by simp [p, pow_succ]
  have mono (v w : ℝ → ℝ) (hv₀ : v 0 = 0)
      (hvw : ∀ x ∈ Set.Icc 0 r, HasDerivAt v (w x) x)
      (hw : ∀ x ∈ Set.Icc 0 r, w x ≤ q x) :
      ∀ x ∈ Set.Icc 0 r, v x ≤ p x := by
    have hder (x : ℝ) (hx : x ∈ Set.Icc 0 r) :
        HasDerivAt (fun t => p t - v t) (q x - w x) x := (hp x).sub (hvw x hx)
    have hm : MonotoneOn (fun t => p t - v t) (Set.Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hder x (interior_subset hx)).deriv]
        exact sub_nonneg.mpr (hw x (interior_subset hx))
    intro x hx
    have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hx.1.trans hx.2⟩
    have hh := hm h0 hx hx.1
    dsimp only at hh
    rw [hp₀, hv₀, sub_zero] at hh
    exact sub_nonneg.mp hh
  intro x hx
  refine abs_le.mpr ⟨?_, mono f g hf₀ hd (fun y hy => (le_abs_self _).trans (hb y hy)) x hx⟩
  exact neg_le.mp (mono (fun y => -f y) (fun y => -g y) (by simp [hf₀])
    (fun y hy => (hd y hy).neg) (fun y hy => (neg_le_abs _).trans (hb y hy)) x hx)

/-- The fourth-derivative enclosure yields the two precise Taylor bounds
used in the radius certificate. Each function represents a consecutive derivative. -/
theorem even_taylor_radius_bounds
    (J D₁ D₂ D₃ D₄ : ℝ → ℝ) (r M : ℝ)
    (hJ₀ : J 0 = 0) (hD₁₀ : D₁ 0 = 0) (hD₃₀ : D₃ 0 = 0)
    (h₁ : ∀ x ∈ Set.Icc 0 r, HasDerivAt J (D₁ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 r, HasDerivAt D₁ (D₂ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 r, HasDerivAt D₂ (D₃ x) x)
    (h₄ : ∀ x ∈ Set.Icc 0 r, HasDerivAt D₃ (D₄ x) x)
    (hb : ∀ x ∈ Set.Icc 0 r, |D₄ x| ≤ M) :
    ∀ x ∈ Set.Icc 0 r,
      |D₁ x - D₂ 0 * x| ≤ M * x^3 / 6 ∧
      |J x - D₂ 0 * x^2 / 2| ≤ M * x^4 / 24 := by
  let c := D₂ 0
  have hthree := integrate_power_bound D₃ D₄ r M 0 hD₃₀ h₄
    (by simpa using hb)
  have htwo := integrate_power_bound (fun x => D₂ x - c) D₃ r (M/2) 1
    (by simp [c]) (fun x hx => (h₃ x hx).sub_const c) (by
      intro x hx
      have he : M * x^(0+1) = M / 2 * (((↑(1 : ℕ)) : ℝ) + 1) * x^1 := by norm_num
      rw [← he]
      exact hthree x hx)
  have hone := integrate_power_bound (fun x => D₁ x - c*x) (fun x => D₂ x - c) r (M/6) 2
    (by simp [hD₁₀]) (by
      intro x hx
      have hp : HasDerivAt (fun y : ℝ => c*y) c x := by
        simpa [id] using (hasDerivAt_id x).const_mul c
      exact (h₂ x hx).sub hp) (by
      intro x hx
      have he : M / 2 * x^(1+1) = M / 6 * (((↑(2 : ℕ)) : ℝ) + 1) * x^2 := by norm_num; exact Or.inl (by ring)
      rw [← he]
      exact htwo x hx)
  have hzero := integrate_power_bound (fun x => J x - (c/2)*x^2) (fun x => D₁ x - c*x) r
    (M/24) 3 (by simp [hJ₀]) (by
      intro x hx
      have hp := (hasDerivAt_pow 2 x).const_mul (c/2)
      have he : c / 2 * (((2 : ℕ) : ℝ) * x^(2-1)) = c*x := by norm_num; ring
      have hp' : HasDerivAt (fun y : ℝ => (c/2)*y^2) (c*x) x := by
        simpa only [he] using hp
      exact (h₁ x hx).sub hp') (by
      intro x hx
      have he : M / 6 * x^(2+1) = M / 24 * (((↑(3 : ℕ)) : ℝ) + 1) * x^3 := by norm_num; exact Or.inl (by ring)
      rw [← he]
      exact hone x hx)
  intro x hx
  have he₁ : M / 6 * x^(2+1) = M*x^3/6 := by ring
  have he₂ : M / 24 * x^(3+1) = M*x^4/24 := by ring
  have he₃ : D₂ 0*x^2/2 = (c/2)*x^2 := by dsimp [c]; ring
  rw [← he₁, ← he₂, he₃]
  exact ⟨hone x hx, hzero x hx⟩

end ATUF.Winding

#print axioms ATUF.Winding.integrate_power_bound
#print axioms ATUF.Winding.even_taylor_radius_bounds
