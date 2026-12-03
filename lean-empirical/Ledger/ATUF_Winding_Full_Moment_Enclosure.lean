import Mathlib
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
