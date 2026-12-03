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
