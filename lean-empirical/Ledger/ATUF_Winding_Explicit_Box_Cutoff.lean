import Mathlib
set_option warningAsError true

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
