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
