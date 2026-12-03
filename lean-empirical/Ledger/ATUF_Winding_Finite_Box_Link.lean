import Mathlib
set_option warningAsError true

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
