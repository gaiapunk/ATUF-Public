import Mathlib
set_option warningAsError true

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

noncomputable def windingLogLo : ℕ → ℝ
  | 2 => 0.693146
  | 3 => 1.098611
  | 4 => 1.386293
  | 5 => 1.609436
  | 6 => 1.791758
  | 7 => 1.945909
  | 8 => 2.079440
  | 9 => 2.197223
  | 10 => 2.302584
  | 11 => 2.397894
  | 12 => 2.484905
  | 13 => 2.564948
  | 14 => 2.639056
  | 15 => 2.708049
  | 16 => 2.772587
  | 17 => 2.833212
  | 18 => 2.890370
  | 19 => 2.944437
  | 20 => 2.995731
  | 21 => 3.044521
  | 22 => 3.091041
  | 23 => 3.135493
  | 24 => 3.178052
  | _ => 0

noncomputable def windingLogHi : ℕ → ℝ
  | 2 => 0.693149
  | 3 => 1.098614
  | 4 => 1.386296
  | 5 => 1.609439
  | 6 => 1.791761
  | 7 => 1.945912
  | 8 => 2.079443
  | 9 => 2.197226
  | 10 => 2.302587
  | 11 => 2.397897
  | 12 => 2.484908
  | 13 => 2.564951
  | 14 => 2.639059
  | 15 => 2.708052
  | 16 => 2.772590
  | 17 => 2.833215
  | 18 => 2.890373
  | 19 => 2.944440
  | 20 => 2.995734
  | 21 => 3.044524
  | 22 => 3.091044
  | 23 => 3.135496
  | 24 => 3.178055
  | _ => 0

theorem winding_log_interval (g : ℕ) (h₁ : 1 ≤ g) (h₂ : g ≤ 24) :
    windingLogLo g ≤ Real.log (g : ℝ) ∧ Real.log (g : ℝ) ≤ windingLogHi g := by
  interval_cases g <;> first
  | (norm_num [windingLogLo, windingLogHi]; done)
  | exact log_2_enclosure
  | exact log_3_enclosure
  | exact log_4_enclosure
  | exact log_5_enclosure
  | exact log_6_enclosure
  | exact log_7_enclosure
  | exact log_8_enclosure
  | exact log_9_enclosure
  | exact log_10_enclosure
  | exact log_11_enclosure
  | exact log_12_enclosure
  | exact log_13_enclosure
  | exact log_14_enclosure
  | exact log_15_enclosure
  | exact log_16_enclosure
  | exact log_17_enclosure
  | exact log_18_enclosure
  | exact log_19_enclosure
  | exact log_20_enclosure
  | exact log_21_enclosure
  | exact log_22_enclosure
  | exact log_23_enclosure
  | exact log_24_enclosure

theorem finite_winding_moment_enclosure {ι : Type*} (s : Finset ι)
    (q g : ι → ℕ) (a : ι → ℝ)
    (ha : ∀ p ∈ s, 0 ≤ a p) (hg : ∀ p ∈ s, 1 ≤ g p ∧ g p ≤ 24)
    (hlo : ∀ p ∈ s, 0 ≤ windingLogLo (g p)) :
    (∑ p ∈ s, a p*windingLogLo (g p)*(0.7408182206 : ℝ)^(q p)) ≤
    (∑ p ∈ s, a p*Real.log (g p : ℝ)*Real.exp (-(3/10 : ℝ)*(q p : ℝ))) ∧
    (∑ p ∈ s, a p*Real.log (g p : ℝ)*Real.exp (-(3/10 : ℝ)*(q p : ℝ))) ≤
    (∑ p ∈ s, a p*windingLogHi (g p)*(0.7408182208 : ℝ)^(q p)) := by
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have hlog := winding_log_interval (g p) (hg p hp).1 (hg p hp).2
    have hw := heat_weight_enclosure (q p)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog.1 (ha p hp)) hw.1
      (pow_nonneg (by norm_num) _) (mul_nonneg (ha p hp) ((hlo p hp).trans hlog.1))
  · apply Finset.sum_le_sum
    intro p hp
    have hlog := winding_log_interval (g p) (hg p hp).1 (hg p hp).2
    have hw := heat_weight_enclosure (q p)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog.2 (ha p hp)) hw.2
      (Real.exp_pos _).le (mul_nonneg (ha p hp) ((hlo p hp).trans (hlog.1.trans hlog.2)))

end ATUF.Winding
#print axioms ATUF.Winding.winding_log_interval
#print axioms ATUF.Winding.finite_winding_moment_enclosure
