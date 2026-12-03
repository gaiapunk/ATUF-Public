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
