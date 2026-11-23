import Mathlib

/-! Global constitutive inversion, eliminated curvature action, and passive response. -/
noncomputable section
namespace ATUF.Response

structure StiffLaw where
  force : ℝ → ℝ
  floor : ℝ
  positive : 0 < floor
  smooth : Differentiable ℝ force
  bound : ∀ x, floor ≤ deriv force x

namespace StiffLaw
variable (L : StiffLaw)

theorem secant {x y : ℝ} (h : x ≤ y) :
    L.floor * (y-x) ≤ L.force y - L.force x :=
  mul_sub_le_image_sub_of_le_deriv L.smooth L.bound h

theorem increasing : StrictMono L.force := by
  intro x y h
  have := L.secant h.le
  have := mul_pos L.positive (sub_pos.mpr h)
  linarith

theorem onto : Function.Surjective L.force := by
  intro y
  let r := |y - L.force 0| / L.floor
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) L.positive.le
  have he : L.floor * r = |y - L.force 0| := by
    dsimp [r]; field_simp [L.positive.ne']
  have ha := L.secant (x := -r) (y := 0) (by linarith)
  have hb := L.secant (x := 0) (y := r) hr
  have hlo := neg_abs_le (y - L.force 0)
  have hhi := le_abs_self (y - L.force 0)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
    L.smooth.continuous.continuousOn (show y ∈ Set.Icc (L.force (-r)) (L.force r) from
      ⟨by nlinarith, by nlinarith⟩)
  exact ⟨x,hx⟩

def lawIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective L.force L.increasing L.onto

def strain (t : ℝ) : ℝ := L.lawIso.symm t

theorem force_strain (t : ℝ) : L.force (L.strain t) = t := L.lawIso.apply_symm_apply t

theorem unique_strain (t : ℝ) : ∃! x, L.force x = t :=
  ⟨L.strain t, L.force_strain t, fun _ hx => L.increasing.injective (hx.trans (L.force_strain t).symm)⟩

theorem strain_derivative (t : ℝ) :
    HasDerivAt L.strain (deriv L.force (L.strain t))⁻¹ t := by
  apply HasDerivAt.of_local_left_inverse (L.lawIso.symm.continuous.continuousAt)
    (L.smooth (L.strain t)).hasDerivAt (lt_of_lt_of_le L.positive (L.bound _)).ne'
  exact Filter.Eventually.of_forall L.force_strain

def dual (W : ℝ → ℝ) (t : ℝ) := t * L.strain t - W (L.strain t)

theorem dual_maximum (W : ℝ → ℝ) (hW : ∀ x, HasDerivAt W (L.force x) x) (t : ℝ) :
    IsGreatest (Set.range (fun x => t*x-W x)) (L.dual W t) := by
  have eqD : deriv W = L.force := funext fun x => (hW x).deriv
  have mono : Monotone (deriv W) := eqD ▸ L.increasing.monotone
  have cv := Monotone.convexOn_univ_of_deriv (fun x => (hW x).differentiableAt) mono
  refine ⟨⟨L.strain t, rfl⟩, ?_⟩
  rintro _ ⟨x,rfl⟩
  change t*x-W x ≤ t*L.strain t-W (L.strain t)
  rcases lt_trichotomy x (L.strain t) with h | h | h
  · have b := cv.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ _) h (hW _)
    rw [slope_def_field, L.force_strain, div_le_iff₀ (sub_pos.mpr h)] at b
    nlinarith only [b]
  · rw [h]
  · have b := cv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ x) h (hW _)
    rw [slope_def_field, L.force_strain, le_div_iff₀ (sub_pos.mpr h)] at b
    nlinarith only [b]

theorem dual_derivative (W : ℝ → ℝ) (hW : ∀ x, HasDerivAt W (L.force x) x) (t : ℝ) :
    HasDerivAt (L.dual W) (L.strain t) t := by
  have h := ((hasDerivAt_id t).mul (L.strain_derivative t)).sub
    ((hW _).comp t (L.strain_derivative t))
  simpa [dual, Function.comp_def, L.force_strain] using h

/-- Curvature R couples to strain through c R / k. -/
def action (W : ℝ → ℝ) (a k c R : ℝ) := a * R + k * L.dual W ((c/k)*R)

theorem action_derivative (W : ℝ → ℝ) (hW : ∀ x, HasDerivAt W (L.force x) x)
    (a k c R : ℝ) (hk : k ≠ 0) :
    HasDerivAt (L.action W a k c) (a + c * L.strain ((c/k)*R)) R := by
  have u := (hasDerivAt_id R).const_mul (c/k)
  have h := ((hasDerivAt_id R).const_mul a).add
    (((L.dual_derivative W hW _).comp R u).const_mul k)
  convert h using 1
  simp [id_eq]; field_simp; ring

theorem action_second (W : ℝ → ℝ) (hW : ∀ x, HasDerivAt W (L.force x) x)
    (a k c R : ℝ) (hk : k ≠ 0) :
    HasDerivAt (deriv (L.action W a k c))
      (c^2 / (k * deriv L.force (L.strain ((c/k)*R)))) R := by
  have eqn : deriv (L.action W a k c) = fun r => a + c * L.strain ((c/k)*r) :=
    funext fun r => (L.action_derivative W hW a k c r hk).deriv
  rw [eqn]
  have h := (((L.strain_derivative _).comp R ((hasDerivAt_id R).const_mul (c/k))).const_mul c).const_add a
  convert h using 1
  simp only [id_eq, mul_one]; ring

theorem curvature_bounds (k c t : ℝ) (hk : 0 < k) (hc : c ≠ 0) :
    0 < c^2 / (k * deriv L.force (L.strain t)) ∧
    c^2 / (k * deriv L.force (L.strain t)) ≤ c^2 / (k * L.floor) := by
  have hd := lt_of_lt_of_le L.positive (L.bound (L.strain t))
  exact ⟨div_pos (sq_pos_of_ne_zero hc) (mul_pos hk hd),
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hk L.positive)
      (mul_le_mul_of_nonneg_left (L.bound _) hk.le)⟩
end StiffLaw

def bathEnergy {n : ℕ} (V : ℝ) (ω t x p : Fin n → ℝ) : ℝ :=
  V + ∑ i, (p i ^ 2 + (ω i * (x i - t i)) ^ 2) / 2

theorem bath_lower {n : ℕ} (V : ℝ) (ω t x p : Fin n → ℝ) :
    V ≤ bathEnergy V ω t x p := by
  unfold bathEnergy
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

theorem bath_relaxed {n : ℕ} (V : ℝ) (ω t : Fin n → ℝ) :
    bathEnergy V ω t t (fun _ => 0) = V := by simp [bathEnergy]

theorem bath_minimum {n : ℕ} (V : ℝ) (ω t : Fin n → ℝ) :
    IsLeast (Set.range (fun z : (Fin n → ℝ) × (Fin n → ℝ) => bathEnergy V ω t z.1 z.2)) V :=
  ⟨⟨(t, fun _ => 0), bath_relaxed _ _ _⟩, fun _ ⟨_,hz⟩ => hz ▸ bath_lower _ _ _ _ _⟩

def response (r j : ℝ) : ℂ := (⟨r,-j⟩ : ℂ)⁻¹

theorem absorption (r j : ℝ) : (response r j).im = j / (r^2 + j^2) := by
  simp [response, Complex.inv_im, Complex.normSq_apply, pow_two]

theorem passive (r j : ℝ) (h : 0 < j) : 0 < (response r j).im := by
  rw [absorption]; positivity

def exterior (χ : ℝ → ℂ) (t : ℝ) := χ t - ((χ 0).re : ℂ)

theorem zero_static (χ : ℝ → ℂ) (h : (χ 0).im = 0) : exterior χ 0 = 0 := by
  apply Complex.ext <;> simp [exterior,h]

theorem same_absorption (χ : ℝ → ℂ) (t : ℝ) : (exterior χ t).im = (χ t).im := by
  simp [exterior]

end ATUF.Response

#print axioms ATUF.Response.StiffLaw.secant
#print axioms ATUF.Response.StiffLaw.increasing
#print axioms ATUF.Response.StiffLaw.onto
#print axioms ATUF.Response.StiffLaw.force_strain
#print axioms ATUF.Response.StiffLaw.unique_strain
#print axioms ATUF.Response.StiffLaw.strain_derivative
#print axioms ATUF.Response.StiffLaw.dual_maximum
#print axioms ATUF.Response.StiffLaw.dual_derivative
#print axioms ATUF.Response.StiffLaw.action_derivative
#print axioms ATUF.Response.StiffLaw.action_second
#print axioms ATUF.Response.StiffLaw.curvature_bounds
#print axioms ATUF.Response.bath_lower
#print axioms ATUF.Response.bath_relaxed
#print axioms ATUF.Response.bath_minimum
#print axioms ATUF.Response.absorption
#print axioms ATUF.Response.passive
#print axioms ATUF.Response.zero_static
#print axioms ATUF.Response.same_absorption
