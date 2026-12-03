import Mathlib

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
