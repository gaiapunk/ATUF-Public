import Mathlib
set_option warningAsError true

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
