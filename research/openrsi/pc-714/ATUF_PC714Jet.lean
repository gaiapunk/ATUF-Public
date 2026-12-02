import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

namespace ATUF.PC714

/-- The first component of the initial layered velocity. -/
noncomputable def initialA (_x z : ℝ) : ℝ := Real.sin z

/-- The second component of the initial layered velocity, with sign parameter `s`. -/
noncomputable def initialB (s x z : ℝ) : ℝ := Real.sin x + s * Real.sin (x + z)

/-- The Laplacian on functions independent of the second spatial coordinate. -/
noncomputable def layeredLaplacian (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (fun ξ => deriv (fun η => f η z) ξ) x +
    deriv (fun ξ => deriv (f x) ξ) z

/-- The first velocity component's time derivative prescribed by the layered equation. -/
noncomputable def initialDtA (ν x z : ℝ) : ℝ :=
  ν * layeredLaplacian initialA x z

/-- The second velocity component's time derivative prescribed by the layered equation. -/
noncomputable def initialDtB (s ν x z : ℝ) : ℝ :=
  ν * layeredLaplacian (initialB s) x z - initialA x z * deriv (fun ξ => initialB s ξ z) x

/-- The initial conditions and the layered equations at time zero, with right time derivatives. -/
structure IsLayeredSolutionAtZero (s ν : ℝ) (A B : ℝ → ℝ → ℝ → ℝ) : Prop where
  initial_A : A 0 = initialA
  initial_B : B 0 = initialB s
  equation_A (x z : ℝ) :
    HasDerivWithinAt (fun t => A t x z) (ν * layeredLaplacian (A 0) x z) (Set.Ici 0) 0
  equation_B (x z : ℝ) :
    HasDerivWithinAt (fun t => B t x z)
      (ν * layeredLaplacian (B 0) x z - A 0 x z * deriv (fun ξ => B 0 ξ z) x)
      (Set.Ici 0) 0

theorem IsLayeredSolutionAtZero.hasDerivWithinAt_A {s ν : ℝ} {A B : ℝ → ℝ → ℝ → ℝ}
    (h : IsLayeredSolutionAtZero s ν A B) (x z : ℝ) :
    HasDerivWithinAt (fun t => A t x z) (initialDtA ν x z) (Set.Ici 0) 0 := by
  simpa only [h.initial_A, initialDtA] using h.equation_A x z

theorem IsLayeredSolutionAtZero.hasDerivWithinAt_B {s ν : ℝ} {A B : ℝ → ℝ → ℝ → ℝ}
    (h : IsLayeredSolutionAtZero s ν A B) (x z : ℝ) :
    HasDerivWithinAt (fun t => B t x z) (initialDtB s ν x z) (Set.Ici 0) 0 := by
  simpa only [h.initial_A, h.initial_B, initialDtB] using h.equation_B x z

private theorem hasDerivAt_sin_add_const (x z : ℝ) :
    HasDerivAt (fun ξ => Real.sin (ξ + z)) (Real.cos (x + z)) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).add_const z).sin

private theorem hasDerivAt_cos_add_const (x z : ℝ) :
    HasDerivAt (fun ξ => Real.cos (ξ + z)) (-Real.sin (x + z)) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).add_const z).cos

theorem initialDxB_eq (s x z : ℝ) :
    deriv (fun ξ => initialB s ξ z) x = Real.cos x + s * Real.cos (x + z) :=
  ((Real.hasDerivAt_sin x).add ((hasDerivAt_sin_add_const x z).const_mul s)).deriv

private theorem initialDzB_eq (s x z : ℝ) :
    deriv (initialB s x) z = s * Real.cos (x + z) := by
  have h := ((hasDerivAt_sin_add_const z x).const_mul s).const_add (Real.sin x)
  simpa only [initialB, add_comm] using h.deriv

theorem layeredLaplacian_initialA (x z : ℝ) :
    layeredLaplacian initialA x z = -Real.sin z := by
  have dx : (fun ξ => deriv (fun η => initialA η z) ξ) = fun _ => 0 := by
    funext ξ
    simp [initialA]
  have dz : (fun ξ => deriv (initialA x) ξ) = Real.cos := by
    funext ξ
    exact (Real.hasDerivAt_sin ξ).deriv
  rw [layeredLaplacian, dx, dz, (Real.hasDerivAt_cos z).deriv]
  simp

theorem layeredLaplacian_initialB (s x z : ℝ) :
    layeredLaplacian (initialB s) x z = -Real.sin x - 2 * s * Real.sin (x + z) := by
  have dx : (fun ξ => deriv (fun η => initialB s η z) ξ) =
      fun ξ => Real.cos ξ + s * Real.cos (ξ + z) := by
    funext ξ
    exact initialDxB_eq s ξ z
  have dz : (fun ξ => deriv (initialB s x) ξ) =
      fun ξ => s * Real.cos (x + ξ) := by
    funext ξ
    exact initialDzB_eq s x ξ
  have dxx :=
    ((Real.hasDerivAt_cos x).add ((hasDerivAt_cos_add_const x z).const_mul s)).deriv
  have dzz : deriv (fun ξ => s * Real.cos (x + ξ)) z = s * -Real.sin (x + z) := by
    simpa only [add_comm] using ((hasDerivAt_cos_add_const z x).const_mul s).deriv
  rw [layeredLaplacian, dx, dz, dxx, dzz]
  ring

theorem initialDtA_eq (ν x z : ℝ) : initialDtA ν x z = -ν * Real.sin z := by
  rw [initialDtA, layeredLaplacian_initialA]
  ring

private theorem neg_sin_mul_cos (x z : ℝ) :
    -(Real.sin z * Real.cos x) = (Real.sin (x - z) - Real.sin (x + z)) / 2 := by
  rw [Real.sin_sub, Real.sin_add]
  ring

theorem initialDtB_eq (s ν x z : ℝ) :
    initialDtB s ν x z =
      (-ν + s / 2) * Real.sin x + (-2 * ν * s - 1 / 2) * Real.sin (x + z) +
        (1 / 2) * Real.sin (x - z) - (s / 2) * Real.sin (x + 2 * z) := by
  have hshift := neg_sin_mul_cos (x + z) z
  rw [show x + z - z = x by ring, show x + z + z = x + 2 * z by ring] at hshift
  rw [initialDtB, layeredLaplacian_initialB, initialDxB_eq, initialA]
  calc
    _ = ν * (-Real.sin x - 2 * s * Real.sin (x + z)) +
        -(Real.sin z * Real.cos x) + s * -(Real.sin z * Real.cos (x + z)) := by ring
    _ = _ := by
      rw [neg_sin_mul_cos x z, hshift]
      ring

end ATUF.PC714
