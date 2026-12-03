import Mathlib
set_option warningAsError true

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
