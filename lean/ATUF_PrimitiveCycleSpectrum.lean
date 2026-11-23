import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Primitive torus cycles and summation

Every nonzero oriented integral cycle is a unique positive integer multiple of
one primitive oriented cycle. The torus quadratic form scales by the square of
that integer. The summation lemma reindexes an absolutely summable factorization.
-/
namespace ATUF.PrimitiveCycleSpectrum

abbrev Cycle := ℤ × ℤ
abbrev NonzeroCycle := {v : Cycle // v ≠ (0, 0)}
abbrev PrimitiveCycle := {v : Cycle // Int.gcd v.1 v.2 = 1}
abbrev PositiveMultiplicity := {d : ℕ // 0 < d}

def scaleCycle (d : ℕ) (v : Cycle) : Cycle := ((d : ℤ) * v.1, (d : ℤ) * v.2)

theorem gcd_scaleCycle (d : ℕ) (v : Cycle) :
    Int.gcd (scaleCycle d v).1 (scaleCycle d v).2 = d * Int.gcd v.1 v.2 := by
  simp only [scaleCycle, Int.gcd_mul_left, Int.natAbs_ofNat]

private theorem gcd_positive (v : NonzeroCycle) : 0 < Int.gcd v.val.1 v.val.2 := by
  apply Int.gcd_pos_iff.mpr
  by_cases h₁ : v.val.1 = 0
  · right
    intro h₂
    exact v.property (Prod.ext h₁ h₂)
  · exact Or.inl h₁

private def composeCycle (dv : PositiveMultiplicity × PrimitiveCycle) : NonzeroCycle :=
  ⟨scaleCycle dv.1.val dv.2.val, by
    intro hzero
    have hd : Int.gcd (scaleCycle dv.1.val dv.2.val).1
        (scaleCycle dv.1.val dv.2.val).2 = dv.1.val := by
      rw [gcd_scaleCycle, dv.2.property, mul_one]
    rw [hzero] at hd
    exact dv.1.property.ne' (by simpa using hd.symm)⟩

private def splitCycle (v : NonzeroCycle) : PositiveMultiplicity × PrimitiveCycle :=
  let d := Int.gcd v.val.1 v.val.2
  ⟨⟨d, gcd_positive v⟩,
    ⟨(v.val.1 / (d : ℤ), v.val.2 / (d : ℤ)), Int.gcd_div_gcd_div_gcd (gcd_positive v)⟩⟩

/-- A positive dilation and a primitive oriented cycle determine precisely one
nonzero oriented cycle, with the gcd as its dilation. -/
def primitiveCycleEquiv : PositiveMultiplicity × PrimitiveCycle ≃ NonzeroCycle where
  toFun := composeCycle
  invFun := splitCycle
  left_inv := by
    rintro ⟨⟨d, hd⟩, ⟨v, hprim⟩⟩
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    apply Prod.ext
    · apply Subtype.ext
      change Int.gcd (scaleCycle d v).1 (scaleCycle d v).2 = d
      rw [gcd_scaleCycle, hprim, mul_one]
    · apply Subtype.ext
      change ((scaleCycle d v).1 / (Int.gcd (scaleCycle d v).1 (scaleCycle d v).2 : ℤ),
        (scaleCycle d v).2 / (Int.gcd (scaleCycle d v).1 (scaleCycle d v).2 : ℤ)) = v
      rw [gcd_scaleCycle, hprim, mul_one]
      apply Prod.ext
      · exact Int.mul_ediv_cancel_left v.1 hd'
      · exact Int.mul_ediv_cancel_left v.2 hd'
  right_inv := by
    intro v
    apply Subtype.ext
    apply Prod.ext
    · change (Int.gcd v.val.1 v.val.2 : ℤ) *
        (v.val.1 / (Int.gcd v.val.1 v.val.2 : ℤ)) = v.val.1
      rw [mul_comm]
      exact Int.ediv_mul_cancel Int.gcd_dvd_left
    · change (Int.gcd v.val.1 v.val.2 : ℤ) *
        (v.val.2 / (Int.gcd v.val.1 v.val.2 : ℤ)) = v.val.2
      rw [mul_comm]
      exact Int.ediv_mul_cancel Int.gcd_dvd_right

noncomputable def shapeQ (x y : ℝ) (v : Cycle) : ℝ :=
  (((v.1 : ℝ) + (v.2 : ℝ) * x)^2 + ((v.2 : ℝ) * y)^2) / y

theorem shapeQ_scale (x y : ℝ) (d : ℕ) (v : Cycle) :
    shapeQ x y (scaleCycle d v) = (d : ℝ)^2 * shapeQ x y v := by
  simp only [shapeQ, scaleCycle, Int.cast_mul, Int.cast_natCast]
  ring

theorem shapeQ_pos (x : ℝ) {y : ℝ} (hy : 0 < y) (v : NonzeroCycle) :
    0 < shapeQ x y v.val := by
  unfold shapeQ
  apply div_pos _ hy
  by_cases h₂ : v.val.2 = 0
  · have h₁ : v.val.1 ≠ 0 := fun h => v.property (Prod.ext h h₂)
    simp only [h₂, Int.cast_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h₁)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr h₂) hy.ne'))

private theorem primitive_ne_zero (v : PrimitiveCycle) : v.val ≠ (0, 0) := by
  intro hzero
  have hg := v.property
  rw [hzero] at hg
  simp at hg

/-- The complex exponent of the dilation is doubled because the length in
the partition is squared. -/
theorem shapeQ_cpow_scale (x : ℝ) {y : ℝ} (hy : 0 < y) (d : ℕ)
    (v : NonzeroCycle) (z : ℂ) :
    (shapeQ x y (scaleCycle d v.val) : ℂ)^z =
      (d : ℂ)^(2 * z) * (shapeQ x y v.val : ℂ)^z := by
  rw [shapeQ_scale, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (shapeQ_pos x hy v).le,
    Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.natCast_cpow_natCast_mul d 2 z]
  norm_num

/-- Reindexing the cycle sum and multiplying sums of absolutely summable factors. -/
theorem cycle_sum_factorization (f : NonzeroCycle → ℂ)
    (dilation : PositiveMultiplicity → ℂ) (primitive : PrimitiveCycle → ℂ)
    (hd : Summable fun d => ‖dilation d‖) (hp : Summable fun v => ‖primitive v‖)
    (hf : ∀ dv, f (primitiveCycleEquiv dv) = dilation dv.1 * primitive dv.2) :
    (∑' v, f v) = (∑' d, dilation d) * ∑' v, primitive v := by
  calc
    _ = ∑' dv, f (primitiveCycleEquiv dv) := (primitiveCycleEquiv.tsum_eq f).symm
    _ = ∑' dv : PositiveMultiplicity × PrimitiveCycle, dilation dv.1 * primitive dv.2 :=
      tsum_congr hf
    _ = _ := (tsum_mul_tsum_of_summable_norm hd hp).symm

/-- The exact torus Dirichlet factorization, assuming absolute summability
of the primitive and dilation factors. -/
theorem shape_partition_factorization (x : ℝ) {y : ℝ} (hy : 0 < y) (z : ℂ)
    (hd : Summable fun d : PositiveMultiplicity => ‖(d.val : ℂ)^(2 * z)‖)
    (hp : Summable fun v : PrimitiveCycle => ‖(shapeQ x y v.val : ℂ)^z‖) :
    (∑' v : NonzeroCycle, (shapeQ x y v.val : ℂ)^z) =
      (∑' d : PositiveMultiplicity, (d.val : ℂ)^(2 * z)) *
        (∑' v : PrimitiveCycle, (shapeQ x y v.val : ℂ)^z) := by
  apply cycle_sum_factorization _ _ _ hd hp
  intro dv
  exact shapeQ_cpow_scale x hy dv.1.val ⟨dv.2.val, primitive_ne_zero dv.2⟩ z

#print axioms gcd_scaleCycle
#print axioms primitiveCycleEquiv
#print axioms shapeQ_scale
#print axioms shapeQ_pos
#print axioms shapeQ_cpow_scale
#print axioms cycle_sum_factorization
#print axioms shape_partition_factorization

end ATUF.PrimitiveCycleSpectrum
