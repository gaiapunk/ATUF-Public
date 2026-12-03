import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem nonneg_product_tsum {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ)
    (ha : Summable a) (hb : Summable b) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 ≤ b j) :
    (∑' p : ι × κ, a p.1*b p.2) = (∑' i, a i)*(∑' j, b j) := by
  rw [(ha.mul_of_nonneg hb ha₀ hb₀).tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

theorem square_tail_union {ι : Type*} (a : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (ha : Summable a) (ha₀ : ∀ i, 0 ≤ a i) :
    (∑' p : ι × ι, if P p.1 ∨ P p.2 then a p.1*a p.2 else 0) ≤
      2*(∑' i, if P i then a i else 0)*(∑' i, a i) := by
  let b := fun i => if P i then a i else 0
  have hb₀ (i : ι) : 0 ≤ b i := by dsimp [b]; split <;> simp_all
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le hb₀ _ ha
    intro i
    dsimp [b]
    split <;> simp_all
  let f := fun p : ι × ι => if P p.1 ∨ P p.2 then a p.1*a p.2 else 0
  have hsum₁ := hb.mul_of_nonneg ha hb₀ ha₀
  have hsum₂ := ha.mul_of_nonneg hb ha₀ hb₀
  have hf₀ (p : ι × ι) : 0 ≤ f p := by
    dsimp [f]
    split
    · exact mul_nonneg (ha₀ p.1) (ha₀ p.2)
    · exact le_rfl
  have hle (p : ι × ι) : f p ≤ b p.1*a p.2+a p.1*b p.2 := by
    by_cases h₁ : P p.1 <;> by_cases h₂ : P p.2 <;>
      simp [f,b,h₁,h₂, mul_nonneg (ha₀ p.1) (ha₀ p.2)]
  have hf := Summable.of_nonneg_of_le hf₀ hle (hsum₁.add hsum₂)
  calc
    _ ≤ (∑' p : ι × ι, (b p.1*a p.2+a p.1*b p.2)) :=
      hf.tsum_le_tsum hle (hsum₁.add hsum₂)
    _ = _ := by
      rw [hsum₁.tsum_add hsum₂, nonneg_product_tsum b a hb ha hb₀ ha₀,
        nonneg_product_tsum a b ha hb ha₀ hb₀]
      change _ = 2*(∑' i, b i)*(∑' i, a i)
      ring

end ATUF.Winding
#print axioms ATUF.Winding.nonneg_product_tsum
#print axioms ATUF.Winding.square_tail_union
