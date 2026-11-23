import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

namespace ATUF.CalibratedScale

/-- The nonnegative transformed scale used in the reciprocal response. -/
noncomputable def responseScale (d F : ℝ) : ℝ := 2 * (Real.cosh ((F - 1) / d) - 1)

/-- A nondegenerate calibration visits a full positive interval of transformed
scales inside any field interval containing the normalized vacuum. -/
theorem responseScale_covers_positive_interval {l r d : ℝ}
    (hanchor : (1 : ℝ) ∈ Set.Ioo l r) (hd : d ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ Set.Ioo 0 R ⊆ responseScale d '' Set.Ioo l r := by
  obtain ⟨F₀, hF₀₁, hF₀ᵣ⟩ := exists_between hanchor.2
  have hcontinuous : Continuous (responseScale d) := by
    unfold responseScale
    exact continuous_const.mul ((Real.continuous_cosh.comp
      ((continuous_id.sub continuous_const).div_const d)).sub continuous_const)
  have hzero : responseScale d 1 = 0 := by simp [responseScale]
  have hpos : 0 < responseScale d F₀ :=
    mul_pos two_pos (sub_pos.mpr (Real.one_lt_cosh.mpr
      (div_ne_zero (sub_ne_zero.mpr hF₀₁.ne') hd)))
  refine ⟨responseScale d F₀, hpos, ?_⟩
  intro t ht
  have hcovered := intermediate_value_Ioo hF₀₁.le hcontinuous.continuousOn
  rw [hzero] at hcovered
  obtain ⟨F, hF, hsample⟩ := hcovered ht
  exact ⟨F, ⟨hanchor.1.trans hF.1, hF.2.trans hF₀ᵣ⟩, hsample⟩

#print axioms responseScale_covers_positive_interval

end ATUF.CalibratedScale
