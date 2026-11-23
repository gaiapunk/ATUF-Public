import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace ATUF.EntireSpectrum

private def evalHom {K : Set ℂ} (x : K) : (K →ᵇ ℂ) →* ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem locallyUniform_response {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖) :
    TendstoLocallyUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∏ k ∈ s, (1 + a k * z))
      (fun z : ℂ => ∏' k, (1 + a k * z)) atTop univ := by
  classical
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hKempty : K = ∅
  · simp [hKempty]
  haveI : Nonempty K := (nonempty_subtype.2 (nonempty_iff_ne_empty.2 hKempty))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let b : ℕ → K →ᵇ ℂ := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => a k * x.val, continuous_const.mul continuous_subtype_val⟩
  have hR0 : 0 ≤ R := by
    obtain ⟨x⟩ := ‹Nonempty K›
    exact (norm_nonneg x.val).trans (hR _ x.prop)
  have hb : Summable fun k => ‖b k‖ := by
    refine (ha.mul_right R).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) hR0)).2
    intro x
    change ‖a k * x.val‖ ≤ ‖a k‖ * R
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hR _ x.prop) (norm_nonneg _)
  have hP := (multipliable_one_add_of_summable hb).hasProd
  have hEval (x : K) :
      (∏' k, (1 + b k)) x = ∏' k, (1 + a k * x.val) := by
    have hh := hP.map (evalHom x) BoundedContinuousFunction.continuous_eval_const
    exact hh.tprod_eq.symm
  have hd := (Metric.tendsto_nhds.mp hP ε hε)
  filter_upwards [hd] with s hs z hz
  let x : K := ⟨z, hz⟩
  have he : (∏ k ∈ s, (1 + b k)) x = ∏ k ∈ s, (1 + a k * z) :=
    map_prod (evalHom x) (fun k => 1 + b k) s
  rw [← hEval x, ← he]
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (by simpa [dist_comm] using hs)

theorem differentiable_response {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖) :
    Differentiable ℂ (fun z : ℂ => ∏' k, (1 + a k * z)) := by
  rw [← differentiableOn_univ]
  apply (locallyUniform_response ha).differentiableOn _ isOpen_univ
  exact Eventually.of_forall fun s =>
    (Differentiable.finset_prod (fun k _ =>
      (differentiable_const (1 : ℂ)).add ((differentiable_const (a k)).mul differentiable_id))).differentiableOn

theorem response_eq_of_frequently_eq {a b : ℕ → ℂ} {z₀ : ℂ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (h : ∃ᶠ z in 𝓝[≠] z₀, (∏' k, (1 + a k * z)) = ∏' k, (1 + b k * z)) :
    (fun z : ℂ => ∏' k, (1 + a k * z)) = fun z : ℂ => ∏' k, (1 + b k * z) := by
  exact AnalyticOnNhd.eq_of_frequently_eq
    (fun z _ => (differentiable_response ha).analyticAt z)
    (fun z _ => (differentiable_response hb).analyticAt z) h

/-- An exact response on any nonempty real open interval determines the entire product. -/
theorem response_eq_of_real_interval {a b : ℕ → ℂ} {l r : ℝ}
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (hlr : l < r)
    (h : ∀ x ∈ Ioo l r, (∏' k, (1 + a k * (x : ℂ))) = ∏' k, (1 + b k * (x : ℂ))) :
    (fun z : ℂ => ∏' k, (1 + a k * z)) = fun z : ℂ => ∏' k, (1 + b k * z) := by
  apply response_eq_of_frequently_eq (z₀ := (l : ℂ)) ha hb
  let E : Set ℂ := {z | (∏' k, (1 + a k * z)) = ∏' k, (1 + b k * z)}
  change ∃ᶠ z in 𝓝[≠] (l : ℂ), z ∈ E
  apply (mem_closure_ne_iff_frequently_within (s := E)).1
  have hl : l ∈ closure (Ioo l r) := by
    rw [closure_Ioo hlr.ne]
    exact ⟨le_rfl, hlr.le⟩
  have himage : (l : ℂ) ∈ closure (Complex.ofReal '' Ioo l r) :=
    image_closure_subset_closure_image Complex.continuous_ofReal ⟨l, hl, rfl⟩
  apply closure_mono _ himage
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨h x hx, ?_⟩
  simpa using hx.1.ne'

#print axioms locallyUniform_response
#print axioms differentiable_response
#print axioms response_eq_of_frequently_eq
#print axioms response_eq_of_real_interval

end ATUF.EntireSpectrum
