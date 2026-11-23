import Mathlib
import ATUF_Curvature

/-! Algebraic interface between spherical metric derivative identities and
the curvature ceiling. The differential-geometric curvature formula itself
remains a premise, not a mechanized tensor computation. -/

namespace ATUF.Metric

theorem spherical_curvature_interface
    (ell fpp fp_over_r angular K a b d : ℝ)
    (hell : 0 < ell)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h1 : ell^2 * fpp = 3*d - 2*a)
    (h2 : ell^2 * fp_over_r = a - 3*b)
    (h3 : ell^2 * angular = a)
    (hgeom : K = fpp^2 + 4*fp_over_r^2 + 4*angular^2) :
    K ≤ 24 / ell^4 := by
  apply ATUF.Curvature.dimensionful_curvature_bound ell K a b d
    hell ha ha1 hb hba hd hd1
  calc
    K * ell^4 = (ell^2 * fpp)^2 + 4*(ell^2 * fp_over_r)^2 +
        4*(ell^2 * angular)^2 := by rw [hgeom]; ring
    _ = ATUF.Curvature.normalizedK a b d := by
      rw [h1, h2, h3]
      rfl

#print axioms spherical_curvature_interface

end ATUF.Metric
