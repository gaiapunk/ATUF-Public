import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ATUF.ShapeResponse

/-- A lapse-weighted quadratic term in two shape velocities has the inverse
coefficient in its Legendre transform. In the homogeneous torus calculation,
`w = F * area / (lapse * y²)`; the remaining action is supplied separately. -/
theorem shape_legendre {w v₁ v₂ : ℝ} (hw : w ≠ 0) :
    (w * v₁) * v₁ + (w * v₂) * v₂ - w / 2 * (v₁^2 + v₂^2) =
      ((w * v₁)^2 + (w * v₂)^2) / (2 * w) := by
  field_simp [hw]
  ring

/-- Shape derivatives of a block Hamiltonian `H_other + α * C` are
`α` times those of its Casimir `C`. Their canonical shape bracket vanishes.
The theorem assumes `α` and `H_other` are independent of shape coordinates
and momenta through the supplied derivatives. -/
theorem shape_casimir_bracket_zero {a b c d Cx Cy Cpx Cpy α : ℝ}
    (hx : a = α * Cx) (hy : b = α * Cy)
    (hpx : c = α * Cpx) (hpy : d = α * Cpy) :
    Cx*c + Cy*d - Cpx*a - Cpy*b = 0 := by
  rw [hx, hy, hpx, hpy]
  ring

#print axioms shape_legendre
#print axioms shape_casimir_bracket_zero

end ATUF.ShapeResponse
