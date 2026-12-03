import Mathlib
set_option warningAsError true

namespace ATUF.Winding

theorem heat_term_first (q : ℝ → ℝ) (β w x d : ℝ)
    (h : HasDerivAt q d x) :
    HasDerivAt (fun y => w * Real.exp (-β*q y))
      (w*(-β*d)*Real.exp (-β*q x)) x := by
  convert ((h.const_mul (-β)).exp).const_mul w using 1
  ring

theorem heat_term_second (q q₁ : ℝ → ℝ) (β w x r : ℝ)
    (h : HasDerivAt q (q₁ x) x) (h₁ : HasDerivAt q₁ r x) :
    HasDerivAt (fun y => w*(-β*q₁ y)*Real.exp (-β*q y))
      (w*(β^2*(q₁ x)^2-β*r)*Real.exp (-β*q x)) x := by
  have hd := (h₁.const_mul (-β)).const_mul w
  have he := (h.const_mul (-β)).exp
  convert hd.mul he using 1
  ring

theorem shear_length_derivatives (m n x : ℝ) :
    HasDerivAt (fun y => (m+n*y)^2+n^2) (2*n*(m+n*x)) x ∧
    HasDerivAt (fun y => 2*n*(m+n*y)) (2*n^2) x := by
  have h := ((hasDerivAt_id x).const_mul n).const_add m
  constructor
  · convert (h.pow 2).add_const (n^2) using 1
    · funext y
      rfl
    · simp only [id_eq]
      ring
  · convert h.const_mul (2*n) using 1
    · funext y
      rfl
    · simp only [mul_one]
      ring

theorem stretch_length_derivatives (m n x : ℝ) :
    HasDerivAt (fun y => Real.exp (-y)*m^2+Real.exp y*n^2)
      (Real.exp x*n^2-Real.exp (-x)*m^2) x ∧
    HasDerivAt (fun y => Real.exp y*n^2-Real.exp (-y)*m^2)
      (Real.exp (-x)*m^2+Real.exp x*n^2) x := by
  have hₘ := ((hasDerivAt_id x).neg.exp).mul_const (m^2)
  have hₙ := (hasDerivAt_id x).exp.mul_const (n^2)
  constructor
  · convert hₘ.add hₙ using 1
    · funext y
      rfl
    · simp only [id_eq, Pi.neg_apply]
      ring
  · convert hₙ.sub hₘ using 1
    · funext y
      rfl
    · simp only [id_eq, Pi.neg_apply]
      ring

end ATUF.Winding
#print axioms ATUF.Winding.heat_term_first
#print axioms ATUF.Winding.heat_term_second
#print axioms ATUF.Winding.shear_length_derivatives
#print axioms ATUF.Winding.stretch_length_derivatives
