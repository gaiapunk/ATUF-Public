import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# ATUF: horizon exclusion and radial energy balance

Research direction: ATUF Research. AI-assisted proof drafting.
This module isolates algebraic consequences of the static spherical
ansatz. Its hypotheses are explicit; no Einstein equation, global
geodesic extension, or semiclassical stability is asserted here.

Verification: the pinned project includes a reproducible build and axiom audit.
-/

namespace ATUF.Horizon

/-- Lapse of the normalized spherical family, with local dimensionless
mean-density variable `A`. -/
noncomputable def staticLapse (ell r A : ℝ) : ℝ :=
  1 - r ^ 2 * A / ell ^ 2

/-- A zero of the lapse can be excluded without assuming any particular
density mixture: only the normalized mean-density ceiling is needed. -/
theorem positive_lapse_below_core (ell r A : ℝ)
    (hell : 0 < ell) (hr : 0 ≤ r) (hrlt : r < ell)
    (hA : A ≤ 1) : 0 < staticLapse ell r A := by
  have hell2 : 0 < ell ^ 2 := by positivity
  have hnum : r ^ 2 * A ≤ r ^ 2 := by
    have h := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hA)
    nlinarith only [h]
  have hsq : r ^ 2 < ell ^ 2 := by
    have h := mul_pos (sub_pos.mpr hrlt) (show 0 < ell + r by linarith)
    nlinarith only [h]
  have hratio : r ^ 2 * A / ell ^ 2 < 1 :=
    (div_lt_iff₀ hell2).2 (by simpa using lt_of_le_of_lt hnum hsq)
  unfold staticLapse
  linarith

/-- Any static lapse zero lies at or outside the core length. This does
not identify an event horizon or establish global causal structure. -/
theorem horizon_radius_ge_core (ell r A : ℝ)
    (hell : 0 < ell) (hr : 0 ≤ r) (hA : A ≤ 1)
    (hh : staticLapse ell r A = 0) : ell ≤ r := by
  by_contra! hlt
  have hp := positive_lapse_below_core ell r A hell hr hlt hA
  rw [hh] at hp
  exact (lt_irrefl _ hp)

/-- The central lapse is exactly one for a positive core scale. -/
theorem lapse_at_center (ell A : ℝ) : staticLapse ell 0 A = 1 := by
  simp [staticLapse]

/-- A strictly positive mean density makes the lapse smaller than one
at every positive radius. -/
theorem lapse_lt_one (ell r A : ℝ)
    (hell : 0 < ell) (hr : 0 < r) (hA : 0 < A) :
    staticLapse ell r A < 1 := by
  have hp : 0 < r ^ 2 * A / ell ^ 2 := by positivity
  unfold staticLapse
  linarith

/-- A quantitative central de Sitter expansion: if the mean density
approaches unity with quadratic error, the lapse error is quartic.
This is a pointwise estimate; a uniform hypothesis over small radii
yields the corresponding big-O expansion. -/
theorem central_lapse_quartic_error (ell r A C : ℝ)
    (hA : A ≤ 1) (herr : 1 - A ≤ C * r ^ 2) :
    0 ≤ staticLapse ell r A - (1 - r ^ 2 / ell ^ 2) ∧
    staticLapse ell r A - (1 - r ^ 2 / ell ^ 2) ≤
      C * r ^ 4 / ell ^ 2 := by
  have heq : staticLapse ell r A - (1 - r ^ 2 / ell ^ 2) =
      r ^ 2 * (1 - A) / ell ^ 2 := by
    unfold staticLapse
    ring
  rw [heq]
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hA))
      (sq_nonneg ell)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg ell)
    have h := mul_le_mul_of_nonneg_left herr (sq_nonneg r)
    nlinarith only [h]

/-- Squared radial speed supplied by the unit-rest-mass geodesic first
integral. `E2` denotes the squared conserved energy and is real. -/
noncomputable def radialSpeedSq (ell r A E2 : ℝ) : ℝ :=
  E2 - staticLapse ell r A

/-- At the center, the squared radial speed is exactly E²−1. -/
theorem radial_speed_at_center (ell A E2 : ℝ) :
    radialSpeedSq ell 0 A E2 = E2 - 1 := by
  simp [radialSpeedSq, lapse_at_center]

/-- Supercritical energies allow positive squared speed whenever
the normalized mass density is nonnegative. This is a pointwise result. -/
theorem supercritical_radial_speed (ell r A E2 : ℝ)
    (hA : 0 ≤ A) (hE : 1 < E2) :
    0 < radialSpeedSq ell r A E2 := by
  have hn : 0 ≤ r ^ 2 * A / ell ^ 2 := by positivity
  unfold radialSpeedSq staticLapse
  linarith

/-- Marginal energy E²=1 gives exactly the positive core term and
cannot turn at any strictly positive radius where A>0. -/
theorem marginal_radial_speed (ell r A : ℝ)
    (hell : 0 < ell) (hr : 0 < r) (hA : 0 < A) :
    0 < radialSpeedSq ell r A 1 := by
  have hp := lapse_lt_one ell r A hell hr hA
  unfold radialSpeedSq
  linarith

/-- Subcritical energy forbids radii satisfying r² < ell²(1−E²),
provided the normalized mean-density ceiling A≤1 holds. -/
theorem subcritical_forbidden_radius (ell r A E2 : ℝ)
    (hell : 0 < ell) (hA : A ≤ 1)
    (hr : r ^ 2 < ell ^ 2 * (1 - E2)) :
    radialSpeedSq ell r A E2 < 0 := by
  have hell2 : 0 < ell ^ 2 := by positivity
  have hnum : r ^ 2 * A ≤ r ^ 2 := by
    have h := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hA)
    nlinarith only [h]
  have hratio : r ^ 2 * A / ell ^ 2 < 1 - E2 :=
    (div_lt_iff₀ hell2).2 (by
      rw [mul_comm (1 - E2)]
      exact lt_of_le_of_lt hnum hr)
  unfold radialSpeedSq staticLapse
  linarith

/-- In the subcritical regime any actual turning point obeys the
squared-radius lower bound. No existence of turning points is claimed. -/
theorem turning_radius_lower_bound (ell r A E2 : ℝ)
    (hell : 0 < ell) (hA : A ≤ 1)
    (hturn : radialSpeedSq ell r A E2 = 0) :
    ell ^ 2 * (1 - E2) ≤ r ^ 2 := by
  by_contra! hlt
  have hn := subcritical_forbidden_radius ell r A E2 hell hA hlt
  rw [hturn] at hn
  exact (lt_irrefl _ hn)

/-- If the usual normalized derivative relation holds,
ell² f'/r = A−3B, then the radial acceleration −f'/2 is outward
where local density dominates the mean by B>A/3. -/
theorem outward_radial_acceleration (ell r A B fp : ℝ)
    (hell : 0 < ell) (hr : 0 < r)
    (hderiv : ell ^ 2 * fp = r * (A - 3 * B))
    (hcore : A < 3 * B) : 0 < -fp / 2 := by
  have hell2 : 0 < ell ^ 2 := by positivity
  have hh : r * (A - 3 * B) < 0 :=
    mul_neg_of_pos_of_neg hr (sub_neg.mpr hcore)
  have hfp : fp < 0 := by
    by_contra! hnonneg
    have h := mul_nonneg hell2.le hnonneg
    linarith
  linarith

end ATUF.Horizon

#print axioms ATUF.Horizon.horizon_radius_ge_core
#print axioms ATUF.Horizon.turning_radius_lower_bound
#print axioms ATUF.Horizon.outward_radial_acceleration
