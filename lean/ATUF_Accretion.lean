import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# ATUF — Prescribed spherical accretion

Research direction: ATUF Research.
Mathematical and Lean drafting: ChatGPT (OpenAI).

This module formalizes only the algebraic consequences of the prescribed
mass profile m(v,r) = M(v) Q(r/a(M)), with a(M)^3 proportional to M.
The chain rule gives m_v = Mdot (Q(x) - x Q'(x)/3), where x = r/a.
This chain-rule identity and the analytic properties of Q are explicit
hypotheses in this module.

The effective ingoing flux coefficient is m_v/(4*pi*r^2), at r > 0.
Nonnegative accretion and the monotonic profile imply nonnegative flux.
The central cubic flux bound follows from an order-five profile defect.
These facts are not a self-consistent collapse or mass-inflation theorem.
-/

namespace ATUF
namespace Accretion

noncomputable def profileDefect (x q qPrime : ℝ) : ℝ :=
  q - x * qPrime / 3

noncomputable def massRate (mDot x q qPrime : ℝ) : ℝ :=
  mDot * profileDefect x q qPrime

noncomputable def flux (mDot r x q qPrime : ℝ) : ℝ :=
  massRate mDot x q qPrime / (4 * Real.pi * r^2)

/-- This hypothesis is supplied by a nonincreasing radial density and
the mass-integral definition of Q, with q = Q(x), qPrime = Q'(x). -/
theorem profileDefect_nonneg (x q qPrime : ℝ)
    (hmono : x * qPrime / 3 ≤ q) :
    0 ≤ profileDefect x q qPrime := by
  exact sub_nonneg.mpr hmono

theorem massRate_nonneg (mDot x q qPrime : ℝ)
    (hmDot : 0 ≤ mDot)
    (hmono : x * qPrime / 3 ≤ q) :
    0 ≤ massRate mDot x q qPrime := by
  exact mul_nonneg hmDot (profileDefect_nonneg x q qPrime hmono)

theorem flux_nonneg (mDot r x q qPrime : ℝ)
    (hmDot : 0 ≤ mDot)
    (hmono : x * qPrime / 3 ≤ q) :
    0 ≤ flux mDot r x q qPrime := by
  unfold flux
  exact div_nonneg (massRate_nonneg mDot x q qPrime hmDot hmono) (by positivity)

/-- The leading cubic homogeneous density term cancels exactly. -/
theorem central_cubic_cancellation (x alpha : ℝ) :
    profileDefect x (alpha*x^3) (3*alpha*x^2) = 0 := by
  unfold profileDefect
  ring

/-- With Q(x) expressed using the mean radial density and Q'(x) using
the local density, the mass-rate defect is proportional to their gap.
This identity connects the accretion and static curvature calculations. -/
theorem profileDefect_mean_local (x meanDensity localDensity : ℝ) :
    profileDefect x ((4*Real.pi/3)*x^3*meanDensity)
        (4*Real.pi*x^2*localDensity) =
      (4*Real.pi/3)*x^3*(meanDensity-localDensity) := by
  unfold profileDefect
  ring

/-- A nonnegative mean-minus-local density gap bounded by C*x^2 directly
supplies the fifth-order profile defect, with its explicit geometric factor. -/
theorem profileDefect_mean_local_bound (x meanDensity localDensity C : ℝ)
    (hx : 0 ≤ x)
    (hgap : 0 ≤ meanDensity-localDensity)
    (hupper : meanDensity-localDensity ≤ C*x^2) :
    0 ≤ profileDefect x ((4*Real.pi/3)*x^3*meanDensity)
        (4*Real.pi*x^2*localDensity) ∧
    profileDefect x ((4*Real.pi/3)*x^3*meanDensity)
        (4*Real.pi*x^2*localDensity) ≤ (4*Real.pi/3)*C*x^5 := by
  rw [profileDefect_mean_local]
  have hscale : 0 ≤ (4*Real.pi/3)*x^3 := by positivity
  refine ⟨mul_nonneg hscale hgap, ?_⟩
  calc
    (4*Real.pi/3)*x^3*(meanDensity-localDensity) ≤
        (4*Real.pi/3)*x^3*(C*x^2) :=
      mul_le_mul_of_nonneg_left hupper hscale
    _ = (4*Real.pi/3)*C*x^5 := by ring

/-- If the integrated profile differs from a cubic by at most Cq*x^5
and its derivative differs by at most Cd*x^4, the residual after the
central cubic cancellation is controlled by (Cq + Cd/3)*x^5. -/
theorem profileDefect_abs_le (x q qPrime alpha Cq Cd : ℝ)
    (hx : 0 ≤ x)
    (hq : |q - alpha*x^3| ≤ Cq*x^5)
    (hd : |qPrime - 3*alpha*x^2| ≤ Cd*x^4) :
    |profileDefect x q qPrime| ≤ (Cq + Cd/3)*x^5 := by
  have heq : profileDefect x q qPrime =
      (q-alpha*x^3) - (x/3)*(qPrime-3*alpha*x^2) := by
    unfold profileDefect
    ring
  rw [heq]
  have hqrange := abs_le.mp hq
  have hdrange := abs_le.mp hd
  have hleft := mul_le_mul_of_nonneg_left hdrange.1 (show 0 ≤ x/3 by positivity)
  have hright := mul_le_mul_of_nonneg_left hdrange.2 (show 0 ≤ x/3 by positivity)
  apply abs_le.mpr
  exact ⟨by nlinarith only [hqrange.1, hright],
    by nlinarith only [hqrange.2, hleft]⟩

/-- A sharper one-sided version suffices for decreasing smooth density:
Q is at most its central cubic profile, while Q' has a lower quartic
remainder bound. No absolute-value estimates on individual terms are needed. -/
theorem profileDefect_le_of_cubic_upper (x q qPrime alpha C : ℝ)
    (hx : 0 ≤ x)
    (hq : q ≤ alpha*x^3)
    (hd : 3*alpha*x^2 - 3*C*x^4 ≤ qPrime) :
    profileDefect x q qPrime ≤ C*x^5 := by
  unfold profileDefect
  have hm := mul_le_mul_of_nonneg_left hd hx
  nlinarith only [hq, hm]

/-- Explicit central O(r^3) estimate, valid for either sign of mass rate.
The estimate does not claim bounded curvature for general time dependence. -/
theorem flux_cubic_bound (mDot r a q qPrime C : ℝ)
    (hr : 0 < r) (ha : 0 < a)
    (hdef : |profileDefect (r/a) q qPrime| ≤ C*(r/a)^5) :
    |flux mDot r (r/a) q qPrime| ≤
      (|mDot| * C / (4*Real.pi*a^5))*r^3 := by
  have hden : 0 < 4*Real.pi*r^2 := by positivity
  unfold flux massRate
  rw [abs_div, abs_mul, abs_of_pos hden]
  calc
    |mDot| * |profileDefect (r/a) q qPrime| / (4*Real.pi*r^2) ≤
        (|mDot| * (C*(r/a)^5)) / (4*Real.pi*r^2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdef (abs_nonneg _)) (le_of_lt hden)
    _ = (|mDot| * C/(4*Real.pi*a^5))*r^3 := by
      field_simp [ne_of_gt hr, ne_of_gt ha, ne_of_gt Real.pi_pos]
      ring

/-- Combined positivity and central estimate under explicit profile conditions. -/
theorem nonnegative_flux_cubic_bound
    (mDot r a q qPrime alpha C : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hmDot : 0 ≤ mDot)
    (hmono : (r/a)*qPrime/3 ≤ q)
    (hq : q ≤ alpha*(r/a)^3)
    (hd : 3*alpha*(r/a)^2 - 3*C*(r/a)^4 ≤ qPrime) :
    0 ≤ flux mDot r (r/a) q qPrime ∧
    flux mDot r (r/a) q qPrime ≤
      (mDot*C/(4*Real.pi*a^5))*r^3 := by
  have hnonneg := flux_nonneg mDot r (r/a) q qPrime hmDot hmono
  refine ⟨hnonneg, ?_⟩
  have hdef : |profileDefect (r/a) q qPrime| ≤ C*(r/a)^5 := by
    rw [abs_of_nonneg (profileDefect_nonneg (r/a) q qPrime hmono)]
    exact profileDefect_le_of_cubic_upper (r/a) q qPrime alpha C
      (by positivity) hq hd
  have hbound := flux_cubic_bound mDot r a q qPrime C hr ha hdef
  rw [abs_of_nonneg hnonneg, abs_of_nonneg hmDot] at hbound
  exact hbound

#print axioms profileDefect_nonneg
#print axioms central_cubic_cancellation
#print axioms profileDefect_mean_local_bound
#print axioms profileDefect_abs_le
#print axioms flux_cubic_bound
#print axioms nonnegative_flux_cubic_bound

end Accretion
end ATUF
