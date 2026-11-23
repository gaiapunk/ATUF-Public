import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Equal-norm electric octupole couplings

The 13 directions in `angularGram` represent antipodal pairs, because
the transverse bilinear integrand is even. The three direction families
are axes, face diagonals, and body diagonals. The sum is an exact
seventh-degree spherical cubature for the unit-sphere average. The
cubature-to-integral argument is supplied separately. This file proves
the exact Gram calculation for all pairs of real STF Cartesian tensors.
-/
namespace ATUF.OctupoleModes

structure Coordinates where
  xxx : ℝ
  xxy : ℝ
  xxz : ℝ
  xyy : ℝ
  xyz : ℝ
  yyy : ℝ
  yyz : ℝ

/-- A vector with Cartesian coordinates, left unnormalized in the node sum. -/
structure Direction where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (u v : Direction) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

/-- The vector with components Q_ijk n_i n_j. -/
def contraction (q : Coordinates) (n : Direction) : Direction :=
  let ⟨x,y,z⟩ := n
  let xzz := -q.xxx-q.xyy
  let yzz := -q.xxy-q.yyy
  let zzz := -q.xxz-q.yyz
  ⟨q.xxx*x^2 + q.xyy*y^2 + xzz*z^2 + 2*(q.xxy*x*y + q.xxz*x*z + q.xyz*y*z),
   q.xxy*x^2 + q.yyy*y^2 + yzz*z^2 + 2*(q.xyy*x*y + q.xyz*x*z + q.yyz*y*z),
   q.xxz*x^2 + q.yyz*y^2 + zzz*z^2 + 2*(q.xyz*x*y + xzz*x*z + yzz*y*z)⟩

/-- Transverse dot product on the normalized direction; r is n ⋅ n. -/
noncomputable def probe (q s : Coordinates) (n : Direction) (r : ℝ) : ℝ :=
  let u := contraction q n
  let v := contraction s n
  dot u v / r^2 - (dot n u * dot n v) / r^3

noncomputable def angularGram (q s : Coordinates) : ℝ :=
  (2/21) * (probe q s ⟨1,0,0⟩ 1 + probe q s ⟨0,1,0⟩ 1 + probe q s ⟨0,0,1⟩ 1) +
  (8/105) * (probe q s ⟨1,1,0⟩ 2 + probe q s ⟨1,-1,0⟩ 2 +
    probe q s ⟨1,0,1⟩ 2 + probe q s ⟨1,0,-1⟩ 2 +
    probe q s ⟨0,1,1⟩ 2 + probe q s ⟨0,1,-1⟩ 2) +
  (9/140) * (probe q s ⟨1,1,1⟩ 3 + probe q s ⟨1,1,-1⟩ 3 +
    probe q s ⟨1,-1,1⟩ 3 + probe q s ⟨1,-1,-1⟩ 3)

def frobenius (q s : Coordinates) : ℝ :=
  q.xxx*s.xxx + q.yyy*s.yyy + (q.xxz+q.yyz)*(s.xxz+s.yyz) +
  3 * (q.xxy*s.xxy + q.xxz*s.xxz + q.xyy*s.xyy + q.yyz*s.yyz +
    (q.xxx+q.xyy)*(s.xxx+s.xyy) + (q.xxy+q.yyy)*(s.xxy+s.yyy)) +
  6 * q.xyz*s.xyz

set_option maxHeartbeats 2000000 in
theorem angularGram_eq (q s : Coordinates) :
    angularGram q s = (8/105) * frobenius q s := by
  unfold angularGram probe contraction dot frobenius
  dsimp
  ring

#print axioms angularGram_eq

end ATUF.OctupoleModes
