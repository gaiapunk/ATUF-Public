import Mathlib
set_option warningAsError true

namespace ATUF.Winding

def heatFixedLo : ℕ → ℕ
  | 0 => 1000000000000
  | n+1 => heatFixedLo n * 7408182206 / 10000000000

def heatFixedHi : ℕ → ℕ
  | 0 => 1000000000000
  | n+1 => (heatFixedHi n * 7408182208 + 9999999999) / 10000000000

theorem heatFixedLo_sound (n : ℕ) :
    (heatFixedLo n : ℝ) / 1000000000000 ≤ (0.7408182206 : ℝ)^n := by
  induction n with
  | zero => norm_num [heatFixedLo]
  | succ n ih =>
    have hi := Nat.div_mul_le_self (heatFixedLo n * 7408182206) 10000000000
    have hr : (heatFixedLo (n+1) : ℝ) * 10000000000 ≤
        (heatFixedLo n : ℝ) * 7408182206 := by
      exact_mod_cast hi
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ (0.7408182206 : ℝ) by norm_num)
    linarith

theorem heatFixedHi_sound (n : ℕ) :
    (0.7408182208 : ℝ)^n ≤ (heatFixedHi n : ℝ) / 1000000000000 := by
  induction n with
  | zero => norm_num [heatFixedHi]
  | succ n ih =>
    have ceil (a : ℕ) : a ≤ ((a + 9999999999) / 10000000000) * 10000000000 := by omega
    have hr : (heatFixedHi n : ℝ) * 7408182208 ≤
        (heatFixedHi (n+1) : ℝ) * 10000000000 := by
      exact_mod_cast ceil (heatFixedHi n * 7408182208)
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ (0.7408182208 : ℝ) by norm_num)
    linarith

end ATUF.Winding
#print axioms ATUF.Winding.heatFixedLo_sound
#print axioms ATUF.Winding.heatFixedHi_sound

namespace ATUF.Winding

def fixedLogLo : Array ℕ := #[0, 0, 693146, 1098611, 1386293, 1609436, 1791758, 1945909, 2079440, 2197223, 2302584, 2397894, 2484905, 2564948, 2639056, 2708049, 2772587, 2833212, 2890370, 2944437, 2995731, 3044521, 3091041, 3135493, 3178052]

def fixedLogWeight (upper weighted : Bool) (g : ℕ) : ℕ :=
  if !weighted then 1000000 else
  if g < 2 then 0 else fixedLogLo[g]! + (if upper then 3 else 0)

def fixedMomentFactor (k m n : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => (2*m*n)^2
  | 2 => 2*n^2
  | 3 => (m^2-n^2)^2+(n^2-m^2)^2
  | _ => m^2+n^2

def fixedBoxSum (heat : Array ℕ) (upper weighted : Bool) (k : ℕ) : ℕ :=
  (List.range 49).foldl (fun total i =>
    (List.range 49).foldl (fun s j =>
      let m := ((i : ℤ)-24).natAbs
      let n := ((j : ℤ)-24).natAbs
      let q := m^2+n^2
      if q = 0 then s else
        s + fixedMomentFactor k m n * heat[q]! * fixedLogWeight upper weighted (m.gcd n)) total) 0

def fixedBoxEndpoints : List (ℕ × ℕ) :=
  let lo : Array ℕ := Array.ofFn (fun n : Fin 1153 => heatFixedLo n)
  let hi : Array ℕ := Array.ofFn (fun n : Fin 1153 => heatFixedHi n)
  (List.range 10).map fun k =>
    let w := k%2 == 1
    (fixedBoxSum lo false w (k/2), fixedBoxSum hi true w (k/2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixedBoxEndpoints_exact : fixedBoxEndpoints =
    [(9471975507584000000,9471975524420000000),
     (1465303252433533608,1465308988750666940),
     (116355282532448000000,116356435723344000000),
     (26473848016424145216,26474667407123549904),
     (34906584988532000000,34906587944624000000),
     (9481346712732418892,9481382786135387180),
     (116355282569956000000,116355743662280000000),
     (53411939420295505100,53412369426716557556),
     (34906584988532000000,34906587944624000000),
     (9481346712732418892,9481382786135387180)] := by
  decide +native

end ATUF.Winding
#print axioms ATUF.Winding.fixedBoxEndpoints_exact
