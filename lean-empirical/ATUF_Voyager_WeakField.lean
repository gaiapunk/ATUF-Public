import Mathlib
set_option warningAsError true
noncomputable section

namespace ATUF.Voyager

def balance (c x : ℝ) : ℝ :=
  (1 + c * x) * (1 + c / x) / (1 + c)^2

theorem balance_rewrite (c x : ℝ) (hx : x ≠ 0) (hc : 1 + c ≠ 0) :
    balance c x = 1 + (c / (1 + c)^2) * ((x - 1)^2 / x) := by
  unfold balance
  field_simp [hx, hc]; ring

theorem equal_linear_response_different_products (t : ℝ) :
    (1 + t / 8)^2 - (1 + t / 4) = t^2 / 64 := by
  ring

def stiffness (weights : List ℝ) : ℝ := 2 * weights.sum

theorem equal_stiffness :
    stiffness [1 / 4] = stiffness [1 / 8, 1 / 8] := by
  norm_num [stiffness, List.sum_cons]

def potential (gm alpha lambda r : ℝ) : ℝ :=
  -gm * (1 + alpha * Real.exp (-r / lambda)) / r

def acceleration (gm alpha lambda r : ℝ) : ℝ :=
  -(gm / r^2) * (1 + alpha * (1 + r / lambda) * Real.exp (-r / lambda))

theorem negative_potential_derivative (gm alpha lambda r : ℝ)
    (hr : r ≠ 0) (hl : lambda ≠ 0) :
    HasDerivAt (potential gm alpha lambda)
      (-acceleration gm alpha lambda r) r := by
  have he := (((hasDerivAt_id r).neg).div_const lambda).exp
  have hn := ((he.const_mul alpha).const_add 1).const_mul (-gm)
  have h := hn.div (hasDerivAt_id r) hr
  unfold potential acceleration
  convert h using 1
  all_goals try (funext x; rfl)
  simp only [Pi.neg_apply, id_eq]
  field_simp [hr, hl]; ring_nf

theorem newtonian_when_decoupled (gm lambda r : ℝ) :
    acceleration gm 0 lambda r = -(gm / r^2) := by
  simp [acceleration]

end ATUF.Voyager
#print axioms ATUF.Voyager.balance_rewrite
#print axioms ATUF.Voyager.equal_linear_response_different_products
#print axioms ATUF.Voyager.equal_stiffness
#print axioms ATUF.Voyager.negative_potential_derivative
#print axioms ATUF.Voyager.newtonian_when_decoupled
