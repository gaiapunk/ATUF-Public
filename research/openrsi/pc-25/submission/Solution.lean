import Mathlib

/- The PC-25 interface uses the radial Einstein–Vlasov moments in
Gerhard Rein, arXiv:2305.02098. Names and types follow the registered entry. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PhysicsCommons.PC000025

noncomputable section

def localEnergy (q : ℝ) : ℝ :=
  Real.sqrt (1 + q^2)

def particleEnergy (μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  (Real.exp (μ r)) * (localEnergy q)

def densityIntegrand (φ μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  (q^2 * localEnergy q) * φ (particleEnergy μ r q)

def pressureIntegrand (φ μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  (q^4 / localEnergy q) * φ (particleEnergy μ r q)

def density (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi) * (∫ q in Ici (0 : ℝ), densityIntegrand φ μ r q)

def pressure (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((4 * Real.pi) / 3) * (∫ q in Ici (0 : ℝ), pressureIntegrand φ μ r q)

def massIntegrand (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  density φ μ r * r^2

def mass (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi) * (∫ s in (0 : ℝ)..r, massIntegrand φ μ s)

def admMass (φ μ : ℝ → ℝ) : ℝ :=
  (4 * Real.pi) * (∫ s in Ici (0 : ℝ), massIntegrand φ μ s)

def compactness (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * mass φ μ r) / r

structure IsIsotropicSteadyState (φ μ : ℝ → ℝ) (E₀ : ℝ) : Prop where
  measurable_profile : Measurable φ
  nonnegative_profile : ∀ E : ℝ, 0 ≤ φ E
  cutoff_in_unit_interval : E₀ ∈ Ioo (0 : ℝ) 1
  above_cutoff : ∀ E > E₀, φ E = 0
  density_integrable : ∀ r ≥ 0, IntegrableOn (densityIntegrand φ μ r) (Ici (0 : ℝ))
  pressure_integrable : ∀ r ≥ 0, IntegrableOn (pressureIntegrand φ μ r) (Ici (0 : ℝ))
  continuous_lapse_exponent : ContinuousOn μ (Ici (0 : ℝ))
  continuous_density : ContinuousOn (density φ μ) (Ici (0 : ℝ))
  continuous_pressure : ContinuousOn (pressure φ μ) (Ici (0 : ℝ))
  finite_mass : IntegrableOn (massIntegrand φ μ) (Ici (0 : ℝ))
  positive_mass : 0 < admMass φ μ
  compact_matter : ∃ R > 0, ∀ r > R, density φ μ r = 0
  asymptotically_flat : Tendsto μ atTop (𝓝 0)
  positive_radial_metric : ∀ r > 0, 0 < 1 - compactness φ μ r
  lapse_equation : ∀ r > 0, HasDerivAt μ
    ((mass φ μ r / r^2 + (4 * Real.pi * r) * pressure φ μ r) /
      (1 - compactness φ μ r)) r
  pressure_balance : ∀ r > 0, HasDerivAt (pressure φ μ)
    (-(density φ μ r + pressure φ μ r) * deriv μ r) r

end

end PhysicsCommons.PC000025


/-!
Standalone PC-25 radial proof at ATUF commit a91ce723654312abe2207c9b1a128d863904dcec.
Repository imports are replaced by scoped, byte-preserved module bodies.
This file exposes the verified ATUF theorem names.
-/

section Portable_ATUF_PC25Barrier

/-! Rational polynomial barrier for a reduced static isotropic
Einstein–Vlasov comparison. This verifies the barrier inequalities
over the reals. The field equations and entry estimates are analytic. -/

namespace ATUF.PC25

/-- The barrier divided by its positive argument. -/
noncomputable def graphQuotient (v : ℝ) : ℝ :=
  (895489 - 504013*v + 248698*v^2 - 430316*v^3 + 1119493*v^4 -
    1860723*v^5 + 1569695*v^6 - 539676*v^7) / 1000000

/-- The comparison graph, with argument 3/2 minus the local density-to-compactness ratio. -/
noncomputable def graph (v : ℝ) : ℝ := v * graphQuotient v

/-- The polynomial derivative of the comparison graph. -/
noncomputable def graphSlope (v : ℝ) : ℝ :=
  (895489 - 1008026*v + 746094*v^2 - 1721264*v^3 + 5597465*v^4 -
    11164338*v^5 + 10987865*v^6 - 4317408*v^7) / 1000000

/-- A rational polynomial lower bound for the positive square root. -/
noncomputable def sqrtLower (v : ℝ) : ℝ :=
  (1731622 - 591976*v - 38728*v^2 - 100928*v^3) / 1000000

noncomputable def inwardQuotient (v factor : ℝ) : ℝ :=
  graphSlope v * (3/2-v) * (graphQuotient v * factor - 2*(1-graph v)) -
    2 * graphQuotient v * (1-v) * (1-graph v)

noncomputable def inwardNumerator (v factor : ℝ) : ℝ :=
  graphSlope v * (3/2-v) * (graph v * factor - 2*v*(1-graph v)) -
    2 * graph v * (1-v) * (1-graph v)

/- The following identities give Bernstein certificates on the indicated
intervals. The exact rational coefficients multiply nonnegative powers
of the distances to the interval endpoints. -/
private theorem graphSlope_lower (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1 / 100) ≤ graphSlope v := by
  have hl : 0 ≤ v - (0 : ℝ) := sub_nonneg.mpr hv₀
  have hr : 0 ≤ (1 : ℝ) - v := sub_nonneg.mpr hv₁
  have h_identity : graphSlope v = (1 / 100) + (
      (885489 / 1000000) * (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^7 +
      (5190397 / 1000000) * (v - (0 : ℝ))^1 * ((1 : ℝ) - v)^6 +
      (13293207 / 1000000) * (v - (0 : ℝ))^2 * ((1 : ℝ) - v)^5 +
      (17880931 / 1000000) * (v - (0 : ℝ))^3 * ((1 : ℝ) - v)^4 +
      (1062809 / 62500) * (v - (0 : ℝ))^4 * ((1 : ℝ) - v)^3 +
      (1559073 / 250000) * (v - (0 : ℝ))^5 * ((1 : ℝ) - v)^2 +
      (489453 / 200000) * (v - (0 : ℝ))^6 * ((1 : ℝ) - v)^1 +
      (5877 / 1000000) * (v - (0 : ℝ))^7 * ((1 : ℝ) - v)^0) := by
    unfold graphSlope
    ring
  rw [h_identity]
  exact le_add_of_nonneg_right (by positivity)

private theorem graphQuotient_lower (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1 / 3) ≤ graphQuotient v := by
  have hl : 0 ≤ v - (0 : ℝ) := sub_nonneg.mpr hv₀
  have hr : 0 ≤ (1 : ℝ) - v := sub_nonneg.mpr hv₁
  have h_identity : graphQuotient v = (1 / 3) + (
      (1686467 / 3000000) * (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^7 +
      (1029323 / 300000) * (v - (0 : ℝ))^1 * ((1 : ℝ) - v)^6 +
      (9029889 / 1000000) * (v - (0 : ℝ))^2 * ((1 : ℝ) - v)^5 +
      (19392641 / 1500000) * (v - (0 : ℝ))^3 * ((1 : ℝ) - v)^4 +
      (4305149 / 375000) * (v - (0 : ℝ))^4 * ((1 : ℝ) - v)^3 +
      (2823957 / 500000) * (v - (0 : ℝ))^5 * ((1 : ℝ) - v)^2 +
      (4919897 / 3000000) * (v - (0 : ℝ))^6 * ((1 : ℝ) - v)^1 +
      (495941 / 3000000) * (v - (0 : ℝ))^7 * ((1 : ℝ) - v)^0) := by
    unfold graphQuotient
    ring
  rw [h_identity]
  exact le_add_of_nonneg_right (by positivity)

private theorem sqrtLower_positive_bound (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (9 / 10) ≤ sqrtLower v := by
  have hl : 0 ≤ v - (0 : ℝ) := sub_nonneg.mpr hv₀
  have hr : 0 ≤ (1 : ℝ) - v := sub_nonneg.mpr hv₁
  have h_identity : sqrtLower v = (9 / 10) + (
      (415811 / 500000) * (v - (0 : ℝ))^0 * ((1 : ℝ) - v)^3 +
      (190289 / 100000) * (v - (0 : ℝ))^1 * ((1 : ℝ) - v)^2 +
      (636093 / 500000) * (v - (0 : ℝ))^2 * ((1 : ℝ) - v)^1 +
      (9999 / 100000) * (v - (0 : ℝ))^3 * ((1 : ℝ) - v)^0) := by
    unfold sqrtLower
    ring
  rw [h_identity]
  exact le_add_of_nonneg_right (by positivity)

private theorem sqrtLower_sq_gap (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1 / 100000) ≤ 3 - 2*v - sqrtLower v ^ 2 := by
  by_cases hhalf : v ≤ 1 / 2
  ·
    have hl : 0 ≤ v - (0 : ℝ) := sub_nonneg.mpr hv₀
    have hr : 0 ≤ (1 / 2) - v := sub_nonneg.mpr hhalf
    have h_identity : 3 - 2*v - sqrtLower v ^ 2 = (1 / 100000) + (
        (368812279 / 3906250000) * (v - (0 : ℝ))^0 * ((1 / 2) - v)^6 +
        (4241269971 / 1953125000) * (v - (0 : ℝ))^1 * ((1 / 2) - v)^5 +
        (23361073591 / 3906250000) * (v - (0 : ℝ))^2 * ((1 / 2) - v)^4 +
        (1592833387 / 244140625) * (v - (0 : ℝ))^3 * ((1 / 2) - v)^3 +
        (342306217 / 97656250) * (v - (0 : ℝ))^4 * ((1 / 2) - v)^2 +
        (256993066 / 244140625) * (v - (0 : ℝ))^5 * ((1 / 2) - v)^1 +
        (38614861 / 244140625) * (v - (0 : ℝ))^6 * ((1 / 2) - v)^0) := by
      unfold sqrtLower
      ring
    rw [h_identity]
    exact le_add_of_nonneg_right (by positivity)
  · have hhalf' : (1 : ℝ) / 2 ≤ v := le_of_not_ge hhalf
    have hl : 0 ≤ v - (1 / 2) := sub_nonneg.mpr hhalf'
    have hr : 0 ≤ (1 : ℝ) - v := sub_nonneg.mpr hv₁
    have h_identity : 3 - 2*v - sqrtLower v ^ 2 = (1 / 100000) + (
        (38614861 / 244140625) * (v - (1 / 2))^0 * ((1 : ℝ) - v)^6 +
        (206385266 / 244140625) * (v - (1 / 2))^1 * ((1 : ℝ) - v)^5 +
        (241090617 / 97656250) * (v - (1 / 2))^2 * ((1 : ℝ) - v)^4 +
        (1151946073 / 244140625) * (v - (1 / 2))^3 * ((1 : ℝ) - v)^3 +
        (18392978519 / 3906250000) * (v - (1 / 2))^4 * ((1 : ℝ) - v)^2 +
        (696343039 / 390625000) * (v - (1 / 2))^5 * ((1 : ℝ) - v)^1 +
        (99999 / 156250000) * (v - (1 / 2))^6 * ((1 : ℝ) - v)^0) := by
      unfold sqrtLower
      ring
    rw [h_identity]
    exact le_add_of_nonneg_right (by positivity)

private theorem inwardQuotient_lower (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1 / 10000) ≤ inwardQuotient v (2-v/3+sqrtLower v) := by
  by_cases hhalf : v ≤ 1 / 2
  ·
    have hl : 0 ≤ v - (0 : ℝ) := sub_nonneg.mpr hv₀
    have hr : 0 ≤ (1 / 2) - v := sub_nonneg.mpr hhalf
    have h_identity : inwardQuotient v (2-v/3+sqrtLower v) = (1 / 10000) + (
        (11039596368006393 / 3814697265625) * (v - (0 : ℝ))^0 * ((1 / 2) - v)^18 +
        (336585109271192499 / 7629394531250) * (v - (0 : ℝ))^1 * ((1 / 2) - v)^17 +
        (7965717930489615617 / 22888183593750) * (v - (0 : ℝ))^2 * ((1 / 2) - v)^16 +
        (16291013178154736579 / 9155273437500) * (v - (0 : ℝ))^3 * ((1 / 2) - v)^15 +
        (194935907656121893661 / 30517578125000) * (v - (0 : ℝ))^4 * ((1 / 2) - v)^14 +
        (193347119357597210849 / 11444091796875) * (v - (0 : ℝ))^5 * ((1 / 2) - v)^13 +
        (3126080274709348722127 / 91552734375000) * (v - (0 : ℝ))^6 * ((1 / 2) - v)^12 +
        (26499866020827142039143 / 488281250000000) * (v - (0 : ℝ))^7 * ((1 / 2) - v)^11 +
        (203164953044227961680487 / 2929687500000000) * (v - (0 : ℝ))^8 * ((1 / 2) - v)^10 +
        (3387877679570035573151 / 46875000000000) * (v - (0 : ℝ))^9 * ((1 / 2) - v)^9 +
        (362176735447137216479441 / 5859375000000000) * (v - (0 : ℝ))^10 * ((1 / 2) - v)^8 +
        (202739090999118612728429 / 4687500000000000) * (v - (0 : ℝ))^11 * ((1 / 2) - v)^7 +
        (229464014332016057943101 / 9375000000000000) * (v - (0 : ℝ))^12 * ((1 / 2) - v)^6 +
        (514919850892394939715323 / 46875000000000000) * (v - (0 : ℝ))^13 * ((1 / 2) - v)^5 +
        (178178970056727497079941 / 46875000000000000) * (v - (0 : ℝ))^14 * ((1 / 2) - v)^4 +
        (15218316374093758394181 / 15625000000000000) * (v - (0 : ℝ))^15 * ((1 / 2) - v)^3 +
        (4067089064941037480117 / 23437500000000000) * (v - (0 : ℝ))^16 * ((1 / 2) - v)^2 +
        (224624889701433743443 / 11718750000000000) * (v - (0 : ℝ))^17 * ((1 / 2) - v)^1 +
        (1931400222557102501 / 1953125000000000) * (v - (0 : ℝ))^18 * ((1 / 2) - v)^0) := by
      unfold inwardQuotient graph graphSlope graphQuotient sqrtLower
      ring
    rw [h_identity]
    exact le_add_of_nonneg_right (by positivity)
  · have hhalf' : (1 : ℝ) / 2 ≤ v := le_of_not_ge hhalf
    by_cases hquarter : v ≤ 3 / 4
    ·
      have hl : 0 ≤ v - (1 / 2) := sub_nonneg.mpr hhalf'
      have hr : 0 ≤ (3 / 4) - v := sub_nonneg.mpr hquarter
      have h_identity : inwardQuotient v (2-v/3+sqrtLower v) = (1 / 10000) + (
          (988876913949236480512 / 3814697265625) * (v - (1 / 2))^0 * ((3 / 4) - v)^18 +
          (51347044148104635760768 / 11444091796875) * (v - (1 / 2))^1 * ((3 / 4) - v)^17 +
          (83646768594741487202912 / 2288818359375) * (v - (1 / 2))^2 * ((3 / 4) - v)^16 +
          (710092730706433840694744 / 3814697265625) * (v - (1 / 2))^3 * ((3 / 4) - v)^15 +
          (7605485440261996696051784 / 11444091796875) * (v - (1 / 2))^4 * ((3 / 4) - v)^14 +
          (4044006862177292282447824 / 2288818359375) * (v - (1 / 2))^5 * ((3 / 4) - v)^13 +
          (41514673967263423764624808 / 11444091796875) * (v - (1 / 2))^6 * ((3 / 4) - v)^12 +
          (134729945459606597960125537 / 22888183593750) * (v - (1 / 2))^7 * ((3 / 4) - v)^11 +
          (87677467932989141964931606 / 11444091796875) * (v - (1 / 2))^8 * ((3 / 4) - v)^10 +
          (92330519975103143079965822 / 11444091796875) * (v - (1 / 2))^9 * ((3 / 4) - v)^9 +
          (631682498437389421367023087 / 91552734375000) * (v - (1 / 2))^10 * ((3 / 4) - v)^8 +
          (116854624517264737990362317 / 24414062500000) * (v - (1 / 2))^11 * ((3 / 4) - v)^7 +
          (979996240553786500698479401 / 366210937500000) * (v - (1 / 2))^12 * ((3 / 4) - v)^6 +
          (54480595266145841978060453 / 45776367187500) * (v - (1 / 2))^13 * ((3 / 4) - v)^5 +
          (20105753858847782466001557 / 48828125000000) * (v - (1 / 2))^14 * ((3 / 4) - v)^4 +
          (626125351764893183277043307 / 5859375000000000) * (v - (1 / 2))^15 * ((3 / 4) - v)^3 +
          (57302260696494497019450139 / 2929687500000000) * (v - (1 / 2))^16 * ((3 / 4) - v)^2 +
          (4391790372560947873755923 / 1953125000000000) * (v - (1 / 2))^17 * ((3 / 4) - v)^1 +
          (119029992497881335113457 / 976562500000000) * (v - (1 / 2))^18 * ((3 / 4) - v)^0) := by
        unfold inwardQuotient graph graphSlope graphQuotient sqrtLower
        ring
      rw [h_identity]
      exact le_add_of_nonneg_right (by positivity)
    · have hquarter' : (3 : ℝ) / 4 ≤ v := le_of_not_ge hquarter
      have hl : 0 ≤ v - (3 / 4) := sub_nonneg.mpr hquarter'
      have hr : 0 ≤ (1 : ℝ) - v := sub_nonneg.mpr hv₁
      have h_identity : inwardQuotient v (2-v/3+sqrtLower v) = (1 / 10000) + (
          (119029992497881335113457 / 976562500000000) * (v - (3 / 4))^0 * ((1 : ℝ) - v)^18 +
          (4178369087286508254412981 / 1953125000000000) * (v - (3 / 4))^1 * ((1 : ℝ) - v)^17 +
          (25930008960998143363102559 / 1464843750000000) * (v - (3 / 4))^2 * ((1 : ℝ) - v)^16 +
          (535984190948303829721983029 / 5859375000000000) * (v - (3 / 4))^3 * ((1 : ℝ) - v)^15 +
          (64377729824420241317116201 / 195312500000000) * (v - (3 / 4))^4 * ((1 : ℝ) - v)^14 +
          (1282574012057357537253756277 / 1464843750000000) * (v - (3 / 4))^5 * ((1 : ℝ) - v)^13 +
          (51776452293588265681326257 / 29296875000000) * (v - (3 / 4))^6 * ((1 : ℝ) - v)^12 +
          (168018986482041294300621717 / 61035156250000) * (v - (3 / 4))^7 * ((1 : ℝ) - v)^11 +
          (152207411820175655678643833 / 45776367187500) * (v - (3 / 4))^8 * ((1 : ℝ) - v)^10 +
          (35478994740251539600847768 / 11444091796875) * (v - (3 / 4))^9 * ((1 : ℝ) - v)^9 +
          (25165233697606166646466624 / 11444091796875) * (v - (3 / 4))^10 * ((1 : ℝ) - v)^8 +
          (13221957226232035844927824 / 11444091796875) * (v - (3 / 4))^11 * ((1 : ℝ) - v)^7 +
          (330651209787176361106112 / 762939453125) * (v - (3 / 4))^12 * ((1 : ℝ) - v)^6 +
          (1329503730539914872687872 / 11444091796875) * (v - (3 / 4))^13 * ((1 : ℝ) - v)^5 +
          (23563722702324771514368 / 762939453125) * (v - (3 / 4))^14 * ((1 : ℝ) - v)^4 +
          (32342640292118342377472 / 2288818359375) * (v - (3 / 4))^15 * ((1 : ℝ) - v)^3 +
          (71984644305274206552064 / 11444091796875) * (v - (3 / 4))^16 * ((1 : ℝ) - v)^2 +
          (6125165222825437560832 / 3814697265625) * (v - (3 / 4))^17 * ((1 : ℝ) - v)^1 +
          (392587388005841108992 / 2288818359375) * (v - (3 / 4))^18 * ((1 : ℝ) - v)^0) := by
        unfold inwardQuotient graph graphSlope graphQuotient sqrtLower
        ring
      rw [h_identity]
      exact le_add_of_nonneg_right (by positivity)

theorem graph_zero : graph 0 = 0 := by norm_num [graph]

theorem graph_one : graph 1 = 498647 / 1000000 := by
  norm_num [graph, graphQuotient]

theorem graphSlope_pos (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : 0 < graphSlope v :=
  lt_of_lt_of_le (by norm_num) (graphSlope_lower v h₀ h₁)

theorem graph_hasDerivAt (v : ℝ) : HasDerivAt graph (graphSlope v) v := by
  have hf : graph = (fun z : ℝ =>
      (895489*z^1 - 504013*z^2 + 248698*z^3 - 430316*z^4 + 1119493*z^5 -
        1860723*z^6 + 1569695*z^7 - 539676*z^8)/1000000) := by
    funext z
    unfold graph graphQuotient
    ring
  rw [hf]
  let h (n : ℕ) := hasDerivAt_pow n v
  have hpoly := (((((((h 1).const_mul (895489 : ℝ)).sub ((h 2).const_mul 504013)).add
    ((h 3).const_mul 248698)).sub ((h 4).const_mul 430316)).add
    ((h 5).const_mul 1119493)).sub ((h 6).const_mul 1860723)).add
    ((h 7).const_mul 1569695)
  have hresult := (hpoly.sub ((h 8).const_mul 539676)).div_const 1000000
  convert hresult using 1
  unfold graphSlope
  norm_num
  ring

theorem graph_strictMonoOn : StrictMonoOn graph (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact fun v _ => (graph_hasDerivAt v).continuousAt.continuousWithinAt
  · intro v hv
    have hi : v ∈ Set.Icc (0 : ℝ) 1 := interior_subset hv
    rw [(graph_hasDerivAt v).deriv]
    exact graphSlope_pos v hi.1 hi.2

theorem graph_endpoint_bound (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    graph v ≤ 498647 / 1000000 := by
  rw [← graph_one]
  exact graph_strictMonoOn.monotoneOn ⟨h₀, h₁⟩ ⟨zero_le_one, le_rfl⟩ h₁

theorem sqrtLower_le (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    sqrtLower v ≤ Real.sqrt (3-2*v) := by
  apply Real.le_sqrt_of_sq_le
  have h := sqrtLower_sq_gap v h₀ h₁
  linarith

theorem exact_inward_margin (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    v / 10000 ≤ inwardNumerator v (2-v/3+Real.sqrt (3-2*v)) := by
  have hcast := sqrtLower_le v h₀ h₁
  have hfinite := inwardQuotient_lower v h₀ h₁
  have hfactor : 0 ≤ graphSlope v * (3/2-v) * graphQuotient v := by
    have hmid : 0 ≤ (3:ℝ)/2-v := by linarith
    have hq : 0 ≤ graphQuotient v := le_trans (by norm_num) (graphQuotient_lower v h₀ h₁)
    exact mul_nonneg (mul_nonneg (graphSlope_pos v h₀ h₁).le hmid) hq
  have hmono := mul_le_mul_of_nonneg_left hcast hfactor
  have hlarge : 1/10000 ≤ inwardQuotient v (2-v/3+Real.sqrt (3-2*v)) := by
    unfold inwardQuotient at hfinite ⊢
    nlinarith only [hfinite, hmono]
  calc
    v / 10000 = v * (1/10000) := by ring
    _ ≤ v * inwardQuotient v (2-v/3+Real.sqrt (3-2*v)) :=
      mul_le_mul_of_nonneg_left hlarge h₀
    _ = inwardNumerator v (2-v/3+Real.sqrt (3-2*v)) := by
      unfold inwardNumerator inwardQuotient graph
      ring

/-- The center estimate has strict room for entering below the comparison graph. -/
theorem center_slope_entry :
    1 < graphSlope 0 * ((3:ℝ)/10 * (2 + Real.sqrt 3)) := by
  have hr : (1732 : ℝ)/1000 ≤ Real.sqrt 3 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  rw [show graphSlope 0 = (895489:ℝ)/1000000 by norm_num [graphSlope]]
  linarith

/-- At the graph, the reduced lower velocity bound points into the invariant region. -/
theorem inward_at_graph (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    v / (10000 * (1-graph v)) ≤
      graphSlope v * (3/2-v) *
        (graph v * (2-v/3+Real.sqrt (3-2*v))/(1-graph v)-2*v) -
      2 * graph v * (1-v) := by
  have hg : 0 < 1 - graph v := by
    have htop := graph_endpoint_bound v h₀ h₁
    linarith
  rw [← div_div]
  apply (div_le_iff₀ hg).2
  have heq :
      (graphSlope v * (3/2-v) *
        (graph v * (2-v/3+Real.sqrt (3-2*v))/(1-graph v)-2*v) -
        2 * graph v * (1-v)) * (1-graph v) =
      inwardNumerator v (2-v/3+Real.sqrt (3-2*v)) := by
    unfold inwardNumerator
    field_simp [ne_of_gt hg]
  rw [heq]
  exact exact_inward_margin v h₀ h₁

/-- Above the comparison graph, the reduced velocity excess has universal growth bound 2. -/
theorem above_graph_velocity_le (v x dx dv : ℝ)
    (h₀ : 0 ≤ v) (h₁ : v ≤ 1) (hₓ : graph v ≤ x) (hx₁ : x < 1)
    (hdx : dx = 2*x*(1-v))
    (hdv : (3/2-v)*(x*(2-v/3+Real.sqrt (3-2*v))/(1-x)-2*v) ≤ dv) :
    dx - graphSlope v * dv ≤ 2*(x-graph v) := by
  have hg : 0 < 1 - graph v := sub_pos.mpr (hₓ.trans_lt hx₁)
  have hx : 0 < 1 - x := sub_pos.mpr hx₁
  have hfrac : graph v / (1-graph v) ≤ x / (1-x) := by
    apply (div_le_div_iff₀ hg hx).2
    nlinarith only [hₓ]
  let F := 2-v/3+Real.sqrt (3-2*v)
  have hf : 0 ≤ F := by
    dsimp [F]
    linarith [Real.sqrt_nonneg (3-2*v)]
  have hweighted : graph v*F/(1-graph v) ≤ x*F/(1-x) := by
    rw [mul_comm (graph v) F, mul_comm x F, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfrac hf
  have hmid : 0 ≤ (3:ℝ)/2-v := by linarith
  have hvprod : graphSlope v*((3/2-v)*(graph v*F/(1-graph v)-2*v)) ≤
      graphSlope v*dv := by
    apply mul_le_mul_of_nonneg_left _ (graphSlope_pos v h₀ h₁).le
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hweighted (2*v)) hmid).trans hdv
  have hpos : 0 ≤ v/(10000*(1-graph v)) := by positivity
  have hin := hpos.trans (inward_at_graph v h₀ h₁)
  have hloss : 0 ≤ (x-graph v)*v := mul_nonneg (sub_nonneg.mpr hₓ) h₀
  dsimp [F] at hvprod
  rw [hdx]
  nlinarith only [hin, hvprod, hloss]


end ATUF.PC25

end Portable_ATUF_PC25Barrier

section Portable_ATUF_PC25Velocity

/-! Pointwise reduction from static moment inequalities to the two
comparison velocities. The field equations and moment calculus supply
the hypotheses of the reduction. -/

namespace ATUF.PC25

private theorem amgm_two (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sqrt (u*v) ≤ u+v := by
  rw [Real.sqrt_mul hu]
  nlinarith only [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Minimize the pressure-dependent terms by AM–GM. -/
theorem pressure_coefficient_lower {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 < b) :
    3*x/2 + a/3 + Real.sqrt (2*a*x) ≤ (3+a/(3*b))*(x/2+b) := by
  have hprod : (6*b)*(a*x/(3*b)) = 2*a*x := by
    field_simp [ne_of_gt hb]
    ring
  have hs := amgm_two (6*b) (a*x/(3*b)) (by positivity)
    (div_nonneg (mul_nonneg ha hx) (by positivity))
  rw [hprod] at hs
  have heq : (3+a/(3*b))*(x/2+b) =
      3*x/2 + a/3 + ((6*b)+(a*x/(3*b)))/2 := by
    field_simp [ne_of_gt hb]
    ring
  rw [heq]
  linarith only [hs]

/-- The normalized central moment coefficient has a uniform lower bound. -/
theorem center_amgm_coefficient {β : ℝ} (hβ : 0 < β) :
    3/10*(2+Real.sqrt 3) ≤ 3/20*(1+3*β)*(3+(3*β)⁻¹) := by
  have hprod : (9*β)*(3*β)⁻¹ = 3 := by
    field_simp [ne_of_gt hβ]
    ring
  have hs := amgm_two (9*β) ((3*β)⁻¹) (by positivity) (by positivity)
  rw [hprod] at hs
  have heq : (1+3*β)*(3+(3*β)⁻¹) = 4 + 9*β + (3*β)⁻¹ := by
    field_simp [ne_of_gt hβ]
    ring
  rw [mul_assoc, heq]
  linarith only [hs]

private theorem normalized_sqrt {x a : ℝ} (hx : 0 < x) :
    Real.sqrt (2*a*x) = x*Real.sqrt (2*(a/x)) := by
  have heq : 2*a*x = x^2*(2*(a/x)) := by
    field_simp [ne_of_gt hx]
  rw [heq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_pos hx]

/-- The identity for the logarithmic-radius derivative of `3/2 − a/x`. -/
theorem ratio_velocity_hasDerivAt {x a : ℝ → ℝ} {t dx da : ℝ}
    (hx : HasDerivAt x dx t) (ha : HasDerivAt a da t) (hx₀ : 0 < x t) :
    HasDerivAt (fun r => 3/2-a r/x r) ((a t*dx-x t*da)/(x t)^2) t := by
  have hq : HasDerivAt (fun r => 3/2-a r/x r)
      (0 - (da*x t-a t*dx)/(x t)^2) t :=
    HasDerivAt.sub (hasDerivAt_const t (3/2 : ℝ)) (ha.div hx (ne_of_gt hx₀))
  rw [show 0 - (da*x t-a t*dx)/(x t)^2 = (a t*dx-x t*da)/(x t)^2 by ring] at hq
  exact hq

/-- Convert the mass and density velocities to the variables of the rational
barrier. The pointwise quotient derivative is supplied by the chain rule. -/
theorem reduced_velocity_from_moments {x a b v dx da dv : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (ha : 0 < a) (hb : 0 < b)
    (hv : v = 3/2-a/x) (hdx : dx = 2*a-x)
    (hda : da ≤ 2*a-(3*a+a^2/(3*b))*(x/2+b)/(1-x))
    (hdv : dv = (a*dx-x*da)/x^2) :
    dx = 2*x*(1-v) ∧
      (3/2-v)*(x*(2-v/3+Real.sqrt (3-2*v))/(1-x)-2*v) ≤ dv := by
  have hmass : (3/2-v)*x = a := by
    rw [hv]
    field_simp [ne_of_gt hx]
    ring
  have hdx' : dx = 2*x*(1-v) := by
    rw [hdx]
    nlinarith only [hmass]
  refine ⟨hdx', ?_⟩
  have hradicand : 3-2*v = 2*(a/x) := by
    rw [hv]
    ring
  have hfactor : x*(2-v/3+Real.sqrt (3-2*v)) =
      3*x/2+a/3+Real.sqrt (2*a*x) := by
    rw [hradicand, normalized_sqrt hx, hv]
    field_simp [ne_of_gt hx]
    ring
  let q := x*(2-v/3+Real.sqrt (3-2*v))/(1-x)
  have hq : q ≤ (3+a/(3*b))*(x/2+b)/(1-x) := by
    dsimp [q]
    rw [hfactor]
    exact div_le_div_of_nonneg_right
      (pressure_coefficient_lower hx.le ha.le hb) (sub_nonneg.mpr hx₁.le)
  have hda' : da ≤ 2*a-a*q := by
    calc
      da ≤ 2*a-(3*a+a^2/(3*b))*(x/2+b)/(1-x) := hda
      _ = 2*a-a*((3+a/(3*b))*(x/2+b)/(1-x)) := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hq ha.le) _
  change (3/2-v)*(q-2*v) ≤ dv
  rw [hdv]
  apply (le_div_iff₀ (sq_pos_of_pos hx)).2
  calc
    (3/2-v)*(q-2*v)*x^2 = ((3/2-v)*x)*(q-2*v)*x := by ring
    _ = a*dx-x*(2*a-a*q) := by rw [hmass, hdx']; ring
    _ ≤ a*dx-x*da := sub_le_sub_left (mul_le_mul_of_nonneg_left hda' hx.le) _

/-- A derivative version of the reduction, ready for pointwise use at radii
where the mass and density variables are differentiable. -/
theorem reduced_velocity_from_derivatives {x a : ℝ → ℝ} {t b dx da : ℝ}
    (hx : HasDerivAt x dx t) (ha : HasDerivAt a da t)
    (hx₀ : 0 < x t) (hx₁ : x t < 1) (ha₀ : 0 < a t) (hb : 0 < b)
    (hdx : dx = 2*a t-x t)
    (hda : da ≤ 2*a t-(3*a t+(a t)^2/(3*b))*(x t/2+b)/(1-x t)) :
    let v := fun r => 3/2-a r/x r
    dx = 2*x t*(1-v t) ∧
      (3/2-v t)*(x t*(2-v t/3+Real.sqrt (3-2*v t))/(1-x t)-2*v t) ≤
        deriv v t := by
  dsimp
  exact reduced_velocity_from_moments hx₀ hx₁ ha₀ hb rfl hdx hda
    (ratio_velocity_hasDerivAt hx ha hx₀).deriv


end ATUF.PC25

end Portable_ATUF_PC25Velocity

section Portable_ATUF_PC25Moment

/-! The weighted integral Cauchy–Schwarz estimate used by the PC-25 matter profile. -/

namespace ATUF.PC25

open MeasureTheory Filter

/-- The moment with integrand `a` is bounded by the pressure moment and the
inverse-pressure moment. The integrand `a` vanishes almost everywhere on the zero set of `b`. -/
theorem integral_moment_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b : α → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hv : Integrable (fun x => a x ^ 2 / b x) μ)
    (hbNonneg : ∀ᵐ x ∂μ, 0 ≤ b x) (hbZero : ∀ᵐ x ∂μ, b x = 0 → a x = 0)
    (hPressure : 0 < ∫ x, b x ∂μ) :
    (∫ x, a x ∂μ) ^ 2 ≤ (∫ x, b x ∂μ) * (∫ x, a x ^ 2 / b x ∂μ) := by
  let r := ∫ x, a x ∂μ
  let p := ∫ x, b x ∂μ
  let v := ∫ x, a x ^ 2 / b x ∂μ
  let k := r / p
  have hp : 0 < p := hPressure
  have hNonneg : 0 ≤ ∫ x, (a x ^ 2 / b x - (2 * k) * a x + k ^ 2 * b x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hbNonneg, hbZero] with x hbx hzx
    change 0 ≤ a x ^ 2 / b x - (2 * k) * a x + k ^ 2 * b x
    by_cases hz : b x = 0
    · simp [hz, hzx hz]
    · have hSquare : a x ^ 2 / b x - (2 * k) * a x + k ^ 2 * b x =
          (a x - k * b x) ^ 2 / b x := by
        field_simp [hz]
        ring
      rw [hSquare]
      exact div_nonneg (sq_nonneg _) hbx
  have hDecomp : (∫ x, (a x ^ 2 / b x - (2 * k) * a x + k ^ 2 * b x) ∂μ) =
      v - (2 * k) * r + k ^ 2 * p := calc
    _ = (∫ x, (a x ^ 2 / b x - (2 * k) * a x) ∂μ) + ∫ x, k ^ 2 * b x ∂μ :=
      integral_add (hv.sub (ha.const_mul (2 * k))) (hb.const_mul (k ^ 2))
    _ = _ := by rw [integral_sub hv (ha.const_mul (2 * k)), integral_const_mul, integral_const_mul]
  rw [hDecomp] at hNonneg
  have hComplete : v - (2 * k) * r + k ^ 2 * p = v - r ^ 2 / p := by
    dsimp only [k]
    field_simp [hp.ne']
    ring
  rw [hComplete] at hNonneg
  exact (div_le_iff₀ hp).mp (sub_nonneg.mp hNonneg) |>.trans_eq (mul_comm _ _)

/-- Translate the moment inequality to the density, pressure and density derivative
once their integral representations have been supplied. -/
theorem density_derivative_of_integral_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b : α → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hv : Integrable (fun x => a x ^ 2 / b x) μ)
    (hbNonneg : ∀ᵐ x ∂μ, 0 ≤ b x) (hbZero : ∀ᵐ x ∂μ, b x = 0 → a x = 0)
    (C rho p rhoY : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hRho : rho = C * (∫ x, a x ∂μ))
    (hP : 3 * p = C * (∫ x, b x ∂μ))
    (hY : rhoY - 3 * rho = C * (∫ x, a x ^ 2 / b x ∂μ)) :
    3 * rho + rho ^ 2 / (3 * p) ≤ rhoY := by
  have h3p : 0 < 3 * p := mul_pos (by norm_num) hp
  have hIntegral : 0 < ∫ x, b x ∂μ := by
    have h := h3p
    rw [hP] at h
    exact pos_of_mul_pos_right h hC.le
  have hCS := integral_moment_cauchy_schwarz μ a b ha hb hv hbNonneg hbZero hIntegral
  have hScale := mul_le_mul_of_nonneg_left hCS (sq_nonneg C)
  have hDensity : rho ^ 2 ≤ (rhoY - 3 * rho) * (3 * p) := by
    rw [hY, hP, hRho]
    nlinarith only [hScale]
  have hDiv := (div_le_iff₀ h3p).mpr hDensity
  linarith only [hDiv]

/-- For a fixed density variable `y`, the squared momentum above the normalized
cutoff is `q² − exp(−y)²`. -/
noncomputable def cutoffMomentumSquared (y q : ℝ) : ℝ :=
  q ^ 2 - Real.exp (-y) ^ 2

/-- The pressure-positive isotropic moment estimate. The supplied cutoff-supported
measure is the normalized momentum measure used in the analytic reduction. -/
theorem isotropic_density_derivative_moment (ν : Measure ℝ) (y rho p rhoY : ℝ)
    (hSupport : ∀ᵐ q ∂ν, Real.exp (-y) < q)
    (hDensity : Integrable (fun q : ℝ => q ^ 2) ν)
    (hPressure : Integrable (cutoffMomentumSquared y) ν)
    (hInverse : Integrable (fun q : ℝ => q ^ 4 / cutoffMomentumSquared y q) ν)
    (hp : 0 < p)
    (hRho : rho = (4 * Real.pi * Real.exp (4 * y)) * (∫ q : ℝ, q ^ 2 ∂ν))
    (hP : 3 * p = (4 * Real.pi * Real.exp (4 * y)) * (∫ q, cutoffMomentumSquared y q ∂ν))
    (hY : rhoY - 3 * rho = (4 * Real.pi * Real.exp (4 * y)) *
      (∫ q : ℝ, q ^ 4 / cutoffMomentumSquared y q ∂ν)) :
    3 * rho + rho ^ 2 / (3 * p) ≤ rhoY := by
  have hb : ∀ᵐ q ∂ν, 0 < cutoffMomentumSquared y q := by
    filter_upwards [hSupport] with q hq
    unfold cutoffMomentumSquared
    have hc := Real.exp_pos (-y)
    have hProd := mul_pos (sub_pos.mpr hq) (add_pos (hc.trans hq) hc)
    nlinarith only [hProd]
  have hSquare (q : ℝ) : (q ^ 2) ^ 2 = q ^ 4 := by ring
  refine density_derivative_of_integral_moments ν (fun q => q ^ 2) (cutoffMomentumSquared y)
    hDensity hPressure ?_ (hb.mono (fun _ h => h.le)) (hb.mono (fun _ h hz => (h.ne' hz).elim))
    (4 * Real.pi * Real.exp (4 * y)) rho p rhoY
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.exp_pos _)) hp hRho hP ?_
  · simpa only [hSquare] using hInverse
  · simpa only [hSquare] using hY


/-- The physical density of the momentum measure on the cutoff interval. -/
noncomputable def cutoffProfileKernel (Φ : ℝ → ℝ) (y q : ℝ) : ℝ :=
  Φ q * Real.sqrt (cutoffMomentumSquared y q)

/-- The precise cutoff measure `Φ(q) √(q² − exp(−y)²) dq` on `exp(−y) < q ≤ 1`. -/
noncomputable def isotropicMomentumMeasure (Φ : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (Real.exp (-y)) 1)).withDensity
    (fun q => ENNReal.ofReal (cutoffProfileKernel Φ y q))

private theorem cutoff_density_measurable (Φ : ℝ → ℝ) (hΦ : Measurable Φ) (y : ℝ) :
    Measurable (fun q => ENNReal.ofReal (cutoffProfileKernel Φ y q)) := by
  have hMom : Measurable (cutoffMomentumSquared y) := by
    unfold cutoffMomentumSquared
    fun_prop
  exact (hΦ.mul hMom.sqrt).ennreal_ofReal

theorem isotropicMomentumMeasure_support (Φ : ℝ → ℝ) (y : ℝ) :
    ∀ᵐ q ∂isotropicMomentumMeasure Φ y, Real.exp (-y) < q := by
  have hMem : ∀ᵐ q ∂volume.restrict (Set.Ioc (Real.exp (-y)) 1),
      q ∈ Set.Ioc (Real.exp (-y)) 1 := ae_restrict_mem measurableSet_Ioc
  exact (hMem.mono (fun _ h => h.1)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- The cutoff measure integrates exactly the real profile-weighted integrands. -/
theorem integral_isotropicMomentumMeasure (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (hNonneg : ∀ q, 0 ≤ Φ q) (y : ℝ) (f : ℝ → ℝ) :
    (∫ q, f q ∂isotropicMomentumMeasure Φ y) =
      ∫ q in Set.Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q * f q := by
  unfold isotropicMomentumMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (cutoff_density_measurable Φ hΦ y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  change (ENNReal.ofReal (cutoffProfileKernel Φ y q)).toReal • f q = cutoffProfileKernel Φ y q * f q
  have hKernel : 0 ≤ cutoffProfileKernel Φ y q := mul_nonneg (hNonneg q) (Real.sqrt_nonneg _)
  rw [ENNReal.toReal_ofReal hKernel, smul_eq_mul]

theorem integrable_isotropicMomentumMeasure_iff (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (hNonneg : ∀ q, 0 ≤ Φ q) (y : ℝ) (f : ℝ → ℝ) :
    Integrable f (isotropicMomentumMeasure Φ y) ↔
      IntegrableOn (fun q => cutoffProfileKernel Φ y q * f q) (Set.Ioc (Real.exp (-y)) 1) := by
  unfold isotropicMomentumMeasure IntegrableOn
  rw [integrable_withDensity_iff_integrable_smul' (cutoff_density_measurable Φ hΦ y)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hFun : (fun q => (ENNReal.ofReal (cutoffProfileKernel Φ y q)).toReal • f q) =
      fun q => cutoffProfileKernel Φ y q * f q := by
    funext q
    have hKernel : 0 ≤ cutoffProfileKernel Φ y q := mul_nonneg (hNonneg q) (Real.sqrt_nonneg _)
    rw [ENNReal.toReal_ofReal hKernel, smul_eq_mul]
  rw [hFun]

/-- The density-derivative inequality for a measurable profile at a fixed density
variable, given its finite moments and the density, pressure and derivative identities. -/
theorem isotropic_density_derivative_from_profile_moments (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (hNonneg : ∀ q, 0 ≤ Φ q) (y rho p rhoY : ℝ)
    (hDensity : IntegrableOn (fun q => cutoffProfileKernel Φ y q * q ^ 2)
      (Set.Ioc (Real.exp (-y)) 1))
    (hPressure : IntegrableOn (fun q => cutoffProfileKernel Φ y q * cutoffMomentumSquared y q)
      (Set.Ioc (Real.exp (-y)) 1))
    (hInverse : IntegrableOn (fun q => cutoffProfileKernel Φ y q * (q ^ 4 / cutoffMomentumSquared y q))
      (Set.Ioc (Real.exp (-y)) 1))
    (hp : 0 < p)
    (hRho : rho = (4 * Real.pi * Real.exp (4 * y)) *
      ∫ q in Set.Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q * q ^ 2)
    (hP : 3 * p = (4 * Real.pi * Real.exp (4 * y)) *
      ∫ q in Set.Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q * cutoffMomentumSquared y q)
    (hY : rhoY - 3 * rho = (4 * Real.pi * Real.exp (4 * y)) *
      ∫ q in Set.Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q * (q ^ 4 / cutoffMomentumSquared y q)) :
    3 * rho + rho ^ 2 / (3 * p) ≤ rhoY := by
  apply isotropic_density_derivative_moment (isotropicMomentumMeasure Φ y) y rho p rhoY
    (isotropicMomentumMeasure_support Φ y)
  · exact (integrable_isotropicMomentumMeasure_iff Φ hΦ hNonneg y _).mpr hDensity
  · exact (integrable_isotropicMomentumMeasure_iff Φ hΦ hNonneg y _).mpr hPressure
  · exact (integrable_isotropicMomentumMeasure_iff Φ hΦ hNonneg y _).mpr hInverse
  · exact hp
  · rw [integral_isotropicMomentumMeasure Φ hΦ hNonneg y]
    exact hRho
  · rw [integral_isotropicMomentumMeasure Φ hΦ hNonneg y]
    exact hP
  · rw [integral_isotropicMomentumMeasure Φ hΦ hNonneg y]
    exact hY

end ATUF.PC25


end Portable_ATUF_PC25Moment

section Portable_ATUF_PC25Propagation

/-! An interval-primitive form of the comparison argument. An absolutely
continuous real function supplies its interval-integrable velocity
and the fundamental-theorem increment identity. -/

open MeasureTheory Set Filter
open scoped Interval Topology

namespace ATUF.PC25

/-- A real interval primitive with growth bounded by twice its current value
wherever it is positive stays nonpositive after a nonpositive initial value.
The inequality is required only almost everywhere on the positive set. -/
theorem nonpos_of_interval_primitive_growth {a b : ℝ} {z dz : ℝ → ℝ}
    (hstart : z a ≤ 0) (hint : IntervalIntegrable dz volume a b)
    (hprimitive : ∀ t ∈ Icc a b, z t = z a + ∫ u in a..t, dz u)
    (hvel : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < z t → dz t ≤ 2*z t) :
    ∀ t ∈ Icc a b, z t ≤ 0 := by
  intro y hy
  by_contra! hypos
  have hab : a ≤ b := hy.1.trans hy.2
  have hpc : ContinuousOn (fun t => ∫ u in a..t, dz u) (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : a ∈ [[a,b]])
  have hcont : ContinuousOn z (Icc a b) :=
    (continuousOn_const.add hpc).congr hprimitive
  let S : Set ℝ := Icc a y ∩ z ⁻¹' Iic 0
  have hSclosed : IsClosed S := ContinuousOn.preimage_isClosed_of_isClosed
    (hcont.mono (Icc_subset_Icc le_rfl hy.2)) isClosed_Icc isClosed_Iic
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  have haS : a ∈ S := ⟨⟨le_rfl, hy.1⟩, hstart⟩
  obtain ⟨s, hs⟩ := hS.exists_isGreatest ⟨a, haS⟩
  have hsy : s < y := lt_of_le_of_ne hs.1.1.2 (fun heq => by
    have hsz : z s ≤ 0 := hs.1.2
    exact (not_le_of_gt hypos) (heq ▸ hsz))
  let t := min y (s+1/4)
  have hst : s < t := lt_min hsy (by linarith)
  have hty : t ≤ y := min_le_left _ _
  have htstep : t ≤ s+1/4 := min_le_right _ _
  have hsab : s ∈ Icc a b := ⟨hs.1.1.1, hsy.le.trans hy.2⟩
  have htab : t ∈ Icc a b := ⟨hsab.1.trans hst.le, hty.trans hy.2⟩
  have hstsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hsab.1 htab.2
  have hrightpos (u : ℝ) (hsu : s < u) (huy : u ≤ y) : 0 < z u := by
    by_contra! huz
    have huS : u ∈ S := ⟨⟨hsab.1.trans hsu.le, huy⟩, huz⟩
    exact (not_le_of_gt hsu) (hs.2 huS)
  obtain ⟨r, hr, hrmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hst.le) (hcont.mono hstsub)
  have hrle (u : ℝ) (hu : u ∈ Icc s t) : z u ≤ z r := isMaxOn_iff.mp hrmax u hu
  have hrpos : 0 < z r :=
    (hrightpos t hst hty).trans_le (hrle t ⟨hst.le, le_rfl⟩)
  have hrab : r ∈ Icc a b := hstsub hr
  have hasint : IntervalIntegrable dz volume a s := by
    apply hint.mono_set
    simpa only [uIcc_of_le hsab.1, uIcc_of_le hab] using Icc_subset_Icc le_rfl hsab.2
  have hsrint : IntervalIntegrable dz volume s r := by
    apply hint.mono_set
    simpa only [uIcc_of_le hr.1, uIcc_of_le hab] using Icc_subset_Icc hsab.1 hrab.2
  have hinc : z r = z s + ∫ u in s..r, dz u := by
    rw [hprimitive r hrab, hprimitive s hsab, ←
      intervalIntegral.integral_add_adjacent_intervals hasint hsrint, add_assoc]
  have hsru : Ioc s r ⊆ Icc a b :=
    fun _ hu => ⟨hsab.1.trans hu.1.le, hu.2.trans hrab.2⟩
  have hae : ∀ᵐ u ∂volume.restrict (Ioc s r), dz u ≤ 2*z r := by
    filter_upwards [hvel.filter_mono (ae_mono (Measure.restrict_mono_set volume hsru)),
      ae_restrict_mem measurableSet_Ioc] with u huvel hu
    have huz : 0 < z u := hrightpos u hu.1 (hu.2.trans (hr.2.trans hty))
    exact (huvel huz).trans (mul_le_mul_of_nonneg_left
      (hrle u ⟨hu.1.le, hu.2.trans hr.2⟩) (by norm_num))
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))] at hae
  have hbnd := intervalIntegral.integral_mono_ae_restrict hr.1 hsrint
    (intervalIntegrable_const : IntervalIntegrable (fun _ => 2*z r) volume s r) hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbnd
  have hsnonpos : z s ≤ 0 := hs.1.2
  have hrstep : r - s ≤ 1/4 := by linarith only [hr.2, htstep]
  have habs := mul_le_mul_of_nonneg_right hrstep (show 0 ≤ 2*z r by linarith)
  linarith only [hinc, hbnd, hsnonpos, habs, hrpos]

/-- The capped comparison graph has the same one-sided growth bound.
At the kink, its derivative is zero whenever it exists, by the local
maximum test. -/
theorem capped_excess_velocity_le {x v : ℝ → ℝ} {t dx dv dz : ℝ}
    (hx : HasDerivAt x dx t) (hv : HasDerivAt v dv t)
    (hz : HasDerivAt (fun u => x u-graph (min (v u) 1)) dz t)
    (hv₀ : 0 ≤ v t) (hx₁ : x t < 1)
    (hdx : dx = 2*x t*(1-v t))
    (hdv : v t < 1 →
      (3/2-v t)*(x t*(2-v t/3+Real.sqrt (3-2*v t))/(1-x t)-2*v t) ≤ dv)
    (hzpos : 0 < x t-graph (min (v t) 1)) :
    dz ≤ 2*(x t-graph (min (v t) 1)) := by
  by_cases hvlt : v t < 1
  · have heq : (fun u => x u-graph (min (v u) 1)) =ᶠ[𝓝 t]
        (fun u => x u-graph (v u)) := by
      filter_upwards [hv.continuousAt.eventually_lt_const hvlt] with u hu
      simp only [min_eq_left hu.le]
    have hhel := HasDerivAt.sub hx ((graph_hasDerivAt (v t)).comp t hv)
    rw [hz.unique (hhel.congr_of_eventuallyEq heq), min_eq_left hvlt.le]
    rw [min_eq_left hvlt.le] at hzpos
    exact above_graph_velocity_le (v t) (x t) dx dv hv₀ hvlt.le
      (le_of_lt (sub_pos.mp hzpos)) hx₁ hdx (hdv hvlt)
  · have hvtop : 1 ≤ v t := le_of_not_gt hvlt
    have hcap : HasDerivAt (fun u => graph (min (v u) 1)) (dx-dz) t := by
      apply (HasDerivAt.sub hx hz).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (fun u => by simp)
    have hmax : IsLocalMax (fun u => graph (min (v u) 1)) t := by
      show ∀ᶠ u in 𝓝 t, graph (min (v u) 1) ≤ graph (min (v t) 1)
      filter_upwards [hv.continuousAt.eventually_const_lt (zero_lt_one.trans_le hvtop)]
        with u hu
      rw [min_eq_right hvtop]
      exact graph_endpoint_bound (min (v u) 1) (le_min hu.le zero_le_one)
        (min_le_right _ _) |>.trans_eq graph_one.symm
    have hzero : dx-dz = 0 := hmax.hasDerivAt_eq_zero hcap
    have hxpos : 0 ≤ x t := by
      rw [min_eq_right hvtop, graph_one] at hzpos
      linarith
    have hdxnonpos : dx ≤ 0 := by
      rw [hdx]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hvtop)
    linarith only [hzero, hdxnonpos, hzpos]

/-- The reduced velocities and interval-primitive identities for the capped
excess propagate the center bound. Absolute continuity supplies the
primitive representation and the almost-everywhere derivatives. -/
theorem compactness_le_of_capped_primitive {a b : ℝ} {x v dx dv dz : ℝ → ℝ}
    (hstart : x a ≤ graph (min (v a) 1))
    (hv₀ : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hint : IntervalIntegrable dz volume a b)
    (hprimitive : ∀ t ∈ Icc a b, x t-graph (min (v t) 1) =
      x a-graph (min (v a) 1) + ∫ u in a..t, dz u)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt x (dx t) t ∧ HasDerivAt v (dv t) t ∧
      HasDerivAt (fun u => x u-graph (min (v u) 1)) (dz t) t ∧
      x t < 1 ∧ dx t = 2*x t*(1-v t) ∧ (v t < 1 →
        (3/2-v t)*(x t*(2-v t/3+Real.sqrt (3-2*v t))/(1-x t)-2*v t) ≤ dv t)) :
    ∀ t ∈ Icc a b, x t ≤ 498647/1000000 := by
  have hvel : ∀ᵐ t ∂volume.restrict (Icc a b),
      0 < x t-graph (min (v t) 1) → dz t ≤ 2*(x t-graph (min (v t) 1)) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t h ht
    exact capped_excess_velocity_le h.1 h.2.1 h.2.2.1 (hv₀ t ht) h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2
  have hbound := nonpos_of_interval_primitive_growth (z := fun t => x t-graph (min (v t) 1))
    (sub_nonpos.mpr hstart) hint hprimitive hvel
  intro t ht
  exact (sub_nonpos.mp (hbound t ht)).trans <|
    graph_endpoint_bound (min (v t) 1) (le_min (hv₀ t ht) zero_le_one) (min_le_right _ _)

/-- Start from the mass and density velocities on the whole interval.
The pressure and density loss estimate are used on the uncapped branch. -/
theorem compactness_le_of_moment_primitive {a b : ℝ}
    {x localDensity pressure v dx dDensity dz : ℝ → ℝ}
    (hv : v = fun t => 3/2-localDensity t/x t)
    (hstart : x a ≤ graph (min (v a) 1))
    (hv₀ : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hint : IntervalIntegrable dz volume a b)
    (hprimitive : ∀ t ∈ Icc a b, x t-graph (min (v t) 1) =
      x a-graph (min (v a) 1) + ∫ u in a..t, dz u)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt x (dx t) t ∧ HasDerivAt localDensity (dDensity t) t ∧
      HasDerivAt (fun u => x u-graph (min (v u) 1)) (dz t) t ∧
      0 < x t ∧ x t < 1 ∧ dx t = 2*localDensity t-x t ∧
      (v t < 1 → 0 < localDensity t ∧ 0 < pressure t ∧
        dDensity t ≤ 2*localDensity t-(3*localDensity t+(localDensity t)^2/(3*pressure t))*
          (x t/2+pressure t)/(1-x t))) :
    ∀ t ∈ Icc a b, x t ≤ 498647/1000000 := by
  apply compactness_le_of_capped_primitive
    (dv := fun t => (localDensity t*dx t-x t*dDensity t)/(x t)^2)
    hstart hv₀ hint hprimitive
  filter_upwards [hae] with t ht
  obtain ⟨hxd, hdd, hzd, hx₀, hx₁, hmx, hmd⟩ := ht
  have hvd : HasDerivAt v ((localDensity t*dx t-x t*dDensity t)/(x t)^2) t := by
    rw [hv]
    exact ratio_velocity_hasDerivAt hxd hdd hx₀
  have hratio := congrFun hv t
  have hxd' : dx t = 2*x t*(1-v t) := by
    rw [hmx, hratio]
    field_simp [ne_of_gt hx₀]
    ring
  refine ⟨hxd, hvd, hzd, hx₁, hxd', ?_⟩
  intro htcap
  obtain ⟨hd₀, hp₀, hr⟩ := hmd htcap
  exact (reduced_velocity_from_moments hx₀ hx₁ hd₀ hp₀ hratio hmx hr rfl).2


end ATUF.PC25

end Portable_ATUF_PC25Propagation

section Portable_ATUF_PC25Center

namespace ATUF.PC25

open Filter MeasureTheory Set
open scoped Interval Topology

/-- Enter the capped comparison graph from the strict center coefficient.
The last hypothesis is the eventual lower-bound form of the center liminf. -/
theorem eventually_below_capped_graph_at_center {f : Filter ℝ} {x v : ℝ → ℝ}
    (hv : Tendsto v f (𝓝 0)) (hx : ∀ᶠ t in f, 0 < x t)
    (hLower : ∀ d < (3:ℝ)/10 * (2 + Real.sqrt 3), ∀ᶠ t in f, d*x t ≤ v t) :
    ∀ᶠ t in f, x t < graph (min (v t) 1) := by
  have hs : 0 < graphSlope 0 := graphSlope_pos 0 le_rfl (by norm_num)
  have hRatio : 1 / graphSlope 0 < (3:ℝ)/10 * (2 + Real.sqrt 3) :=
    (div_lt_iff₀ hs).2 (by simpa only [mul_comm] using center_slope_entry)
  obtain ⟨d, hd, hd'⟩ := exists_between hRatio
  have hd₀ : 0 < d := (div_pos (by norm_num) hs).trans hd
  have hq₀ : graphQuotient 0 = graphSlope 0 := by norm_num [graphQuotient, graphSlope]
  have hq : 1/d < graphQuotient 0 := by
    rw [hq₀]
    exact (div_lt_iff₀ hd₀).2 (by
      rw [mul_comm]
      exact (div_lt_iff₀ hs).1 hd)
  have hCont : Continuous graphQuotient := by
    unfold graphQuotient
    fun_prop
  have hTendsto : Tendsto (fun t => graphQuotient (v t)) f (𝓝 (graphQuotient 0)) :=
    (hCont.continuousAt.tendsto).comp hv
  filter_upwards [hx, hLower d hd', hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hTendsto.eventually (lt_mem_nhds hq)] with t hxt hvt hlt hqt
  rw [min_eq_left hlt.le, graph]
  have hvt₀ := (mul_pos hd₀ hxt).trans_le hvt
  calc
    x t ≤ v t / d := (le_div_iff₀ hd₀).2 (by simpa [mul_comm] using hvt)
    _ = v t * (1/d) := by ring
    _ < v t * graphQuotient (v t) := mul_lt_mul_of_pos_left hqt hvt₀

/-- On the log-radius half-line, the center lower estimate and the
almost-everywhere physical moment velocities give the compactness bound. -/
theorem compactness_le_from_center {b : ℝ}
    {x localDensity pressure v dx dDensity dz : ℝ → ℝ}
    (hRatio : v = fun t => 3/2-localDensity t/x t)
    (hv : Tendsto v atBot (𝓝 0)) (hx : ∀ᶠ t in atBot, 0 < x t)
    (hLower : ∀ d < (3:ℝ)/10 * (2 + Real.sqrt 3), ∀ᶠ t in atBot, d*x t ≤ v t)
    (hv₀ : ∀ t ≤ b, 0 ≤ v t)
    (hIntervals : ∀ a ≤ b,
      IntervalIntegrable dz volume a b ∧
      (∀ t ∈ Icc a b, x t-graph (min (v t) 1) =
        x a-graph (min (v a) 1) + ∫ u in a..t, dz u) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt x (dx t) t ∧ HasDerivAt localDensity (dDensity t) t ∧
        HasDerivAt (fun u => x u-graph (min (v u) 1)) (dz t) t ∧
        0 < x t ∧ x t < 1 ∧ dx t = 2*localDensity t-x t ∧
        (v t < 1 → 0 < localDensity t ∧ 0 < pressure t ∧
          dDensity t ≤ 2*localDensity t-(3*localDensity t+(localDensity t)^2/(3*pressure t))*
            (x t/2+pressure t)/(1-x t)))) :
    x b ≤ 498647/1000000 := by
  obtain ⟨s, hs⟩ := eventually_atBot.mp (eventually_below_capped_graph_at_center hv hx hLower)
  let a := min s b
  have ha : a ≤ b := min_le_right _ _
  obtain ⟨hi, hp, hae⟩ := hIntervals a ha
  exact compactness_le_of_moment_primitive hRatio (hs a (min_le_left _ _)).le
    (fun t ht => hv₀ t ht.2) hi hp hae b ⟨ha, le_rfl⟩


end ATUF.PC25

end Portable_ATUF_PC25Center

section Portable_ATUF_PC25Radial

/-! Radial Einstein–Vlasov derivative identities in logarithmic radius.
The radial field equations and profile derivative bound enter as hypotheses. -/

namespace ATUF.PC25

/-- The dimensionless moment in the areal coordinate. -/
noncomputable def scaledRadialMoment (r q : ℝ) : ℝ := 4*Real.pi*r^2*q

/-- The dimensionless compactness at radius `r` with enclosed mass `m`. -/
noncomputable def radialCompactness (r m : ℝ) : ℝ := 2*m/r

/-- The mass equation supplies the exact compactness velocity, including in vacuum. -/
theorem mass_log_radius_velocity {m : ℝ → ℝ} {t r density : ℝ}
    (hr : r = Real.exp t)
    (hm : HasDerivAt m (scaledRadialMoment r density) r) :
    HasDerivAt (fun s => radialCompactness (Real.exp s) (m (Real.exp s)))
      (2*scaledRadialMoment r density-radialCompactness r (m r)) t := by
  have hr₀ : 0 < r := by rw [hr]; exact Real.exp_pos t
  have hm' : HasDerivAt (fun u => 2*m u) (2*scaledRadialMoment r density) r :=
    hm.const_mul 2
  have hradial := hm'.div (hasDerivAt_id r) (ne_of_gt hr₀)
  have hradial' : HasDerivAt (fun u => radialCompactness u (m u))
      ((2*scaledRadialMoment r density-radialCompactness r (m r))/r) r := by
    convert hradial using 1
    · funext u
      rfl
    · simp only [radialCompactness, id_eq, mul_one]
      field_simp [ne_of_gt hr₀]
  have hrₑ : HasDerivAt Real.exp r t := hr.symm ▸ Real.hasDerivAt_exp t
  have hcomp : HasDerivAt (fun s => radialCompactness (Real.exp s) (m (Real.exp s)))
      (((2*scaledRadialMoment r density-radialCompactness r (m r))/r)*r) t :=
    hradial'.comp_of_eq t hrₑ hr
  simpa only [div_mul_cancel₀ _ (ne_of_gt hr₀)] using hcomp

/-- Normalize the potential derivative prescribed by the radial field equation. -/
theorem potential_log_radius_velocity {m y : ℝ → ℝ} {t r p : ℝ}
    (hr : r = Real.exp t)
    (hpot : HasDerivAt y (-(m r/r^2+4*Real.pi*r*p)/(1-radialCompactness r (m r))) r) :
    HasDerivAt (fun s => y (Real.exp s))
      (-(radialCompactness r (m r)/2+scaledRadialMoment r p)/
        (1-radialCompactness r (m r))) t := by
  have hr₀ : 0 < r := by rw [hr]; exact Real.exp_pos t
  have hrₑ : HasDerivAt Real.exp r t := hr.symm ▸ Real.hasDerivAt_exp t
  have hcomp := hpot.comp_of_eq t hrₑ hr
  have hnum : (m r/r^2+4*Real.pi*r*p)*r =
      radialCompactness r (m r)/2+scaledRadialMoment r p := by
    unfold radialCompactness scaledRadialMoment
    field_simp [ne_of_gt hr₀]
  have hvel : (-(m r/r^2+4*Real.pi*r*p)/(1-radialCompactness r (m r)))*r =
      -(radialCompactness r (m r)/2+scaledRadialMoment r p)/(1-radialCompactness r (m r)) := by
    rw [← hnum]
    ring
  rwa [hvel] at hcomp

/-- Rescaling the profile derivative preserves its lower moment inequality. -/
theorem scaled_profile_derivative_lower {r density p d : ℝ}
    (hr : 0 < r) (hp : 0 < p)
    (hprofile : 3*density+density^2/(3*p) ≤ d) :
    3*scaledRadialMoment r density +
      (scaledRadialMoment r density)^2/(3*scaledRadialMoment r p) ≤
      scaledRadialMoment r d := by
  have hscale : 0 < 4*Real.pi*r^2 := by positivity
  have ht := mul_le_mul_of_nonneg_left hprofile hscale.le
  unfold scaledRadialMoment
  convert ht using 1
  field_simp [Real.pi_ne_zero, ne_of_gt hr, ne_of_gt hp]

/-- The radial potential equation and the profile derivative inequality
supply the reduced logarithmic density velocity and its upper bound. -/
theorem density_log_radius_velocity {m y profile : ℝ → ℝ} {t r p d : ℝ}
    (hr : r = Real.exp t) (hx₀ : 0 ≤ radialCompactness r (m r))
    (hx₁ : radialCompactness r (m r) < 1) (hp : 0 < p)
    (hpot : HasDerivAt y (-(m r/r^2+4*Real.pi*r*p)/(1-radialCompactness r (m r))) r)
    (hprofileD : HasDerivAt profile d (y r))
    (hprofile : 3*profile (y r)+(profile (y r))^2/(3*p) ≤ d) :
    let x := radialCompactness r (m r)
    let a := scaledRadialMoment r (profile (y r))
    let b := scaledRadialMoment r p
    ∃ da, HasDerivAt (fun s => scaledRadialMoment (Real.exp s) (profile (y (Real.exp s)))) da t ∧
      da ≤ 2*a-(3*a+a^2/(3*b))*(x/2+b)/(1-x) := by
  have hr₀ : 0 < r := by rw [hr]; exact Real.exp_pos t
  have hrₑ : HasDerivAt Real.exp r t := hr.symm ▸ Real.hasDerivAt_exp t
  let x := radialCompactness r (m r)
  let a := scaledRadialMoment r (profile (y r))
  let b := scaledRadialMoment r p
  let q := (x/2+b)/(1-x)
  have hq : 0 ≤ q := by
    apply div_nonneg
    · have hb : 0 ≤ b := by dsimp [b, scaledRadialMoment]; positivity
      change 0 ≤ x at hx₀
      linarith
    · exact sub_nonneg.mpr hx₁.le
  have hylog : HasDerivAt (fun s => y (Real.exp s)) (-q) t := by
    convert potential_log_radius_velocity hr hpot using 1
    unfold q
    ring
  have hprof : HasDerivAt (fun s => profile (y (Real.exp s))) (d*(-q)) t :=
    hprofileD.comp_of_eq t hylog (congrArg y hr)
  have hweight : HasDerivAt (fun s => 4*Real.pi*(Real.exp s)^2) (2*(4*Real.pi*r^2)) t := by
    have hs := (hrₑ.pow 2).const_mul (4*Real.pi)
    convert hs using 1
    rw [← hr]
    ring
  let da := 2*a-scaledRadialMoment r d*q
  refine ⟨da, ?_, ?_⟩
  · have hs := HasDerivAt.mul hweight hprof
    have hda : (2*(4*Real.pi*r^2))*profile (y (Real.exp t)) +
        (4*Real.pi*(Real.exp t)^2)*(d*(-q)) = da := by
      unfold da a scaledRadialMoment
      rw [← hr]
      ring
    rwa [hda] at hs
  · have hcoef := scaled_profile_derivative_lower hr₀ hp hprofile
    have hca : 3*a+a^2/(3*b) ≤ scaledRadialMoment r d := hcoef
    have hle := mul_le_mul_of_nonneg_right hca hq
    change 2*a-scaledRadialMoment r d*q ≤ 2*a-(3*a+a^2/(3*b))*(x/2+b)/(1-x)
    rw [show (3*a+a^2/(3*b))*(x/2+b)/(1-x)=(3*a+a^2/(3*b))*q by unfold q; ring]
    exact sub_le_sub_left hle _


end ATUF.PC25

end Portable_ATUF_PC25Radial

section Portable_ATUF_PC25CentralMean

/-! Exact weighted radial mean algebra used in the PC-25 inner-bound
estimate, with a right-limit theorem at a regular center. -/

open MeasureTheory Set Filter
open scoped Interval Topology

namespace ATUF.PC25

/-- The volume-weighted radial mean density inside the radius. -/
noncomputable def weightedRadialMean (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  3/r^3 * ∫ s in (0 : ℝ)..r, ρ s*s^2

private theorem integral_radial_sq (r : ℝ) : (∫ s in (0 : ℝ)..r, s^2) = r^3/3 := by
  have hderiv (s : ℝ) : HasDerivAt (fun u => u^3/3) (s^2) s := by
    convert (hasDerivAt_pow 3 s).div_const (3:ℝ) using 1
    norm_num
  have hint : IntervalIntegrable (fun s : ℝ => s^2) volume 0 r := by
    apply Continuous.intervalIntegrable
    fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint

private theorem integral_radial_fourth (r : ℝ) : (∫ s in (0 : ℝ)..r, s^4) = r^5/5 := by
  have hderiv (s : ℝ) : HasDerivAt (fun u => u^5/5) (s^4) s := by
    convert (hasDerivAt_pow 5 s).div_const (5:ℝ) using 1
    norm_num
  have hint : IntervalIntegrable (fun s : ℝ => s^4) volume 0 r := by
    apply Continuous.intervalIntegrable
    fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint

/-- Averaging the quadratic center contrast gives its exact factor 2/5. -/
theorem weightedRadialMean_sub_lower {ρ : ℝ → ℝ} {r k : ℝ} (hr : 0 < r)
    (hint : IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hcontrast : ∀ s ∈ Icc 0 r, k*(r^2-s^2) ≤ ρ s-ρ r) :
    2/5*k*r^2 ≤ weightedRadialMean ρ r-ρ r := by
  have hkprop : IntervalIntegrable (fun s : ℝ => k*(r^2-s^2)*s^2) volume 0 r := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hrconst : IntervalIntegrable (fun s : ℝ => ρ r*s^2) volume 0 r := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hdint := hint.sub hrconst
  have hdint' : IntervalIntegrable (fun s => (ρ s-ρ r)*s^2) volume 0 r := by
    simpa only [sub_mul] using hdint
  have hle := intervalIntegral.integral_mono_on hr.le hkprop hdint'
    (fun s hs => mul_le_mul_of_nonneg_right (hcontrast s hs) (sq_nonneg s))
  have hpower : (∫ s in (0 : ℝ)..r, k*(r^2-s^2)*s^2) = 2/15*k*r^5 := by
    have hf : (fun s : ℝ => k*(r^2-s^2)*s^2) =
        (fun s : ℝ => (k*r^2)*s^2-k*s^4) := by
      funext s
      ring
    rw [hf, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_radial_sq, integral_radial_fourth]
    · ring
    · exact (by fun_prop : Continuous (fun s : ℝ => (k*r^2)*s^2)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun s : ℝ => k*s^4)).intervalIntegrable _ _
  have hdiff : (∫ s in (0 : ℝ)..r, (ρ s-ρ r)*s^2) =
      (∫ s in (0 : ℝ)..r, ρ s*s^2)-ρ r*(r^3/3) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub hint hrconst, intervalIntegral.integral_const_mul,
      integral_radial_sq]
  rw [hpower, hdiff] at hle
  have hscaled := mul_le_mul_of_nonneg_left hle (show 0 ≤ (3:ℝ)/r^3 by positivity)
  convert hscaled using 1
  · field_simp [ne_of_gt hr]
    ring
  · unfold weightedRadialMean
    field_simp [ne_of_gt hr]

/-- If the pointwise density is between constants, so is its weighted mean. -/
theorem weightedRadialMean_mem_Icc {ρ : ℝ → ℝ} {r lo hi : ℝ} (hr : 0 < r)
    (hint : IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hbounds : ∀ s ∈ Icc 0 r, ρ s ∈ Icc lo hi) :
    weightedRadialMean ρ r ∈ Icc lo hi := by
  have hconst (k : ℝ) : IntervalIntegrable (fun s : ℝ => k*s^2) volume 0 r :=
    (by fun_prop : Continuous (fun s : ℝ => k*s^2)).intervalIntegrable _ _
  have hlo := intervalIntegral.integral_mono_on hr.le (hconst lo) hint
    (fun s hs => mul_le_mul_of_nonneg_right (hbounds s hs).1 (sq_nonneg s))
  have hhi := intervalIntegral.integral_mono_on hr.le hint (hconst hi)
    (fun s hs => mul_le_mul_of_nonneg_right (hbounds s hs).2 (sq_nonneg s))
  rw [intervalIntegral.integral_const_mul, integral_radial_sq] at hlo hhi
  have hfactor (k : ℝ) : 3/r^3*(k*(r^3/3))=k := by
    field_simp [ne_of_gt hr]
  have hs : 0 ≤ (3:ℝ)/r^3 := by positivity
  exact ⟨by simpa only [weightedRadialMean, hfactor] using mul_le_mul_of_nonneg_left hlo hs,
    by simpa only [weightedRadialMean, hfactor] using mul_le_mul_of_nonneg_left hhi hs⟩

/-- Continuity of density at the center gives convergence of the radial mean
through positive radii. Integrability is needed only eventually. -/
theorem weightedRadialMean_tendsto_center {ρ : ℝ → ℝ} (hρ : ContinuousAt ρ 0)
    (hint : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s => ρ s*s^2) volume 0 r) :
    Tendsto (weightedRadialMean ρ) (𝓝[>] (0:ℝ)) (𝓝 (ρ 0)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hρδ⟩ := Metric.continuousAt_iff.mp hρ (ε/2) (by linarith)
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall, hint] with r hr hrs hir
  have hclose := weightedRadialMean_mem_Icc hr hir
    (lo := ρ 0-ε/2) (hi := ρ 0+ε/2) ?_
  · rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hclose.1], by linarith [hclose.2]⟩
  · intro s hs
    have hds : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hrs
    have hd := hρδ hds
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

/-- Convert the radial averaged contrast to the exact central ratio bound. -/
theorem central_ratio_lower {r mean density L D x v : ℝ}
    (hr : 0 < r) (hmean : 0 < mean)
    (hx : x = (8*Real.pi/3)*mean*r^2)
    (hv : v = (3/2)*(mean-density)/mean)
    (hcontrast : (L*D/5)*r^2 ≤ mean-density) :
    (9/(80*Real.pi))*(L*D/mean^2) ≤ v/x := by
  have hpos : 0 < 16*Real.pi*mean^2*r^2 := by positivity
  have hscale := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcontrast (show (0:ℝ) ≤ 9 by norm_num)) hpos.le
  convert hscale using 1
  · field_simp [Real.pi_ne_zero, ne_of_gt hr, ne_of_gt hmean]
    ring
  · rw [hx, hv]
    field_simp [Real.pi_ne_zero, ne_of_gt hr, ne_of_gt hmean]
    ring


end ATUF.PC25

end Portable_ATUF_PC25CentralMean

section Portable_ATUF_PC25MomentPrimitive

/-! Absolute-continuity bridge for the integrated nonnegative density
kernels. A single threshold in each kernel is handled by splitting the
interval before applying the nonnegative-derivative FTC. -/

open MeasureTheory Set Function
open scoped Interval ENNReal Topology

namespace ATUF.PC25

private theorem primitive_of_nonneg_derivative {f df : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 ≤ df t) :
    IntervalIntegrable df volume a b ∧ (∫ t in a..b, df t) = f b-f a := by
  have hint : IntervalIntegrable df volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos)
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint⟩

/-- A continuous scalar kernel can have one exceptional threshold. A
nonnegative derivative off the threshold is still integrable and gives
the exact increment. -/
theorem kernel_primitive_with_threshold {f df : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (df t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 ≤ df t) :
    IntervalIntegrable df volume a b ∧ (∫ t in a..b, df t) = f b-f a := by
  by_cases hc : c ∈ Ioo a b
  · have hac : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2.le
    have hcb : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1.le le_rfl
    have hac' (t : ℝ) (ht : t ∈ Ioo a c) : t ∈ Ioo a b :=
      ⟨ht.1, ht.2.trans hc.2⟩
    have hcb' (t : ℝ) (ht : t ∈ Ioo c b) : t ∈ Ioo a b :=
      ⟨hc.1.trans ht.1, ht.2⟩
    obtain ⟨hi₁, hf₁⟩ := primitive_of_nonneg_derivative hc.1.le (hcont.mono hac)
      (fun t ht => hderiv t (hac' t ht) ht.2.ne) (fun t ht => hpos t (hac' t ht))
    obtain ⟨hi₂, hf₂⟩ := primitive_of_nonneg_derivative hc.2.le (hcont.mono hcb)
      (fun t ht => hderiv t (hcb' t ht) ht.1.ne') (fun t ht => hpos t (hcb' t ht))
    refine ⟨hi₁.trans hi₂, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hf₁, hf₂]
    exact sub_add_sub_cancel' _ _ _
  · apply primitive_of_nonneg_derivative hab hcont _ hpos
    intro t ht
    exact hderiv t ht (fun he => hc (he ▸ ht))

/-- Tonelli gives a real interval primitive for the integrated nonnegative
kernels, assuming their upper endpoint moment is finite. -/
theorem kernel_tonelli_interval_primitive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {a b : ℝ} {K D : Ω → ℝ → ℝ≥0∞}
    (hab : a ≤ b) (hKa : Measurable (fun q => K q a))
    (hD : Measurable (uncurry D))
    (hinc : ∀ q, K q b = K q a + ∫⁻ t in Ioc a b, D q t)
    (hfinite : (∫⁻ q, K q b ∂μ) ≠ ⊤) :
    IntervalIntegrable (fun t => (∫⁻ q, D q t ∂μ).toReal) volume a b ∧
      (∫⁻ q, K q b ∂μ).toReal =
        (∫⁻ q, K q a ∂μ).toReal + ∫ t in a..b, (∫⁻ q, D q t ∂μ).toReal := by
  let ν := volume.restrict (Ioc a b)
  have hsum : (∫⁻ q, K q b ∂μ) =
      (∫⁻ q, K q a ∂μ) + ∫⁻ t, (∫⁻ q, D q t ∂μ) ∂ν := by
    calc
      (∫⁻ q, K q b ∂μ) = (∫⁻ q, K q a+(∫⁻ t, D q t ∂ν) ∂μ) :=
        lintegral_congr hinc
      _ = (∫⁻ q, K q a ∂μ)+(∫⁻ q, ∫⁻ t, D q t ∂ν ∂μ) :=
        lintegral_add_left hKa _
      _ = _ := by rw [lintegral_lintegral_swap hD.aemeasurable]
  have hboth := ENNReal.add_ne_top.mp (hsum ▸ hfinite)
  have hDm : Measurable (fun t => ∫⁻ q, D q t ∂μ) := hD.lintegral_prod_left
  have hint := integrable_toReal_of_lintegral_ne_top hDm.aemeasurable hboth.2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint, ?_⟩
  rw [hsum, ENNReal.toReal_add hboth.1 hboth.2, intervalIntegral.integral_of_le hab]
  exact congrArg ((∫⁻ q, K q a ∂μ).toReal + ·)
    (MeasureTheory.integral_toReal hDm.aemeasurable (ae_lt_top hDm hboth.2)).symm

/-- The unweighted energy density kernel, after the radial momentum change
of variables. The real square root is zero for a nonpositive argument. -/
noncomputable def densityMomentKernel (q y : ℝ) : ℝ :=
  Real.exp (4*y)*q^2*Real.sqrt (q^2-Real.exp (-2*y))

/-- The density kernel velocity with an arbitrary zero value at the
single threshold. -/
noncomputable def densityMomentKernelDeriv (q y : ℝ) : ℝ :=
  if 0 < q^2-Real.exp (-2*y) then
    3*densityMomentKernel q y + Real.exp (4*y)*q^4/Real.sqrt (q^2-Real.exp (-2*y))
  else 0

theorem densityMomentKernel_hasDerivAt {q y : ℝ} (hy : q^2-Real.exp (-2*y) ≠ 0) :
    HasDerivAt (densityMomentKernel q) (densityMomentKernelDeriv q y) y := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [densityMomentKernelDeriv, ite_eq_right (not_lt_of_ge hneg.le)]
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    have ht : ContinuousAt (fun u => q^2-Real.exp (-2*u)) y := by fun_prop
    filter_upwards [ht.eventually_lt_const hneg] with u hu
    unfold densityMomentKernel
    rw [Real.sqrt_eq_zero_of_nonpos hu.le, mul_zero]
  · rw [densityMomentKernelDeriv, ite_eq_left hpos]
    have hnlin : HasDerivAt (fun u : ℝ => -2*u) (-2) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-2)
    have he : HasDerivAt (fun u => Real.exp (-2*u)) (Real.exp (-2*y)*(-2)) y :=
      (Real.hasDerivAt_exp (-2*y)).comp y hnlin
    have hrad : HasDerivAt (fun u => q^2-Real.exp (-2*u)) (2*Real.exp (-2*y)) y := by
      convert HasDerivAt.sub (hasDerivAt_const y (q^2)) he using 1
      ring
    have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp y hrad
    have hplin : HasDerivAt (fun u : ℝ => 4*u) 4 y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul 4
    have he₄ : HasDerivAt (fun u => Real.exp (4*u)) (Real.exp (4*y)*4) y :=
      (Real.hasDerivAt_exp (4*y)).comp y hplin
    have h := HasDerivAt.mul (he₄.mul_const (q^2)) hsqrt
    convert h using 1
    · funext u
      simp only [densityMomentKernel, Pi.mul_apply, Function.comp_apply]
    · let s := Real.sqrt (q^2-Real.exp (-2*y))
      have hs : 0 < s := Real.sqrt_pos.2 hpos
      have hsq : s^2 = q^2-Real.exp (-2*y) := Real.sq_sqrt hpos.le
      have hrewrite : Real.exp (4*y)*q^4/s =
          Real.exp (4*y)*q^2*s + Real.exp (4*y)*q^2*Real.exp (-2*y)/s := by
        have hdecomp : q^4 = q^2*(s^2+Real.exp (-2*y)) := by rw [hsq]; ring
        rw [hdecomp]
        field_simp [ne_of_gt hs]
      change 3*(Real.exp (4*y)*q^2*s)+Real.exp (4*y)*q^4/s =
        (Real.exp (4*y)*4*q^2)*s +
          Real.exp (4*y)*q^2*(1/(2*s)*(2*Real.exp (-2*y)))
      rw [hrewrite]
      field_simp [ne_of_gt hs]
      ring

theorem densityMomentKernel_interval_primitive (q : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (densityMomentKernelDeriv q) volume a b ∧
      (∫ t in a..b, densityMomentKernelDeriv q t) =
        densityMomentKernel q b-densityMomentKernel q a := by
  apply kernel_primitive_with_threshold (c := -Real.log (q^2)/2) hab
  · exact (by unfold densityMomentKernel; fun_prop : Continuous (densityMomentKernel q)).continuousOn
  · intro t _ ht
    apply densityMomentKernel_hasDerivAt
    intro hz
    have heq : q^2 = Real.exp (-2*t) := sub_eq_zero.mp hz
    have hlog : Real.log (q^2) = -2*t := by rw [heq, Real.log_exp]
    apply ht
    rw [hlog]
    ring
  · intro t _
    unfold densityMomentKernelDeriv
    split_ifs
    · unfold densityMomentKernel
      positivity
    · exact le_rfl

/-- The integrated density moment is an interval primitive with the
integrated derivative kernel. A measurable phase-space weight can be
included in the measure `μ`. -/
theorem density_moment_tonelli_primitive {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b) (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    IntervalIntegrable (fun t =>
      (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q t) ∂μ).toReal) volume a b ∧
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ).toReal =
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q a) ∂μ).toReal +
        ∫ t in a..b, (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q t) ∂μ).toReal := by
  apply kernel_tonelli_interval_primitive hab _ _ _ hfinite
  · unfold densityMomentKernel
    fun_prop
  · change Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (densityMomentKernelDeriv z.1 z.2))
    apply Measurable.ennreal_ofReal
    unfold densityMomentKernelDeriv densityMomentKernel
    apply Measurable.ite
    · exact measurableSet_lt measurable_const (by fun_prop)
    · fun_prop
    · exact measurable_const
  · intro q
    have hik := densityMomentKernel_interval_primitive q hab
    have hnon (t : ℝ) : 0 ≤ densityMomentKernelDeriv q t := by
      unfold densityMomentKernelDeriv
      split_ifs
      · unfold densityMomentKernel
        positivity
      · exact le_rfl
    have hsum : densityMomentKernel q b =
        densityMomentKernel q a + ∫ t in a..b, densityMomentKernelDeriv q t := by
      linarith only [hik.2]
    have ha : 0 ≤ densityMomentKernel q a := by unfold densityMomentKernel; positivity
    have hi : 0 ≤ ∫ t in a..b, densityMomentKernelDeriv q t :=
      intervalIntegral.integral_nonneg hab (fun t _ => hnon t)
    rw [hsum, ENNReal.ofReal_add ha hi, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hik.1.1
        (Filter.Eventually.of_forall hnon)]


end ATUF.PC25

end Portable_ATUF_PC25MomentPrimitive

section Portable_ATUF_PC25MomentDerivative

/-! Almost-everywhere differentiation of the density moment's real
interval primitive, by the one-dimensional Lebesgue differentiation theorem. -/

open Set MeasureTheory Filter IsUnifLocDoublingMeasure
open scoped Interval Topology ENNReal

namespace ATUF.PC25

/-- An interval-integrable primitive has its specified derivative almost
everywhere in the interior. -/
theorem ae_hasDerivAt_of_interval_primitive {f df : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable df volume a b)
    (hprimitive : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, df s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt f (df t) t := by
  let d : ℝ → ℝ := (Ioc a b).indicator df
  have hd : Integrable d volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 hint.1
  have hdiff (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) :
      ∫ s in x..y, df s = f y-f x := by
    have hax : IntervalIntegrable df volume a x := by
      apply hint.mono_set
      simpa only [uIcc_of_le hx.1.le, uIcc_of_le hab] using Icc_subset_Icc le_rfl hx.2.le
    have hxy' : IntervalIntegrable df volume x y := by
      apply hint.mono_set
      simpa only [uIcc_of_le hxy, uIcc_of_le hab] using Icc_subset_Icc hx.1.le hy.2.le
    rw [hprimitive x (Ioo_subset_Icc_self hx), hprimitive y (Ioo_subset_Icc_self hy),
      ← intervalIntegral.integral_add_adjacent_intervals hax hxy']
    ring
  have havg (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
      (⨍ s in Icc x y, d s) = (f y-f x)/(y-x) := by
    have hset : Icc x y ⊆ Ioc a b :=
      fun _ h => ⟨hx.1.trans_le h.1, h.2.trans hy.2.le⟩
    have hdeq : (∫ s in Icc x y, d s) = ∫ s in Icc x y, df s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      exact indicator_of_mem (hset hs) df
    rw [setAverage_eq, hdeq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hxy.le, hdiff x y hx hy hxy.le]
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    simp [div_eq_mul_inv, mul_comm]
  have hV := (vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hd.locallyIntegrable
  filter_upwards [hV.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with x hxV hx
  have hxIoc : x ∈ Ioc a b := ⟨hx.1, hx.2.le⟩
  have hdx : d x = df x := indicator_of_mem hxIoc df
  rw [hdx] at hxV
  have hneighL : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a b :=
    (isOpen_Ioo.mem_nhds hx : Ioo a b ∈ 𝓝 x) |> nhdsWithin_le_nhds
  have hneighR : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo a b :=
    (isOpen_Ioo.mem_nhds hx : Ioo a b ∈ 𝓝 x) |> nhdsWithin_le_nhds
  have hright : Tendsto (fun y => (f y-f x)/(y-x)) (𝓝[>] x) (𝓝 (df x)) := by
    apply Tendsto.congr' _ (hxV.comp (Real.tendsto_Icc_vitaliFamily_right x))
    filter_upwards [self_mem_nhdsWithin, hneighR] with y hxy hy
    exact havg x y hx hy hxy
  have hleft : Tendsto (fun y => (f y-f x)/(y-x)) (𝓝[<] x) (𝓝 (df x)) := by
    apply Tendsto.congr' _ (hxV.comp (Real.tendsto_Icc_vitaliFamily_left x))
    filter_upwards [self_mem_nhdsWithin, hneighL] with y hyx hy
    rw [Function.comp_apply, havg y x hy hx hyx]
    rw [← neg_sub (f y) (f x), ← neg_sub y x, neg_div_neg_eq]
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  exact ⟨hleft, hright⟩

theorem densityMomentKernel_monotone (q : ℝ) : Monotone (densityMomentKernel q) := by
  intro x y hxy
  have he₄ : Real.exp (4*x) ≤ Real.exp (4*y) := Real.exp_le_exp.mpr (by linarith)
  have he₂ : Real.exp (-2*y) ≤ Real.exp (-2*x) := Real.exp_le_exp.mpr (by linarith)
  unfold densityMomentKernel
  exact mul_le_mul (mul_le_mul_of_nonneg_right he₄ (sq_nonneg q))
    (Real.sqrt_le_sqrt (sub_le_sub_left he₂ _)) (Real.sqrt_nonneg _) (by positivity)

/-- The integrated velocity kernel is the actual derivative of the
density moment at almost every potential value in the interval. -/
theorem density_moment_ae_hasDerivAt {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      HasDerivAt (fun t => (∫⁻ q, ENNReal.ofReal (densityMomentKernel q t) ∂μ).toReal)
        (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ).toReal y := by
  apply ae_hasDerivAt_of_interval_primitive hab
    (density_moment_tonelli_primitive hab hfinite).1
  intro t ht
  have hle : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q t) ∂μ) ≤
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) := by
    apply lintegral_mono
    exact fun q => ENNReal.ofReal_le_ofReal (densityMomentKernel_monotone q ht.2)
  exact (density_moment_tonelli_primitive ht.1 (ne_top_of_le_ne_top hfinite hle)).2

/-- The inverse-square-root density moment above the energy threshold. -/
noncomputable def densityMomentKernelCorrection (q y : ℝ) : ℝ :=
  if 0 < q^2-Real.exp (-2*y) then Real.exp (4*y)*q^4/Real.sqrt (q^2-Real.exp (-2*y)) else 0

private theorem densityMomentKernel_correction_nonneg (q y : ℝ) :
    0 ≤ densityMomentKernelCorrection q y := by
  unfold densityMomentKernelCorrection
  split_ifs
  · positivity
  · exact le_rfl

theorem densityMomentKernel_derivative_split (q y : ℝ) :
    densityMomentKernelDeriv q y =
      3*densityMomentKernel q y+densityMomentKernelCorrection q y := by
  by_cases hp : 0 < q^2-Real.exp (-2*y)
  · simp only [densityMomentKernelDeriv, densityMomentKernelCorrection, ite_eq_left hp]
  · rw [densityMomentKernelDeriv, densityMomentKernelCorrection, ite_eq_right hp, ite_eq_right hp,
      densityMomentKernel, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)]
    ring

/-- Tonelli and the finite upper endpoint give finite integral of the
velocity kernel at almost every potential, before applying `toReal`. -/
theorem density_moment_derivative_finite_ae {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ) ≠ ⊤ := by
  have hDm : Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (densityMomentKernelDeriv z.1 z.2)) := by
    apply Measurable.ennreal_ofReal
    unfold densityMomentKernelDeriv densityMomentKernel
    apply Measurable.ite
    · exact measurableSet_lt measurable_const (by fun_prop)
    · fun_prop
    · exact measurable_const
  have houter : Measurable (fun y => ∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ) :=
    hDm.lintegral_prod_left'
  have hker_bound (q : ℝ) :
      (∫⁻ y in Ioc a b, ENNReal.ofReal (densityMomentKernelDeriv q y)) ≤
        ENNReal.ofReal (densityMomentKernel q b) := by
    have hker := densityMomentKernel_interval_primitive q hab
    have hnonneg (y : ℝ) : 0 ≤ densityMomentKernelDeriv q y := by
      unfold densityMomentKernelDeriv
      split_ifs
      · unfold densityMomentKernel
        positivity
      · exact le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hker.1.1 (ae_of_all _ hnonneg),
      ← intervalIntegral.integral_of_le hab, hker.2]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by unfold densityMomentKernel; positivity))
  have hswap :
      (∫⁻ q, (∫⁻ y in Ioc a b, ENNReal.ofReal (densityMomentKernelDeriv q y)) ∂μ) =
      ∫⁻ y in Ioc a b, (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ) :=
    lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioc a b)) hDm.aemeasurable
  have htotal : (∫⁻ y in Ioc a b, (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ)) ≠ ⊤ := by
    rw [← hswap]
    exact ne_top_of_le_ne_top hfinite (lintegral_mono hker_bound)
  exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
    ((ae_lt_top houter htotal).mono fun _ h => h.ne)

/-- Almost everywhere the derivative minus three times the density equals
the integral of the inverse-square-root correction row. -/
theorem density_moment_ae_derivative_correction {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      deriv (fun t => (∫⁻ q, ENNReal.ofReal (densityMomentKernel q t) ∂μ).toReal) y -
        3*(∫⁻ q, ENNReal.ofReal (densityMomentKernel q y) ∂μ).toReal =
        (∫⁻ q, ENNReal.ofReal (densityMomentKernelCorrection q y) ∂μ).toReal := by
  filter_upwards [density_moment_ae_hasDerivAt hab hfinite,
    density_moment_derivative_finite_ae hab hfinite] with y hDeriv hFin
  have hK : Measurable (fun q => ENNReal.ofReal (densityMomentKernel q y)) := by
    unfold densityMomentKernel
    fun_prop
  have hpoint (q : ℝ) : ENNReal.ofReal (densityMomentKernelDeriv q y) =
      (3:ℝ≥0∞)*ENNReal.ofReal (densityMomentKernel q y) +
        ENNReal.ofReal (densityMomentKernelCorrection q y) := by
    rw [densityMomentKernel_derivative_split,
      ENNReal.ofReal_add (by unfold densityMomentKernel; positivity) (densityMomentKernel_correction_nonneg q y),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have heq :
      (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q y) ∂μ) =
      (3:ℝ≥0∞)*(∫⁻ q, ENNReal.ofReal (densityMomentKernel q y) ∂μ) +
        (∫⁻ q, ENNReal.ofReal (densityMomentKernelCorrection q y) ∂μ) := by
    simp_rw [hpoint]
    have hScaled : Measurable (fun q : ℝ =>
        (3 : ℝ≥0∞) * ENNReal.ofReal (densityMomentKernel q y)) := measurable_const.mul hK
    rw [lintegral_add_left hScaled (fun q => ENNReal.ofReal (densityMomentKernelCorrection q y)),
      lintegral_const_mul (3 : ℝ≥0∞) hK]
  have hs := ENNReal.add_ne_top.mp (heq ▸ hFin)
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hs.1 hs.2, ENNReal.toReal_mul] at hr
  norm_num at hr
  rw [hDeriv.deriv]
  linarith only [hr]


end ATUF.PC25

end Portable_ATUF_PC25MomentDerivative

section Portable_ATUF_PC25PhysicalMoments

/-! Exact pressure kernel and weighted energy measure for the static
isotropic density and pressure comparison. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ATUF.PC25

/-- Three times the pressure kernel in the normalized energy variable. -/
noncomputable def pressureMomentKernel (q y : ℝ) : ℝ :=
  Real.exp (4*y)*(q^2-Real.exp (-2*y))*Real.sqrt (q^2-Real.exp (-2*y))

theorem pressureMomentKernel_nonneg (q y : ℝ) : 0 ≤ pressureMomentKernel q y := by
  unfold pressureMomentKernel
  by_cases h : 0 ≤ q^2-Real.exp (-2*y)
  · positivity
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge h)), mul_zero]

theorem pressureMomentKernel_le_density (q y : ℝ) :
    pressureMomentKernel q y ≤ densityMomentKernel q y := by
  unfold pressureMomentKernel densityMomentKernel
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (Real.exp_nonneg _)

theorem densityMomentKernel_zero_of_pressure_zero {q y : ℝ}
    (h : pressureMomentKernel q y = 0) : densityMomentKernel q y = 0 := by
  by_cases hp : 0 < q^2-Real.exp (-2*y)
  · have hpos : 0 < pressureMomentKernel q y := by
      unfold pressureMomentKernel
      exact mul_pos (mul_pos (Real.exp_pos _) hp) (Real.sqrt_pos.2 hp)
    exact False.elim (hpos.ne' h)
  · unfold densityMomentKernel
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp), mul_zero]

/-- The ratio entering the weighted Cauchy–Schwarz inequality is exactly
the correction kernel from the density derivative. -/
theorem densityMomentKernel_sq_div_pressure (q y : ℝ) :
    (densityMomentKernel q y)^2 / pressureMomentKernel q y =
      densityMomentKernelCorrection q y := by
  by_cases hp : 0 < q^2-Real.exp (-2*y)
  · let s := Real.sqrt (q^2-Real.exp (-2*y))
    have hs : 0 < s := Real.sqrt_pos.2 hp
    have heq : s^2 = q^2-Real.exp (-2*y) := Real.sq_sqrt hp.le
    unfold densityMomentKernel pressureMomentKernel densityMomentKernelCorrection
    rw [ite_eq_left hp]
    change (Real.exp (4*y)*q^2*s)^2/(Real.exp (4*y)*(q^2-Real.exp (-2*y))*s) =
      Real.exp (4*y)*q^4/s
    rw [← heq]
    field_simp [ne_of_gt hs, Real.exp_ne_zero]
  · unfold densityMomentKernel pressureMomentKernel densityMomentKernelCorrection
    rw [ite_eq_right hp, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)]
    simp

private theorem density_kernel_nonneg (q y : ℝ) : 0 ≤ densityMomentKernel q y := by
  unfold densityMomentKernel
  positivity

private theorem correction_kernel_nonneg (q y : ℝ) : 0 ≤ densityMomentKernelCorrection q y := by
  unfold densityMomentKernelCorrection
  split_ifs
  · positivity
  · exact le_rfl

private theorem measurable_density_kernel (y : ℝ) : Measurable (fun q => densityMomentKernel q y) := by
  unfold densityMomentKernel
  fun_prop

private theorem measurable_pressure_kernel (y : ℝ) : Measurable (fun q => pressureMomentKernel q y) := by
  unfold pressureMomentKernel
  fun_prop

private theorem measurable_correction_kernel (y : ℝ) :
    Measurable (fun q => densityMomentKernelCorrection q y) := by
  unfold densityMomentKernelCorrection
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (by fun_prop)
  · fun_prop
  · exact measurable_const

private theorem integrable_from_nonneg_lintegral {μ : Measure ℝ} {f : ℝ → ℝ}
    (hm : Measurable f) (h₀ : ∀ q, 0 ≤ f q)
    (hfinite : (∫⁻ q, ENNReal.ofReal (f q) ∂μ) ≠ ⊤) : Integrable f μ :=
  (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hfinite).congr
    (ae_of_all _ fun q => ENNReal.toReal_ofReal (h₀ q))

/-- The density moment for a nonnegative measure on energy. -/
noncomputable def isotropicKernelDensity (μ : Measure ℝ) (y : ℝ) : ℝ :=
  (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y) ∂μ).toReal

/-- The isotropic pressure moment for the same measure on energy. -/
noncomputable def isotropicKernelPressure (μ : Measure ℝ) (y : ℝ) : ℝ :=
  (∫ q, pressureMomentKernel q y ∂μ)/3

/-- The pressure-positive density derivative bound follows directly from
finite endpoint density and the actual pressure kernel. -/
theorem isotropic_kernel_ae_density_derivative_lower {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      HasDerivAt (isotropicKernelDensity μ) (deriv (isotropicKernelDensity μ) y) y ∧
        (0 < isotropicKernelPressure μ y →
          3*isotropicKernelDensity μ y +
            (isotropicKernelDensity μ y)^2/(3*isotropicKernelPressure μ y) ≤
              deriv (isotropicKernelDensity μ) y) := by
  filter_upwards [density_moment_ae_hasDerivAt hab hfinite,
    density_moment_derivative_finite_ae hab hfinite,
    density_moment_ae_derivative_correction hab hfinite] with y hD hFin hCorr
  refine ⟨hD.differentiableAt.hasDerivAt, ?_⟩
  intro hp
  let K := fun q => densityMomentKernel q y
  let P := fun q => pressureMomentKernel q y
  let C := fun q => densityMomentKernelCorrection q y
  have hsplit (q : ℝ) : densityMomentKernelDeriv q y = 3*K q+C q :=
    densityMomentKernel_derivative_split q y
  have hKle (q : ℝ) : K q ≤ densityMomentKernelDeriv q y := by
    have h₀ := density_kernel_nonneg q y
    have hc := correction_kernel_nonneg q y
    rw [hsplit]
    change 0 ≤ K q at h₀
    change 0 ≤ C q at hc
    linarith
  have hCle (q : ℝ) : C q ≤ densityMomentKernelDeriv q y := by
    rw [hsplit]
    have hk : 0 ≤ K q := density_kernel_nonneg q y
    linarith
  have hKfinite : (∫⁻ q, ENNReal.ofReal (K q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hFin (lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hKle q)))
  have hCfinite : (∫⁻ q, ENNReal.ofReal (C q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hFin (lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hCle q)))
  have hPfinite : (∫⁻ q, ENNReal.ofReal (P q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hKfinite (lintegral_mono
      (fun q => ENNReal.ofReal_le_ofReal (pressureMomentKernel_le_density q y)))
  have hKi := integrable_from_nonneg_lintegral (measurable_density_kernel y)
    (fun q => density_kernel_nonneg q y) hKfinite
  have hPi := integrable_from_nonneg_lintegral (measurable_pressure_kernel y)
    (fun q => pressureMomentKernel_nonneg q y) hPfinite
  have hCi := integrable_from_nonneg_lintegral (measurable_correction_kernel y)
    (fun q => correction_kernel_nonneg q y) hCfinite
  have hratio (q : ℝ) : K q ^ 2 / P q = C q := densityMomentKernel_sq_div_pressure q y
  have hInv : Integrable (fun q => K q^2/P q) μ :=
    hCi.congr (ae_of_all _ fun q => (hratio q).symm)
  have hRho : isotropicKernelDensity μ y = 1*(∫ q, K q ∂μ) := by
    rw [one_mul, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun q => density_kernel_nonneg q y) hKi.1]
    rfl
  have hPressure : 3*isotropicKernelPressure μ y = 1*(∫ q, P q ∂μ) := by
    unfold isotropicKernelPressure
    change 3*((∫ q, P q ∂μ)/3) = 1*(∫ q, P q ∂μ)
    ring
  have hY : deriv (isotropicKernelDensity μ) y-3*isotropicKernelDensity μ y =
      1*(∫ q, K q^2/P q ∂μ) := by
    rw [one_mul]
    simp_rw [hratio]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun q => correction_kernel_nonneg q y) hCi.1]
    exact hCorr
  exact density_derivative_of_integral_moments μ K P hKi hPi hInv
    (ae_of_all _ fun q => pressureMomentKernel_nonneg q y)
    (ae_of_all _ fun _ hq => densityMomentKernel_zero_of_pressure_zero hq)
    1 (isotropicKernelDensity μ y) (isotropicKernelPressure μ y)
    (deriv (isotropicKernelDensity μ) y) zero_lt_one hp hRho hPressure hY

/-- The physical energy weight on the normalized interval. The factor
(4pi) is absorbed here rather than in each moment kernel. -/
noncomputable def isotropicEnergyMeasure (Φ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun q => ENNReal.ofReal (4*Real.pi*Φ q))

instance isotropicEnergyMeasure_sfinite (Φ : ℝ → ℝ) : SFinite (isotropicEnergyMeasure Φ) := by
  unfold isotropicEnergyMeasure
  infer_instance

private theorem radicand_eq_cutoff (q y : ℝ) :
    q^2-Real.exp (-2*y) = cutoffMomentumSquared y q := by
  unfold cutoffMomentumSquared
  rw [show -2*y = (2:ℕ)*(-y) by push_cast; ring, Real.exp_nat_mul]

private theorem energy_kernel_integral (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (h₀ : ∀ q, 0 ≤ Φ q) (y : ℝ) (m : ℝ → ℝ) :
    (∫ q, Real.exp (4*y)*m q*Real.sqrt (cutoffMomentumSquared y q) ∂isotropicEnergyMeasure Φ) =
      (4*Real.pi*Real.exp (4*y)) *
        ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q * m q := by
  unfold isotropicEnergyMeasure
  have hμm : Measurable (fun q => ENNReal.ofReal (4*Real.pi*Φ q)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hμm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq (q : ℝ) :
      (ENNReal.ofReal (4*Real.pi*Φ q)).toReal •
        (Real.exp (4*y)*m q*Real.sqrt (cutoffMomentumSquared y q)) =
      (4*Real.pi*Real.exp (4*y))*(cutoffProfileKernel Φ y q*m q) := by
    rw [ENNReal.toReal_ofReal (by have := h₀ q; positivity), smul_eq_mul]
    unfold cutoffProfileKernel
    ring
  simp_rw [heq, integral_const_mul]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc ?_ ?_
  · exact Ioc_subset_Ioc_left (Real.exp_nonneg _)
  · intro q hq
    have hle : q ≤ Real.exp (-y) := le_of_not_gt (fun h => hq.2 ⟨h, hq.1.2⟩)
    have hrad : cutoffMomentumSquared y q ≤ 0 := by
      unfold cutoffMomentumSquared
      have hmul := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (Real.exp_nonneg (-y)) hq.1.1.le)
      nlinarith only [hmul]
    unfold cutoffProfileKernel
    rw [Real.sqrt_eq_zero_of_nonpos hrad, mul_zero, zero_mul]

/-- Exact density formula with the energy cutoff and physical weight. -/
theorem isotropic_energy_density_formula (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (h₀ : ∀ q, 0 ≤ Φ q) (y : ℝ) :
    isotropicKernelDensity (isotropicEnergyMeasure Φ) y =
      (4*Real.pi*Real.exp (4*y)) *
        ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*q^2 := by
  unfold isotropicKernelDensity
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => density_kernel_nonneg q y)
    (measurable_density_kernel y).aestronglyMeasurable]
  simp_rw [densityMomentKernel, radicand_eq_cutoff]
  exact energy_kernel_integral Φ hΦ h₀ y (fun q => q^2)

/-- Exact pressure formula with the energy cutoff and physical weight. -/
theorem isotropic_energy_pressure_formula (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (h₀ : ∀ q, 0 ≤ Φ q) (y : ℝ) :
    3*isotropicKernelPressure (isotropicEnergyMeasure Φ) y =
      (4*Real.pi*Real.exp (4*y)) *
        ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*cutoffMomentumSquared y q := by
  have hP : 3*isotropicKernelPressure (isotropicEnergyMeasure Φ) y =
      ∫ q, pressureMomentKernel q y ∂isotropicEnergyMeasure Φ := by
    unfold isotropicKernelPressure
    ring
  rw [hP]
  simp_rw [pressureMomentKernel, radicand_eq_cutoff]
  exact energy_kernel_integral Φ hΦ h₀ y (cutoffMomentumSquared y)

/-- The actual cutoff-integral density and pressure of a measurable
energy profile satisfy the derivative inequality almost everywhere
where pressure is positive. -/
theorem isotropic_profile_ae_density_derivative_lower (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (h₀ : ∀ q, 0 ≤ Φ q) {a b : ℝ} (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂isotropicEnergyMeasure Φ) ≠ ⊤) :
    let ρ := fun y => (4*Real.pi*Real.exp (4*y)) *
      ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*q^2
    let p := fun y => ((4*Real.pi*Real.exp (4*y)) *
      ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*cutoffMomentumSquared y q)/3
    ∀ᵐ y ∂volume.restrict (Ioo a b),
      HasDerivAt ρ (deriv ρ y) y ∧ (0 < p y → 3*ρ y+(ρ y)^2/(3*p y) ≤ deriv ρ y) := by
  let ρ := fun y => (4*Real.pi*Real.exp (4*y)) *
    ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*q^2
  let p := fun y => ((4*Real.pi*Real.exp (4*y)) *
    ∫ q in Ioc (Real.exp (-y)) 1, cutoffProfileKernel Φ y q*cutoffMomentumSquared y q)/3
  have hRho : isotropicKernelDensity (isotropicEnergyMeasure Φ) = ρ :=
    funext (isotropic_energy_density_formula Φ hΦ h₀)
  have hP : isotropicKernelPressure (isotropicEnergyMeasure Φ) = p := by
    funext y
    have h := isotropic_energy_pressure_formula Φ hΦ h₀ y
    dsimp only [p]
    linarith only [h]
  change ∀ᵐ y ∂volume.restrict (Ioo a b),
    HasDerivAt ρ (deriv ρ y) y ∧ (0 < p y → 3*ρ y+(ρ y)^2/(3*p y) ≤ deriv ρ y)
  rw [← hRho, ← hP]
  exact isotropic_kernel_ae_density_derivative_lower hab hfinite


end ATUF.PC25

end Portable_ATUF_PC25PhysicalMoments

section Portable_ATUF_PC25RadialNull

/-! Null-set transport through a radially nondegenerate potential coordinate. -/

namespace ATUF.PC25

open Set MeasureTheory
open scoped NNReal ENNReal Interval

/-- A map with a Lipschitz inverse on its image pulls back null sets to null sets
inside the set on which the inverse bound holds. -/
theorem volume_preimage_inter_eq_zero_of_inverse_bound
    (f : ℝ → ℝ) (s z : Set ℝ) (K : ℝ≥0)
    (hbound : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (K:ℝ) * dist (f x) (f y))
    (hz : volume z = 0) :
    volume (s ∩ f ⁻¹' z) = 0 := by
  have hi : InjOn f s := by
    intro x hx y hy he
    have h := hbound x hx y hy
    rw [he, dist_self, mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  let g := Function.invFunOn f s
  have hinv : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have hLip : LipschitzOnWith K g (f '' s ∩ z) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨⟨x, hx, rfl⟩, _⟩ _ ⟨⟨y, hy, rfl⟩, _⟩
    rw [hinv hx, hinv hy]
    exact hbound x hx y hy
  have hnull : volume (f '' s ∩ z) = 0 := measure_mono_null inter_subset_right hz
  have hmeasure := hLip.hausdorffMeasure_image_le (d := 1) (by norm_num)
  rw [hausdorffMeasure_real, hnull, mul_zero] at hmeasure
  apply measure_mono_null _ (le_antisymm hmeasure bot_le)
  rintro x ⟨hx, hfx⟩
  exact ⟨f x, ⟨⟨x, hx, rfl⟩, hfx⟩, hinv hx⟩

/-- Transfer an almost-everywhere fact along the potential when its local
inverse has a Lipschitz bound and the image stays in the audited interval. -/
theorem ae_comp_of_inverse_bound (f : ℝ → ℝ) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (K : ℝ≥0)
    (hbound : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (K:ℝ)*dist (f x) (f y))
    (himage : MapsTo f s t) {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume.restrict t, p y) :
    ∀ᵐ x ∂volume.restrict s, p (f x) := by
  have hpNull : volume ({y | ¬p y} ∩ t) = 0 := by
    rw [← Measure.restrict_apply' ht, ← ae_iff]
    exact hp
  have h0 := volume_preimage_inter_eq_zero_of_inverse_bound f s
    ({y | ¬p y} ∩ t) K hbound hpNull
  rw [ae_iff, Measure.restrict_apply' hs]
  apply measure_mono_null _ h0
  intro x hx
  exact ⟨hx.2, hx.1, himage hx.2⟩

theorem inverse_bound_of_negative_interval_primitive
    (f df : ℝ → ℝ) {a b κ : ℝ} (hκ : 0 < κ)
    (hPrimitive : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      IntervalIntegrable df volume u v ∧ f v = f u + ∫ t in u..v, df t)
    (hVelocity : ∀ᵐ t ∂volume.restrict (Icc a b), df t ≤ -κ) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      dist u v ≤ (1 / κ) * dist (f u) (f v) := by
  have hordered : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      dist u v ≤ (1 / κ) * dist (f u) (f v) := by
    intro u hu v hv huv
    obtain ⟨hint, hincrement⟩ := hPrimitive u hu v hv huv
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hlocal : df ≤ᵐ[volume.restrict (Icc u v)] (fun _ => -κ) :=
      hVelocity.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hle := intervalIntegral.integral_mono_ae_restrict huv hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ => -κ) volume u v) hlocal
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hdecrease : (v-u)*κ ≤ f u-f v := by linarith
    have hnonneg : 0 ≤ f u-f v :=
      (mul_nonneg (sub_nonneg.mpr huv) hκ.le).trans hdecrease
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), abs_of_nonneg hnonneg, neg_sub]
    calc
      v-u = ((v-u)*κ)/κ := by rw [mul_div_cancel_right₀ _ hκ.ne']
      _ ≤ (f u-f v)/κ := div_le_div_of_nonneg_right hdecrease hκ.le
      _ = (1/κ)*(f u-f v) := by ring
  intro u hu v hv
  rcases le_total u v with h | h
  · exact hordered u hu v hv h
  · rw [dist_comm u v, dist_comm (f u) (f v)]
    exact hordered v hv u hu h

/-- A uniformly negative potential velocity transfers an almost-everywhere
potential-variable statement to the corresponding compact radial interval. -/
theorem ae_radial_of_negative_interval_primitive
    (f df : ℝ → ℝ) {a b κ : ℝ} (hκ : 0 < κ)
    (hPrimitive : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      IntervalIntegrable df volume u v ∧ f v = f u + ∫ t in u..v, df t)
    (hVelocity : ∀ᵐ t ∂volume.restrict (Icc a b), df t ≤ -κ)
    {s : Set ℝ} (hs : MeasurableSet s) (hImage : MapsTo f (Icc a b) s)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume.restrict s, p y) :
    ∀ᵐ r ∂volume.restrict (Icc a b), p (f r) := by
  refine ae_comp_of_inverse_bound f measurableSet_Icc hs (Real.toNNReal (1/κ)) ?_ hImage hp
  rw [Real.coe_toNNReal (1/κ) (by positivity)]
  exact inverse_bound_of_negative_interval_primitive f df hκ hPrimitive hVelocity

/-- On a compact positive-radius matter interval, mass bounded below gives a
uniformly nonzero inverse bound for the potential velocity. -/
theorem radial_negative_velocity_upper {r b m m₀ p : ℝ}
    (hr : 0 < r) (hrb : r ≤ b) (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hp : 0 ≤ p)
    (hchart : 0 < 1-2*m/r) :
    -(m/r^2+4*Real.pi*r*p)/(1-2*m/r) ≤ -(m₀/b^2) := by
  have hb : 0 < b := hr.trans_le hrb
  have hR : 0 < r^2 := by positivity
  have hsq : r^2 ≤ b^2 := by nlinarith only [hr, hrb, mul_nonneg (sub_nonneg.mpr hrb) (add_pos hr hb).le]
  have hmass : m₀/b^2 ≤ m/r^2 :=
    (div_le_div_of_nonneg_left hm₀.le hR hsq).trans (div_le_div_of_nonneg_right hm hR.le)
  have hNum : m₀/b^2 ≤ m/r^2+4*Real.pi*r*p :=
    hmass.trans (le_add_of_nonneg_right (by positivity))
  have hmPos : 0 < m := hm₀.trans_le hm
  have hden : 1-2*m/r ≤ 1 := sub_le_self _ (by positivity)
  have htop : m₀/b^2 ≤ (m/r^2+4*Real.pi*r*p)/(1-2*m/r) := by
    apply (le_div_iff₀ hchart).2
    exact (mul_le_of_le_one_right (by positivity) hden).trans hNum
  rw [neg_div]
  exact neg_le_neg htop


end ATUF.PC25

end Portable_ATUF_PC25RadialNull

section Portable_ATUF_PC25CenterVelocity

/-! Center entry from the integrated density and lapse velocities.
Absolute continuity of the physical profiles supplies the two interval
primitives. -/

open Set MeasureTheory Filter
open scoped Interval Topology

namespace ATUF.PC25

private theorem interval_integral_radial_linear (s r k : ℝ) :
    (∫ t in s..r, k*t) = (k/2)*(r^2-s^2) := by
  have hderiv (t : ℝ) : HasDerivAt (fun u => u^2/2) t t := by
    convert (hasDerivAt_pow 2 t).div_const (2:ℝ) using 1
    norm_num
  have hi : IntervalIntegrable (fun t : ℝ => t) volume s r :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hi]
  ring

/-- Integrate the local lapse loss and then the density loss to get the
quadratic lower contrast used in the average. -/
theorem center_density_contrast_from_primitives {ρ y dρ dy : ℝ → ℝ}
    {s r L D : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hY : y s-y r = ∫ u in s..r, dy u)
    (hyInt : IntervalIntegrable dy volume s r)
    (hyLower : ∀ᵐ u ∂volume.restrict (Ioo s r), D*u ≤ dy u)
    (hRho : y r ≤ y s →
      ρ s-ρ r = ∫ u in y r..y s, dρ u)
    (hρInt : y r ≤ y s → IntervalIntegrable dρ volume (y r) (y s))
    (hρLower : y r ≤ y s → ∀ᵐ u ∂volume.restrict (Ioo (y r) (y s)), L ≤ dρ u) :
    (L*D/2)*(r^2-s^2) ≤ ρ s-ρ r := by
  have hYLower : (D/2)*(r^2-s^2) ≤ y s-y r := by
    rw [hY, ← interval_integral_radial_linear s r D]
    have hi : IntervalIntegrable (fun u : ℝ => D*u) volume s r :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    apply intervalIntegral.integral_mono_ae_restrict hsr hi hyInt
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    exact hyLower
  have hdist : 0 ≤ r^2-s^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hsr) (add_nonneg (hs.trans hsr) hs)
    nlinarith only [hh]
  have hry : y r ≤ y s :=
    sub_nonneg.mp ((mul_nonneg (div_nonneg hD (by norm_num)) hdist).trans hYLower)
  have hRD : L*(y s-y r) ≤ ρ s-ρ r := by
    rw [hRho hry, show L*(y s-y r) = (∫ u in y r..y s, L) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] ]
    apply intervalIntegral.integral_mono_ae_restrict hry intervalIntegrable_const (hρInt hry)
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    exact hρLower hry
  calc
    (L*D/2)*(r^2-s^2) = L*((D/2)*(r^2-s^2)) := by ring
    _ ≤ L*(y s-y r) := mul_le_mul_of_nonneg_left hYLower hL
    _ ≤ ρ s-ρ r := hRD

/-- The physical center coefficient is at least the exact universal
coefficient needed for entry into the comparison graph. -/
theorem physical_center_coefficient_lower {ρc pc : ℝ} (hρ : 0 < ρc) (hp : 0 < pc) :
    (3:ℝ)/10 * (2+Real.sqrt 3) ≤
      (9/(80*Real.pi))*((3*ρc+ρc^2/(3*pc))*(4*Real.pi*(ρc/3+pc))/ρc^2) := by
  have hβ : 0 < pc/ρc := div_pos hp hρ
  have hident :
      (9/(80*Real.pi))*((3*ρc+ρc^2/(3*pc))*(4*Real.pi*(ρc/3+pc))/ρc^2) =
      3/20*(1+3*(pc/ρc))*(3+(3*(pc/ρc))⁻¹) := by
    field_simp [Real.pi_ne_zero, ne_of_gt hρ, ne_of_gt hp]
    ring
  rw [hident]
  exact center_amgm_coefficient hβ

/-- The quantified center lower ratio on the log-radius half-line.
The lapse and density velocities are supplied by the indicated local
absolutely continuous primitives, with every strict lower central
coefficient eventually valid. -/
theorem log_center_ratio_from_velocity_primitives
    {ρ y dρ dy x v : ℝ → ℝ} {pc : ℝ}
    (hρ : ContinuousAt ρ 0) (hρ₀ : 0 < ρ 0) (hp : 0 < pc)
    (hmeanInt : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hX : ∀ᶠ t in atBot,
      x t = (8*Real.pi/3)*weightedRadialMean ρ (Real.exp t)*(Real.exp t)^2)
    (hV : ∀ᶠ t in atBot,
      v t = (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
        weightedRadialMean ρ (Real.exp t))
    (hLapse : ∀ D' : ℝ, 0 < D' → D' < 4*Real.pi*(ρ 0/3+pc) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
        (y s-y r = ∫ u in s..r, dy u) ∧ IntervalIntegrable dy volume s r ∧
          (∀ᵐ u ∂volume.restrict (Ioo s r), D'*u ≤ dy u))
    (hDensity : ∀ L' : ℝ, 0 < L' → L' < 3*ρ 0+(ρ 0)^2/(3*pc) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
        (ρ s-ρ r = ∫ u in y r..y s, dρ u) ∧
          IntervalIntegrable dρ volume (y r) (y s) ∧
          (∀ᵐ u ∂volume.restrict (Ioo (y r) (y s)), L' ≤ dρ u)) :
    ∀ d < (3:ℝ)/10 * (2+Real.sqrt 3), ∀ᶠ t in atBot, d*x t ≤ v t := by
  intro d hd
  let L := 3*ρ 0+(ρ 0)^2/(3*pc)
  let D := 4*Real.pi*(ρ 0/3+pc)
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : d < (9/(80*Real.pi))*(L*D/(ρ 0)^2) :=
    hd.trans_le (physical_center_coefficient_lower hρ₀ hp)
  have hslackC : Continuous (fun ε : ℝ => (9/(80*Real.pi))*((L-ε)*(D-ε)/(ρ 0)^2)) := by
    fun_prop
  have hslack : Tendsto (fun ε : ℝ => (9/(80*Real.pi))*((L-ε)*(D-ε)/(ρ 0)^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((9/(80*Real.pi))*(L*D/(ρ 0)^2))) := by
    simpa only [sub_zero] using hslackC.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hevent : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      0 < ε ∧ ε < L ∧ ε < D ∧ d < (9/(80*Real.pi))*((L-ε)*(D-ε)/(ρ 0)^2) := by
    have hεL : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < L :=
      (eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds
    have hεD : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < D :=
      (eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hεL, hεD, hslack.eventually_const_lt hc]
      with ε hε h₁ h₂ h₃
    exact ⟨hε, h₁, h₂, h₃⟩
  obtain ⟨ε, hε, hεL, hεD, hεc⟩ := hevent.exists
  let L' := L-ε
  let D' := D-ε
  have hL' : 0 < L' := sub_pos.mpr hεL
  have hD' : 0 < D' := sub_pos.mpr hεD
  have hL'Lt : L' < L := sub_lt_self L hε
  have hD'Lt : D' < D := sub_lt_self D hε
  have hM := weightedRadialMean_tendsto_center hρ hmeanInt
  have hMpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < weightedRadialMean ρ r :=
    hM.eventually_const_lt hρ₀
  have hratio : Tendsto (fun r => (9/(80*Real.pi))*(L'*D'/(weightedRadialMean ρ r)^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((9/(80*Real.pi))*(L'*D'/(ρ 0)^2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div (hM.pow 2) (pow_ne_zero 2 hρ₀.ne'))
  have hRpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hcentral : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 0 < weightedRadialMean ρ r ∧
      d < (9/(80*Real.pi))*(L'*D'/(weightedRadialMean ρ r)^2) ∧
      (L'*D'/5)*r^2 ≤ weightedRadialMean ρ r-ρ r := by
    filter_upwards [hRpos, hMpos, hratio.eventually_const_lt hεc, hmeanInt,
      hLapse D' hD' hD'Lt, hDensity L' hL' hL'Lt] with r hr hm hcoef hir hyR hρR
    refine ⟨hr, hm, hcoef, ?_⟩
    have hcontrast (s : ℝ) (hs : s ∈ Icc 0 r) :
        (L'*D'/2)*(r^2-s^2) ≤ ρ s-ρ r := by
      obtain ⟨hyEq, hyInt, hyLo⟩ := hyR s hs
      exact center_density_contrast_from_primitives hs.1 hs.2 hL'.le hD'.le
        hyEq hyInt hyLo
        (fun h => (hρR s hs h).1) (fun h => (hρR s hs h).2.1) (fun h => (hρR s hs h).2.2)
    have hAvg := weightedRadialMean_sub_lower (k := L'*D'/2) hr hir hcontrast
    linarith only [hAvg]
  filter_upwards [Real.tendsto_exp_atBot_nhdsGT.eventually hcentral, hX, hV]
    with t ht hxt hvt
  obtain ⟨htr, htm, htd, htc⟩ := ht
  have htx : 0 < x t := by rw [hxt]; positivity
  exact (le_div_iff₀ htx).1
    (htd.le.trans (central_ratio_lower htr htm hxt hvt htc))

/-- The physical lapse-loss coefficient tends to its center value, after
the mass is written in terms of the volume-weighted mean density. -/
theorem center_lapse_rate_tendsto {ρ p : ℝ → ℝ} {pc : ℝ}
    (hρ : ContinuousAt ρ 0)
    (hInt : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hp : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 pc)) :
    Tendsto (fun r => 4*Real.pi*(weightedRadialMean ρ r/3+p r)/
      (1-(8*Real.pi/3)*weightedRadialMean ρ r*r^2))
      (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi*(ρ 0/3+pc))) := by
  have hM := weightedRadialMean_tendsto_center hρ hInt
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun r => (8*Real.pi/3)*weightedRadialMean ρ r*r^2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds.mul hM).mul (hr.pow 2)
  have hDen : Tendsto (fun r => 1-(8*Real.pi/3)*weightedRadialMean ρ r*r^2)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hX
  have hNum : Tendsto (fun r => 4*Real.pi*(weightedRadialMean ρ r/3+p r))
      (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi*(ρ 0/3+pc))) :=
    tendsto_const_nhds.mul ((hM.div_const 3).add hp)
  have h := hNum.div hDen one_ne_zero
  change Tendsto (fun r => 4*Real.pi*(weightedRadialMean ρ r/3+p r)/
    (1-(8*Real.pi/3)*weightedRadialMean ρ r*r^2))
    (𝓝[>] (0:ℝ)) (𝓝 ((4*Real.pi*(ρ 0/3+pc))/1)) at h
  simpa only [div_one] using h

/-- The Cauchy–Schwarz density derivative lower coefficient is continuous
under convergence of the density and strictly positive pressure. -/
theorem center_density_rate_tendsto {ι : Type*} {l : Filter ι} {ρ p : ι → ℝ}
    {ρc pc : ℝ} (hρ : Tendsto ρ l (𝓝 ρc)) (hp : Tendsto p l (𝓝 pc)) (hpc : 0 < pc) :
    Tendsto (fun y => 3*ρ y+(ρ y)^2/(3*p y)) l (𝓝 (3*ρc+ρc^2/(3*pc))) := by
  exact (tendsto_const_nhds.mul hρ).add
    ((hρ.pow 2).div (tendsto_const_nhds.mul hp) (mul_ne_zero (by norm_num) hpc.ne'))

/-- A one-sided limit of the normalized lapse-loss rate gives all strict
local lower coefficients for the integrated lapse equation. -/
theorem lapse_local_lower_from_rate {y dy rate : ℝ → ℝ}
    {R D : ℝ} (hR : 0 < R) (hRate : Tendsto rate (𝓝[>] (0:ℝ)) (𝓝 D))
    (hAE : ∀ᵐ u ∂volume.restrict (Ioo 0 R), rate u*u ≤ dy u)
    (hPrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
      (y s-y r = ∫ u in s..r, dy u) ∧ IntervalIntegrable dy volume s r) :
    ∀ D' : ℝ, D' < D →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
        (y s-y r = ∫ u in s..r, dy u) ∧ IntervalIntegrable dy volume s r ∧
          (∀ᵐ u ∂volume.restrict (Ioo s r), D'*u ≤ dy u) := by
  intro D' hD'
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hRate.eventually_const_lt hD')
  have hsmallδ : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hsmallR : ∀ᶠ r in 𝓝[>] (0:ℝ), r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  filter_upwards [hPrimitive, hsmallδ, hsmallR] with r hpr hrδ hrR
  intro s hs
  obtain ⟨heq, hi⟩ := hpr s hs
  refine ⟨heq, hi, ?_⟩
  have hsub : Ioo s r ⊆ Ioo 0 R := Ioo_subset_Ioo hs.1 hrR.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAE,
    ae_restrict_mem measurableSet_Ioo] with u hu hmem
  have hu₀ := hs.1.trans_lt hmem.1
  have hbound : D' < rate u := hδsub ⟨hu₀, hmem.2.trans hrδ⟩
  exact (mul_le_mul_of_nonneg_right hbound.le hu₀.le).trans hu

/-- A left limit of the density-loss coefficient at the central potential
gives all strict local lower coefficients for the density primitive. -/
theorem density_local_lower_from_rate {ρ y dρ rate : ℝ → ℝ}
    {A L : ℝ} (hA : A < y 0)
    (hCenter : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hYtop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0)
    (hRate : Tendsto rate (𝓝[<] (y 0)) (𝓝 L))
    (hAE : ∀ᵐ u ∂volume.restrict (Ioo A (y 0)), rate u ≤ dρ u)
    (hPrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
      (ρ s-ρ r = ∫ u in y r..y s, dρ u) ∧ IntervalIntegrable dρ volume (y r) (y s)) :
    ∀ L' : ℝ, L' < L →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
        (ρ s-ρ r = ∫ u in y r..y s, dρ u) ∧
          IntervalIntegrable dρ volume (y r) (y s) ∧
          (∀ᵐ u ∂volume.restrict (Ioo (y r) (y s)), L' ≤ dρ u) := by
  intro L' hL'
  obtain ⟨B, hB, hBsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hRate.eventually_const_lt hL')
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hYtop
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hPrimitive, hCenter.eventually_const_lt hA, hCenter.eventually_const_lt hB,
    hsmall] with r hpr hrA hrB hrδ
  intro s hs hyr
  obtain ⟨heq, hi⟩ := hpr s hs hyr
  have hys : y s ≤ y 0 := by
    rcases hs.1.eq_or_lt with hzero | hpos
    · rw [← hzero]
    · exact hδsub ⟨hpos, hs.2.trans_lt hrδ⟩
  refine ⟨heq, hi, ?_⟩
  have hsub : Ioo (y r) (y s) ⊆ Ioo A (y 0) := Ioo_subset_Ioo hrA.le hys
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAE,
    ae_restrict_mem measurableSet_Ioo] with u hu hmem
  have hbound : L' < rate u := hBsub ⟨hrB.trans hmem.1, hmem.2.trans_le hys⟩
  exact hbound.le.trans hu

/-- Assemble the center lower ratio directly from the physical normalized
lapse and density rate formulas, their central convergence, and the two
local absolute-continuity primitives. -/
theorem log_center_ratio_from_physical_rates
    {ρ p profileDensity profilePressure y dρ dy x v : ℝ → ℝ}
    {pc R A : ℝ} (hR : 0 < R) (hA : A < y 0)
    (hρ : ContinuousAt ρ 0) (hρ₀ : 0 < ρ 0) (hp : 0 < pc)
    (hMeanInt : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hP : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 pc))
    (hCenter : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hYtop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0)
    (hProfileRho : Tendsto profileDensity (𝓝[<] (y 0)) (𝓝 (ρ 0)))
    (hProfileP : Tendsto profilePressure (𝓝[<] (y 0)) (𝓝 pc))
    (hX : ∀ᶠ t in atBot,
      x t = (8*Real.pi/3)*weightedRadialMean ρ (Real.exp t)*(Real.exp t)^2)
    (hV : ∀ᶠ t in atBot,
      v t = (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
        weightedRadialMean ρ (Real.exp t))
    (hLapseAE : ∀ᵐ u ∂volume.restrict (Ioo 0 R),
      (4*Real.pi*(weightedRadialMean ρ u/3+p u)/
        (1-(8*Real.pi/3)*weightedRadialMean ρ u*u^2))*u ≤ dy u)
    (hDensityAE : ∀ᵐ u ∂volume.restrict (Ioo A (y 0)),
      3*profileDensity u+(profileDensity u)^2/(3*profilePressure u) ≤ dρ u)
    (hLapsePrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
      (y s-y r = ∫ u in s..r, dy u) ∧ IntervalIntegrable dy volume s r)
    (hDensityPrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
      (ρ s-ρ r = ∫ u in y r..y s, dρ u) ∧ IntervalIntegrable dρ volume (y r) (y s)) :
    ∀ d < (3:ℝ)/10 * (2+Real.sqrt 3), ∀ᶠ t in atBot, d*x t ≤ v t := by
  have hLapse := lapse_local_lower_from_rate hR (center_lapse_rate_tendsto hρ hMeanInt hP)
    hLapseAE hLapsePrimitive
  have hDensity := density_local_lower_from_rate hA hCenter hYtop
    (center_density_rate_tendsto hProfileRho hProfileP hp) hDensityAE hDensityPrimitive
  exact log_center_ratio_from_velocity_primitives hρ hρ₀ hp hMeanInt hX hV
    (fun D' _ hlt => hLapse D' hlt) (fun L' _ hlt => hDensity L' hlt)


end ATUF.PC25

end Portable_ATUF_PC25CenterVelocity

section Portable_ATUF_PC25PhysicalRadial

/-! The physical energy moment inequality survives both radial coordinate changes. -/

namespace ATUF.PC25

open Set MeasureTheory
open scoped ENNReal Interval NNReal

theorem exp_inverse_dist_on_interval {a b : ℝ} :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      dist u v ≤ Real.exp (-a) * dist (Real.exp u) (Real.exp v) := by
  have ordered : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      dist u v ≤ Real.exp (-a) * dist (Real.exp u) (Real.exp v) := by
    intro u hu v _ huv
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, show u+(v-u) = v by ring] at ht
    have hstep : Real.exp u * (v-u) ≤ Real.exp v - Real.exp u := by linarith
    have hleft := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.1) (sub_nonneg.mpr huv)
    have hfund := mul_le_mul_of_nonneg_left (hleft.trans hstep) (Real.exp_pos (-a)).le
    rw [←mul_assoc, ←Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hfund
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv),
      abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)), neg_sub, neg_sub]
    exact hfund
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact ordered u hu v hv huv
  · rw [dist_comm u v, dist_comm (Real.exp u) (Real.exp v)]
    exact ordered v hv u hu hvu

theorem ae_exp_comp_on_interval {a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict (Icc (Real.exp a) (Real.exp b)), P r) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (Real.exp t) := by
  refine ae_comp_of_inverse_bound Real.exp measurableSet_Icc measurableSet_Icc
    (Real.toNNReal (Real.exp (-a))) ?_ ?_ hP
  · rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
    exact exp_inverse_dist_on_interval
  · intro t ht
    exact ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩

/-- The supplied radial Einstein equations have these two integrable right-hand sides. -/
noncomputable def isotropicMassVelocity (μ : Measure ℝ) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  scaledRadialMoment r (isotropicKernelDensity μ (y r))

noncomputable def isotropicPotentialVelocity (μ : Measure ℝ) (m y : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(m r/r^2+4*Real.pi*r*isotropicKernelPressure μ (y r))/(1-radialCompactness r (m r))

/-- The physical moment inequality, the mass and potential primitives and the radial
coordinate changes imply the logarithmic moment velocities a.e. on a matter interval.
For an energy profile use μ = isotropicEnergyMeasure Φ; its two moments are the
physical cutoff integrals by isotropic_energy_density_formula and
isotropic_energy_pressure_formula. -/
theorem isotropic_log_moment_velocities_ae {μ : Measure ℝ} [SFinite μ]
    {m y : ℝ → ℝ} {a b y₀ y₁ m₀ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁) (hm₀ : 0 < m₀)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁))
    (hmBounds : ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r)
    (hChart : ∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1)
    (hPressure : ∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r))
    (hmIntegrable : IntervalIntegrable (isotropicMassVelocity μ y) volume (Real.exp a) (Real.exp b))
    (hmPrimitive : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let B := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelPressure μ (y (Real.exp t)))
    ∀ᵐ t ∂volume.restrict (Icc a b),
      0 < x t ∧ x t < 1 ∧ 0 < B t ∧
      HasDerivAt x (2*A t-x t) t ∧
      HasDerivAt (fun s => y (Real.exp s)) (-(x t/2+B t)/(1-x t)) t ∧
      HasDerivAt A (deriv A t) t ∧
      deriv A t ≤ 2*A t-(3*A t+(A t)^2/(3*B t))*(x t/2+B t)/(1-x t) := by
  let l := Real.exp a
  let u := Real.exp b
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  let ρ := isotropicKernelDensity μ
  let p := isotropicKernelPressure μ
  let radialPot := isotropicPotentialVelocity μ m y
  let κ := m₀/u^2
  have hκ : 0 < κ := div_pos hm₀ (by dsimp [u]; positivity)
  have hneg : ∀ᵐ r ∂volume.restrict (Icc l u), radialPot r ≤ -κ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := u))] with r hr
    exact radial_negative_velocity_upper ((Real.exp_pos a).trans_le hr.1) hr.2 hm₀
      (hmBounds r hr) (hPressure r hr).le (sub_pos.mpr (hChart r hr))
  have hprofile := ae_radial_of_negative_interval_primitive y radialPot hκ hyPrimitive hneg
    measurableSet_Ioo hyImage (isotropic_kernel_ae_density_derivative_lower hy₀₁ hfinite)
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu
  have hPotInt := (hyPrimitive l hl u (right_mem_Icc.mpr hlu) hlu).1
  have hPotPrimitive (r : ℝ) (hr : r ∈ Icc l u) :=
    (hyPrimitive l hl r hr hr.1).2
  have hmDeriv := ae_hasDerivAt_of_interval_primitive hlu hmIntegrable hmPrimitive
  have hyDeriv := ae_hasDerivAt_of_interval_primitive hlu hPotInt hPotPrimitive
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] at hmDeriv hyDeriv
  unfold isotropicMassVelocity at hmDeriv
  have hθ := ae_exp_comp_on_interval hprofile
  have hmθ := ae_exp_comp_on_interval hmDeriv
  have hyθ := ae_exp_comp_on_interval hyDeriv
  filter_upwards [hθ, hmθ, hyθ, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hmt hyt hmem
  let r := Real.exp t
  have hr : r ∈ Icc l u := ⟨Real.exp_le_exp.mpr hmem.1, Real.exp_le_exp.mpr hmem.2⟩
  have hp := hPressure r hr
  have hx : 0 < radialCompactness r (m r) := by
    unfold radialCompactness
    exact div_pos (mul_pos (by norm_num) (hm₀.trans_le (hmBounds r hr))) (Real.exp_pos t)
  have hB : 0 < scaledRadialMoment r (p (y r)) := by unfold scaledRadialMoment; positivity
  have hy' : HasDerivAt y (-(m r/r^2+4*Real.pi*r*p (y r))/(1-radialCompactness r (m r))) r := hyt
  obtain ⟨dA, hdA, hdA_le⟩ := density_log_radius_velocity rfl hx.le (hChart r hr)
    hp hy' ht.1 (ht.2 hp)
  exact ⟨hx, hChart r hr, hB, mass_log_radius_velocity rfl hmt,
    potential_log_radius_velocity rfl hy', hdA.differentiableAt.hasDerivAt,
    by rwa [hdA.deriv]⟩

/-- Propagate the compactness bound using the physical log-radius velocities.
The only derivative input about the capped graph is its interval primitive;
a.e. differentiation follows from that primitive. -/
theorem isotropic_log_compactness_of_capped_primitive {μ : Measure ℝ} [SFinite μ]
    {m y dz : ℝ → ℝ} {a b y₀ y₁ m₀ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁) (hm₀ : 0 < m₀)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁))
    (hmBounds : ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r)
    (hChart : ∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1)
    (hPressure : ∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r))
    (hmIntegrable : IntervalIntegrable (isotropicMassVelocity μ y) volume (Real.exp a) (Real.exp b))
    (hmPrimitive : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    let z := fun t => x t-graph (min (v t) 1)
    x a ≤ graph (min (v a) 1) →
    (∀ t ∈ Icc a b, 0 ≤ v t) →
    IntervalIntegrable dz volume a b →
    (∀ t ∈ Icc a b, z t = z a + ∫ s in a..t, dz s) →
    ∀ t ∈ Icc a b, x t ≤ 498647/1000000 := by
  dsimp only
  intro hStart hv₀ hzIntegrable hzPrimitive
  have hzDeriv := ae_hasDerivAt_of_interval_primitive hab hzIntegrable hzPrimitive
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] at hzDeriv
  let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
  let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
  let B := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelPressure μ (y (Real.exp t)))
  let v := fun t => 3/2-A t/x t
  refine compactness_le_of_moment_primitive (x := x) (localDensity := A) (pressure := B)
    (v := v) (dx := fun t => 2*A t-x t) (dDensity := deriv A) rfl
    hStart hv₀ hzIntegrable hzPrimitive ?_
  have hMoment := isotropic_log_moment_velocities_ae hab hy₀₁ hm₀ hfinite hyImage
    hmBounds hChart hPressure hmIntegrable hmPrimitive hyPrimitive
  filter_upwards [hMoment, hzDeriv] with t ht hz
  obtain ⟨hx, hChart', hB, hxDeriv, _, hADeriv, hAbound⟩ := ht
  refine ⟨hxDeriv, hADeriv, hz, hx, hChart', rfl, fun hv => ⟨?_, hB, hAbound⟩⟩
  change 3/2-A t/x t < 1 at hv
  have hratio : 1/2 < A t/x t := by linarith
  exact (div_pos_iff_of_pos_right hx).mp (lt_trans (by norm_num) hratio)


end ATUF.PC25

end Portable_ATUF_PC25PhysicalRadial

section Portable_ATUF_PC25PrimitiveDomination

namespace ATUF.PC25

open Set MeasureTheory Filter
open scoped ENNReal Interval Topology

/-- A globally integrable bound on all increments gives an integrable
primitive. The two monotone functions are the bounding primitive plus or
minus the controlled function. Their Stieltjes measures sum to an explicit
absolutely continuous measure. -/
theorem interval_primitive_of_global_increment_dominance {f g : ℝ → ℝ}
    (hg : Integrable g volume) (hg₀ : 0 ≤ᵐ[volume] g) (hf : Continuous f)
    (hcontrol : ∀ u v : ℝ, u ≤ v → |f v-f u| ≤ ∫ s in u..v, g s) :
    ∃ d : ℝ → ℝ, Integrable d volume ∧ ∀ u v, u ≤ v →
      f v = f u + ∫ s in u..v, d s := by
  let G := fun v => ∫ s in (0:ℝ)..v, g s
  have hGc : Continuous G := hg.continuous_primitive 0
  have hG (u v : ℝ) : G v-G u = ∫ s in u..v, g s := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a := 0) (b := u)) (hg.intervalIntegrable (a := u) (b := v))
    unfold G
    linarith
  let Fp : StieltjesFunction ℝ :=
    ⟨fun t => G t+f t, fun u v huv => by
      have h := (neg_le_abs (f v-f u)).trans (hcontrol u v huv)
      rw [← hG] at h
      change G u+f u ≤ G v+f v
      linarith, fun _ => (hGc.add hf).continuousWithinAt⟩
  let Fn : StieltjesFunction ℝ :=
    ⟨fun t => G t-f t, fun u v huv => by
      have h := (le_abs_self (f v-f u)).trans (hcontrol u v huv)
      rw [← hG] at h
      change G u-f u ≤ G v-f v
      linarith, fun _ => (hGc.sub hf).continuousWithinAt⟩
  let H := fun t => 2*g t
  let M := (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (H t))
  have hH : Integrable H volume := hg.const_mul 2
  have hH₀ : 0 ≤ᵐ[volume] H := by
    filter_upwards [hg₀] with t ht
    exact mul_nonneg (by norm_num) ht
  have hM : (Fp + Fn).measure = M := by
    apply Measure.ext_of_Ioc
    intro u v huv
    rw [StieltjesFunction.measure_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hH.integrableOn (ae_restrict_of_ae hH₀),
      ← intervalIntegral.integral_of_le huv.le]
    congr 1
    change G v+f v+(G v-f v)-(G u+f u+(G u-f u)) = ∫ s in u..v, 2*g s
    rw [intervalIntegral.integral_const_mul, ← hG]
    ring
  have hMfinite : M univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hH hH₀]
    exact ENNReal.ofReal_lt_top
  have hsum : Fp.measure + Fn.measure = M := by
    rwa [StieltjesFunction.measure_add] at hM
  have hMp : Fp.measure ≤ M := by rw [← hsum]; exact le_add_of_nonneg_right bot_le
  have hMn : Fn.measure ≤ M := by rw [← hsum]; exact le_add_of_nonneg_left bot_le
  have hMpAC : Fp.measure ≪ volume :=
    hMp.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hMnAC : Fn.measure ≪ volume :=
    hMn.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  let : IsFiniteMeasure Fp.measure :=
    ⟨((Measure.le_iff'.1 hMp) univ).trans_lt hMfinite⟩
  let : IsFiniteMeasure Fn.measure :=
    ⟨((Measure.le_iff'.1 hMn) univ).trans_lt hMfinite⟩
  let dp := fun t => (Fp.measure.rnDeriv volume t).toReal
  let dn := fun t => (Fn.measure.rnDeriv volume t).toReal
  have hdp : Integrable dp volume := by
    apply (integrableOn_univ.1)
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top Fp.measure univ)
  have hdn : Integrable dn volume := by
    apply (integrableOn_univ.1)
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top Fn.measure univ)
  refine ⟨fun t => (dp t-dn t)*(1/2), (hdp.sub hdn).mul_const _, ?_⟩
  intro u v huv
  have hp : (∫ s in u..v, dp s) = Fp v - Fp u := by
    rw [intervalIntegral.integral_of_le huv, Measure.setIntegral_toReal_rnDeriv hMpAC,
      measureReal_def, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Fp.mono huv))]
  have hn : (∫ s in u..v, dn s) = Fn v - Fn u := by
    rw [intervalIntegral.integral_of_le huv, Measure.setIntegral_toReal_rnDeriv hMnAC,
      measureReal_def, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Fn.mono huv))]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (hdp.intervalIntegrable (a := u) (b := v)) (hdn.intervalIntegrable (a := u) (b := v)), hp, hn]
  change f v = f u + ((G v+f v-(G u+f u))-(G v-f v-(G u-f u)))*(1/2)
  ring

/-- An integrable bound on all increments of a continuous function on
a compact interval supplies its interval primitive. -/
theorem interval_primitive_of_increment_dominance {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t) (hf : ContinuousOn f (Icc a b))
    (hcontrol : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |f v-f u| ≤ ∫ s in u..v, g s) :
    ∃ d : ℝ → ℝ, IntervalIntegrable d volume a b ∧
      ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, d s := by
  let clip := fun x => max a (min x b)
  have hClip : ∀ x, clip x ∈ Icc a b :=
    fun _ => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hClipId : ∀ x ∈ Icc a b, clip x = x := by
    intro x hx
    simp only [clip, min_eq_left hx.2, max_eq_right hx.1]
  have hClipMono : Monotone clip :=
    fun _ _ huv => max_le_max le_rfl (min_le_min huv le_rfl)
  have hClipCont : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  let F := fun t => f (clip t)
  let gCut := (Ioc a b).indicator g
  have hF : Continuous F := continuousOn_univ.mp
    (hf.comp hClipCont.continuousOn (fun t _ => hClip t))
  have hgCut : Integrable gCut volume := (integrable_indicator_iff measurableSet_Ioc).2 hg.1
  have hgCut₀ : 0 ≤ᵐ[volume] gCut := by
    apply ae_of_all
    intro t
    by_cases ht : t ∈ Ioc a b
    · change 0 ≤ (Ioc a b).indicator g t
      rw [indicator_of_mem ht]
      exact hg₀ t (Ioc_subset_Icc_self ht)
    · simp [gCut, ht]
  have hSets (u v : ℝ) : Ioc a b ∩ Ioc u v = Ioc (clip u) (clip v) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, clip, max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, hu, hv⟩
      exact ⟨⟨ha, Or.inl hu⟩, Or.inr ⟨hv, hb⟩⟩
    · rintro ⟨⟨ha, hu | hbx⟩, hxa | ⟨hv, hb⟩⟩
      · exact ((not_le_of_gt ha) hxa).elim
      · exact ⟨⟨ha, hb⟩, hu, hv⟩
      · exact ((not_le_of_gt ha) hxa).elim
      · exact ((not_le_of_gt hbx) hb).elim
  have hI (u v : ℝ) (huv : u ≤ v) :
      (∫ s in u..v, gCut s) = ∫ s in clip u..clip v, g s := by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le (hClipMono huv)]
    change (∫ s in Ioc u v, (Ioc a b).indicator g s) = ∫ s in Ioc (clip u) (clip v), g s
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hSets]
  have hFC (u v : ℝ) (huv : u ≤ v) : |F v - F u| ≤ ∫ s in u..v, gCut s := by
    rw [hI u v huv]
    exact hcontrol (clip u) (hClip u) (clip v) (hClip v) (hClipMono huv)
  obtain ⟨d, hd, hEq⟩ := interval_primitive_of_global_increment_dominance hgCut hgCut₀ hF hFC
  refine ⟨d, hd.intervalIntegrable, ?_⟩
  intro t ht
  simpa only [F, hClipId a (left_mem_Icc.mpr hab), hClipId t ht] using hEq a t ht.1


end ATUF.PC25

end Portable_ATUF_PC25PrimitiveDomination

section Portable_ATUF_PC25CappedPrimitive

namespace ATUF.PC25

open Set MeasureTheory
open scoped Interval NNReal

theorem graph_lipschitz_on_unit_interval :
    ∃ K : ℝ≥0, LipschitzOnWith K graph (Icc 0 1) := by
  have hC : Continuous graphSlope := by
    unfold graphSlope
    fun_prop
  obtain ⟨M, hM⟩ : BddAbove ((fun v => |graphSlope v|) '' Icc 0 1) :=
    (isCompact_Icc.image hC.abs).bddAbove
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |graphSlope t| ≤ M :=
    hM ⟨t, ht, rfl⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hbound 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨Real.toNNReal M, (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t _ => (graph_hasDerivAt t).hasDerivWithinAt) ?_⟩
  intro t ht
  exact_mod_cast (show ‖graphSlope t‖ ≤ (Real.toNNReal M : ℝ) by
    simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hM₀] using hbound t ht)

private theorem quotient_increment_bound {x y A B δ M : ℝ}
    (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) (hA : |A| ≤ M) :
    |B/y-A/x| ≤ |B-A|/δ + M/δ^2*|y-x| := by
  have hx₀ : 0 < x := hδ.trans_le hx
  have hy₀ : 0 < y := hδ.trans_le hy
  have hδsq : 0 < δ^2 := by positivity
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans hA
  have hxy : δ^2 ≤ x*y := by
    rw [pow_two]
    exact mul_le_mul hx hy hδ.le hx₀.le
  have hN : 0 ≤ |A| *|y-x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hfirst : |(B-A)/y| ≤ |B-A|/δ := by
    rw [abs_div, abs_of_pos hy₀]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hy
  have hsecond : |A*(x-y)/(x*y)| ≤ M/δ^2*|y-x| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hx₀ hy₀), abs_sub_comm x y]
    calc
      |A| *|y-x|/(x*y) ≤ |A| *|y-x|/δ^2 := div_le_div_of_nonneg_left hN hδsq hxy
      _ ≤ M*|y-x|/δ^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hδsq.le
      _ = M/δ^2*|y-x| := by ring
  rw [show B/y-A/x = (B-A)/y+A*(x-y)/(x*y) by
    field_simp [hx₀.ne', hy₀.ne']
    ring]
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

theorem interval_increment_le {f df : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable df volume a b)
    (hp : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, df s)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    |f v-f u| ≤ ∫ s in u..v, |df s| := by
  have ha_u : IntervalIntegrable df volume a u := by
    apply hi.mono_set
    simpa only [uIcc_of_le hu.1, uIcc_of_le hab] using Icc_subset_Icc le_rfl hu.2
  have hu_v : IntervalIntegrable df volume u v := by
    apply hi.mono_set
    simpa only [uIcc_of_le huv, uIcc_of_le hab] using Icc_subset_Icc hu.1 hv.2
  have hinc : f v-f u = ∫ s in u..v, df s := by
    rw [hp v hv, hp u hu, ← intervalIntegral.integral_add_adjacent_intervals ha_u hu_v]
    ring
  rw [hinc]
  exact intervalIntegral.abs_integral_le_integral_abs huv

/-- The capped excess acquires an actual interval primitive from the two
ordinary moment primitives, as long as the compactness stays away from zero. -/
theorem capped_excess_primitive_of_log_moment_primitives
    {x A dx dA : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hx₀ : ∀ t ∈ Icc a b, δ ≤ x t)
    (hv₀ : ∀ t ∈ Icc a b, 0 ≤ 3/2-A t/x t)
    (hxi : IntervalIntegrable dx volume a b) (hAi : IntervalIntegrable dA volume a b)
    (hxp : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, dx s)
    (hAp : ∀ t ∈ Icc a b, A t = A a + ∫ s in a..t, dA s) :
    let Z := fun t => x t-graph (min (3/2-A t/x t) 1)
    ∃ dz, IntervalIntegrable dz volume a b ∧
      ∀ t ∈ Icc a b, Z t = Z a + ∫ s in a..t, dz s := by
  have hxc : ContinuousOn x (Icc a b) := by
    rw [← uIcc_of_le hab]
    have h : ContinuousOn (fun t => x a + ∫ s in a..t, dx s) (uIcc a b) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hxi left_mem_uIcc)
    exact h.congr (fun t ht => hxp t (by rwa [uIcc_of_le hab] at ht))
  have hAc : ContinuousOn A (Icc a b) := by
    rw [← uIcc_of_le hab]
    have h : ContinuousOn (fun t => A a + ∫ s in a..t, dA s) (uIcc a b) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hAi left_mem_uIcc)
    exact h.congr (fun t ht => hAp t (by rwa [uIcc_of_le hab] at ht))
  obtain ⟨M, hM⟩ : BddAbove ((fun t => |A t|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hAc.abs).bddAbove
  have hMA (t : ℝ) (ht : t ∈ Icc a b) : |A t| ≤ M := hM ⟨t, ht, rfl⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  let v := fun t => 3/2-A t/x t
  let V := fun t => min (v t) 1
  let Z := fun t => x t-graph (V t)
  have hvc : ContinuousOn v (Icc a b) :=
    continuousOn_const.sub (hAc.div hxc (fun t ht => (hδ.trans_le (hx₀ t ht)).ne'))
  have hGc : Continuous graph :=
    continuous_iff_continuousAt.mpr (fun t => (graph_hasDerivAt t).continuousAt)
  have hVc : ContinuousOn V (Icc a b) :=
    ((LipschitzWith.id (α := ℝ)).min_const 1).continuous.comp_continuousOn hvc
  have hZc : ContinuousOn Z (Icc a b) :=
    hxc.sub (hGc.comp_continuousOn hVc)
  obtain ⟨K, hK⟩ := graph_lipschitz_on_unit_interval
  have hV (t : ℝ) (ht : t ∈ Icc a b) : V t ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (hv₀ t ht) zero_le_one, min_le_right _ _⟩
  have hK₀ : 0 ≤ (K:ℝ) := NNReal.coe_nonneg _
  let C := 1+(K:ℝ)*M/δ^2
  let D := (K:ℝ)/δ
  have hC₀ : 0 ≤ C := by positivity
  have hD₀ : 0 ≤ D := by positivity
  let g := fun t => C*|dx t|+D*|dA t|
  have hgi : IntervalIntegrable g volume a b :=
    (hxi.abs.const_mul C).add (hAi.abs.const_mul D)
  have hg₀ (t : ℝ) (_ : t ∈ Icc a b) : 0 ≤ g t := by dsimp [g]; positivity
  apply interval_primitive_of_increment_dominance hab hgi hg₀ hZc
  intro u hu t ht hut
  have hu_t_x : IntervalIntegrable dx volume u t := by
    apply hxi.mono_set
    simpa only [uIcc_of_le hut, uIcc_of_le hab] using Icc_subset_Icc hu.1 ht.2
  have hu_t_A : IntervalIntegrable dA volume u t := by
    apply hAi.mono_set
    simpa only [uIcc_of_le hut, uIcc_of_le hab] using Icc_subset_Icc hu.1 ht.2
  have hvInc :
      |v t-v u| ≤ |A t-A u|/δ + M/δ^2*|x t-x u| := by
    dsimp [v]
    rw [show 3/2-A t/x t-(3/2-A u/x u) = -(A t/x t-A u/x u) by ring, abs_neg]
    exact quotient_increment_bound hδ (hx₀ u hu) (hx₀ t ht) (hMA u hu)
  have hVInc : |V t-V u| ≤ |v t-v u| := by
    have h := ((LipschitzWith.id (α := ℝ)).min_const 1).dist_le_mul (v t) (v u)
    simpa only [V, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using h
  have hGInc : |graph (V t)-graph (V u)| ≤ (K:ℝ)*|v t-v u| := by
    have h := hK.dist_le_mul (V t) (hV t ht) (V u) (hV u hu)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hVInc hK₀)
  have hZInc : |Z t-Z u| ≤ C*|x t-x u|+D*|A t-A u| := by
    calc
      |Z t-Z u| = |(x t-x u)-(graph (V t)-graph (V u))| := by unfold Z; congr 1; ring
      _ ≤ |x t-x u|+|graph (V t)-graph (V u)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (x t-x u) 0 (graph (V t)-graph (V u))
      _ ≤ |x t-x u|+(K:ℝ)*|v t-v u| := add_le_add (le_refl _) hGInc
      _ ≤ |x t-x u|+(K:ℝ)*(|A t-A u|/δ+M/δ^2*|x t-x u|) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hvInc hK₀)
      _ = C*|x t-x u|+D*|A t-A u| := by unfold C D; ring
  have hdx := interval_increment_le hab hxi hxp hu ht hut
  have hdA := interval_increment_le hab hAi hAp hu ht hut
  refine hZInc.trans ((add_le_add (mul_le_mul_of_nonneg_left hdx hC₀)
    (mul_le_mul_of_nonneg_left hdA hD₀)).trans_eq ?_)
  have hdxI := hu_t_x.abs
  have hdAI := hu_t_A.abs
  simp only [g, intervalIntegral.integral_add (hdxI.const_mul C) (hdAI.const_mul D),
    intervalIntegral.integral_const_mul]


end ATUF.PC25

end Portable_ATUF_PC25CappedPrimitive

section Portable_ATUF_PC25PhysicalPropagation

namespace ATUF.PC25

open Set MeasureTheory
open scoped Interval ENNReal

/-- The physical log-radius velocities and the ordinary compactness and
density primitives propagate the bound without a separate capped-excess
regularity or primitive assumption. -/
theorem isotropic_log_compactness_of_log_moment_primitives {μ : Measure ℝ} [SFinite μ]
    {m y dx dA : ℝ → ℝ} {a b y₀ y₁ m₀ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁) (hm₀ : 0 < m₀)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁))
    (hmBounds : ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r)
    (hChart : ∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1)
    (hPressure : ∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r))
    (hmIntegrable : IntervalIntegrable (isotropicMassVelocity μ y) volume (Real.exp a) (Real.exp b))
    (hmPrimitive : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    x a ≤ graph (min (v a) 1) →
    (∀ t ∈ Icc a b, 0 ≤ v t) →
    IntervalIntegrable dx volume a b →
    IntervalIntegrable dA volume a b →
    (∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, dx s) →
    (∀ t ∈ Icc a b, A t = A a + ∫ s in a..t, dA s) →
    ∀ t ∈ Icc a b, x t ≤ 498647/1000000 := by
  dsimp only
  intro hStart hv₀ hxi hAi hxp hAp
  let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
  let δ := 2*m₀/Real.exp b
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hx₀ : ∀ t ∈ Icc a b, δ ≤ x t := by
    intro t ht
    have htb := Real.exp_le_exp.mpr ht.2
    have hm := hmBounds (Real.exp t) ⟨Real.exp_le_exp.mpr ht.1, htb⟩
    dsimp [δ, x, radialCompactness]
    calc
      2*m₀/Real.exp b ≤ 2*m₀/Real.exp t :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos t) htb
      _ ≤ 2*m (Real.exp t)/Real.exp t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (Real.exp_pos t).le
  obtain ⟨dz, hzi, hzp⟩ :=
    capped_excess_primitive_of_log_moment_primitives hab hδ hx₀ hv₀ hxi hAi hxp hAp
  exact isotropic_log_compactness_of_capped_primitive hab hy₀₁ hm₀ hfinite hyImage
    hmBounds hChart hPressure hmIntegrable hmPrimitive hyPrimitive hStart hv₀ hzi hzp


end ATUF.PC25

end Portable_ATUF_PC25PhysicalPropagation

section Portable_ATUF_PC25PhysicalCenter

/-! Center and exterior connections for the physical compactness comparison. -/

open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace ATUF.PC25

/-- The regular-center mass primitive gives the two same normalizations
used by the center-ratio and physical interval comparisons. -/
theorem isotropic_log_center_normalizations {μ : Measure ℝ} {m y : ℝ → ℝ}
    (hρ : ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0)
    (hρ₀ : 0 < isotropicKernelDensity μ (y 0))
    (hint : ∀ᶠ r in 𝓝[>] (0:ℝ),
      IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r)
    (hMass : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2)) :
    let ρ := fun r => isotropicKernelDensity μ (y r)
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (ρ (Real.exp t))
    let v := fun t => 3/2-A t/x t
    (∀ᶠ t in atBot, x t = (8*Real.pi/3)*weightedRadialMean ρ (Real.exp t)*(Real.exp t)^2) ∧
    (∀ᶠ t in atBot, v t = (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
      weightedRadialMean ρ (Real.exp t)) ∧
    Tendsto v atBot (𝓝 0) ∧ (∀ᶠ t in atBot, 0 < x t) := by
  intro ρ x A v
  have hMean := weightedRadialMean_tendsto_center hρ hint
  have hM : Tendsto (fun t => weightedRadialMean ρ (Real.exp t)) atBot (𝓝 (ρ 0)) :=
    hMean.comp Real.tendsto_exp_atBot_nhdsGT
  have hρLim : Tendsto (fun t => ρ (Real.exp t)) atBot (𝓝 (ρ 0)) :=
    hρ.tendsto.comp Real.tendsto_exp_atBot
  have hMpos : ∀ᶠ t in atBot, 0 < weightedRadialMean ρ (Real.exp t) :=
    hM.eventually_const_lt hρ₀
  have hX : ∀ᶠ t in atBot,
      x t = (8*Real.pi/3)*weightedRadialMean ρ (Real.exp t)*(Real.exp t)^2 := by
    filter_upwards [Real.tendsto_exp_atBot_nhdsGT.eventually hMass] with t ht
    dsimp [x, ρ, radialCompactness, weightedRadialMean]
    rw [ht]
    field_simp [Real.exp_ne_zero]
    ring
  have hV : ∀ᶠ t in atBot, v t =
      (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
        weightedRadialMean ρ (Real.exp t) := by
    filter_upwards [hX, hMpos] with t ht hMt
    dsimp only [v, A]
    rw [ht]
    unfold scaledRadialMoment
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero, ne_of_gt hMt]
    ring
  have hVModel : Tendsto (fun t => (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
      weightedRadialMean ρ (Real.exp t)) atBot (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (3/2 : ℝ)).mul (hM.sub hρLim)).div hM hρ₀.ne'
    change Tendsto (fun t => (3/2)*(weightedRadialMean ρ (Real.exp t)-ρ (Real.exp t))/
      weightedRadialMean ρ (Real.exp t)) atBot (𝓝 ((3/2)*(ρ 0-ρ 0)/ρ 0)) at h
    simpa only [sub_self, mul_zero, zero_div] using h
  refine ⟨hX, hV, Tendsto.congr' (hV.mono fun _ h => h.symm) hVModel, ?_⟩
  filter_upwards [hX, hMpos] with t ht hMt
  rw [ht]
  positivity

/-- Apply the physical compactness comparison using any regular-center
data that supply its exact quantified lower ratio. The local primitives
are those of compactness and scaled density. -/
theorem isotropic_log_compactness_from_center {μ : Measure ℝ} [SFinite μ]
    {m y dx dA : ℝ → ℝ} {b : ℝ} :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    Tendsto v atBot (𝓝 0) → (∀ᶠ t in atBot, 0 < x t) →
    (∀ d < (3:ℝ)/10*(2+Real.sqrt 3), ∀ᶠ t in atBot, d*x t ≤ v t) →
    (∀ a ≤ b, ∃ y₀ y₁ m₀ : ℝ,
      y₀ ≤ y₁ ∧ 0 < m₀ ∧
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤ ∧
      MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r)) ∧
      IntervalIntegrable (isotropicMassVelocity μ y) volume (Real.exp a) (Real.exp b) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b),
        m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s) ∧
      (∀ u ∈ Icc (Real.exp a) (Real.exp b), ∀ w ∈ Icc (Real.exp a) (Real.exp b), u ≤ w →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
          y w = y u + ∫ s in u..w, isotropicPotentialVelocity μ m y s) ∧
      (∀ t ∈ Icc a b, 0 ≤ v t) ∧
      IntervalIntegrable dx volume a b ∧ IntervalIntegrable dA volume a b ∧
      (∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, dx s) ∧
      (∀ t ∈ Icc a b, A t = A a + ∫ s in a..t, dA s)) →
    x b ≤ 498647/1000000 := by
  intro x A v hv hx hLower hIntervals
  obtain ⟨d, hd⟩ := eventually_atBot.mp (eventually_below_capped_graph_at_center hv hx hLower)
  let a := min d b
  have hab : a ≤ b := min_le_right _ _
  obtain ⟨y₀, y₁, m₀, hy, hm₀, hfin, him, hm, hChart, hp, hmint, hmprim, hyprim,
    hv₀, hxi, hAi, hxp, hAp⟩ := hIntervals a hab
  exact isotropic_log_compactness_of_log_moment_primitives hab hy hm₀ hfin him hm hChart hp
    hmint hmprim hyprim (hd a (min_le_left _ _)).le hv₀ hxi hAi hxp hAp b ⟨hab, le_rfl⟩

/-- Continuity at a positive surface radius extends an interior upper
compactness bound to the surface itself. -/
theorem radial_compactness_le_at_surface {m : ℝ → ℝ} {R cap : ℝ}
    (hR : 0 < R) (hm : ContinuousAt m R)
    (hbound : ∀ᶠ r in 𝓝[<] R, radialCompactness r (m r) ≤ cap) :
    radialCompactness R (m R) ≤ cap := by
  have hCont : ContinuousAt (fun r => radialCompactness r (m r)) R := by
    unfold radialCompactness
    exact (continuousAt_const.mul hm).div continuousAt_id hR.ne'
  exact le_of_tendsto (hCont.tendsto.mono_left nhdsWithin_le_nhds) hbound

/-- The vacuum mass primitive preserves the surface mass and hence
propagates a surface compactness upper bound through the vacuum. -/
theorem isotropic_radial_compactness_vacuum_exterior {μ : Measure ℝ}
    {m y : ℝ → ℝ} {R r cap : ℝ} (hR : 0 < R) (hRr : R ≤ r) (hm₀ : 0 ≤ m R)
    (hbound : radialCompactness R (m R) ≤ cap)
    (hvacuum : ∀ s ∈ Icc R r, isotropicKernelDensity μ (y s) = 0)
    (hMass : m r = m R + ∫ s in R..r, isotropicMassVelocity μ y s) :
    radialCompactness r (m r) ≤ cap := by
  have hZero : (∫ s in R..r, isotropicMassVelocity μ y s) = 0 := by
    calc
      _ = ∫ s in R..r, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hz := hvacuum s (by simpa only [uIcc_of_le hRr] using hs)
        simp [isotropicMassVelocity, scaledRadialMoment, hz]
      _ = 0 := by simp
  rw [hZero, add_zero] at hMass
  rw [hMass]
  unfold radialCompactness at *
  exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hm₀) hR hRr).trans hbound


end ATUF.PC25

end Portable_ATUF_PC25PhysicalCenter

section Portable_ATUF_PC25LogMassPrimitive

/-! The ordinary radial mass primitive implies the exact log-radius
compactness primitive for a physical isotropic density. -/

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- The finite upper endpoint moment gives an interval primitive of the
exact energy density moment on the full closed potential interval. -/
theorem isotropic_profile_density_interval_primitive {μ : Measure ℝ} [SFinite μ]
    {a b : ℝ} (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    let D := fun t => (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q t) ∂μ).toReal
    IntervalIntegrable D volume a b ∧
      ∀ t ∈ Icc a b, isotropicKernelDensity μ t =
        isotropicKernelDensity μ a + ∫ u in a..t, D u := by
  refine ⟨(density_moment_tonelli_primitive hab hfinite).1, ?_⟩
  intro t ht
  have hle : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q t) ∂μ) ≤
      ∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ :=
    lintegral_mono fun q => ENNReal.ofReal_le_ofReal (densityMomentKernel_monotone q ht.2)
  exact (density_moment_tonelli_primitive ht.1 (ne_top_of_le_ne_top hfinite hle)).2

theorem continuousOn_from_interval_primitive {a b : ℝ} {f df : ℝ → ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable df volume a b)
    (hprim : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, df s) :
    ContinuousOn f (Icc a b) := by
  rw [← uIcc_of_le hab]
  have hc : ContinuousOn (fun t => f a + ∫ s in a..t, df s) (uIcc a b) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
  exact hc.congr fun t ht => hprim t (by rwa [uIcc_of_le hab] at ht)

theorem isotropic_kernel_density_continuousOn {μ : Measure ℝ} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ContinuousOn (isotropicKernelDensity μ) (Icc a b) := by
  obtain ⟨hi, hp⟩ := isotropic_profile_density_interval_primitive hab hfinite
  exact continuousOn_from_interval_primitive hab hi hp

theorem hasDerivAt_from_continuous_interval_primitive {a b : ℝ} {f df : ℝ → ℝ}
    (hdf : ContinuousOn df (Icc a b))
    (hprim : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, df s)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt f (df t) t := by
  have hint : IntervalIntegrable df volume a t :=
    (hdf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter df (𝓝 t) volume :=
    (hdf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hc : ContinuousAt df t :=
    hdf.continuousAt (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hF := (intervalIntegral.integral_hasDerivAt_right hint hm hc).const_add (f a)
  apply hF.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hprim s (Ioo_subset_Icc_self hs)

/-- No positivity, monotonicity, pressure or chart assumptions enter this
mass calculation. A continuous radial density and the original radial mass
primitive suffice for the exact logarithmic compactness primitive. -/
theorem log_compactness_primitive_of_radial_mass {a b : ℝ} {m ρ : ℝ → ℝ}
    (hab : a ≤ b) (hρ : ContinuousOn ρ (Icc (Real.exp a) (Real.exp b)))
    (hMass : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, scaledRadialMoment s (ρ s)) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let dx := fun t => 2*scaledRadialMoment (Real.exp t) (ρ (Real.exp t))-x t
    IntervalIntegrable dx volume a b ∧
      ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, dx s := by
  let l := Real.exp a
  let u := Real.exp b
  let dm := fun r => scaledRadialMoment r (ρ r)
  let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
  let dx := fun t => 2*dm (Real.exp t)-x t
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  have hdm : ContinuousOn dm (Icc l u) := by
    unfold dm scaledRadialMoment
    exact ((continuous_const.mul (continuous_id.pow 2)).continuousOn.mul hρ)
  have hmc : ContinuousOn m (Icc l u) :=
    continuousOn_from_interval_primitive hlu (hdm.intervalIntegrable_of_Icc hlu) hMass
  have hExp : MapsTo Real.exp (Icc a b) (Icc l u) :=
    fun _ ht => ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
  have hxc : ContinuousOn x (Icc a b) := by
    unfold x radialCompactness
    exact (continuousOn_const.mul (hmc.comp Real.continuous_exp.continuousOn hExp)).div
      Real.continuous_exp.continuousOn (fun t _ => Real.exp_ne_zero t)
  have hdxc : ContinuousOn dx (Icc a b) :=
    (continuousOn_const.mul (hdm.comp Real.continuous_exp.continuousOn hExp)).sub hxc
  have hdx : ∀ t ∈ Ioo a b, HasDerivAt x (dx t) t := by
    intro t ht
    have ht' : Real.exp t ∈ Ioo l u :=
      ⟨Real.exp_lt_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩
    exact mass_log_radius_velocity rfl (hasDerivAt_from_continuous_interval_primitive hdm hMass ht')
  refine ⟨hdxc.intervalIntegrable_of_Icc hab, ?_⟩
  intro t ht
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hso : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
  have hi : IntervalIntegrable dx volume a t := (hdxc.mono hs).intervalIntegrable_of_Icc ht.1
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hxc.mono hs) (fun s hs' => hdx s (hso hs')) hi
  change x t = x a + ∫ s in a..t, dx s
  linarith only [hEq]

/-- For the physical kernel density, continuity itself follows from the
potential primitive and the already audited finite density moment. -/
theorem isotropic_log_compactness_primitive {μ : Measure ℝ} [SFinite μ]
    {m y : ℝ → ℝ} {a b y₀ y₁ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Icc y₀ y₁))
    (hMass : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let dx := fun t => 2*isotropicMassVelocity μ y (Real.exp t)-x t
    IntervalIntegrable dx volume a b ∧
      ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, dx s := by
  let l := Real.exp a
  let u := Real.exp b
  let dy := isotropicPotentialVelocity μ m y
  let ρ := fun r => isotropicKernelDensity μ (y r)
  have hle : l ≤ u := Real.exp_le_exp.mpr hab
  have hleft : l ∈ Icc l u := left_mem_Icc.mpr hle
  have hi : IntervalIntegrable dy volume l u :=
    (hyPrimitive l hleft u (right_mem_Icc.mpr hle) hle).1
  have hp (r : ℝ) (hr : r ∈ Icc l u) : y r = y l + ∫ s in l..r, dy s :=
    (hyPrimitive l hleft r hr hr.1).2
  have hyc : ContinuousOn y (Icc l u) :=
    continuousOn_from_interval_primitive hle hi hp
  have hρ : ContinuousOn ρ (Icc l u) :=
    (isotropic_kernel_density_continuousOn (μ := μ) hy₀₁ hfinite).comp hyc hyImage
  have hm : ∀ r ∈ Icc l u, m r = m l + ∫ s in l..r, scaledRadialMoment s (ρ s) := hMass
  exact log_compactness_primitive_of_radial_mass (m := m) (ρ := ρ) hab hρ hm


end ATUF.PC25

end Portable_ATUF_PC25LogMassPrimitive

section Portable_ATUF_PC25LogDensityPrimitive

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- A strictly descending differentiable parameter transports an interval
primitive by one-dimensional substitution. Differentiability is required
only inside the parameter interval, and the outer derivative may be any
integrable function. -/
theorem interval_primitive_comp_of_negative_derivative
    {Y dY f df : ℝ → ℝ} {a b l u : ℝ}
    (hab : a ≤ b) (hYc : ContinuousOn Y (Icc a b))
    (hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hYneg : ∀ t ∈ Ioo a b, dY t < 0)
    (hYim : MapsTo Y (Icc a b) (Icc l u))
    (hi : IntervalIntegrable df volume l u)
    (hF : ∀ q ∈ Icc l u, f q = f l + ∫ s in l..q, df s) :
    let dcomp := fun t => dY t*df (Y t)
    IntervalIntegrable dcomp volume a b ∧
      ∀ t ∈ Icc a b, f (Y t) = f (Y a) + ∫ s in a..t, dcomp s := by
  let dcomp := fun t => dY t*df (Y t)
  have hAnti : StrictAntiOn Y (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hYc
    intro t ht
    rw [interior_Icc] at ht
    rw [(hY' t ht).deriv]
    exact hYneg t ht
  have hYa : Y a ∈ Icc l u := hYim (left_mem_Icc.mpr hab)
  have hEach (t : ℝ) (ht : t ∈ Icc a b) :
      IntervalIntegrable dcomp volume a t ∧
        f (Y t) = f (Y a) + ∫ s in a..t, dcomp s := by
    have hYt := hYim ht
    have hYta : Y t ≤ Y a := hAnti.antitoneOn (left_mem_Icc.mpr hab) ht ht.1
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hoSub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
    have hAnti' : StrictAntiOn Y (Icc a t) := hAnti.mono hsub
    have hImage : Y '' Ioo a t = Ioo (Y t) (Y a) :=
      hAnti'.image_Ioo_subset.antisymm (intermediate_value_Ioo' ht.1 (hYc.mono hsub))
    have hInj : InjOn Y (Ioo a t) := hAnti'.injOn.mono Ioo_subset_Icc_self
    have hDeriv (s : ℝ) (hs : s ∈ Ioo a t) :
        HasDerivWithinAt Y (dY s) (Ioo a t) s :=
      (hY' s (hoSub hs)).hasDerivWithinAt
    have hi1 : IntervalIntegrable df volume l (Y t) := by
      apply hi.mono_set
      rw [uIcc_of_le hYt.1, uIcc_of_le (hYt.1.trans hYt.2)]
      exact Icc_subset_Icc le_rfl hYt.2
    have hi2 : IntervalIntegrable df volume (Y t) (Y a) := by
      apply hi.mono_set
      rw [uIcc_of_le hYta, uIcc_of_le (hYt.1.trans hYt.2)]
      exact Icc_subset_Icc hYt.1 hYa.2
    have hAbsInt : IntegrableOn (fun s => |dY s| • df (Y s)) (Ioo a t) volume :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hDeriv hInj df).1
        (hImage.symm ▸ (intervalIntegrable_iff_integrableOn_Ioo_of_le hYta).1 hi2)
    have hSign :
        (fun s => |dY s| • df (Y s)) =ᵐ[volume.restrict (Ioo a t)] fun s => -dcomp s := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      rw [smul_eq_mul, abs_of_neg (hYneg s (hoSub hs))]
      simp only [dcomp, neg_mul]
    have hCompInt : IntervalIntegrable dcomp volume a t := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      have H := (hAbsInt.congr hSign).neg
      change Integrable (fun s => -(-dcomp s)) (volume.restrict (Ioo a t)) at H
      rw [show (fun s => -(-dcomp s)) = dcomp from funext (fun s => neg_neg _)] at H
      exact H
    have hCV := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj df
    rw [hImage, integral_congr_ae hSign, integral_neg,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      ← intervalIntegral.integral_of_le hYta, ← intervalIntegral.integral_of_le ht.1] at hCV
    have hfinc : f (Y a) = f (Y t) + ∫ s in Y t..Y a, df s := by
      rw [hF _ hYa, hF _ hYt, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      ring
    exact ⟨hCompInt, by linarith only [hCV, hfinc]⟩
  exact ⟨(hEach b (right_mem_Icc.mpr hab)).1, fun t ht => (hEach t ht).2⟩


end ATUF.PC25

end Portable_ATUF_PC25LogDensityPrimitive

section Portable_ATUF_PC25IntervalProduct

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped Interval Topology

/-- The product of two interval primitives is the interval primitive of
their usual product-rule coefficient. -/
theorem interval_primitive_mul {f g df dg : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfi : IntervalIntegrable df volume a b)
    (hgi : IntervalIntegrable dg volume a b)
    (hfp : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, df s)
    (hgp : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, dg s) :
    let d := fun t => df t*g t+f t*dg t
    IntervalIntegrable d volume a b ∧
      ∀ t ∈ Icc a b, f t*g t = f a*g a + ∫ s in a..t, d s := by
  let d := fun t => df t*g t+f t*dg t
  let H := fun t => f t*g t
  have hfc := continuousOn_from_interval_primitive hab hfi hfp
  have hgc := continuousOn_from_interval_primitive hab hgi hgp
  obtain ⟨M, hM⟩ : BddAbove ((fun t => |f t|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hfc.abs).bddAbove
  obtain ⟨N, hN⟩ : BddAbove ((fun t => |g t|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hgc.abs).bddAbove
  have hMf (t : ℝ) (ht : t ∈ Icc a b) : |f t| ≤ M := hM ⟨t, ht, rfl⟩
  have hNg (t : ℝ) (ht : t ∈ Icc a b) : |g t| ≤ N := hN ⟨t, ht, rfl⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hMf a (left_mem_Icc.mpr hab))
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hNg a (left_mem_Icc.mpr hab))
  let G := fun t => N*|df t| + M*|dg t|
  have hGi : IntervalIntegrable G volume a b := (hfi.abs.const_mul N).add (hgi.abs.const_mul M)
  have hG₀ : ∀ t ∈ Icc a b, 0 ≤ G t := by
    intro t _
    dsimp [G]
    positivity
  have hH : ∀ u ∈ Icc a b, ∀ t ∈ Icc a b, u ≤ t → |H t-H u| ≤ ∫ s in u..t, G s := by
    intro u hu t ht hut
    have hs : uIcc u t ⊆ uIcc a b := by
      simpa only [uIcc_of_le hut, uIcc_of_le hab] using Icc_subset_Icc hu.1 ht.2
    have hfut := (hfi.mono_set hs).abs.const_mul N
    have hgut := (hgi.mono_set hs).abs.const_mul M
    have hΔf := interval_increment_le hab hfi hfp hu ht hut
    have hΔg := interval_increment_le hab hgi hgp hu ht hut
    calc
      |H t-H u| = |(f t-f u)*g t+f u*(g t-g u)| := by unfold H; congr 1; ring
      _ ≤ |f t-f u| *|g t|+|f u| *|g t-g u| := by
        simpa only [abs_mul] using abs_add_le ((f t-f u)*g t) (f u*(g t-g u))
      _ ≤ (∫ s in u..t, |df s|)*N+M*(∫ s in u..t, |dg s|) :=
        add_le_add
          ((mul_le_mul_of_nonneg_right hΔf (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hNg t ht) ((abs_nonneg _).trans hΔf)))
          ((mul_le_mul_of_nonneg_left hΔg (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hMf u hu) ((abs_nonneg _).trans hΔg)))
      _ = ∫ s in u..t, G s := by
        rw [show G = fun t => N*|df t|+M*|dg t| from rfl,
          intervalIntegral.integral_add hfut hgut, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        ring
  obtain ⟨dH, hdHi, hHp⟩ := interval_primitive_of_increment_dominance hab hGi hG₀
    (hfc.mul hgc) hH
  have hdEq : dH =ᵐ[volume.restrict (Ioo a b)] d := by
    filter_upwards [ae_hasDerivAt_of_interval_primitive hab hfi hfp,
      ae_hasDerivAt_of_interval_primitive hab hgi hgp,
      ae_hasDerivAt_of_interval_primitive hab hdHi hHp] with t hf' hg' hH'
    exact hH'.unique (hf'.mul hg')
  have hdi : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hdHi).congr hdEq)
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at hdEq
  refine ⟨hdi, fun t ht => ?_⟩
  have hEq : dH =ᵐ[volume.restrict (uIoc a t)] d := by
    rw [uIoc_of_le ht.1]
    exact hdEq.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)))
  exact (hHp t ht).trans (congrArg (H a + ·) (intervalIntegral.integral_congr_ae_restrict hEq))


end ATUF.PC25

end Portable_ATUF_PC25IntervalProduct

section Portable_ATUF_PC25DensityFieldPrimitive

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- The pressure profile is continuous on a compact potential interval
with finite upper density moment. The density kernel at the upper endpoint
dominates all the pressure kernels on the interval. -/
theorem isotropic_kernel_pressure_continuousOn {μ : Measure ℝ} {a b : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ) ≠ ⊤) :
    ContinuousOn (isotropicKernelPressure μ) (Icc a b) := by
  have hM : Measurable (fun q => densityMomentKernel q b) := by
    unfold densityMomentKernel
    fun_prop
  have hK : Integrable (fun q => densityMomentKernel q b) μ :=
    (integrable_toReal_of_lintegral_ne_top hM.ennreal_ofReal.aemeasurable hfinite).congr
      (ae_of_all _ fun _ => ENNReal.toReal_ofReal (by unfold densityMomentKernel; positivity))
  have hP : ContinuousOn (fun y => ∫ q, pressureMomentKernel q y ∂μ) (Icc a b) := by
    apply continuousOn_of_dominated (bound := fun q => densityMomentKernel q b)
    · intro y _
      apply Measurable.aestronglyMeasurable
      unfold pressureMomentKernel
      fun_prop
    · intro y hy
      refine ae_of_all _ fun q => ?_
      rw [Real.norm_of_nonneg (pressureMomentKernel_nonneg q y)]
      exact (pressureMomentKernel_le_density q y).trans (densityMomentKernel_monotone q hy.2)
    · exact hK
    · refine ae_of_all _ fun q => Continuous.continuousOn ?_
      unfold pressureMomentKernel
      fun_prop
  exact hP.div_const 3

/-- The standard areal coordinate field primitives imply the exact
log-radius primitive for the ordinary density moment. -/
theorem isotropic_log_density_moment_primitive {μ : Measure ℝ} [SFinite μ]
    {m y : ℝ → ℝ} {a b y₀ y₁ m₀ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁) (hm₀ : 0 < m₀)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Icc y₀ y₁))
    (hmBounds : ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r)
    (hChart : ∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1)
    (hMass : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let Y := fun t => y (Real.exp t)
    let X := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let P := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelPressure μ (Y t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (Y t))
    let D := fun z => (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q z) ∂μ).toReal
    let dA := fun t => 2*A t -
      scaledRadialMoment (Real.exp t) (D (Y t))*(X t/2+P t)/(1-X t)
    IntervalIntegrable dA volume a b ∧
      ∀ t ∈ Icc a b, A t = A a + ∫ s in a..t, dA s := by
  let l := Real.exp a
  let u := Real.exp b
  let Y := fun t => y (Real.exp t)
  let X := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
  let P := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelPressure μ (Y t))
  let dY := fun t => -(X t/2+P t)/(1-X t)
  let dy := isotropicPotentialVelocity μ m y
  let ρ := isotropicKernelDensity μ
  let p := isotropicKernelPressure μ
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu
  have hyi : IntervalIntegrable dy volume l u :=
    (hyPrimitive l hl u (right_mem_Icc.mpr hlu) hlu).1
  have hyp (r : ℝ) (hr : r ∈ Icc l u) : y r = y l + ∫ s in l..r, dy s :=
    (hyPrimitive l hl r hr hr.1).2
  have hyc : ContinuousOn y (Icc l u) := continuousOn_from_interval_primitive hlu hyi hyp
  have hρc : ContinuousOn (fun r => ρ (y r)) (Icc l u) :=
    (isotropic_kernel_density_continuousOn (μ := μ) hy₀₁ hfinite).comp hyc hyImage
  have hpc : ContinuousOn (fun r => p (y r)) (Icc l u) :=
    (isotropic_kernel_pressure_continuousOn (μ := μ) hfinite).comp hyc hyImage
  have hdm : ContinuousOn (isotropicMassVelocity μ y) (Icc l u) := by
    unfold isotropicMassVelocity scaledRadialMoment
    exact (continuousOn_const.mul (continuous_id.pow 2).continuousOn).mul hρc
  have hmc : ContinuousOn m (Icc l u) :=
    continuousOn_from_interval_primitive hlu (hdm.intervalIntegrable_of_Icc hlu) hMass
  have hr₀ (r : ℝ) (hr : r ∈ Icc l u) : 0 < r := (Real.exp_pos a).trans_le hr.1
  have hdyc : ContinuousOn dy (Icc l u) := by
    have hnum : ContinuousOn (fun r => m r/r^2+4*Real.pi*r*p (y r)) (Icc l u) :=
      (hmc.div (continuous_id.pow 2).continuousOn
      (fun r hr => pow_ne_zero _ (hr₀ r hr).ne')).add
      ((continuousOn_const.mul continuous_id.continuousOn).mul hpc)
    have hrad : ContinuousOn (fun r => radialCompactness r (m r)) (Icc l u) :=
      (continuousOn_const.mul hmc).div continuous_id.continuousOn (fun r hr => (hr₀ r hr).ne')
    exact hnum.neg.div (continuousOn_const.sub hrad) (fun r hr => (sub_pos.mpr (hChart r hr)).ne')
  have hexp : MapsTo Real.exp (Icc a b) (Icc l u) := by
    intro t ht
    exact ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
  have hYc : ContinuousOn Y (Icc a b) := hyc.comp Real.continuous_exp.continuousOn hexp
  have hYim : MapsTo Y (Icc a b) (Icc y₀ y₁) := hyImage.comp hexp
  have hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t := by
    intro t ht
    have hr : Real.exp t ∈ Ioo l u :=
      ⟨Real.exp_lt_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩
    have hd := hasDerivAt_from_continuous_interval_primitive hdyc hyp hr
    exact potential_log_radius_velocity rfl hd
  have hYneg : ∀ t ∈ Ioo a b, dY t < 0 := by
    intro t ht
    have hr := hexp (Ioo_subset_Icc_self ht)
    have hm : 0 < m (Real.exp t) := hm₀.trans_le (hmBounds _ hr)
    have hX : 0 < X t := by dsimp [X, radialCompactness]; positivity
    have hP : 0 ≤ P t := by
      have hP₀ : 0 ≤ p (Y t) := by
        unfold p isotropicKernelPressure
        exact div_nonneg (integral_nonneg fun q => pressureMomentKernel_nonneg q (Y t)) (by norm_num)
      unfold P scaledRadialMoment
      change 0 ≤ 4*Real.pi*(Real.exp t)^2*p (Y t)
      positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos_of_pos_of_nonneg (by positivity) hP))
      (sub_pos.mpr (hChart _ hr))
  let D := fun z => (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q z) ∂μ).toReal
  obtain ⟨hDi, hDp⟩ := isotropic_profile_density_interval_primitive (μ := μ) hy₀₁ hfinite
  obtain ⟨hRhoI, hRhoP⟩ := interval_primitive_comp_of_negative_derivative
    (f := ρ) (df := D) hab hYc hY' hYneg hYim hDi hDp
  let W := fun t => 4*Real.pi*(Real.exp t)^2
  have hW : ∀ t : ℝ, HasDerivAt W (2*W t) t := by
    intro t
    have hf := ((Real.hasDerivAt_exp t).pow 2).const_mul (4*Real.pi)
    convert hf using 1
    unfold W
    ring
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW t).continuousAt
  have hWi : IntervalIntegrable (fun t => 2*W t) volume a b :=
    (continuous_const.mul hWc).intervalIntegrable a b
  have hWp (t : ℝ) (ht : t ∈ Icc a b) : W t = W a + ∫ s in a..t, 2*W s := by
    have hi : IntervalIntegrable (fun t => 2*W t) volume a t :=
      (continuous_const.mul hWc).intervalIntegrable a t
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hW s) hi
    linarith only [hEq]
  have hProd := interval_primitive_mul hab hWi hRhoI hWp hRhoP
  let A := fun t => scaledRadialMoment (Real.exp t) (ρ (Y t))
  have hEq (t : ℝ) :
      2*W t*ρ (Y t)+W t*(dY t*D (Y t)) =
        2*A t - scaledRadialMoment (Real.exp t) (D (Y t))*(X t/2+P t)/(1-X t) := by
    unfold A W dY scaledRadialMoment
    ring
  simp only [hEq, A, W, scaledRadialMoment] at hProd
  simpa only [ρ, Y, D, X, P, scaledRadialMoment] using hProd


end ATUF.PC25

end Portable_ATUF_PC25DensityFieldPrimitive

section Portable_ATUF_PC25PhysicalPrimitivePropagation

namespace ATUF.PC25

open Set MeasureTheory
open scoped ENNReal Interval

/-- The radial mass and potential primitives and the physical moment kernels
supply the log-radius compactness comparison on a compact matter interval. -/
theorem isotropic_log_compactness_of_physical_primitives {μ : Measure ℝ} [SFinite μ]
    {m y : ℝ → ℝ} {a b y₀ y₁ m₀ : ℝ} (hab : a ≤ b) (hy₀₁ : y₀ ≤ y₁) (hm₀ : 0 < m₀)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤)
    (hyImage : MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁))
    (hmBounds : ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r)
    (hChart : ∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1)
    (hPressure : ∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r))
    (hmPrimitive : ∀ r ∈ Icc (Real.exp a) (Real.exp b),
      m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s)
    (hyPrimitive : ∀ u ∈ Icc (Real.exp a) (Real.exp b),
      ∀ v ∈ Icc (Real.exp a) (Real.exp b), u ≤ v →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u v ∧
          y v = y u + ∫ s in u..v, isotropicPotentialVelocity μ m y s) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    x a ≤ graph (min (v a) 1) →
    (∀ t ∈ Icc a b, 0 ≤ v t) →
    ∀ t ∈ Icc a b, x t ≤ 498647/1000000 := by
  intro x A v hStart hv₀
  let l := Real.exp a
  let u := Real.exp b
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu
  have hyClosed : MapsTo y (Icc l u) (Icc y₀ y₁) := fun _ hr => Ioo_subset_Icc_self (hyImage hr)
  have hyInt := (hyPrimitive l hl u (right_mem_Icc.mpr hlu) hlu).1
  have hyAnchor (r : ℝ) (hr : r ∈ Icc l u) := (hyPrimitive l hl r hr hr.1).2
  have hyc : ContinuousOn y (Icc l u) :=
    continuousOn_from_interval_primitive hlu hyInt hyAnchor
  have hρc : ContinuousOn (fun r => isotropicKernelDensity μ (y r)) (Icc l u) :=
    (isotropic_kernel_density_continuousOn (μ := μ) hy₀₁ hfinite).comp hyc hyClosed
  have hmRateCont : ContinuousOn (isotropicMassVelocity μ y) (Icc l u) := by
    unfold isotropicMassVelocity scaledRadialMoment
    exact (continuousOn_const.mul (continuous_id.pow 2).continuousOn).mul hρc
  have hmInt := hmRateCont.intervalIntegrable_of_Icc hlu (μ := volume)
  obtain ⟨hxi, hxp⟩ := isotropic_log_compactness_primitive hab hy₀₁ hfinite
    hyClosed hmPrimitive hyPrimitive
  obtain ⟨hAi, hAp⟩ := isotropic_log_density_moment_primitive hab hy₀₁ hm₀ hfinite
    hyClosed hmBounds hChart hmPrimitive hyPrimitive
  exact isotropic_log_compactness_of_log_moment_primitives hab hy₀₁ hm₀ hfinite
    hyImage hmBounds hChart hPressure hmInt hmPrimitive hyPrimitive hStart hv₀ hxi hAi hxp hAp


end ATUF.PC25

end Portable_ATUF_PC25PhysicalPrimitivePropagation

section Portable_ATUF_PC25CenterRadialPropagation

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped Interval ENNReal Topology

/-- The regular-center mass identities and physical loss rates supply the
barrier entry automatically. The radial field primitives then supply
comparison on every compact log-radius interval. -/
theorem isotropic_log_compactness_from_center_and_radial_primitives
    {μ : Measure ℝ} [SFinite μ] {m y dρ dy : ℝ → ℝ} {b R yLower : ℝ} :
    let profileDensity := isotropicKernelDensity μ
    let profilePressure := isotropicKernelPressure μ
    let ρ := fun r => profileDensity (y r)
    let p := fun r => profilePressure (y r)
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (ρ (Real.exp t))
    let v := fun t => 3/2-A t/x t
    0 < R → yLower < y 0 → ContinuousAt ρ 0 → 0 < ρ 0 → 0 < p 0 →
    (∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable (fun s => ρ s*s^2) volume 0 r) →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) →
    Tendsto p (𝓝[>] (0:ℝ)) (𝓝 (p 0)) →
    Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)) →
    (∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0) →
    Tendsto profileDensity (𝓝[<] (y 0)) (𝓝 (ρ 0)) →
    Tendsto profilePressure (𝓝[<] (y 0)) (𝓝 (p 0)) →
    (∀ᵐ u ∂volume.restrict (Ioo 0 R),
      (4*Real.pi*(weightedRadialMean ρ u/3+p u)/
        (1-(8*Real.pi/3)*weightedRadialMean ρ u*u^2))*u ≤ dy u) →
    (∀ᵐ u ∂volume.restrict (Ioo yLower (y 0)),
      3*profileDensity u+(profileDensity u)^2/(3*profilePressure u) ≤ dρ u) →
    (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
      (y s-y r = ∫ u in s..r, dy u) ∧ IntervalIntegrable dy volume s r) →
    (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
      (ρ s-ρ r = ∫ u in y r..y s, dρ u) ∧ IntervalIntegrable dρ volume (y r) (y s)) →
    (∀ a ≤ b, ∃ y₀ y₁ m₀ : ℝ,
      y₀ ≤ y₁ ∧ 0 < m₀ ∧
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤ ∧
      MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r)) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b),
        m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s) ∧
      (∀ u ∈ Icc (Real.exp a) (Real.exp b), ∀ w ∈ Icc (Real.exp a) (Real.exp b), u ≤ w →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
          y w = y u + ∫ s in u..w, isotropicPotentialVelocity μ m y s) ∧
      (∀ t ∈ Icc a b, 0 ≤ v t)) →
    x b ≤ 498647/1000000 := by
  intro profileDensity profilePressure ρ p x A v hR hLower hρ hρ₀ hp₀ hMeanInt hMass
    hP hCenter hYtop hProfileRho hProfileP hLapseAE hDensityAE hLapsePrimitive hDensityPrimitive
    hIntervals
  obtain ⟨hX, hV, hv, hx⟩ := isotropic_log_center_normalizations hρ hρ₀ hMeanInt hMass
  have hRatio := log_center_ratio_from_physical_rates hR hLower hρ hρ₀ hp₀ hMeanInt hP
    hCenter hYtop hProfileRho hProfileP hX hV hLapseAE hDensityAE hLapsePrimitive hDensityPrimitive
  obtain ⟨d, hd⟩ := eventually_atBot.mp (eventually_below_capped_graph_at_center hv hx hRatio)
  let a := min d b
  have hab : a ≤ b := min_le_right _ _
  obtain ⟨y₀, y₁, m₀, hy, hm₀, hfin, him, hm, hChart, hp, hmprim, hyprim, hv₀⟩ :=
    hIntervals a hab
  exact isotropic_log_compactness_of_physical_primitives hab hy hm₀ hfin him hm hChart hp
    hmprim hyprim (hd a (min_le_left _ _)).le hv₀ b ⟨hab, le_rfl⟩


end ATUF.PC25

end Portable_ATUF_PC25CenterRadialPropagation

section Portable_ATUF_PC25CenterLapseOrder

open Set Filter MeasureTheory
open scoped Interval Topology

namespace ATUF.PC25

/-- At positive radius in the regular chart, nonnegative mass and the physical
pressure kernel imply nonpositive radial potential velocity. -/
theorem isotropicPotentialVelocity_nonpos {μ : Measure ℝ} {m y : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hm : 0 ≤ m r) (hx : radialCompactness r (m r) < 1) :
    isotropicPotentialVelocity μ m y r ≤ 0 := by
  have hp : 0 ≤ isotropicKernelPressure μ (y r) := by
    unfold isotropicKernelPressure
    exact div_nonneg (integral_nonneg fun q => pressureMomentKernel_nonneg q (y r)) (by norm_num)
  unfold isotropicPotentialVelocity
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hx.le)
  exact neg_nonpos.mpr (add_nonneg (div_nonneg hm (sq_nonneg r))
    (mul_nonneg (by positivity) hp))

/-- Integrating the radial potential equation over a positive interval gives
the order of its endpoint values whenever the mass is nonnegative in the regular chart. -/
theorem isotropic_potential_le_of_radial_primitive {μ : Measure ℝ} {m y : ℝ → ℝ} {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r)
    (hChart : ∀ t ∈ Icc s r, 0 ≤ m t ∧ radialCompactness t (m t) < 1)
    (hPrimitive : y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    y r ≤ y s := by
  have hInt : (∫ t in s..r, isotropicPotentialVelocity μ m y t) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hsr
    intro t ht
    obtain ⟨hm, hx⟩ := hChart t ht
    exact neg_nonneg.mpr (isotropicPotentialVelocity_nonpos (hs.trans_le ht.1) hm hx)
  linarith only [hPrimitive, hInt]

/-- The punctured potential primitives and the physical field sign force the
potential to approach its center value from below, using only the right limit. -/
theorem isotropic_potential_le_center_of_radial_primitives {μ : Measure ℝ} {m y : ℝ → ℝ}
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hChart : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      0 ≤ m s ∧ radialCompactness s (m s) < 1)
    (hPunctured : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0 := by
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hChart, hPunctured]
    with r hr hcr hpr
  apply ge_of_tendsto hy
  have hSmall : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < r :=
    (eventually_lt_nhds (show 0 < r from hr)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hSmall]
    with s hs hsr
  exact isotropic_potential_le_of_radial_primitive hs hsr.le
    (fun t ht => hcr t ⟨hs.trans_le ht.1, ht.2⟩) (hpr s ⟨hs, hsr.le⟩)

/-- The physical potential is antitone on an entire material interval through
its center under the punctured field primitives and prescribed center limit. -/
theorem isotropic_potential_antitoneOn_radial_interval {μ : Measure ℝ} {m y : ℝ → ℝ} {R : ℝ}
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hChart : ∀ s ∈ Ioc 0 R, 0 ≤ m s ∧ radialCompactness s (m s) < 1)
    (hPunctured : ∀ s ∈ Ioc 0 R, ∀ r ∈ Ioc 0 R, s ≤ r →
      y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    AntitoneOn y (Icc 0 R) := by
  intro s hs r hr hsr
  rcases hs.1.eq_or_lt with hz | hs₀
  · subst s
    rcases hr.1.eq_or_lt with heq | hr₀
    · subst r
      exact le_rfl
    · apply ge_of_tendsto hy
      have hSmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < r :=
        (eventually_lt_nhds hr₀).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hSmall] with t ht htr
      have htR : t ∈ Ioc 0 R := ⟨ht, htr.le.trans hr.2⟩
      exact isotropic_potential_le_of_radial_primitive ht htr.le
        (fun u hu => hChart u ⟨ht.trans_le hu.1, hu.2.trans hr.2⟩)
        (hPunctured t htR r ⟨hr₀, hr.2⟩ htr.le)
  · exact isotropic_potential_le_of_radial_primitive hs₀ hsr
      (fun t ht => hChart t ⟨hs₀.trans_le ht.1, ht.2.trans hr.2⟩)
      (hPunctured s ⟨hs₀, hs.2⟩ r ⟨hs₀.trans_le hsr, hr.2⟩ hsr)

/-- Logarithmic intervals ending at a fixed interior radius cover the
entire punctured radial chart with its potential primitives. -/
theorem isotropic_punctured_radial_chart_of_log_intervals {μ : Measure ℝ} {m y : ℝ → ℝ}
    {b : ℝ}
    (hIntervals : ∀ a ≤ b,
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 ≤ m r ∧ radialCompactness r (m r) < 1) ∧
      (∀ u ∈ Icc (Real.exp a) (Real.exp b), ∀ w ∈ Icc (Real.exp a) (Real.exp b), u ≤ w →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
          y w = y u + ∫ t in u..w, isotropicPotentialVelocity μ m y t)) :
    (∀ r ∈ Ioc 0 (Real.exp b), 0 ≤ m r ∧ radialCompactness r (m r) < 1) ∧
    (∀ u ∈ Ioc 0 (Real.exp b), ∀ w ∈ Ioc 0 (Real.exp b), u ≤ w →
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
        y w = y u + ∫ t in u..w, isotropicPotentialVelocity μ m y t) := by
  have hInterval (u : ℝ) (hu : u ∈ Ioc 0 (Real.exp b)) :
      Real.log u ≤ b ∧ u ∈ Icc (Real.exp (Real.log u)) (Real.exp b) := by
    refine ⟨Real.exp_le_exp.mp ?_, ⟨(Real.exp_log hu.1).le, hu.2⟩⟩
    simpa only [Real.exp_log hu.1] using hu.2
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨hrL, hrMem⟩ := hInterval r hr
    exact (hIntervals _ hrL).1 r hrMem
  · intro u hu w hw huw
    obtain ⟨huL, huMem⟩ := hInterval u hu
    exact (hIntervals _ huL).2 u huMem w ⟨huMem.1.trans huw, hw.2⟩ huw

/-- Positive logarithmic intervals ending at a fixed interior radius supply
the punctured center chart and radial potential primitive on smaller radii. -/
theorem isotropic_punctured_center_of_log_intervals {μ : Measure ℝ} {m y : ℝ → ℝ}
    {b : ℝ}
    (hIntervals : ∀ a ≤ b,
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 ≤ m r ∧ radialCompactness r (m r) < 1) ∧
      (∀ u ∈ Icc (Real.exp a) (Real.exp b), ∀ w ∈ Icc (Real.exp a) (Real.exp b), u ≤ w →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
          y w = y u + ∫ t in u..w, isotropicPotentialVelocity μ m y t)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      0 ≤ m s ∧ radialCompactness s (m s) < 1) ∧
    (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
        y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) := by
  obtain ⟨hChart, hPrimitive⟩ := isotropic_punctured_radial_chart_of_log_intervals hIntervals
  have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 (Real.exp b) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (Real.exp_pos b)).filter_mono nhdsWithin_le_nhds] with r hr hsmall
    exact ⟨hr, hsmall.le⟩
  exact ⟨hSmall.mono fun _ hr _ hs => hChart _ ⟨hs.1, hs.2.trans hr.2⟩,
    hSmall.mono fun r hr s hs => hPrimitive s ⟨hs.1, hs.2.trans hr.2⟩ r hr hs.2⟩


end ATUF.PC25

end Portable_ATUF_PC25CenterLapseOrder

section Portable_ATUF_PC25CenterLapse

open Set Filter MeasureTheory
open scoped Interval Topology

namespace ATUF.PC25

/-- The radial mass identity gives the exact normalized lapse loss at positive radii. -/
theorem isotropic_lapse_loss_eq_of_mass {μ : Measure ℝ} {m y : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hm : m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2)) :
    let ρ := fun s => isotropicKernelDensity μ (y s)
    let p := fun s => isotropicKernelPressure μ (y s);
    -isotropicPotentialVelocity μ m y r =
      (4*Real.pi*(weightedRadialMean ρ r/3+p r)/
        (1-(8*Real.pi/3)*weightedRadialMean ρ r*r^2))*r := by
  intro ρ p
  have hr0 := hr.ne'
  have hx : radialCompactness r (m r) =
      (8*Real.pi/3)*weightedRadialMean ρ r*r^2 := by
    unfold radialCompactness weightedRadialMean
    rw [hm]
    dsimp only [ρ]
    field_simp [hr0]
    ring
  have hnum : m r/r^2+4*Real.pi*r*p r =
      (4*Real.pi*(weightedRadialMean ρ r/3+p r))*r := by
    unfold weightedRadialMean
    rw [hm]
    dsimp only [ρ]
    field_simp [hr0]
  unfold isotropicPotentialVelocity
  rw [neg_div, neg_neg, hx]
  change (m r/r^2+4*Real.pi*r*p r)/_ = _
  rw [hnum]
  ring

/-- The actual normalized lapse loss has the same explicit right limit as the
weighted mean formula. -/
theorem isotropic_center_lapse_loss_rate {μ : Measure ℝ} {m y : ℝ → ℝ}
    (hρ : ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0)
    (hInt : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable
      (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r)
    (hMass : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hp : Tendsto (fun r => isotropicKernelPressure μ (y r)) (𝓝[>] (0:ℝ))
      (𝓝 (isotropicKernelPressure μ (y 0)))) :
    Tendsto (fun r => -isotropicPotentialVelocity μ m y r / r) (𝓝[>] (0:ℝ))
      (𝓝 (4*Real.pi*(isotropicKernelDensity μ (y 0)/3+isotropicKernelPressure μ (y 0)))) := by
  refine (center_lapse_rate_tendsto hρ hInt hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hMass] with r hr hm
  have hr' : 0 < r := hr
  rw [isotropic_lapse_loss_eq_of_mass hr' hm, mul_div_cancel_right₀ _ hr'.ne']

private theorem center_integrable_of_punctured {loss : ℝ → ℝ} {r K : ℝ}
    (hr : 0 < r) (hbound : ∀ s ∈ Ioc 0 r, ‖loss s‖ ≤ K)
    (hPrimitive : ∀ s ∈ Ioc 0 r, IntervalIntegrable loss volume s r) :
    IntervalIntegrable loss volume 0 r := by
  let lower (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hlower (n : ℕ) : 0 < lower n := by dsimp [lower]; positivity
  have hCover : Ioc 0 r = ⋃ n : ℕ, Ioc (lower n) r := by
    ext s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs.1
      exact mem_iUnion.mpr ⟨n, hn, hs.2⟩
    · intro hs
      obtain ⟨n, hn⟩ := mem_iUnion.mp hs
      exact ⟨(hlower n).trans hn.1, hn.2⟩
  have hMeas : AEStronglyMeasurable loss (volume.restrict (Ioc 0 r)) := by
    rw [hCover, aestronglyMeasurable_iUnion_iff]
    intro n
    by_cases hn : lower n ≤ r
    · exact (hPrimitive (lower n) ⟨hlower n, hn⟩).1.1
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hn), Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure loss
  have hBoundAE : ∀ᵐ s ∂volume.restrict (Ioc 0 r), ‖loss s‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact hbound s hs
  have hConst : IntegrableOn (fun _ : ℝ => K) (Ioc 0 r) :=
    integrableOn_const (ne_of_lt measure_Ioc_lt_top)
  have hint₀ : IntegrableOn loss (Ioc 0 r) := hConst.mono' hMeas hBoundAE
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hint₀

private theorem center_loss_eq_of_punctured {y loss : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hint : IntervalIntegrable loss volume 0 r)
    (hPrimitive : ∀ s ∈ Ioc 0 r, y s-y r = ∫ t in s..r, loss t) :
    y 0-y r = ∫ t in (0:ℝ)..r, loss t := by
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < r :=
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  have hCont : ContinuousOn (fun s : ℝ => ∫ t in s..r, loss t) (Icc 0 r) := by
    have hInt : IntegrableOn loss (uIcc 0 r) := by
      rw [uIcc_of_le hr.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).1 hint
    simpa only [uIcc_of_le hr.le] using intervalIntegral.continuousOn_primitive_interval_left hInt
  have hInside : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    apply le_inf nhdsWithin_le_nhds
    rw [le_principal_iff]
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hsmall]
      with s hs hsr
    exact ⟨hs.le, hsr.le⟩
  have hIntLim : Tendsto (fun s : ℝ => ∫ t in s..r, loss t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in (0:ℝ)..r, loss t)) :=
    (hCont 0 (left_mem_Icc.mpr hr.le)).tendsto.mono_left hInside
  have hyLim : Tendsto (fun s : ℝ => y s-y r) (𝓝[>] (0:ℝ)) (𝓝 (y 0-y r)) :=
    hy.sub tendsto_const_nhds
  have hEq : (fun s : ℝ => ∫ t in s..r, loss t) =ᶠ[𝓝[>] (0:ℝ)]
      (fun s => y s-y r) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hsmall] with s hs hsr
    exact (hPrimitive s ⟨hs, hsr.le⟩).symm
  exact tendsto_nhds_unique hyLim (hIntLim.congr' hEq)

/-- A bounded loss with a punctured interval primitive extends that
primitive to the center whenever the potential has the prescribed right limit. -/
theorem center_loss_primitive_of_punctured {y loss : ℝ → ℝ} {r K : ℝ}
    (hr : 0 < r) (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hbound : ∀ s ∈ Ioc 0 r, ‖loss s‖ ≤ K)
    (hPrimitive : ∀ s ∈ Ioc 0 r,
      IntervalIntegrable loss volume s r ∧ y s-y r = ∫ t in s..r, loss t) :
    IntervalIntegrable loss volume 0 r ∧ y 0-y r = ∫ t in (0:ℝ)..r, loss t := by
  have hint := center_integrable_of_punctured hr hbound (fun s hs => (hPrimitive s hs).1)
  exact ⟨hint, center_loss_eq_of_punctured hr hy hint (fun s hs => (hPrimitive s hs).2)⟩

/-- The mass identity and the punctured radial potential field primitives
supply the center lapse inputs, including the strict approach from below. -/
theorem isotropic_center_lapse_of_radial_primitives {μ : Measure ℝ} {m y : ℝ → ℝ}
    (hρ : ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0)
    (hρ₀ : 0 < isotropicKernelDensity μ (y 0))
    (hInt : ∀ᶠ r in 𝓝[>] (0:ℝ), IntervalIntegrable
      (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r)
    (hMass : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hp : Tendsto (fun r => isotropicKernelPressure μ (y r)) (𝓝[>] (0:ℝ))
      (𝓝 (isotropicKernelPressure μ (y 0))))
    (hp₀ : 0 ≤ isotropicKernelPressure μ (y 0))
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hPunctured : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
        y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    let ρ := fun r => isotropicKernelDensity μ (y r)
    let p := fun r => isotropicKernelPressure μ (y r)
    let loss := fun r => -isotropicPotentialVelocity μ m y r
    ∃ R > 0,
      (∀ᵐ u ∂volume.restrict (Ioo 0 R),
        (4*Real.pi*(weightedRadialMean ρ u/3+p u)/
          (1-(8*Real.pi/3)*weightedRadialMean ρ u*u^2))*u ≤ loss u) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
        (y s-y r = ∫ t in s..r, loss t) ∧ IntervalIntegrable loss volume s r) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), y r < y 0) := by
  intro ρ p loss
  let D := 4*Real.pi*(ρ 0/3+p 0)
  have hD : 0 < D := by
    dsimp [D, ρ, p]
    positivity
  have hRate : Tendsto (fun r => loss r/r) (𝓝[>] (0:ℝ)) (𝓝 D) :=
    isotropic_center_lapse_loss_rate hρ hInt hMass hp
  have hVerySmall : ∀ᶠ r in 𝓝[>] (0:ℝ),
      D/2 < loss r/r ∧ loss r/r < D+1 ∧ r < 1 ∧
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2) := by
    filter_upwards [hRate.eventually_const_lt (show D/2 < D by linarith),
      hRate.eventually_lt_const (lt_add_one D),
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      hMass] with r hr₁ hr₂ hr₃ hm
    exact ⟨hr₁, hr₂, hr₃, hm⟩
  obtain ⟨R, hR, hNear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hVerySmall
  have hSmallR : ∀ᶠ r in 𝓝[>] (0:ℝ), r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  have hLossBounds (u : ℝ) (hu : u ∈ Ioo 0 R) :
      D/2*u ≤ loss u ∧ ‖loss u‖ ≤ D+1 := by
    obtain ⟨hlo, hhi, hu₁, _⟩ := hNear hu
    have hlo' := (lt_div_iff₀ hu.1).mp hlo
    have hhi' := (div_lt_iff₀ hu.1).mp hhi
    have hloss : 0 ≤ loss u := (mul_nonneg (by positivity) hu.1.le).trans hlo'.le
    have huBound : (D+1)*u ≤ D+1 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu₁.le (show 0 ≤ D+1 by positivity)
    rw [Real.norm_of_nonneg hloss]
    exact ⟨hlo'.le, hhi'.le.trans huBound⟩
  have hPrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
      (y s-y r = ∫ t in s..r, loss t) ∧ IntervalIntegrable loss volume s r := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hSmallR, hPunctured]
      with r hr hrR hpr
    have hpos (s : ℝ) (hs : s ∈ Ioc 0 r) :
        IntervalIntegrable loss volume s r ∧ y s-y r = ∫ t in s..r, loss t := by
      have hi := (hpr s hs).1.neg
      have heq := (hpr s hs).2
      refine ⟨hi, ?_⟩
      rw [show (fun t => loss t) = (fun t => -isotropicPotentialVelocity μ m y t) from rfl,
        intervalIntegral.integral_neg]
      linarith only [heq]
    have hzero := center_loss_primitive_of_punctured hr hy
      (fun s hs => (hLossBounds s ⟨hs.1, hs.2.trans_lt hrR⟩).2) hpos
    intro s hs
    rcases hs.1.eq_or_lt with hz | hs₀
    · subst s
      exact hzero.symm
    · exact (hpos s ⟨hs₀, hs.2⟩).symm
  refine ⟨R, hR, ?_, hPrimitive, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := R))]
      with u hu
    exact (isotropic_lapse_loss_eq_of_mass hu.1 (hNear hu).2.2.2).ge
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hSmallR, hPrimitive]
      with r hr hrR hpr
    obtain ⟨heq, hint⟩ := hpr 0 ⟨le_rfl, hr.le⟩
    have hlinear : Continuous (fun t : ℝ => D/2*t) := by fun_prop
    have hlinearPos : 0 < ∫ t in (0:ℝ)..r, D/2*t := by
      apply intervalIntegral.integral_pos hr hlinear.continuousOn
      · intro r' hr'
        exact mul_nonneg (by positivity) hr'.1.le
      · exact ⟨r, right_mem_Icc.mpr hr.le, mul_pos (by positivity) hr⟩
    have hcompare : (∫ t in (0:ℝ)..r, D/2*t) ≤ ∫ t in (0:ℝ)..r, loss t := by
      apply intervalIntegral.integral_mono_ae_restrict hr.le (hlinear.intervalIntegrable _ _) hint
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := r))]
        with t ht
      exact (hLossBounds t ⟨ht.1, ht.2.trans hrR⟩).1
    exact sub_pos.mp (heq ▸ hlinearPos.trans_le hcompare)


end ATUF.PC25

end Portable_ATUF_PC25CenterLapse

section Portable_ATUF_PC25CenterDensity

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- In this physical isotropic moment family, positive density forces
positive pressure when the density moment is finite. -/
theorem isotropic_kernel_pressure_pos_of_density_pos {μ : Measure ℝ} {y : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y) ∂μ) ≠ ⊤)
    (hρ : 0 < isotropicKernelDensity μ y) :
    0 < isotropicKernelPressure μ y := by
  let P := fun q => pressureMomentKernel q y
  have hP₀ : ∀ q, 0 ≤ P q := fun q => pressureMomentKernel_nonneg q y
  have hm : Measurable P := by
    unfold P pressureMomentKernel
    fun_prop
  have hPfin : (∫⁻ q, ENNReal.ofReal (P q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (pressureMomentKernel_le_density q y))
  have hPi : Integrable P μ :=
    (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hPfin).congr
      (ae_of_all _ fun q => ENNReal.toReal_ofReal (hP₀ q))
  have hPnn : 0 ≤ ∫ q, P q ∂μ := integral_nonneg hP₀
  by_contra hnot
  have hPzero : (∫ q, P q ∂μ) = 0 := by
    have h : ¬ 0 < (∫ q, P q ∂μ)/3 := hnot
    have := le_of_not_gt h
    linarith
  have hPae := (integral_eq_zero_iff_of_nonneg hP₀ hPi).1 hPzero
  have hρae : (fun q => ENNReal.ofReal (densityMomentKernel q y)) =ᵐ[μ] 0 := by
    filter_upwards [hPae] with q hq
    have hz := densityMomentKernel_zero_of_pressure_zero (show pressureMomentKernel q y = 0 from hq)
    simp only [hz, ENNReal.ofReal_zero, Pi.zero_apply]
  have hρzero : isotropicKernelDensity μ y = 0 := by
    unfold isotropicKernelDensity
    rw [lintegral_congr_ae hρae]
    simp
  exact hρ.ne' hρzero

/-- A finite upper potential moment gives genuine one-sided continuity of both
profiles up to the central potential, including its endpoint. -/
theorem isotropic_center_profiles_continuousWithinAt {μ : Measure ℝ} [SFinite μ] {yc : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q yc) ∂μ) ≠ ⊤) :
    ContinuousWithinAt (isotropicKernelDensity μ) (Iic yc) yc ∧
      ContinuousWithinAt (isotropicKernelPressure μ) (Iic yc) yc := by
  let l := yc-1
  have hl : l < yc := by dsimp [l]; linarith
  have hr : yc ∈ Icc l yc := right_mem_Icc.mpr hl.le
  have hρ := (isotropic_kernel_density_continuousOn (μ := μ) hl.le hfinite) yc hr
  have hp := (isotropic_kernel_pressure_continuousOn (μ := μ) (a := l) hfinite) yc hr
  exact ⟨hρ.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hl),
    hp.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hl)⟩

/-- The profile left limits and the radial right limits follow from the
finite central moment and the one-sided potential limit and upper bound. -/
theorem isotropic_center_moment_limits {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hyTop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0) :
    let R := isotropicKernelDensity μ
    let P := isotropicKernelPressure μ
    ContinuousWithinAt R (Iio (y 0)) (y 0) ∧
      ContinuousWithinAt P (Iio (y 0)) (y 0) ∧
      Tendsto (fun r => R (y r)) (𝓝[>] (0:ℝ)) (𝓝 (R (y 0))) ∧
      Tendsto (fun r => P (y r)) (𝓝[>] (0:ℝ)) (𝓝 (P (y 0))) := by
  obtain ⟨hR, hP⟩ := isotropic_center_profiles_continuousWithinAt hfinite
  have hy' : Tendsto y (𝓝[>] (0:ℝ)) (𝓝[≤] (y 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hyTop⟩
  exact ⟨hR.mono Iio_subset_Iic_self, hP.mono Iio_subset_Iic_self, hR.tendsto.comp hy',
    hP.tendsto.comp hy'⟩

/-- A one-sided radial limit supplies the ordinary continuity hypothesis
after extending the radial function evenly across the center. -/
theorem continuousAt_even_extension_of_radial_limit {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0))) :
    ContinuousAt (fun r : ℝ => f |r|) 0 := by
  have hR : ContinuousWithinAt f (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.mp hf
  have hAbs : Tendsto (fun r : ℝ => |r|) (𝓝 0) (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto,
        Eventually.of_forall fun r : ℝ => abs_nonneg r⟩
  simpa only [ContinuousAt, Function.comp_def, abs_zero] using hR.tendsto.comp hAbs

/-- For any two-sided regular radial representative whose potential remains
below the center from both sides, the radial density is continuous at zero. -/
theorem isotropic_center_radial_density_continuousAt {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hy : ContinuousAt y 0) (hyTop : ∀ᶠ r in 𝓝 (0:ℝ), y r ≤ y 0) :
    ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0 := by
  have hy' : Tendsto y (𝓝 (0:ℝ)) (𝓝[≤] (y 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy.tendsto, hyTop⟩
  exact (isotropic_center_profiles_continuousWithinAt hfinite).1.tendsto.comp hy'

/-- Choose one pressure-positive potential interval below the center. The
integrated derivative kernel gives both the a.e. center lower rate and the
exact potential-difference primitive along all sufficiently small radii. -/
theorem isotropic_center_density_rate_and_primitive {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hρ : 0 < isotropicKernelDensity μ (y 0))
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hyTop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0) :
    let R := isotropicKernelDensity μ
    let P := isotropicKernelPressure μ
    let D := fun t => (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q t) ∂μ).toReal
    ∃ l < y 0,
      (∀ᵐ t ∂volume.restrict (Ioo l (y 0)), 3*R t+(R t)^2/(3*P t) ≤ D t) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
        (R (y s)-R (y r) = ∫ t in y r..y s, D t) ∧
          IntervalIntegrable D volume (y r) (y s)) := by
  intro R P D
  have hp₀ : 0 < P (y 0) := isotropic_kernel_pressure_pos_of_density_pos hfinite hρ
  have hP := (isotropic_center_moment_limits hfinite hy hyTop).2.1
  have hpEv : ∀ᶠ t in 𝓝[<] (y 0), 0 < P t := hP.tendsto.eventually_const_lt hp₀
  obtain ⟨l, hl, hPos⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hpEv
  refine ⟨l, hl, ?_, ?_⟩
  · filter_upwards [isotropic_kernel_ae_density_derivative_lower hl.le hfinite,
      density_moment_ae_hasDerivAt hl.le hfinite, ae_restrict_mem measurableSet_Ioo] with t ht hd htmem
    have hRate := ht.2 (hPos htmem)
    have hDeriv : HasDerivAt R (D t) t := hd
    exact hRate.trans_eq hDeriv.deriv
  · obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hyTop
    have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hSmall] with r hsmall
    intro s hs hrs
    have hys : y s ≤ y 0 := by
      rcases hs.1.eq_or_lt with heq | hpos
      · rw [← heq]
      · exact hδsub ⟨hpos, hs.2.trans_lt hsmall⟩
    have hfinS : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y s)) ∂μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite
        (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (densityMomentKernel_monotone q hys))
    have hSub := density_moment_tonelli_primitive hrs hfinS
    refine ⟨?_, hSub.1⟩
    have hEq : R (y s) = R (y r) + ∫ t in y r..y s, D t := hSub.2
    rw [hEq]
    ring


end ATUF.PC25

end Portable_ATUF_PC25CenterDensity

section Portable_ATUF_PC25CenterDensityWeight

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- The center radial density is continuous for an even representative of
the physical radial potential. Only the original right-hand potential data
are used to obtain the density limit. -/
theorem isotropic_center_radial_density_continuousAt_of_even
    {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hyTop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0)
    (hEven : ∀ᶠ r in 𝓝 (0:ℝ), y r = y |r|) :
    ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0 := by
  have hρ := (isotropic_center_moment_limits hfinite hy hyTop).2.2.1
  exact (continuousAt_even_extension_of_radial_limit hρ).congr
    (hEven.mono fun r hr => congrArg (isotropicKernelDensity μ) hr.symm)

/-- The same finite central moment and supplied potential primitive give
local integrability of the exact density weighted by the radial volume. -/
theorem isotropic_center_weighted_density_integrable {μ : Measure ℝ} [SFinite μ]
    {y dy : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hyTop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0)
    (hyPrimitive : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
      (y s-y r = ∫ t in s..r, dy t) ∧ IntervalIntegrable dy volume s r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r := by
  let l := y 0-1
  have hl : l < y 0 := by dsimp [l]; linarith
  have hRange : ∀ᶠ s in 𝓝[>] (0:ℝ), y s ∈ Icc l (y 0) := by
    filter_upwards [hy.eventually_const_lt hl, hyTop] with s hs htop
    exact ⟨hs.le, htop⟩
  obtain ⟨δ, hδ, hδRange⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hRange
  have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hyPrimitive, hSmall, self_mem_nhdsWithin] with r hprim hr hpos
  have hr₀ : 0 < r := hpos
  have hZero := hprim 0 (left_mem_Icc.mpr hr₀.le)
  have hyc : ContinuousOn y (Icc 0 r) := by
    refine continuousOn_from_interval_primitive hr₀.le hZero.2.neg ?_
    intro s hs
    have hSub := hprim s hs
    have hIs : IntervalIntegrable dy volume 0 s := by
      apply hZero.2.mono_set
      simpa only [uIcc_of_le hs.1, uIcc_of_le hr₀.le] using Icc_subset_Icc le_rfl hs.2
    have hEq := intervalIntegral.integral_add_adjacent_intervals hIs hSub.2
    change y s = y 0 + ∫ t in (0:ℝ)..s, -dy t
    rw [intervalIntegral.integral_neg]
    linarith only [hZero.1, hSub.1, hEq]
  have hYmap : MapsTo y (Icc 0 r) (Icc l (y 0)) := by
    intro s hs
    rcases hs.1.eq_or_lt with heq | hp
    · rw [← heq]
      exact right_mem_Icc.mpr hl.le
    · exact hδRange ⟨hp, hs.2.trans_lt hr⟩
  have hρc := (isotropic_kernel_density_continuousOn (μ := μ) hl.le hfinite).comp hyc hYmap
  exact (hρc.mul (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hr₀.le


end ATUF.PC25

end Portable_ATUF_PC25CenterDensityWeight

section Portable_ATUF_PC25CenterDensityContinuity

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- Continuity along each sufficiently small radial interval is enough for
the weighted center density integral. The field primitive may be built
separately on punctured intervals. -/
theorem isotropic_center_weighted_density_integrable_of_continuousOn {μ : Measure ℝ} [SFinite μ]
    {y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hyTop : ∀ᶠ r in 𝓝[>] (0:ℝ), y r ≤ y 0)
    (hyCont : ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn y (Icc 0 r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r := by
  let l := y 0-1
  have hl : l < y 0 := by dsimp [l]; linarith
  have hRange : ∀ᶠ s in 𝓝[>] (0:ℝ), y s ∈ Icc l (y 0) := by
    filter_upwards [hy.eventually_const_lt hl, hyTop] with s hs htop
    exact ⟨hs.le, htop⟩
  obtain ⟨δ, hδ, hδRange⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hRange
  have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hyCont, hSmall, self_mem_nhdsWithin] with r hCont hr hpos
  have hr₀ : 0 < r := hpos
  have hYmap : MapsTo y (Icc 0 r) (Icc l (y 0)) := by
    intro s hs
    rcases hs.1.eq_or_lt with heq | hp
    · rw [← heq]
      exact right_mem_Icc.mpr hl.le
    · exact hδRange ⟨hp, hs.2.trans_lt hr⟩
  have hρc := (isotropic_kernel_density_continuousOn (μ := μ) hl.le hfinite).comp hCont hYmap
  exact (hρc.mul (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hr₀.le


end ATUF.PC25

end Portable_ATUF_PC25CenterDensityContinuity

section Portable_ATUF_PC25RegularCenterData

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

namespace ATUF.PC25

/-- Punctured potential primitives give continuity through a regular center
when the center value is the right limit. This only uses short intervals. -/
theorem radial_continuousOn_center_of_punctured_primitives {y f : ℝ → ℝ}
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hPunctured : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable f volume s r ∧ y r = y s + ∫ t in s..r, f t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn y (Icc 0 r) := by
  obtain ⟨δ, hδ, hδp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hPunctured
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < δ :=
    (eventually_lt_nhds (show 0 < δ from hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hSmall] with r hr hrδ
  intro s hs
  rcases hs.1.eq_or_lt with hsEq | hs₀
  · subst s
    exact (continuousWithinAt_Ioi_iff_Ici.mp hy).mono Icc_subset_Ici_self
  · let a := s/2
    have ha : 0 < a := div_pos hs₀ (by norm_num)
    have has : a < s := by dsimp [a]; linarith
    have har : a ≤ r := has.le.trans hs.2
    have hInt : IntervalIntegrable f volume a r := (hδp ⟨hr, hrδ⟩ a ⟨ha, har⟩).1
    have hCont : ContinuousOn y (Icc a r) := by
      apply continuousOn_from_interval_primitive har hInt
      intro t ht
      exact (hδp ⟨ha.trans_le ht.1, ht.2.trans_lt hrδ⟩ a ⟨ha, ht.1⟩).2
    apply (hCont s ⟨has.le, hs.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds has), self_mem_nhdsWithin]
      with t ht htr
    exact ⟨ht, htr.2⟩

/-- All center hypotheses of the checked compactness comparison for the physical
density, pressure, canonical density derivative kernel, and actual lapse loss. -/
structure IsotropicRegularCenterData (μ : Measure ℝ) (m y : ℝ → ℝ) : Prop where
  density_continuous : ContinuousAt (fun r => isotropicKernelDensity μ (y r)) 0
  density_pos : 0 < isotropicKernelDensity μ (y 0)
  pressure_pos : 0 < isotropicKernelPressure μ (y 0)
  weighted_density_integrable : ∀ᶠ r in 𝓝[>] (0:ℝ),
    IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 r
  centered_mass : ∀ᶠ r in 𝓝[>] (0:ℝ),
    m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2)
  center_limit : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0))
  potential_lt_center : ∀ᶠ r in 𝓝[>] (0:ℝ), y r < y 0
  radial_pressure_limit : Tendsto (fun r => isotropicKernelPressure μ (y r)) (𝓝[>] (0:ℝ))
    (𝓝 (isotropicKernelPressure μ (y 0)))
  density_profile_limit : Tendsto (isotropicKernelDensity μ) (𝓝[<] (y 0))
    (𝓝 (isotropicKernelDensity μ (y 0)))
  pressure_profile_limit : Tendsto (isotropicKernelPressure μ) (𝓝[<] (y 0))
    (𝓝 (isotropicKernelPressure μ (y 0)))
  density_rate_data :
    let R := isotropicKernelDensity μ
    let P := isotropicKernelPressure μ
    let D := fun t => (∫⁻ q, ENNReal.ofReal (densityMomentKernelDeriv q t) ∂μ).toReal
    ∃ l < y 0,
      (∀ᵐ t ∂volume.restrict (Ioo l (y 0)), 3*R t+(R t)^2/(3*P t) ≤ D t) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, y r ≤ y s →
        (R (y s)-R (y r) = ∫ t in y r..y s, D t) ∧
          IntervalIntegrable D volume (y r) (y s))
  lapse_rate_data :
    let ρ := fun r => isotropicKernelDensity μ (y r)
    let p := fun r => isotropicKernelPressure μ (y r)
    let loss := fun r => -isotropicPotentialVelocity μ m y r
    ∃ R > 0,
      (∀ᵐ u ∂volume.restrict (Ioo 0 R),
        (4*Real.pi*(weightedRadialMean ρ u/3+p u)/
          (1-(8*Real.pi/3)*weightedRadialMean ρ u*u^2))*u ≤ loss u) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r,
        (y s-y r = ∫ t in s..r, loss t) ∧ IntervalIntegrable loss volume s r)

/-- Assemble all regular-center hypotheses for a potential represented evenly
near zero. The field yields center order before the profile continuity is used. -/
theorem isotropic_regular_center_data_of_even {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hρ₀ : 0 < isotropicKernelDensity μ (y 0))
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hEven : ∀ᶠ r in 𝓝 (0:ℝ), y r = y |r|)
    (hMass : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hChart : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      0 ≤ m s ∧ radialCompactness s (m s) < 1)
    (hPunctured : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
        y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    IsotropicRegularCenterData μ m y := by
  have hYtop := isotropic_potential_le_center_of_radial_primitives hy hChart
    (hPunctured.mono fun _ hr _ hs => (hr _ hs).2)
  have hCont := radial_continuousOn_center_of_punctured_primitives hy hPunctured
  have hρ := isotropic_center_radial_density_continuousAt_of_even hfinite hy hYtop hEven
  have hp₀ := isotropic_kernel_pressure_pos_of_density_pos hfinite hρ₀
  have ⟨hρp, hpp, _, hp⟩ := isotropic_center_moment_limits hfinite hy hYtop
  have hInt := isotropic_center_weighted_density_integrable_of_continuousOn hfinite hy hYtop hCont
  obtain ⟨R, hR, hLAE, hLPrim, hYlt⟩ :=
    isotropic_center_lapse_of_radial_primitives hρ hρ₀ hInt hMass hp hp₀.le hy hPunctured
  exact ⟨hρ, hρ₀, hp₀, hInt, hMass, hy, hYlt, hp, hρp.tendsto, hpp.tendsto,
    isotropic_center_density_rate_and_primitive hfinite hρ₀ hy hYtop, ⟨R, hR, hLAE, hLPrim⟩⟩

/-- The even potential representative agrees with the physical potential at
all nonnegative radii, so the center data require only the original right limit. -/
theorem isotropic_regular_center_data_of_radial_primitives
    {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hρ₀ : 0 < isotropicKernelDensity μ (y 0))
    (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hMass : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hChart : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      0 ≤ m s ∧ radialCompactness s (m s) < 1)
    (hPunctured : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
        y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    IsotropicRegularCenterData μ m (fun r : ℝ => y |r|) := by
  let yRad (r : ℝ) := y |r|
  have hAbs (r : ℝ) (hr : 0 ≤ r) : yRad r = y r := by simp only [yRad, abs_of_nonneg hr]
  have hYRad : Tendsto yRad (𝓝[>] (0:ℝ)) (𝓝 (yRad 0)) := by
    rw [hAbs 0 le_rfl]
    apply hy.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
    exact (hAbs r (show 0 < r from hr).le).symm
  have hRadEven : ∀ᶠ r in 𝓝 (0:ℝ), yRad r = yRad |r| :=
    Eventually.of_forall fun r => by simp only [yRad, abs_abs]
  have hMassRad : ∀ᶠ r in 𝓝[>] (0:ℝ),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (yRad s)*s^2) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hMass] with r hr hm
    rw [hm]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show 0 < r from hr).le] at hs
    change isotropicKernelDensity μ (y s)*s^2 = isotropicKernelDensity μ (yRad s)*s^2
    rw [hAbs _ hs.1]
  have hPuncturedRad : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r,
      IntervalIntegrable (isotropicPotentialVelocity μ m yRad) volume s r ∧
        yRad r = yRad s + ∫ t in s..r, isotropicPotentialVelocity μ m yRad t := by
    filter_upwards [hPunctured] with r hpr
    intro s hs
    have hEq (t : ℝ) (ht : 0 ≤ t) :
        isotropicPotentialVelocity μ m y t = isotropicPotentialVelocity μ m yRad t := by
      simp only [isotropicPotentialVelocity, hAbs t ht]
    obtain ⟨hi, he⟩ := hpr s hs
    constructor
    · apply hi.congr
      rw [uIoc_of_le hs.2]
      intro t ht
      exact hEq t (hs.1.le.trans ht.1.le)
    · rw [hAbs r (hs.1.le.trans hs.2), hAbs s hs.1.le, he]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.2] at ht
      exact hEq t (hs.1.le.trans ht.1)
  have hfinRad : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (yRad 0)) ∂μ) ≠ ⊤ := by
    simpa only [hAbs 0 le_rfl] using hfinite
  have hρRad : 0 < isotropicKernelDensity μ (yRad 0) := by
    simpa only [hAbs 0 le_rfl] using hρ₀
  exact isotropic_regular_center_data_of_even hfinRad hρRad hYRad hRadEven hMassRad hChart hPuncturedRad

/-- The assembled center data give strict barrier entry on the far left of
the logarithmic radius. -/
theorem IsotropicRegularCenterData.eventually_below_capped_graph {μ : Measure ℝ}
    {m y : ℝ → ℝ} (h : IsotropicRegularCenterData μ m y) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    ∀ᶠ t in atBot, x t < graph (min (v t) 1) := by
  intro x A v
  obtain ⟨hX, hV, hv, hx⟩ :=
    isotropic_log_center_normalizations h.density_continuous h.density_pos
      h.weighted_density_integrable h.centered_mass
  obtain ⟨R, hR, hLapseAE, hLapsePrimitive⟩ := h.lapse_rate_data
  obtain ⟨l, hl, hDensityAE, hDensityPrimitive⟩ := h.density_rate_data
  have hLow := log_center_ratio_from_physical_rates hR hl h.density_continuous
    h.density_pos h.pressure_pos h.weighted_density_integrable h.radial_pressure_limit
    h.center_limit (h.potential_lt_center.mono fun _ hr => hr.le) h.density_profile_limit
    h.pressure_profile_limit hX hV hLapseAE hDensityAE hLapsePrimitive hDensityPrimitive
  exact eventually_below_capped_graph_at_center hv hx hLow


end ATUF.PC25

end Portable_ATUF_PC25RegularCenterData

section Portable_ATUF_PC25DensityMonotonicity

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- The physical density kernel has no loss of monotonicity when the upper
energy moment is finite and hence the extended integrals are finite. -/
theorem isotropic_kernel_density_monotoneOn_below {μ : Measure ℝ} {ymax : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q ymax) ∂μ) ≠ ⊤) :
    MonotoneOn (isotropicKernelDensity μ) (Iic ymax) := by
  intro y _ z hz hyz
  have hK (a b : ℝ) (hab : a ≤ b) :
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q a) ∂μ) ≤
        ∫⁻ q, ENNReal.ofReal (densityMomentKernel q b) ∂μ :=
    lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (densityMomentKernel_monotone q hab))
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfinite (hK z ymax hz)) (hK y z hyz)

/-- An antitone radial potential gives antitone physical radial density
as long as its image is below a finite upper potential moment. -/
theorem isotropic_radial_density_antitoneOn {μ : Measure ℝ} {y : ℝ → ℝ}
    {s : Set ℝ} {ymax : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q ymax) ∂μ) ≠ ⊤)
    (hy : AntitoneOn y s) (hyImage : MapsTo y s (Iic ymax)) :
    AntitoneOn (fun r => isotropicKernelDensity μ (y r)) s := by
  intro r hr t ht hrt
  exact isotropic_kernel_density_monotoneOn_below hfinite (hyImage ht) (hyImage hr) (hy hr ht hrt)

/-- At any positive radius, decreasing density bounds the exact enclosed
mass below by the density at the outer radius times the Euclidean ball volume. -/
theorem radial_mass_ge_density_cube_of_antitone {ρ m : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hi : IntervalIntegrable (fun s => ρ s*s^2) volume 0 r)
    (hρ : AntitoneOn ρ (Icc 0 r))
    (hm : m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) :
    (4*Real.pi/3)*ρ r*r^3 ≤ m r := by
  have hMean := weightedRadialMean_mem_Icc hr hi (lo := ρ r) (hi := ρ 0)
    (fun s hs => ⟨hρ hs (right_mem_Icc.mpr hr.le) hs.2,
      hρ (left_mem_Icc.mpr hr.le) hs hs.1⟩)
  have hFactor : 0 ≤ (4*Real.pi/3)*r^3 := by positivity
  calc
    (4*Real.pi/3)*ρ r*r^3 = (4*Real.pi/3*r^3)*ρ r := by ring
    _ ≤ (4*Real.pi/3*r^3)*weightedRadialMean ρ r :=
      mul_le_mul_of_nonneg_left hMean.1 hFactor
    _ = m r := by
      rw [hm]
      unfold weightedRadialMean
      field_simp [hr.ne']

/-- The reduced variable is nonnegative by the same enclosed mass
inequality used before the barrier comparison. -/
theorem radial_ratio_nonneg_of_density_antitone {ρ m : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hm₀ : 0 < m r)
    (hi : IntervalIntegrable (fun s => ρ s*s^2) volume 0 r) (hρ : AntitoneOn ρ (Icc 0 r))
    (hm : m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) :
    0 ≤ (3:ℝ)/2-scaledRadialMoment r (ρ r)/radialCompactness r (m r) := by
  have hBound := radial_mass_ge_density_cube_of_antitone hr hi hρ hm
  have hx : 0 < radialCompactness r (m r) := by unfold radialCompactness; positivity
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hx).2
  apply (mul_le_mul_iff_of_pos_right hr).1
  calc
    scaledRadialMoment r (ρ r)*r = 3*((4*Real.pi/3)*ρ r*r^3) := by
      unfold scaledRadialMoment
      ring
    _ ≤ 3*m r := mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ = ((3:ℝ)/2*radialCompactness r (m r))*r := by
      unfold radialCompactness
      field_simp [hr.ne']

/-- Centered exact mass is nondecreasing for every nonnegative integrable density. -/
theorem centered_mass_monotoneOn {ρ m : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hInt : IntervalIntegrable (fun s => ρ s*s^2) volume 0 R)
    (hρ : ∀ s ∈ Icc 0 R, 0 ≤ ρ s)
    (hm : ∀ r ∈ Icc 0 R, m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) :
    MonotoneOn m (Icc 0 R) := by
  intro u hu v hv huv
  have hI₁ : IntervalIntegrable (fun s => ρ s*s^2) volume 0 u := by
    apply hInt.mono_set
    simpa only [uIcc_of_le hu.1, uIcc_of_le hR] using Icc_subset_Icc le_rfl hu.2
  have hI₂ : IntervalIntegrable (fun s => ρ s*s^2) volume u v := by
    apply hInt.mono_set
    simpa only [uIcc_of_le huv, uIcc_of_le hR] using Icc_subset_Icc hu.1 hv.2
  have hs : 0 ≤ ∫ s in u..v, ρ s*s^2 :=
    intervalIntegral.integral_nonneg huv
      (fun s hs => mul_nonneg (hρ s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩) (sq_nonneg s))
  rw [hm u hu, hm v hv, ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (by positivity)

/-- Positive limiting density at the regular center supplies positive
enclosed mass at every positive radius of the centered mass primitive. -/
theorem centered_mass_positive_of_center_density {ρ m : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hInt : IntervalIntegrable (fun s => ρ s*s^2) volume 0 R)
    (hρ : ∀ s ∈ Icc 0 R, 0 ≤ ρ s) (hAnti : AntitoneOn ρ (Icc 0 R))
    (hCenter : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 (ρ 0))) (hρ₀ : 0 < ρ 0)
    (hm : ∀ r ∈ Icc 0 R, m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) :
    ∀ r ∈ Ioc 0 R, 0 < m r := by
  have hPos := hCenter.eventually_const_lt hρ₀
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hPos
  intro r hr
  obtain ⟨s, hs₀, hs⟩ := exists_between (lt_min hε hr.1)
  have hsR : s ∈ Icc (0:ℝ) R := ⟨hs₀.le, (lt_min_iff.mp hs).2.le.trans hr.2⟩
  have hρs : 0 < ρ s := hεsub ⟨hs₀, (lt_min_iff.mp hs).1⟩
  have hI : IntervalIntegrable (fun z => ρ z*z^2) volume 0 s := by
    apply hInt.mono_set
    simpa only [uIcc_of_le hs₀.le, uIcc_of_le hR] using Icc_subset_Icc le_rfl hsR.2
  have hmLower := radial_mass_ge_density_cube_of_antitone hs₀ hI
    (hAnti.mono (Icc_subset_Icc le_rfl hsR.2)) (hm s hsR)
  have hms : 0 < m s := (show 0 < (4*Real.pi/3)*ρ s*s^3 by positivity).trans_le hmLower
  exact hms.trans_le
    (centered_mass_monotoneOn hR hInt hρ hm hsR (Ioc_subset_Icc_self hr) (lt_min_iff.mp hs).2.le)

/-- On a compact log-radius matter interval the mass has a strictly
positive constant lower bound, and the reduced ratio is nonnegative. -/
theorem log_mass_lower_and_ratio_nonneg_from_centered_mass
    {ρ m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable (fun s => ρ s*s^2) volume 0 (Real.exp b))
    (hρ₀ : 0 < ρ (Real.exp a))
    (hρ : ∀ r ∈ Icc 0 (Real.exp b), 0 ≤ ρ r)
    (hAnti : AntitoneOn ρ (Icc 0 (Real.exp b)))
    (hm : ∀ r ∈ Icc 0 (Real.exp b), m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) :
    (∃ m₀ > 0, ∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r) ∧
      ∀ t ∈ Icc a b, 0 ≤ (3:ℝ)/2-
        scaledRadialMoment (Real.exp t) (ρ (Real.exp t))/radialCompactness (Real.exp t) (m (Real.exp t)) := by
  let l := Real.exp a
  let u := Real.exp b
  have hu : 0 < u := Real.exp_pos b
  have hl : 0 < l := Real.exp_pos a
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  have hlU : l ∈ Icc (0:ℝ) u := ⟨hl.le, hlu⟩
  have hI (r : ℝ) (hr : r ∈ Icc 0 u) : IntervalIntegrable (fun s => ρ s*s^2) volume 0 r := by
    apply hi.mono_set
    change uIcc 0 r ⊆ uIcc 0 u
    simpa only [uIcc_of_le hr.1, uIcc_of_le hu.le] using Icc_subset_Icc le_rfl hr.2
  have hmBound : (4*Real.pi/3)*ρ l*l^3 ≤ m l :=
    radial_mass_ge_density_cube_of_antitone hl (hI l hlU) (hAnti.mono (Icc_subset_Icc le_rfl hlu))
      (hm l hlU)
  have hm₀ : 0 < m l := (show 0 < (4*Real.pi/3)*ρ l*l^3 by positivity).trans_le hmBound
  have hmMono := centered_mass_monotoneOn hu.le hi hρ hm
  have hBound (r : ℝ) (hr : r ∈ Icc l u) : m l ≤ m r :=
    hmMono hlU ⟨hl.le.trans hr.1, hr.2⟩ hr.1
  refine ⟨⟨m l, hm₀, hBound⟩, ?_⟩
  intro t ht
  let r := Real.exp t
  have hr : r ∈ Icc l u := ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
  have hr' : r ∈ Icc (0:ℝ) u := ⟨(Real.exp_pos t).le, hr.2⟩
  exact radial_ratio_nonneg_of_density_antitone (Real.exp_pos t) (hm₀.trans_le (hBound r hr))
    (hI r hr') (hAnti.mono (Icc_subset_Icc le_rfl hr.2)) (hm r hr')


end ATUF.PC25

end Portable_ATUF_PC25DensityMonotonicity

section Portable_ATUF_PC25PhysicalMatterInterval

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- A regular centered matter interval supplies the geometric and
positivity inputs of the log-radius comparison. The density is positive at
the right matter endpoint, whose compactness chart is still regular. -/
theorem isotropic_physical_matter_interval_data {μ : Measure ℝ} [SFinite μ]
    {m y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hyCenter : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hρright : 0 < isotropicKernelDensity μ (y (Real.exp b)))
    (hInt : IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 (Real.exp b))
    (hMass : ∀ r ∈ Icc 0 (Real.exp b),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hChart : ∀ r ∈ Ioc 0 (Real.exp b), radialCompactness r (m r) < 1)
    (hyPunctured : ∀ s ∈ Ioc 0 (Real.exp b), ∀ r ∈ Ioc 0 (Real.exp b), s ≤ r →
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
      y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
    let A := fun t => scaledRadialMoment (Real.exp t) (isotropicKernelDensity μ (y (Real.exp t)))
    let v := fun t => 3/2-A t/x t
    ∃ y₀ y₁ m₀ : ℝ,
      y₀ ≤ y₁ ∧ 0 < m₀ ∧
      (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y₁) ∂μ) ≠ ⊤ ∧
      MapsTo y (Icc (Real.exp a) (Real.exp b)) (Ioo y₀ y₁) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), m₀ ≤ m r) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), radialCompactness r (m r) < 1) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b), 0 < isotropicKernelPressure μ (y r)) ∧
      (∀ r ∈ Icc (Real.exp a) (Real.exp b),
        m r = m (Real.exp a) + ∫ s in Real.exp a..r, isotropicMassVelocity μ y s) ∧
      (∀ u ∈ Icc (Real.exp a) (Real.exp b), ∀ w ∈ Icc (Real.exp a) (Real.exp b), u ≤ w →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume u w ∧
          y w = y u + ∫ s in u..w, isotropicPotentialVelocity μ m y s) ∧
      (∀ t ∈ Icc a b, 0 ≤ v t) := by
  let l := Real.exp a
  let u := Real.exp b
  let ρ := fun r => isotropicKernelDensity μ (y r)
  let dy := isotropicPotentialVelocity μ m y
  have hl : 0 < l := Real.exp_pos a
  have hu : 0 < u := Real.exp_pos b
  have hlu : l ≤ u := Real.exp_le_exp.mpr hab
  have hlU : l ∈ Icc 0 u := ⟨hl.le, hlu⟩
  have hρnn (r : ℝ) (_ : r ∈ Icc 0 u) : 0 ≤ ρ r := ENNReal.toReal_nonneg
  have hmnn (r : ℝ) (hr : r ∈ Ioc 0 u) : 0 ≤ m r := by
    rw [hMass r (Ioc_subset_Icc_self hr)]
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg hr.1.le fun s hs =>
      mul_nonneg (hρnn s ⟨hs.1, hs.2.trans hr.2⟩) (sq_nonneg s)
  have hY : AntitoneOn y (Icc 0 u) := isotropic_potential_antitoneOn_radial_interval
    hyCenter (fun r hr => ⟨hmnn r hr, hChart r hr⟩)
    (fun s hs r hr hsr => (hyPunctured s hs r hr hsr).2)
  have hYtop : MapsTo y (Icc 0 u) (Iic (y 0)) :=
    fun _ hr => hY (left_mem_Icc.mpr hu.le) hr hr.1
  have hAnti : AntitoneOn ρ (Icc 0 u) := isotropic_radial_density_antitoneOn hfinite hY hYtop
  have hρpos (r : ℝ) (hr : r ∈ Icc 0 u) : 0 < ρ r :=
    hρright.trans_le (hAnti hr (right_mem_Icc.mpr hu.le) hr.2)
  have hPpos (r : ℝ) (hr : r ∈ Icc 0 u) : 0 < isotropicKernelPressure μ (y r) :=
    isotropic_kernel_pressure_pos_of_density_pos
      (ne_top_of_le_ne_top hfinite (lintegral_mono fun q =>
        ENNReal.ofReal_le_ofReal (densityMomentKernel_monotone q (hYtop hr)))) (hρpos r hr)
  have hI (r : ℝ) (hr : r ∈ Icc 0 u) :
      IntervalIntegrable (fun s => ρ s*s^2) volume 0 r := by
    apply hInt.mono_set
    change uIcc 0 r ⊆ uIcc 0 u
    simpa only [uIcc_of_le hr.1, uIcc_of_le hu.le] using Icc_subset_Icc le_rfl hr.2
  let j := l/2
  have hj : 0 < j := by dsimp [j]; positivity
  have hjl : j < l := by dsimp [j]; linarith
  have hjU : j ∈ Icc 0 u := ⟨hj.le, hjl.le.trans hlu⟩
  have hmjLower := radial_mass_ge_density_cube_of_antitone hj (hI j hjU)
    (hAnti.mono (Icc_subset_Icc le_rfl hjU.2)) (hMass j hjU)
  have hmj : 0 < m j :=
    (show 0 < (4*Real.pi/3)*ρ j*j^3 by have := hρpos j hjU; positivity).trans_le hmjLower
  let k := m j/l^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hMmono : MonotoneOn m (Icc 0 u) := centered_mass_monotoneOn hu.le hInt hρnn hMass
  have hVel (r : ℝ) (hr : r ∈ Icc j l) : dy r ≤ -k := by
    have hrU : r ∈ Ioc 0 u := ⟨hj.trans_le hr.1, hr.2.trans hlu⟩
    exact radial_negative_velocity_upper hrU.1 hr.2 hmj
      (hMmono hjU (Ioc_subset_Icc_self hrU) hr.1) (hPpos r (Ioc_subset_Icc_self hrU)).le
      (sub_pos.mpr (hChart r hrU))
  have hJL := hyPunctured j ⟨hj, hjU.2⟩ l ⟨hl, hlu⟩ hjl.le
  have hLoss := intervalIntegral.integral_mono_on hjl.le hJL.1 intervalIntegrable_const hVel
  rw [intervalIntegral.integral_const, smul_eq_mul] at hLoss
  have hLossNeg : (l-j)*(-k) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hjl) (neg_neg_of_pos hk)
  have hyL : y l < y 0 := by
    have hylj : y l < y j := by linarith only [hJL.2, hLoss, hLossNeg]
    exact hylj.trans_le (hYtop hjU)
  obtain ⟨⟨m₀, hm₀, hmBound⟩, hv₀⟩ :=
    log_mass_lower_and_ratio_nonneg_from_centered_mass hab hInt (hρpos l hlU) hρnn hAnti hMass
  refine ⟨y u-1, y 0, m₀, ?_, hm₀, hfinite, ?_, hmBound, ?_, ?_, ?_, ?_, hv₀⟩
  · have h : y u ≤ y 0 := hYtop (right_mem_Icc.mpr hu.le)
    linarith only [h]
  · intro r hr
    have hrU : r ∈ Icc 0 u := ⟨hl.le.trans hr.1, hr.2⟩
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (hY hrU (right_mem_Icc.mpr hu.le) hr.2),
      (hY hlU hrU hr.1).trans_lt hyL⟩
  · exact fun r hr => hChart r ⟨hl.trans_le hr.1, hr.2⟩
  · exact fun r hr => hPpos r ⟨hl.le.trans hr.1, hr.2⟩
  · intro r hr
    have hrU : r ∈ Icc 0 u := ⟨hl.le.trans hr.1, hr.2⟩
    have hlr : l ≤ r := hr.1
    have hru : r ≤ u := hr.2
    have hI₂ : IntervalIntegrable (fun s => ρ s*s^2) volume l r := by
      apply hInt.mono_set
      change uIcc l r ⊆ uIcc (0:ℝ) u
      simpa only [uIcc_of_le hlr, uIcc_of_le hu.le] using Icc_subset_Icc hl.le hru
    have hRate : isotropicMassVelocity μ y = fun s => 4*Real.pi*(ρ s*s^2) := by
      funext s
      unfold isotropicMassVelocity scaledRadialMoment ρ
      ring
    rw [hRate, intervalIntegral.integral_const_mul, hMass r hrU, hMass l hlU,
      ← intervalIntegral.integral_add_adjacent_intervals (hI l hlU) hI₂]
    ring
  · intro s hs r hr hsr
    exact hyPunctured s ⟨hl.trans_le hs.1, hs.2⟩ r ⟨hl.trans_le hr.1, hr.2⟩ hsr


end ATUF.PC25

end Portable_ATUF_PC25PhysicalMatterInterval

section Portable_ATUF_PC25ClassicalRadial

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- A continuous radial potential which stays below the finite central
potential supplies continuous density and pressure on the closed radial interval. -/
theorem isotropic_radial_moments_continuousOn_of_finite_center
    {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hy : ContinuousOn y (Icc 0 R))
    (hyTop : ∀ r ∈ Icc 0 R, y r ≤ y 0)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤) :
    ContinuousOn (fun r => isotropicKernelDensity μ (y r)) (Icc 0 R) ∧
      ContinuousOn (fun r => isotropicKernelPressure μ (y r)) (Icc 0 R) := by
  obtain ⟨l, hL⟩ : BddBelow (y '' Icc 0 R) := (isCompact_Icc.image_of_continuousOn hy).bddBelow
  have hl : l ≤ y 0 := hL ⟨0, left_mem_Icc.mpr hR, rfl⟩
  have hMap : MapsTo y (Icc 0 R) (Icc l (y 0)) :=
    fun r hr => ⟨hL ⟨r, hr, rfl⟩, hyTop r hr⟩
  exact ⟨(isotropic_kernel_density_continuousOn (μ := μ) hl hfinite).comp hy hMap,
    (isotropic_kernel_pressure_continuousOn (μ := μ) (a := l) hfinite).comp hy hMap⟩

/-- The same hypotheses give integrability of the exact radial volume density. -/
theorem isotropic_weighted_density_integrable_of_finite_center
    {μ : Measure ℝ} [SFinite μ] {y : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hy : ContinuousOn y (Icc 0 R))
    (hyTop : ∀ r ∈ Icc 0 R, y r ≤ y 0)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤) :
    IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 R := by
  have hc := (isotropic_radial_moments_continuousOn_of_finite_center hR hy hyTop hfinite).1
  exact (hc.mul (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hR

/-- The classical radial equations give the ordinary centered mass
primitive and punctured potential primitives used by the compactness comparison.
The radial equations need hold only at interior positive radii. -/
theorem isotropic_radial_primitives_of_classical_odes
    {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm0 : m 0 = 0) (hmCont : ContinuousOn m (Icc 0 R))
    (hyCont : ContinuousOn y (Icc 0 R))
    (hChart : ∀ r ∈ Ioc 0 R, radialCompactness r (m r) < 1)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hmDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt m (isotropicMassVelocity μ y r) r)
    (hyDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt y (isotropicPotentialVelocity μ m y r) r) :
    let ρ := fun r => isotropicKernelDensity μ (y r)
    Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)) ∧
      MonotoneOn m (Icc 0 R) ∧ AntitoneOn y (Icc 0 R) ∧
      IntervalIntegrable (fun s => ρ s*s^2) volume 0 R ∧
      (∀ r ∈ Icc 0 R, m r = 4*Real.pi*(∫ s in (0:ℝ)..r, ρ s*s^2)) ∧
      (∀ s ∈ Ioc 0 R, ∀ r ∈ Ioc 0 R, s ≤ r →
        IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
          y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) := by
  let ρ := fun r => isotropicKernelDensity μ (y r)
  let p := fun r => isotropicKernelPressure μ (y r)
  have hyRight : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)) :=
    continuousWithinAt_Ioi_iff_Ici.mpr
      ((hyCont 0 (left_mem_Icc.mpr hR.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hR))
  have hMassMono : MonotoneOn m (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hmCont ?_ ?_
    · intro r hr
      exact (hmDeriv r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hmDeriv r hr).deriv]
      have hρ : 0 ≤ ρ r := ENNReal.toReal_nonneg
      unfold isotropicMassVelocity scaledRadialMoment
      change 0 ≤ 4*Real.pi*r^2*ρ r
      positivity
  have hmnn (r : ℝ) (hr : r ∈ Icc 0 R) : 0 ≤ m r := by
    rw [← hm0]
    exact hMassMono (left_mem_Icc.mpr hR.le) hr hr.1
  have hYanti : AntitoneOn y (Icc 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hyCont ?_ ?_
    · intro r hr
      exact (hyDeriv r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hyDeriv r hr).deriv]
      exact isotropicPotentialVelocity_nonpos hr.1 (hmnn r (Ioo_subset_Icc_self hr))
        (hChart r ⟨hr.1, hr.2.le⟩)
  have hYtop (r : ℝ) (hr : r ∈ Icc 0 R) : y r ≤ y 0 :=
    hYanti (left_mem_Icc.mpr hR.le) hr hr.1
  obtain ⟨hρc, hpc⟩ := isotropic_radial_moments_continuousOn_of_finite_center hR.le hyCont hYtop hfinite
  have hWeight : IntervalIntegrable (fun s => ρ s*s^2) volume 0 R :=
    (hρc.mul (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hR.le
  have hMc : ContinuousOn (isotropicMassVelocity μ y) (Icc 0 R) := by
    unfold isotropicMassVelocity scaledRadialMoment
    exact (continuousOn_const.mul (continuous_id.pow 2).continuousOn).mul hρc
  refine ⟨hyRight, hMassMono, hYanti, hWeight, ?_, ?_⟩
  · intro r hr
    have hSub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc le_rfl hr.2
    have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 r) :
        HasDerivAt m (isotropicMassVelocity μ y t) t :=
      hmDeriv t (Ioo_subset_Ioo_right hr.2 ht)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hmCont.mono hSub)
      hDeriv ((hMc.mono hSub).intervalIntegrable_of_Icc hr.1)
    rw [hm0, sub_zero] at hEq
    have hRate : isotropicMassVelocity μ y = fun s => 4*Real.pi*(ρ s*s^2) := by
      funext s
      unfold isotropicMassVelocity scaledRadialMoment ρ
      ring
    rw [hRate, intervalIntegral.integral_const_mul] at hEq
    exact hEq.symm
  · intro s hs r hr hsr
    have hSub : Icc s r ⊆ Icc 0 R := Icc_subset_Icc hs.1.le hr.2
    have hPunct (t : ℝ) (ht : t ∈ Icc s r) : t ∈ Ioc 0 R :=
      ⟨hs.1.trans_le ht.1, ht.2.trans hr.2⟩
    have hpc' : ContinuousOn p (Icc s r) := hpc.mono hSub
    have hM' := hmCont.mono hSub
    have hRateNum : ContinuousOn (fun t => m t/t^2+4*Real.pi*t*p t) (Icc s r) :=
      (hM'.div (continuous_id.pow 2).continuousOn
        (fun t ht => pow_ne_zero _ (hPunct t ht).1.ne')).add
        ((continuousOn_const.mul continuous_id.continuousOn).mul hpc')
    have hX : ContinuousOn (fun t => radialCompactness t (m t)) (Icc s r) :=
      (continuousOn_const.mul hM').div continuous_id.continuousOn
        (fun t ht => (hPunct t ht).1.ne')
    have hPc : ContinuousOn (isotropicPotentialVelocity μ m y) (Icc s r) :=
      hRateNum.neg.div (continuousOn_const.sub hX) (fun t ht => (sub_pos.mpr (hChart t (hPunct t ht))).ne')
    have hi : IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r :=
      hPc.intervalIntegrable_of_Icc hsr
    have hyD (t : ℝ) (ht : t ∈ Ioo s r) :
        HasDerivAt y (isotropicPotentialVelocity μ m y t) t :=
      hyDeriv t ⟨hs.1.trans ht.1, ht.2.trans_le hr.2⟩
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsr (hyCont.mono hSub) hyD hi
    exact ⟨hi, by linarith only [hEq]⟩


end ATUF.PC25

end Portable_ATUF_PC25ClassicalRadial

section Portable_ATUF_PC25GlobalSurface

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped Interval Topology

/-- A bound throughout the matter region extends to its surface by mass
continuity and beyond it by the vacuum mass equation. -/
theorem isotropic_radial_compactness_le_all_of_vacuum {μ : Measure ℝ}
    {m y : ℝ → ℝ} {R cap : ℝ} (hR : 0 < R) (hm : ContinuousAt m R) (hm₀ : 0 ≤ m R)
    (hInterior : ∀ r ∈ Ioo 0 R, radialCompactness r (m r) ≤ cap)
    (hVacuum : ∀ r ≥ R, isotropicKernelDensity μ (y r) = 0)
    (hMass : ∀ r ≥ R, m r = m R + ∫ s in R..r, isotropicMassVelocity μ y s) :
    ∀ r > 0, radialCompactness r (m r) ≤ cap := by
  have hSurface := radial_compactness_le_at_surface hR hm
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hR) hInterior)
  intro r hr
  by_cases h : r < R
  · exact hInterior r ⟨hr, h⟩
  · have hRr := le_of_not_gt h
    exact isotropic_radial_compactness_vacuum_exterior hR hRr hm₀ hSurface
      (fun s hs => hVacuum s hs.1) (hMass r hRr)

/-- For nonnegative antitone density positive at some positive radius and
vanishing eventually, the supremum of the positive radii separates matter
from the exterior. Right continuity makes the surface density zero. -/
theorem exists_matter_radius_of_antitone_density {ρ : ℝ → ℝ}
    (hNonneg : ∀ r > 0, 0 ≤ ρ r) (hAnti : AntitoneOn ρ (Ioi 0))
    (hPositive : ∃ r ∈ Ioi 0, 0 < ρ r) (hFinite : ∀ᶠ r in atTop, ρ r = 0) :
    ∃ R > 0, (∀ r ∈ Ioo 0 R, 0 < ρ r) ∧ (∀ r > R, ρ r = 0) ∧
      (ContinuousWithinAt ρ (Ioi R) R → ∀ r ≥ R, ρ r = 0) := by
  let matter : Set ℝ := {r | 0 < r ∧ 0 < ρ r}
  obtain ⟨r₀, hr₀, hρ₀⟩ := hPositive
  have hMatter : matter.Nonempty := ⟨r₀, hr₀, hρ₀⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp hFinite
  have hBounded : BddAbove matter := by
    refine ⟨b, ?_⟩
    intro r hr
    by_contra! hbr
    exact hr.2.ne' (hb r hbr.le)
  let R := sSup matter
  have hR : 0 < R := hr₀.trans_le (le_csSup hBounded ⟨hr₀, hρ₀⟩)
  have hInside (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 < ρ r := by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hMatter hr.2
    exact hs.2.trans_le (hAnti hr.1 hs.1 hrs.le)
  have hOutside (r : ℝ) (hr : R < r) : ρ r = 0 := by
    have hr₀ : 0 < r := hR.trans hr
    refine (hNonneg r hr₀).antisymm' (le_of_not_gt fun hrρ => ?_)
    exact (not_le_of_gt hr) (le_csSup hBounded ⟨hr₀, hrρ⟩)
  refine ⟨R, hR, hInside, hOutside, ?_⟩
  intro hRight r hr
  rcases eq_or_lt_of_le hr with heq | hlt
  · subst r
    have he : ρ =ᶠ[𝓝[>] R] fun _ => 0 :=
      Filter.Eventually.mono self_mem_nhdsWithin hOutside
    exact tendsto_nhds_unique hRight (tendsto_const_nhds.congr' he.symm)
  · exact hOutside r hlt


end ATUF.PC25

end Portable_ATUF_PC25GlobalSurface

section Portable_ATUF_PC25OpenVacuum

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped Interval Topology

/-- A vacuum exterior preserves the mass even if its density has a jump
at the surface. The left endpoint does not enter the interval integral. -/
theorem isotropic_mass_eq_surface_of_open_vacuum {μ : Measure ℝ}
    {m y : ℝ → ℝ} {R r : ℝ} (hRr : R ≤ r)
    (hVacuum : ∀ s ∈ Ioc R r, isotropicKernelDensity μ (y s) = 0)
    (hMass : m r = m R + ∫ s in R..r, isotropicMassVelocity μ y s) : m r = m R := by
  have hZero : (∫ s in R..r, isotropicMassVelocity μ y s) = 0 := by
    calc
      _ = ∫ s in R..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        exact ae_of_all _ fun s hs => by
          rw [uIoc_of_le hRr] at hs
          simp [isotropicMassVelocity, scaledRadialMoment, hVacuum s hs]
      _ = 0 := by simp
  simpa only [hZero, add_zero] using hMass

/-- The interior bound extends to all positive radii under an open-vacuum
hypothesis. No continuity of the density at the surface is needed. -/
theorem isotropic_radial_compactness_le_all_of_open_vacuum {μ : Measure ℝ}
    {m y : ℝ → ℝ} {R cap : ℝ} (hR : 0 < R) (hm : ContinuousAt m R) (hm₀ : 0 ≤ m R)
    (hInterior : ∀ r ∈ Ioo 0 R, radialCompactness r (m r) ≤ cap)
    (hVacuum : ∀ r > R, isotropicKernelDensity μ (y r) = 0)
    (hMass : ∀ r ≥ R, m r = m R + ∫ s in R..r, isotropicMassVelocity μ y s) :
    ∀ r > 0, radialCompactness r (m r) ≤ cap := by
  have hSurface := radial_compactness_le_at_surface hR hm
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hR) hInterior)
  intro r hr
  by_cases h : r < R
  · exact hInterior r ⟨hr, h⟩
  · have hRr := le_of_not_gt h
    rw [isotropic_mass_eq_surface_of_open_vacuum hRr (fun s hs => hVacuum s hs.1) (hMass r hRr)]
    unfold radialCompactness at *
    exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hm₀) hR hRr).trans hSurface


end ATUF.PC25

end Portable_ATUF_PC25OpenVacuum

section Portable_ATUF_PC25StaticMatter

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- Compactness of a physical matter radius from the radial integral field
equations, finite central density moment and the regular-center potential. -/
theorem isotropic_log_compactness_at_matter_radius
    {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ} {b : ℝ}
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hyCenter : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hρright : 0 < isotropicKernelDensity μ (y (Real.exp b)))
    (hInt : IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 (Real.exp b))
    (hMass : ∀ r ∈ Icc 0 (Real.exp b),
      m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hChart : ∀ r ∈ Ioc 0 (Real.exp b), radialCompactness r (m r) < 1)
    (hyPunctured : ∀ s ∈ Ioc 0 (Real.exp b), ∀ r ∈ Ioc 0 (Real.exp b), s ≤ r →
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
      y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    radialCompactness (Real.exp b) (m (Real.exp b)) ≤ 498647/1000000 := by
  let u := Real.exp b
  let ρ := fun r => isotropicKernelDensity μ (y r)
  have hu : 0 < u := Real.exp_pos b
  have hmNonneg (r : ℝ) (hr : r ∈ Ioc 0 u) : 0 ≤ m r := by
    rw [hMass r (Ioc_subset_Icc_self hr)]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr.1.le fun s _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg s))
  have hOrder : AntitoneOn y (Icc 0 u) := isotropic_potential_antitoneOn_radial_interval
    hyCenter (fun r hr => ⟨hmNonneg r hr, hChart r hr⟩)
    (fun s hs r hr hsr => (hyPunctured s hs r hr hsr).2)
  have hTop : MapsTo y (Icc 0 u) (Iic (y 0)) :=
    fun r hr => hOrder (left_mem_Icc.mpr hu.le) hr hr.1
  have hAnti : AntitoneOn ρ (Icc 0 u) := isotropic_radial_density_antitoneOn hfinite hOrder hTop
  have hρ₀ : 0 < ρ 0 := hρright.trans_le
    (hAnti (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le)
  have hSmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 u := by
    have hUpper : ∀ᶠ r in 𝓝[>] (0:ℝ), r < u :=
      nhdsWithin_le_nhds (Iio_mem_nhds hu)
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hUpper] with r hr hru
    exact ⟨hr, hru.le⟩
  have hCenter := isotropic_regular_center_data_of_radial_primitives hfinite hρ₀ hyCenter
    (hSmall.mono fun r hr => hMass r (Ioc_subset_Icc_self hr))
    (hSmall.mono fun _ hr s hs =>
      ⟨hmNonneg s ⟨hs.1, hs.2.trans hr.2⟩, hChart s ⟨hs.1, hs.2.trans hr.2⟩⟩)
    (hSmall.mono fun r hr s hs => hyPunctured s ⟨hs.1, hs.2.trans hr.2⟩ r hr hs.2)
  let x := fun t => radialCompactness (Real.exp t) (m (Real.exp t))
  let A := fun t => scaledRadialMoment (Real.exp t) (ρ (Real.exp t))
  let v := fun t => 3/2-A t/x t
  have hEntry : ∀ᶠ t in atBot, x t < graph (min (v t) 1) := by
    simpa only [abs_of_pos (Real.exp_pos _)] using hCenter.eventually_below_capped_graph
  obtain ⟨d, hd⟩ := eventually_atBot.mp hEntry
  let a := min d b
  have hab : a ≤ b := min_le_right _ _
  obtain ⟨y₀, y₁, m₀, hy, hm₀, hfin, him, hm, hX, hp, hmPrim, hyPrim, hv⟩ :=
    isotropic_physical_matter_interval_data hab hfinite hyCenter hρright hInt hMass hChart hyPunctured
  exact isotropic_log_compactness_of_physical_primitives hab hy hm₀ hfin him hm hX hp hmPrim hyPrim
    (hd a (min_le_left _ _)).le hv b ⟨hab, le_rfl⟩

/-- The same bound written at an arbitrary positive matter radius. -/
theorem isotropic_compactness_at_matter_radius
    {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hyCenter : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (y 0)))
    (hρright : 0 < isotropicKernelDensity μ (y R))
    (hInt : IntervalIntegrable (fun s => isotropicKernelDensity μ (y s)*s^2) volume 0 R)
    (hMass : ∀ r ∈ Icc 0 R, m r = 4*Real.pi*(∫ s in (0:ℝ)..r, isotropicKernelDensity μ (y s)*s^2))
    (hChart : ∀ r ∈ Ioc 0 R, radialCompactness r (m r) < 1)
    (hyPunctured : ∀ s ∈ Ioc 0 R, ∀ r ∈ Ioc 0 R, s ≤ r →
      IntervalIntegrable (isotropicPotentialVelocity μ m y) volume s r ∧
      y r = y s + ∫ t in s..r, isotropicPotentialVelocity μ m y t) :
    radialCompactness R (m R) ≤ 498647/1000000 := by
  rw [← Real.exp_log hR] at hρright hInt hMass hChart hyPunctured ⊢
  exact isotropic_log_compactness_at_matter_radius hfinite hyCenter hρright hInt hMass hChart hyPunctured


end ATUF.PC25

end Portable_ATUF_PC25StaticMatter

section Portable_ATUF_PC25StaticIsotropic

/-! The compactness bound for all positive radii of the classical static
spherical isotropic energy-cutoff field equations. -/

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- A potential at or below zero lies beyond the scaled unit energy cutoff. -/
theorem isotropic_density_zero_below_cutoff {μ : Measure ℝ} {y : ℝ}
    (hSupport : ∀ᵐ q ∂μ, q ∈ Icc (0:ℝ) 1) (hy : y ≤ 0) :
    isotropicKernelDensity μ y = 0 := by
  have hExp : 1 ≤ Real.exp (-2*y) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hEq : (fun q => ENNReal.ofReal (densityMomentKernel q y)) =ᶠ[ae μ] fun _ => 0 := by
    filter_upwards [hSupport] with q hq
    have hSq : q^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ hq.1 zero_le_one).2 hq.2
    have hSq₁ : q^2 ≤ 1 := by simpa only [one_pow] using hSq
    have hSub : q^2 - Real.exp (-2*y) ≤ 0 := sub_nonpos.mpr (hSq₁.trans hExp)
    rw [densityMomentKernel, Real.sqrt_eq_zero_of_nonpos hSub, mul_zero, ENNReal.ofReal_zero]
  rw [isotropicKernelDensity, lintegral_congr_ae hEq]
  simp

/-- For the classical isotropic radial field equations with regular center,
nontrivial matter and a normalized energy cutoff, the bound is uniform at all
positive radii, including the matter surface and vacuum exterior. -/
theorem isotropic_classical_static_compactness
    {μ : Measure ℝ} [SFinite μ] {m y : ℝ → ℝ} {yInf : ℝ}
    (hm0 : m 0 = 0)
    (hmCont : ContinuousOn m (Ici 0)) (hyCont : ContinuousOn y (Ici 0))
    (hChart : ∀ r > 0, radialCompactness r (m r) < 1)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂μ) ≠ ⊤)
    (hmDeriv : ∀ r > 0, HasDerivAt m (isotropicMassVelocity μ y r) r)
    (hyDeriv : ∀ r > 0, HasDerivAt y (isotropicPotentialVelocity μ m y r) r)
    (hMatter : ∃ r ∈ Ioi 0, 0 < isotropicKernelDensity μ (y r))
    (hSupport : ∀ᵐ q ∂μ, q ∈ Icc (0:ℝ) 1)
    (hyInf : Tendsto y atTop (𝓝 yInf)) (hInfNeg : yInf < 0) :
    ∀ r > 0, radialCompactness r (m r) ≤ 498647/1000000 := by
  let ρ := fun r => isotropicKernelDensity μ (y r)
  have hData (R : ℝ) (hR : 0 < R) := isotropic_radial_primitives_of_classical_odes hR hm0
    (hmCont.mono Icc_subset_Ici_self) (hyCont.mono Icc_subset_Ici_self)
    (fun r hr => hChart r hr.1) hfinite (fun r hr => hmDeriv r hr.1) (fun r hr => hyDeriv r hr.1)
  have hDensityAnti : AntitoneOn ρ (Ioi 0) := by
    intro s hs r hr hsr
    obtain ⟨_, _, hY, _, _, _⟩ := hData r hr
    have hTop : MapsTo y (Icc 0 r) (Iic (y 0)) :=
      fun t ht => hY (left_mem_Icc.mpr hr.le) ht ht.1
    exact isotropic_radial_density_antitoneOn hfinite hY hTop ⟨hs.le, hsr⟩ (right_mem_Icc.mpr hr.le) hsr
  have hVacuum : ∀ᶠ r in atTop, ρ r = 0 := by
    filter_upwards [(tendsto_order.1 hyInf).2 0 hInfNeg] with r hr
    exact isotropic_density_zero_below_cutoff hSupport hr.le
  obtain ⟨R, hR, hInside, hOutside, _⟩ := exists_matter_radius_of_antitone_density
    (fun _ _ => ENNReal.toReal_nonneg) hDensityAnti hMatter hVacuum
  have hmR : ContinuousAt m R := (hmCont R hR.le).continuousAt (Ici_mem_nhds hR)
  have hmNonneg : 0 ≤ m R := by
    obtain ⟨_, hmMono, _, _, _, _⟩ := hData R hR
    simpa only [hm0] using hmMono (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR.le
  have hInterior (r : ℝ) (hr : r ∈ Ioo 0 R) : radialCompactness r (m r) ≤ 498647/1000000 := by
    obtain ⟨hyCenter, _, _, hInt, hMass, hPunctured⟩ := hData r hr.1
    exact isotropic_compactness_at_matter_radius hr.1 hfinite hyCenter (hInside r hr) hInt hMass
      (fun s hs => hChart s hs.1) hPunctured
  have hExteriorMass (r : ℝ) (hr : R ≤ r) :
      m r = m R + ∫ s in R..r, isotropicMassVelocity μ y s := by
    have hrPos := hR.trans_le hr
    obtain ⟨_, _, _, hInt, hMass, _⟩ := hData r hrPos
    have hI₁ : IntervalIntegrable (fun s => ρ s*s^2) volume 0 R := (hData R hR).2.2.2.1
    have hI₂ : IntervalIntegrable (fun s => ρ s*s^2) volume R r := by
      apply hInt.mono_set
      simpa only [uIcc_of_le hr, uIcc_of_le hrPos.le] using Icc_subset_Icc hR.le (le_refl r)
    have hRate : isotropicMassVelocity μ y = fun s => 4*Real.pi*(ρ s*s^2) := by
      funext s
      unfold isotropicMassVelocity scaledRadialMoment ρ
      ring
    rw [hRate, intervalIntegral.integral_const_mul,
      hMass r (right_mem_Icc.mpr hrPos.le), hMass R ⟨hR.le,hr⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
    ring
  exact isotropic_radial_compactness_le_all_of_open_vacuum hR hmR hmNonneg hInterior hOutside hExteriorMass

/-- The cutoff energy profile induces a measure supported on the scaled
unit energy interval. -/
theorem isotropicEnergyMeasure_ae_support (Φ : ℝ → ℝ) :
    ∀ᵐ q ∂isotropicEnergyMeasure Φ, q ∈ Icc (0:ℝ) 1 := by
  have hAE : ae (isotropicEnergyMeasure Φ) ≤ ae (volume.restrict (Ioc (0:ℝ) 1)) :=
    Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
  exact hAE ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hq => Ioc_subset_Icc_self hq)

/-- With the physical energy measure and lapse normalized at infinity,
the regular classical PC-25 equations imply the uniform rational bound. -/
theorem isotropic_energy_profile_static_compactness
    {Φ m y : ℝ → ℝ} {E₀ : ℝ} (hEpos : 0 < E₀) (hEcut : E₀ < 1)
    (hm0 : m 0 = 0)
    (hmCont : ContinuousOn m (Ici 0)) (hyCont : ContinuousOn y (Ici 0))
    (hChart : ∀ r > 0, radialCompactness r (m r) < 1)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0)) ∂isotropicEnergyMeasure Φ) ≠ ⊤)
    (hmDeriv : ∀ r > 0, HasDerivAt m (isotropicMassVelocity (isotropicEnergyMeasure Φ) y r) r)
    (hyDeriv : ∀ r > 0, HasDerivAt y (isotropicPotentialVelocity (isotropicEnergyMeasure Φ) m y r) r)
    (hMatter : ∃ r ∈ Ioi 0, 0 < isotropicKernelDensity (isotropicEnergyMeasure Φ) (y r))
    (hyInf : Tendsto y atTop (𝓝 (Real.log E₀))) :
    ∀ r > 0, radialCompactness r (m r) ≤ 498647/1000000 :=
  isotropic_classical_static_compactness hm0 hmCont hyCont hChart hfinite hmDeriv hyDeriv hMatter
    (isotropicEnergyMeasure_ae_support Φ) hyInf (Real.log_neg hEpos hEcut)

theorem static_compactness_constant_lt_half : (498647:ℝ)/1000000 < 1/2 := by norm_num


end ATUF.PC25

end Portable_ATUF_PC25StaticIsotropic

section PC25PortableStrictBound

namespace ATUF.PC25

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

/-- The portable all-radius strict bound in the normalized classical radial model. -/
theorem isotropic_energy_profile_static_compactness_lt_half
    {Φ m y : ℝ → ℝ} {E₀ : ℝ} (hEpos : 0 < E₀) (hEcut : E₀ < 1)
    (hm0 : m 0 = 0)
    (hmCont : ContinuousOn m (Ici 0)) (hyCont : ContinuousOn y (Ici 0))
    (hChart : ∀ r > 0, radialCompactness r (m r) < 1)
    (hfinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (y 0))
      ∂ isotropicEnergyMeasure Φ) ≠ ⊤)
    (hmDeriv : ∀ r > 0, HasDerivAt m (isotropicMassVelocity (isotropicEnergyMeasure Φ) y r) r)
    (hyDeriv : ∀ r > 0, HasDerivAt y (isotropicPotentialVelocity (isotropicEnergyMeasure Φ) m y r) r)
    (hMatter : ∃ r ∈ Ioi 0, 0 < isotropicKernelDensity (isotropicEnergyMeasure Φ) (y r))
    (hyInf : Tendsto y atTop (𝓝 (Real.log E₀))) :
    ∀ r > 0, radialCompactness r (m r) < 1/2 := by
  intro r hr
  exact (isotropic_energy_profile_static_compactness hEpos hEcut hm0 hmCont hyCont
    hChart hfinite hmDeriv hyDeriv hMatter hyInf r hr).trans_lt static_compactness_constant_lt_half


end ATUF.PC25

end PC25PortableStrictBound


/-! Radial-momentum change of variables for the normalized isotropic moments. -/

open MeasureTheory Set
open scoped ENNReal

namespace ATUF.PC25

noncomputable section

private def radialEnergy (p : ℝ) : ℝ := Real.sqrt (1+p^2)

private theorem radialEnergy_pos (p : ℝ) : 0 < radialEnergy p := by
  unfold radialEnergy
  positivity

private theorem radialEnergy_sq (p : ℝ) : radialEnergy p ^ 2 = 1+p^2 :=
  Real.sq_sqrt (by positivity)

private theorem radialEnergy_derivative (p : ℝ) :
    HasDerivAt radialEnergy (p/radialEnergy p) p := by
  have hSq : HasDerivAt (fun x : ℝ => x^2) (2*p) p := by
    simpa using (hasDerivAt_id' p).fun_pow 2
  have h : HasDerivAt (fun x : ℝ => 1+x^2) (2*p) p := by
    simpa using (hasDerivAt_const p (1:ℝ)).fun_add hSq
  have h' : HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2))
      ((2*p)/(2*Real.sqrt (1+p^2))) p :=
    h.sqrt (show 1+p^2 ≠ 0 by positivity)
  have hs : Real.sqrt (1+p^2) ≠ 0 := (radialEnergy_pos p).ne'
  have heq : (2*p)/(2*Real.sqrt (1+p^2)) = p/Real.sqrt (1+p^2) := by
    field_simp [hs]
  change HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2)) (p/Real.sqrt (1+p^2)) p
  rwa [heq] at h'

private theorem normalizedEnergy_derivative (c p : ℝ) :
    HasDerivAt (fun p => c*radialEnergy p) (c*p/radialEnergy p) p := by
  convert (radialEnergy_derivative p).const_mul c using 1
  rw [mul_div_assoc]

private theorem normalizedEnergy_image {c : ℝ} (hc : 0 < c) :
    (fun p => c*radialEnergy p) '' Ioi 0 = Ioi c := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp' : 0 < p := hp
    have hE : 1 < radialEnergy p := by
      by_contra! h
      have hsq := mul_nonneg (sub_nonneg.mpr h) (add_nonneg zero_le_one (radialEnergy_pos p).le)
      nlinarith [radialEnergy_sq p, sq_pos_of_pos hp']
    simpa using mul_lt_mul_of_pos_left hE hc
  · intro hq
    have hq' : c < q := hq
    have hquot : 1 < q/c := (lt_div_iff₀ hc).2 (by simpa using hq')
    have hrad : 0 < (q/c)^2-1 := by nlinarith
    refine ⟨Real.sqrt ((q/c)^2-1), Real.sqrt_pos.2 hrad, ?_⟩
    have hE : radialEnergy (Real.sqrt ((q/c)^2-1)) = q/c := by
      unfold radialEnergy
      rw [Real.sq_sqrt hrad.le, show 1 + ((q/c)^2-1) = (q/c)^2 by ring,
        Real.sqrt_sq (by linarith)]
    change c*radialEnergy (Real.sqrt ((q/c)^2-1)) = q
    rw [hE]
    field_simp

private theorem normalizedEnergy_injOn {c : ℝ} (hc : 0 < c) :
    InjOn (fun p => c*radialEnergy p) (Ioi 0) := by
  intro p hp q hq h
  have hE : radialEnergy p = radialEnergy q := mul_left_cancel₀ hc.ne' h
  have hp' : 0 < p := hp
  have hq' : 0 < q := hq
  have heq := radialEnergy_sq p
  rw [hE, radialEnergy_sq q] at heq
  have hz : (p-q)*(p+q) = 0 := by nlinarith only [heq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

private theorem cutoffMomentumSquared_mul_radialEnergy (y p : ℝ) :
    cutoffMomentumSquared y (Real.exp (-y)*radialEnergy p) = (Real.exp (-y)*p)^2 := by
  unfold cutoffMomentumSquared
  rw [mul_pow, radialEnergy_sq p, mul_pow]
  ring

private theorem scale_energy (y : ℝ) :
    Real.exp (4*y)*(Real.exp (-y))^4 = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  convert Real.exp_zero using 1
  push_cast
  ring

private theorem weighted_energy_density_convert (Φ : ℝ → ℝ) (y : ℝ)
    {p : ℝ} (hp : p ∈ Ioi (0:ℝ)) :
    |Real.exp (-y)*p/radialEnergy p| •
      (Real.exp (4*y) * (cutoffProfileKernel Φ y (Real.exp (-y)*radialEnergy p) *
        (Real.exp (-y)*radialEnergy p)^2)) =
      p^2*radialEnergy p*Φ (Real.exp (-y)*radialEnergy p) := by
  have hp' : 0 ≤ p := hp.le
  have hmul : 0 ≤ Real.exp (-y)*p := by positivity
  have hE := (radialEnergy_pos p).ne'
  rw [abs_of_nonneg (div_nonneg hmul (radialEnergy_pos p).le), smul_eq_mul,
    cutoffProfileKernel, cutoffMomentumSquared_mul_radialEnergy,
    Real.sqrt_sq hmul]
  calc
    _ = (Real.exp (4*y)*Real.exp (-y)^4) *
          (p^2*radialEnergy p*Φ (Real.exp (-y)*radialEnergy p)) := by
        field_simp
    _ = _ := by rw [scale_energy, one_mul]

private theorem weighted_energy_pressure_convert (Φ : ℝ → ℝ) (y : ℝ)
    {p : ℝ} (hp : p ∈ Ioi (0:ℝ)) :
    |Real.exp (-y)*p/radialEnergy p| •
      (Real.exp (4*y) * (cutoffProfileKernel Φ y (Real.exp (-y)*radialEnergy p) *
        cutoffMomentumSquared y (Real.exp (-y)*radialEnergy p))) =
      p^4/radialEnergy p*Φ (Real.exp (-y)*radialEnergy p) := by
  have hp' : 0 ≤ p := hp.le
  have hmul : 0 ≤ Real.exp (-y)*p := by positivity
  rw [abs_of_nonneg (div_nonneg hmul (radialEnergy_pos p).le), smul_eq_mul,
    cutoffProfileKernel, cutoffMomentumSquared_mul_radialEnergy,
    Real.sqrt_sq hmul]
  calc
    _ = (Real.exp (4*y)*Real.exp (-y)^4) *
          (p^4/radialEnergy p*Φ (Real.exp (-y)*radialEnergy p)) := by ring
    _ = _ := by rw [scale_energy, one_mul]

private theorem normalizedEnergy_integral_change (y : ℝ) (g : ℝ → ℝ) :
    (∫ q in Ioi (Real.exp (-y)), g q) =
      ∫ p in Ioi (0:ℝ), |Real.exp (-y)*p/radialEnergy p| •
        g (Real.exp (-y)*radialEnergy p) := by
  rw [← normalizedEnergy_image (Real.exp_pos (-y))]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun p _ => (normalizedEnergy_derivative (Real.exp (-y)) p).hasDerivWithinAt)
    (normalizedEnergy_injOn (Real.exp_pos (-y))) g

private theorem cutoff_integral_of_above_zero {c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ q > 1, g q = 0) :
    (∫ q in Ioi c, g q) = ∫ q in Ioc c 1, g q := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun q hq => hq.1) ?_
  intro q hq
  exact hg q (lt_of_not_ge (fun h => hq.2 ⟨hq.1,h⟩))

/-- The cutoff energy density is the integral in the original nonnegative radial momentum. -/
theorem isotropicKernelDensity_eq_radialMomentum (Φ : ℝ → ℝ)
    (hΦ : Measurable Φ) (hΦ₀ : ∀ q, 0 ≤ Φ q) (hcut : ∀ q > 1, Φ q = 0) (y : ℝ) :
    isotropicKernelDensity (isotropicEnergyMeasure Φ) y =
      4*Real.pi*∫ p in Ici (0:ℝ), p^2*Real.sqrt (1+p^2)*Φ (Real.exp (-y)*Real.sqrt (1+p^2)) := by
  rw [isotropic_energy_density_formula Φ hΦ hΦ₀, integral_Ici_eq_integral_Ioi, mul_assoc,
    ← integral_const_mul]
  change 4*Real.pi*(∫ q in Ioc (Real.exp (-y)) 1,
    Real.exp (4*y)*(cutoffProfileKernel Φ y q*q^2)) =
    4*Real.pi*(∫ p in Ioi (0:ℝ), p^2*radialEnergy p*Φ (Real.exp (-y)*radialEnergy p))
  congr 1
  rw [← cutoff_integral_of_above_zero (fun q hq => by simp [cutoffProfileKernel,hcut q hq]),
    normalizedEnergy_integral_change]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hp => weighted_energy_density_convert Φ y hp)

/-- The cutoff energy pressure is the integral in the original nonnegative radial momentum. -/
theorem isotropicKernelPressure_eq_radialMomentum (Φ : ℝ → ℝ)
    (hΦ : Measurable Φ) (hΦ₀ : ∀ q, 0 ≤ Φ q) (hcut : ∀ q > 1, Φ q = 0) (y : ℝ) :
    isotropicKernelPressure (isotropicEnergyMeasure Φ) y =
      (4*Real.pi/3)*∫ p in Ici (0:ℝ),
        p^4/Real.sqrt (1+p^2)*Φ (Real.exp (-y)*Real.sqrt (1+p^2)) := by
  have h := isotropic_energy_pressure_formula Φ hΦ hΦ₀ y
  rw [integral_Ici_eq_integral_Ioi]
  have h' : (∫ q in Ioc (Real.exp (-y)) 1,
      Real.exp (4*y)*(cutoffProfileKernel Φ y q*cutoffMomentumSquared y q)) =
      ∫ p in Ioi (0:ℝ), p^4/radialEnergy p*Φ (Real.exp (-y)*radialEnergy p) := by
    rw [← cutoff_integral_of_above_zero (fun q hq => by simp [cutoffProfileKernel,hcut q hq]),
      normalizedEnergy_integral_change]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hp => weighted_energy_pressure_convert Φ y hp)
  rw [integral_const_mul] at h'
  change _ = (4*Real.pi/3)*∫ p in Ioi (0:ℝ),
    p^4/radialEnergy p*Φ (Real.exp (-y)*radialEnergy p)
  rw [← h']
  linarith only [h]

private theorem normalizedEnergy_integrable_change (y : ℝ) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (Real.exp (-y))) ↔
      IntegrableOn (fun p => |Real.exp (-y)*p/radialEnergy p| •
        g (Real.exp (-y)*radialEnergy p)) (Ioi (0:ℝ)) := by
  rw [← normalizedEnergy_image (Real.exp_pos (-y))]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun p _ => (normalizedEnergy_derivative (Real.exp (-y)) p).hasDerivWithinAt)
    (normalizedEnergy_injOn (Real.exp_pos (-y))) g

set_option maxHeartbeats 800000 in
/-- Finite original radial density implies finiteness of the corresponding nonnegative
energy kernel. For this one-way implication no upper cutoff of the profile is needed. -/
theorem densityMomentKernel_finite_of_radialMomentum (Φ : ℝ → ℝ)
    (hΦ : Measurable Φ) (hΦ₀ : ∀ q, 0 ≤ Φ q) (y : ℝ)
    (hRadial : IntegrableOn (fun p : ℝ =>
      p^2*Real.sqrt (1+p^2)*Φ (Real.exp (-y)*Real.sqrt (1+p^2))) (Ici 0)) :
    (∫⁻ q, ENNReal.ofReal (densityMomentKernel q y) ∂isotropicEnergyMeasure Φ) ≠ ∞ := by
  let g : ℝ → ℝ := fun q => Real.exp (4*y)*(cutoffProfileKernel Φ y q*q^2)
  have hRadial' := hRadial.mono_set (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)
  have hg : IntegrableOn g (Ioi (Real.exp (-y))) :=
    (normalizedEnergy_integrable_change y g).mpr
      (hRadial'.congr_fun (fun p hp => (weighted_energy_density_convert Φ y hp).symm)
        measurableSet_Ioi)
  have hEq : EqOn ((Ioi (Real.exp (-y))).indicator g) g (Ioc 0 1) := by
    intro q hq
    by_cases hqc : q ∈ Ioi (Real.exp (-y))
    · exact indicator_of_mem hqc g
    · have hz : (Ioi (Real.exp (-y))).indicator g q = 0 := by simp [hqc]
      change (Ioi (Real.exp (-y))).indicator g q = g q
      rw [hz]
      dsimp only [g]
      have hle : q ≤ Real.exp (-y) := le_of_not_gt hqc
      have hq0 : 0 < q := hq.1
      have hrad : cutoffMomentumSquared y q ≤ 0 := by
        unfold cutoffMomentumSquared
        nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
          (add_nonneg (Real.exp_nonneg (-y)) hq0.le)]
      unfold cutoffProfileKernel
      rw [Real.sqrt_eq_zero_of_nonpos hrad]
      ring
  have hf : Integrable ((Ioi (Real.exp (-y))).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hQ : IntegrableOn g (Ioc (0:ℝ) 1) :=
    hf.integrableOn.congr_fun hEq measurableSet_Ioc
  have hweight : Measurable (fun q => ENNReal.ofReal (4*Real.pi*Φ q)) := by fun_prop
  have hWeighted : Integrable (fun q => densityMomentKernel q y) (isotropicEnergyMeasure Φ) := by
    unfold isotropicEnergyMeasure
    apply (integrable_withDensity_iff_integrable_smul' hweight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    refine (hQ.const_mul (4*Real.pi)).congr (ae_of_all _ fun q => ?_)
    change (4*Real.pi)*g q =
      (ENNReal.ofReal (4*Real.pi*Φ q)).toReal • densityMomentKernel q y
    rw [ENNReal.toReal_ofReal (by have := hΦ₀ q; positivity), smul_eq_mul]
    have hr : q^2-Real.exp (-2*y) = cutoffMomentumSquared y q := by
      unfold cutoffMomentumSquared
      rw [show -2*y = (2:ℕ)*(-y) by push_cast; ring, Real.exp_nat_mul]
    dsimp only [g]
    rw [densityMomentKernel, hr, cutoffProfileKernel]
    ring
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => by
    unfold densityMomentKernel
    positivity)).mp hWeighted.2).ne

end
end ATUF.PC25

#print axioms ATUF.PC25.isotropicKernelDensity_eq_radialMomentum
#print axioms ATUF.PC25.isotropicKernelPressure_eq_radialMomentum
#print axioms ATUF.PC25.densityMomentKernel_finite_of_radialMomentum

namespace PhysicsCommons.PC000025

open ATUF.PC25 MeasureTheory
open scoped ENNReal

noncomputable section

private theorem normalized_profile_energy {E₀ : ℝ} (hE₀ : 0 < E₀) (m z : ℝ) :
    E₀ * (Real.exp (-(Real.log E₀-m))*z) = Real.exp m*z := by
  rw [neg_sub, Real.exp_sub, Real.exp_log hE₀]
  field_simp

theorem official_moments_eq_kernel {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (r : ℝ) :
    density φ μ r = isotropicKernelDensity (isotropicEnergyMeasure (fun q => φ (E₀*q)))
        (Real.log E₀-μ r) ∧
    pressure φ μ r = isotropicKernelPressure (isotropicEnergyMeasure (fun q => φ (E₀*q)))
        (Real.log E₀-μ r) := by
  have hE₀ : 0 < E₀ := state.cutoff_in_unit_interval.1
  have hΦ : Measurable (fun q => φ (E₀*q)) :=
    state.measurable_profile.comp (by fun_prop)
  have hΦ₀ (q : ℝ) : 0 ≤ φ (E₀*q) := state.nonnegative_profile _
  have hcut (q : ℝ) (hq : 1 < q) : φ (E₀*q) = 0 := by
    apply state.above_cutoff
    simpa only [mul_one] using mul_lt_mul_of_pos_left hq hE₀
  constructor
  · rw [isotropicKernelDensity_eq_radialMomentum _ hΦ hΦ₀ hcut]
    simp only [density, densityIntegrand, particleEnergy, localEnergy, normalized_profile_energy hE₀]
  · rw [isotropicKernelPressure_eq_radialMomentum _ hΦ hΦ₀ hcut]
    simp only [pressure, pressureIntegrand, particleEnergy, localEnergy, normalized_profile_energy hE₀]

theorem official_density_kernel_finite {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (Real.log E₀-μ r))
      ∂isotropicEnergyMeasure (fun q => φ (E₀*q))) ≠ ∞ := by
  have hE₀ : 0 < E₀ := state.cutoff_in_unit_interval.1
  apply densityMomentKernel_finite_of_radialMomentum
  · exact state.measurable_profile.comp (by fun_prop)
  · exact fun q => state.nonnegative_profile _
  · have hEq :
        (fun p : ℝ => p^2*Real.sqrt (1+p^2) *
          φ (E₀*(Real.exp (-(Real.log E₀-μ r))*Real.sqrt (1+p^2)))) =
        densityIntegrand φ μ r := by
      funext p
      simp only [normalized_profile_energy hE₀, densityIntegrand, particleEnergy, localEnergy]
    rw [hEq]
    exact state.density_integrable r hr

end

end PhysicsCommons.PC000025

#print axioms PhysicsCommons.PC000025.official_moments_eq_kernel
#print axioms PhysicsCommons.PC000025.official_density_kernel_finite

namespace PhysicsCommons.PC000025

open Filter MeasureTheory Set
open scoped ENNReal Topology
open ATUF.PC25

private theorem mass_integrand_continuousOn {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) :
    ContinuousOn (massIntegrand φ μ) (Ici 0) :=
  state.continuous_density.mul (continuous_id.pow 2).continuousOn

private theorem mass_continuousOn {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) : ContinuousOn (mass φ μ) (Ici 0) := by
  intro r hr
  have hr' : 0 ≤ r := hr
  have hB : 0 ≤ r + 1 := by linarith
  have hInt : IntegrableOn (massIntegrand φ μ) (uIcc 0 (r + 1)) :=
    state.finite_mass.mono_set (by rw [uIcc_of_le hB]; exact fun _ h => h.1)
  have hOn : ContinuousOn (mass φ μ) (uIcc 0 (r + 1)) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hInt)
  have hAt := hOn r (show r ∈ uIcc 0 (r + 1) by rw [uIcc_of_le hB]; exact ⟨hr', by linarith⟩)
  apply hAt.mono_of_mem_nhdsWithin
  rw [uIcc_of_le hB, ← Ici_inter_Iic]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

private theorem mass_derivative {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mass φ μ) (4 * Real.pi * (density φ μ r * r ^ 2)) r := by
  have hInt : IntervalIntegrable (massIntegrand φ μ) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr
      (state.finite_mass.mono_set fun _ h => h.1)
  have hOn := mass_integrand_continuousOn state
  have hMeas : StronglyMeasurableAtFilter (massIntegrand φ μ) (𝓝 r) volume :=
    (hOn.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr
  have hAt := (hOn r hr.le).continuousAt (Ici_mem_nhds hr)
  exact (intervalIntegral.integral_hasDerivAt_right hInt hMeas hAt).const_mul (4 * Real.pi)

private theorem positive_density_somewhere {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) : ∃ r ∈ Ioi (0 : ℝ), 0 < density φ μ r := by
  by_contra! h
  have hInt : (∫ r in Ici (0 : ℝ), massIntegrand φ μ r) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ici
    intro r hr
    have hr' : 0 ≤ r := hr
    rcases hr'.eq_or_lt with hr₀ | hpos
    · simp [← hr₀, massIntegrand]
    · exact mul_nonpos_of_nonpos_of_nonneg (h r hpos) (sq_nonneg r)
  have hp : 0 ≤ 4 * Real.pi := by positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp hInt)) state.positive_mass

/-- The official radial state reduces to the normalized compactness theorem once
both physical moment identities and finiteness of the central moment are supplied. -/
theorem isotropic_compactness_lt_half_of_normalized_moments {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀)
    (hDensity : ∀ r ≥ 0, density φ μ r =
      isotropicKernelDensity (isotropicEnergyMeasure (fun q => φ (E₀ * q))) (Real.log E₀ - μ r))
    (hPressure : ∀ r ≥ 0, pressure φ μ r =
      isotropicKernelPressure (isotropicEnergyMeasure (fun q => φ (E₀ * q))) (Real.log E₀ - μ r))
    (hFinite : (∫⁻ q, ENNReal.ofReal (densityMomentKernel q (Real.log E₀ - μ 0))
      ∂ isotropicEnergyMeasure (fun q => φ (E₀ * q))) ≠ ⊤)
    {r : ℝ} (hr : 0 < r) : compactness φ μ r < (1 / 2 : ℝ) := by
  let y := fun s => Real.log E₀ - μ s
  let Φ := fun q => φ (E₀ * q)
  have hm0 : mass φ μ 0 = 0 := by simp [mass]
  have hyCont : ContinuousOn y (Ici 0) := continuousOn_const.sub state.continuous_lapse_exponent
  have hChart (s : ℝ) (hs : 0 < s) : radialCompactness s (mass φ μ s) < 1 :=
    sub_pos.mp (state.positive_radial_metric s hs)
  have hmDeriv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (mass φ μ) (isotropicMassVelocity (isotropicEnergyMeasure Φ) y s) s := by
    unfold isotropicMassVelocity scaledRadialMoment
    rw [← hDensity s hs.le]
    convert mass_derivative state hs using 1
    ring
  have hyDeriv (s : ℝ) (hs : 0 < s) :
      HasDerivAt y (isotropicPotentialVelocity (isotropicEnergyMeasure Φ) (mass φ μ) y s) s := by
    have hl := (state.lapse_equation s hs).const_sub (Real.log E₀)
    unfold isotropicPotentialVelocity
    rw [← hPressure s hs.le, neg_div]
    exact hl
  have hMatter : ∃ s ∈ Ioi 0, 0 < isotropicKernelDensity (isotropicEnergyMeasure Φ) (y s) := by
    obtain ⟨s, hs, hp⟩ := positive_density_somewhere state
    exact ⟨s, hs, (hDensity s (le_of_lt hs)).symm ▸ hp⟩
  have hyInf : Tendsto y atTop (𝓝 (Real.log E₀)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub state.asymptotically_flat
  exact isotropic_energy_profile_static_compactness_lt_half state.cutoff_in_unit_interval.1
    state.cutoff_in_unit_interval.2 hm0 (mass_continuousOn state) hyCont hChart hFinite
    hmDeriv hyDeriv hMatter hyInf r hr

#print axioms isotropic_compactness_lt_half_of_normalized_moments

end PhysicsCommons.PC000025


open PhysicsCommons.PC000025 in
theorem isotropic_compactness_lt_half {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) {r : ℝ} (hr : 0 < r) :
    compactness φ μ r < (1 / 2 : ℝ) := by
  exact isotropic_compactness_lt_half_of_normalized_moments state
    (fun s _ => (official_moments_eq_kernel state s).1)
    (fun s _ => (official_moments_eq_kernel state s).2)
    (official_density_kernel_finite state (r := 0) le_rfl) hr

#print axioms isotropic_compactness_lt_half
