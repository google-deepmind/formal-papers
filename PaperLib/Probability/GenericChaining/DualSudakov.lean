/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gaussian Shift Inequality, Dual Sudakov Minoration, and Maximal Inequalities

This module develops three foundational Gaussian tools on an arbitrary finite-dimensional real
inner product space `E` equipped with the standard Gaussian probability measure `stdGaussian E`:

1. **Gaussian shift lower bound for symmetric sets** (Cameron–Martin density identity and AM–GM
   averaging): for every measurable set `K : Set E` symmetric under negation
   (`∀ x ∈ K, -x ∈ K`) and every shift `y : E`,
   `exp (-‖y‖² / 2) * (stdGaussian E).real K ≤ (stdGaussian E).real (y +ᵥ K)`.
2. **Pajor–Tomczak-Jaegermann dual Sudakov minoration** (packing and covering bounds): for any
   seminorm `p : Seminorm ℝ E`, any `ε > 0`, and any finite `2 ε`-separated subset `F` of the
   unit Euclidean ball, `|F| ≤ 2 exp (2 (𝔼[p(g)] / ε)²)` (with general parametric bound for
   every `α > 1`). Maximal separated nets yield explicit covering sets in
   `Metric.closedBall (0 : E) 1` at arbitrary scale `ε > 0`, arbitrary cardinality budget
   `N ≥ 2`, and the dyadic entropy scale `2 ^ (2 ^ h)` with covering radius
   `2 √6 · 2 ^ (-h / 2) · 𝔼[p(g)]`.
3. **Gaussian maximum upper bounds (first and second moments)**: for any finite nonempty family
   of vectors `(a_i)_{i ∈ s}` in `E` with `‖a_i‖ ≤ M`, the standard Gaussian projections
   `⟪a_i, g⟫` are `‖a_i‖²`-sub-Gaussian and satisfy
   `𝔼[max_{i ∈ s} |⟪a_i, g⟫|] ≤ √(2 log (2 |s|)) · M` and
   `𝔼[(max_{i ∈ s} |⟪a_i, g⟫|)²] ≤ (8 / 3) log (2 |s|) · M²`,
   along with sharp `2 ≤ |s|` specializations and zero-defaulted forms valid for empty sets.

## Main declarations

- `ProbabilityTheory.stdGaussian_vadd_eq_lintegral`: Cameron–Martin shift identity for measurable
  sets under `stdGaussian E`.
- `ProbabilityTheory.exp_neg_norm_sq_div_two_mul_stdGaussian_le_vadd`,
  `ProbabilityTheory.exp_neg_norm_sq_div_two_mul_stdGaussian_real_le_vadd`:
  Gaussian shift lower bound for measurable symmetric sets in `ℝ≥0∞` and `ℝ`.
- `ProbabilityTheory.integral_seminorm_stdGaussian_eq_zero_iff`,
  `ProbabilityTheory.integral_seminorm_stdGaussian_pos_iff`: vanishing and positivity of
  `∫ g, p g ∂stdGaussian E` characterized by `p = 0`.
- `ProbabilityTheory.dual_sudakov_packing_card_le_param`,
  `ProbabilityTheory.dual_sudakov_packing_card_le`,
  `ProbabilityTheory.dual_sudakov_packing_card_le_of_le`:
  dual Sudakov packing bounds for separated finite subsets of the unit Euclidean ball.
- `ProbabilityTheory.dual_sudakov_exists_finset_cover_of_pos`,
  `ProbabilityTheory.dual_sudakov_exists_cover_card_le`,
  `ProbabilityTheory.dual_sudakov_exists_cover`:
  existence of finite `p`-covers of the unit Euclidean ball at scale `ε > 0`, cardinality budget
  `N ≥ 2`, and dyadic entropy level `2 ^ (2 ^ h)`.
- `ProbabilityTheory.hasSubgaussianMGF_inner_stdGaussian`: sub-Gaussian MGF of linear observables
  `g ↦ ⟪a, g⟫_ℝ` under `stdGaussian E`.
- `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one`,
  `ProbabilityTheory.integral_exp_mul_sq_gaussianReal_zero_one`:
  quadratic exponential moment of the standard real Gaussian for `c < 1 / 2`.
- `ProbabilityTheory.integrable_sup'_abs_inner_stdGaussian`,
  `ProbabilityTheory.integrable_sup'_abs_inner_sq_stdGaussian`,
  `ProbabilityTheory.integral_sup'_abs_inner_indexed_le`,
  `ProbabilityTheory.integral_sup'_abs_inner_indexed_le_of_two_le_card`,
  `ProbabilityTheory.integral_sup'_abs_inner_indexed_sq_le`,
  `ProbabilityTheory.integral_sup'_abs_inner_indexed_sq_le_of_two_le_card`,
  `ProbabilityTheory.integral_sup'_abs_inner_le`,
  `ProbabilityTheory.integral_sup'_abs_inner_le_of_two_le_card`,
  `ProbabilityTheory.integral_sup'_abs_inner_sq_le`,
  `ProbabilityTheory.integral_sup'_abs_inner_sq_le_of_two_le_card`,
  `ProbabilityTheory.integral_abs_inner_max_le`,
  `ProbabilityTheory.integral_abs_inner_max_sq_le`:
  first- and second-moment upper bounds for maxima of Gaussian linear observables.
- `ProbabilityTheory.exists_stdGaussian_shift_witness_fin_two`,
  `ProbabilityTheory.exists_dual_sudakov_witness_fin_two`,
  `ProbabilityTheory.exists_dual_sudakov_cover_empty`:
  concrete non-vacuity and zero-dimensional witnesses on `EuclideanSpace ℝ (Fin 2)` and
  `EuclideanSpace ℝ Empty`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian Shift Lower Bound -/

section ShiftBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Cameron–Martin translation identity for sets under `stdGaussian E`: the standard Gaussian
measure of a translated measurable set `y +ᵥ K` equals the integral over `K` of the exponential
tilting density `exp (-‖y‖² / 2 - ⟪x, y⟫)`. -/
theorem stdGaussian_vadd_eq_lintegral {K : Set E} (hK : MeasurableSet K) (y : E) :
    stdGaussian E (y +ᵥ K) =
      ∫⁻ x in K, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫))
        ∂stdGaussian E := by
  let c : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let φ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))
  have hφ_meas : Measurable φ :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have hpre : (fun x : E ↦ y + x) ⁻¹' (y +ᵥ K) = K := by
    ext x
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ by simpa [add_left_cancel hzx] using hz,
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hnorm : ∀ x : E,
      ‖y + x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := fun x ↦ by
    rw [norm_add_sq_real, real_inner_comm]
  have hfactor : ∀ x : E,
      φ (y + x) = ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫)) * φ x := fun x ↦ by
    dsimp only [φ]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [show -‖y + x‖ ^ 2 / 2 = (-‖y‖ ^ 2 / 2 - ⟪x, y⟫) + (-‖x‖ ^ 2 / 2) by
      rw [hnorm x]; ring, Real.exp_add]
    ring
  have hchg : ∫⁻ z in (y +ᵥ K), φ z ∂(volume : Measure E) =
      ∫⁻ x in K, φ (y + x) ∂(volume : Measure E) := by
    have h := (measurePreserving_add_left (volume : Measure E) y).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft y) φ (y +ᵥ K)
    simpa [hpre] using h.symm
  have hwt :
      ∫⁻ x in K, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫))
          ∂(volume.withDensity φ) =
        ∫⁻ x in K, φ x * ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫))
          ∂(volume : Measure E) :=
    setLIntegral_withDensity_eq_setLIntegral_mul _ hφ_meas
      (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))) hK
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ (hK.const_vadd y), hchg]
  simp_rw [hfactor]
  rw [hwt]
  exact setLIntegral_congr_fun hK fun x _ ↦ mul_comm _ _

private lemma two_le_exp_neg_add_exp (t : ℝ) : 2 ≤ Real.exp (-t) + Real.exp t := by
  have hpos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg]
  have hmul : 2 * Real.exp t ≤ 1 + Real.exp t * Real.exp t := by
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have hdiv := div_le_div_of_nonneg_right hmul hpos.le
  field_simp [hpos.ne'] at hdiv ⊢
  linarith

/-- **Gaussian shift lower bound for symmetric sets (`ℝ≥0∞` form).** Translating a measurable
negation-symmetric set `K` by `y` reduces its standard Gaussian measure by at most the factor
`exp (-‖y‖² / 2)`. -/
theorem exp_neg_norm_sq_div_two_mul_stdGaussian_le_vadd {K : Set E} (hK : MeasurableSet K)
    (hKsym : ∀ x ∈ K, -x ∈ K) (y : E) :
    ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) * stdGaussian E K ≤
      stdGaussian E (y +ᵥ K) := by
  have hneg_pre : (fun x : E ↦ -x) ⁻¹' K = K := by
    ext x
    exact ⟨fun hx ↦ by simpa using hKsym (-x) hx, fun hx ↦ hKsym x hx⟩
  have hmp_neg : MeasurePreserving (fun x : E ↦ -x) (stdGaussian E) (stdGaussian E) :=
    ⟨measurable_neg, IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian⟩
  have hshift := stdGaussian_vadd_eq_lintegral hK y
  have hneg_int : stdGaussian E (y +ᵥ K) =
      ∫⁻ x in K, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 + ⟪x, y⟫))
        ∂stdGaussian E := by
    have h := hmp_neg.setLIntegral_comp_preimage_emb measurableEmbedding_neg
      (fun x ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫))) K
    rw [hneg_pre] at h
    rw [hshift, ← h]
    exact setLIntegral_congr_fun hK fun x _ ↦ by simp [sub_eq_add_neg]
  have hdouble : (2 : ℝ≥0∞) * stdGaussian E (y +ᵥ K) =
      ∫⁻ x in K, (ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫)) +
        ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 + ⟪x, y⟫))) ∂stdGaussian E := by
    rw [two_mul, hshift, lintegral_add_left]
    · congr 1
      rw [← hshift, hneg_int]
    · exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have hpt : ∀ x : E,
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) ≤
        ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫)) +
          ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2 + ⟪x, y⟫)) := by
    intro x
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hexp :
        Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫) + Real.exp (-‖y‖ ^ 2 / 2 + ⟪x, y⟫) =
          Real.exp (-‖y‖ ^ 2 / 2) * (Real.exp (-⟪x, y⟫) + Real.exp ⟪x, y⟫) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    rw [hexp, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (two_le_exp_neg_add_exp ⟪x, y⟫) (Real.exp_nonneg _)
  have hbound :
      (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)) * stdGaussian E K) ≤
        (2 : ℝ≥0∞) * stdGaussian E (y +ᵥ K) := by
    rw [← mul_assoc, ← setLIntegral_const, hdouble]
    exact lintegral_mono hpt
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hbound

/-- **Gaussian shift lower bound for symmetric sets (`Measure.real` form).** For any measurable
negation-symmetric set `K : Set E` and any `y : E`,
`exp (-‖y‖² / 2) * (stdGaussian E).real K ≤ (stdGaussian E).real (y +ᵥ K)`. -/
theorem exp_neg_norm_sq_div_two_mul_stdGaussian_real_le_vadd {K : Set E} (hK : MeasurableSet K)
    (hKsym : ∀ x ∈ K, -x ∈ K) (y : E) :
    Real.exp (-‖y‖ ^ 2 / 2) * (stdGaussian E).real K ≤ (stdGaussian E).real (y +ᵥ K) := by
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _)
    (exp_neg_norm_sq_div_two_mul_stdGaussian_le_vadd hK hKsym y)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  simpa [Measure.real] using hreal

end ShiftBound

/-! ### 2. Support and Positivity of Gaussian Seminorm Expectations -/

section SeminormSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian expectation of a seminorm `p` vanishes if and only if `p = 0`. -/
theorem integral_seminorm_stdGaussian_eq_zero_iff (p : Seminorm ℝ E) :
    (∫ g, p g ∂stdGaussian E = 0) ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hae : (fun g ↦ p g) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun g ↦ apply_nonneg p g)
      p.integrable_seminorm_stdGaussian).mp h
  ext x
  by_contra hx
  have hpos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hx)
  have hopen : IsOpen {z : E | 0 < p z} :=
    isOpen_lt continuous_const p.continuous_of_finiteDimensional
  have hmem : x ∈ (stdGaussian E).support := by
    rw [TauCeti.Probability.support_stdGaussian E]; trivial
  have hpos_meas : 0 < stdGaussian E {z : E | 0 < p z} :=
    (Measure.mem_support_iff_forall x).mp hmem _ (hopen.mem_nhds hpos)
  exact hpos_meas.ne' (measure_mono_null (fun _ hz ↦ ne_of_gt hz) (ae_iff.mp hae))

/-- The standard Gaussian expectation of a seminorm `p` is strictly positive if and only if
`p ≠ 0`. -/
theorem integral_seminorm_stdGaussian_pos_iff (p : Seminorm ℝ E) :
    (0 < ∫ g, p g ∂stdGaussian E) ↔ p ≠ 0 := by
  have hnn : 0 ≤ ∫ g, p g ∂stdGaussian E := integral_nonneg fun g ↦ apply_nonneg p g
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm,
    not_iff_not, integral_seminorm_stdGaussian_eq_zero_iff]

end SeminormSupport

/-! ### 3. Dual Sudakov Packing and Covering Bounds -/

section DualSudakov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dual Sudakov packing bound (parametric form).** For any seminorm `p : Seminorm ℝ E`,
parameter `α > 1`, scale `ε > 0`, and finite `2 ε`-separated subset `F` of the unit Euclidean
ball, `|F| ≤ (α / (α - 1)) * exp ((α² / 2) * (𝔼[p(g)] / ε)²)`. -/
theorem dual_sudakov_packing_card_le_param (p : Seminorm ℝ E) {F : Finset E}
    (hball : ∀ x ∈ F, ‖x‖ ≤ 1) {ε α : ℝ} (hε : 0 < ε) (hα : 1 < α)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ε ≤ p (x - y)) :
    (F.card : ℝ) ≤
      (α / (α - 1)) * Real.exp (α ^ 2 / 2 * ((∫ g, p g ∂stdGaussian E) / ε) ^ 2) := by
  set μp : ℝ := ∫ g, p g ∂stdGaussian E
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  by_cases hp : p = 0
  · subst hp
    have hcard : F.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      have := hsep x hx y hy hxy
      simp at this; linarith
    have h1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hα1 : 1 ≤ α / (α - 1) := (one_le_div hα_sub).mpr (by linarith)
    have hμ0 : μp = 0 := by simp [μp]
    rw [hμ0]; simpa using h1.trans hα1
  have hμp : 0 < μp := (integral_seminorm_stdGaussian_pos_iff p).mpr hp
  set t : ℝ := α * μp / ε
  have ht : 0 < t := by positivity
  let K : Set E := {z : E | p z < t * ε}
  have hK_meas : MeasurableSet K :=
    (isOpen_lt p.continuous_of_finiteDimensional continuous_const).measurableSet
  have hK_sym : ∀ z ∈ K, -z ∈ K := fun z hz ↦ by simpa [K, map_neg_eq_map] using hz
  have hr : t * ε = α * μp := by dsimp only [t]; field_simp [hε.ne']
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z ↦ apply_nonneg p z)
    p.integrable_seminorm_stdGaussian (α * μp)
  have htail : (stdGaussian E).real {z : E | α * μp ≤ p z} ≤ 1 / α :=
    (le_div_iff₀ (zero_lt_one.trans hα)).mpr (le_of_mul_le_mul_right (by linarith) hμp)
  have hK_lower : 1 - 1 / α ≤ (stdGaussian E).real K := by
    have hcompl_meas : MeasurableSet {z : E | α * μp ≤ p z} :=
      measurableSet_le measurable_const p.continuous_of_finiteDimensional.measurable
    rw [show K = {z : E | α * μp ≤ p z}ᶜ by ext z; simp [K, hr, not_le],
      measureReal_compl hcompl_meas, probReal_univ]
    linarith
  have hdisj : Set.PairwiseDisjoint (F : Set E) (fun x ↦ (t • x) +ᵥ K) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hsub : t • (x - y) = v - u := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]
      calc t • x + u = t • y + v := hvu.symm
        _ = v + t • y := add_comm _ _
    have hle : t * p (x - y) < t * (2 * ε) := by
      calc t * p (x - y) = p (t • (x - y)) := by
              rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le]
        _ = p (v - u) := by rw [hsub]
        _ ≤ p v + p u := by
              simpa [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add p v (-u)
        _ < t * ε + t * ε := add_lt_add hv hu
        _ = t * (2 * ε) := by ring
    exact not_le_of_gt (lt_of_mul_lt_mul_left hle ht.le) (hsep x hx y hy hxy)
  have hsum_le : ∑ x ∈ F, (stdGaussian E).real ((t • x) +ᵥ K) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ hK_meas.const_vadd (t • x))]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hterm : ∀ x ∈ F, Real.exp (-t ^ 2 / 2) * (1 - 1 / α) ≤
      (stdGaussian E).real ((t • x) +ᵥ K) := by
    intro x hx
    have hnx : ‖t • x‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (hball x hx) ht.le).trans_eq (mul_one t)
    have hexp_le : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-‖t • x‖ ^ 2 / 2) := by
      have hsq : ‖t • x‖ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [norm_nonneg (t • x)]) hnx
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-t ^ 2 / 2) * (1 - 1 / α)
        ≤ Real.exp (-t ^ 2 / 2) * (stdGaussian E).real K :=
          mul_le_mul_of_nonneg_left hK_lower (Real.exp_nonneg _)
      _ ≤ Real.exp (-‖t • x‖ ^ 2 / 2) * (stdGaussian E).real K :=
          mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg
      _ ≤ (stdGaussian E).real ((t • x) +ᵥ K) :=
          exp_neg_norm_sq_div_two_mul_stdGaussian_real_le_vadd hK_meas hK_sym (t • x)
  have hcard_mul : (F.card : ℝ) * (Real.exp (-t ^ 2 / 2) * (1 - 1 / α)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum hterm).trans hsum_le
  have h1sub : 1 - 1 / α = (α - 1) / α := by field_simp [(zero_lt_one.trans hα).ne']
  have h1sub_pos : 0 < 1 - 1 / α := by rw [h1sub]; exact div_pos hα_sub (zero_lt_one.trans hα)
  have ht2 : t ^ 2 / 2 = α ^ 2 / 2 * (μp / ε) ^ 2 := by dsimp only [t]; ring
  calc (F.card : ℝ)
      = (F.card : ℝ) * (Real.exp (-t ^ 2 / 2) * (1 - 1 / α)) *
          ((1 - 1 / α)⁻¹ * Real.exp (t ^ 2 / 2)) := by
        have hexp : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; simp [neg_div]
        calc (F.card : ℝ)
            = (F.card : ℝ) * ((Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2)) *
                ((1 - 1 / α) * (1 - 1 / α)⁻¹)) := by
              rw [hexp, mul_inv_cancel₀ h1sub_pos.ne', mul_one, mul_one]
          _ = _ := by ring
    _ ≤ 1 * ((1 - 1 / α)⁻¹ * Real.exp (t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hcard_mul (by positivity)
    _ = (α / (α - 1)) * Real.exp (α ^ 2 / 2 * (μp / ε) ^ 2) := by
        rw [one_mul, h1sub, inv_div, ht2]

/-- **Dual Sudakov packing bound (`α = 2`).** Any finite `2 ε`-separated subset `F` of the unit
Euclidean ball with respect to a seminorm `p` has cardinality at most
`2 * exp (2 * (𝔼[p(g)] / ε)²)`. -/
theorem dual_sudakov_packing_card_le (p : Seminorm ℝ E) {F : Finset E}
    (hball : ∀ x ∈ F, ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ε ≤ p (x - y)) :
    (F.card : ℝ) ≤ 2 * Real.exp (2 * ((∫ g, p g ∂stdGaussian E) / ε) ^ 2) := by
  have h := dual_sudakov_packing_card_le_param p hball hε (by norm_num : (1 : ℝ) < 2) hsep
  norm_num at h; exact h

/-- **Dual Sudakov packing bound (`ε`-separation form).** Any finite `ε`-separated subset `F` of
the unit Euclidean ball with respect to a seminorm `p` has cardinality at most
`2 * exp (8 * (𝔼[p(g)] / ε)²)`. -/
theorem dual_sudakov_packing_card_le_of_le (p : Seminorm ℝ E) {F : Finset E}
    (hball : ∀ x ∈ F, ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε ≤ p (x - y)) :
    (F.card : ℝ) ≤ 2 * Real.exp (8 * ((∫ g, p g ∂stdGaussian E) / ε) ^ 2) := by
  have h := dual_sudakov_packing_card_le p hball (half_pos hε) fun x hx y hy hxy ↦ by
    simpa [two_mul] using hsep x hx y hy hxy
  convert h using 3; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Existence of a maximal `δ`-separated finite subset of the unit ball under an upper
cardinality bound `N`, yielding a strict `δ`-cover of `Metric.closedBall 0 1`. -/
private lemma exists_maximal_separated_cover (p : Seminorm ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hbound : ∀ F : Finset E, (∀ x ∈ F, ‖x‖ ≤ 1) →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ p (x - y)) → F.card ≤ N) :
    ∃ F : Finset E, F.Nonempty ∧ (∀ y ∈ F, ‖y‖ ≤ 1) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ p (x - y)) ∧ F.card ≤ N ∧
      ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, p (x - y) < δ := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦
    ∃ F : Finset E, (∀ x ∈ F, ‖x‖ ≤ 1) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ p (x - y)) ∧ F.card = k
  have hSne : S.Nonempty := ⟨0, by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ N, ∅, by simp, by simp, rfl⟩⟩
  have hk_mem := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
  obtain ⟨hk_lt, F, hball, hsep, hcard⟩ := hk_mem
  have hcover : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, p (x - y) < δ := by
    intro x hx; by_contra hno; push Not at hno
    have hx_not : x ∉ F := fun hmem ↦ by have := hno x hmem; simp at this; linarith
    have hball' : ∀ z ∈ insert x F, ‖z‖ ≤ 1 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzF <;> [exact hx; exact hball z hzF]
    have hsep' : ∀ u ∈ insert x F, ∀ v ∈ insert x F, u ≠ v → δ ≤ p (u - v) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huF <;>
        rcases Finset.mem_insert.mp hv with rfl | hvF
      · exact absurd rfl huv
      · exact hno v hvF
      · rw [← neg_sub, map_neg_eq_map]; exact hno u huF
      · exact hsep u huF v hvF huv
    have hcard' : (insert x F).card = S.max' hSne + 1 := by
      rw [Finset.card_insert_of_notMem hx_not, hcard]
    have hmem' : S.max' hSne + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hcard' ▸ hbound _ hball' hsep'), _, hball', hsep', hcard'⟩
    exact absurd (Finset.le_max' S _ hmem') (by omega)
  obtain ⟨y₀, hy₀, _⟩ := hcover 0 (by simp)
  exact ⟨F, ⟨y₀, hy₀⟩, hball, hsep, by omega, hcover⟩

/-- **Dual Sudakov covering bound at arbitrary scale `ε > 0`.** For any seminorm `p` and `ε > 0`,
there exists a nonempty finite subset `F` of the unit Euclidean ball with cardinality at most
`2 * exp (2 * (𝔼[p(g)] / ε)²)` such that every point `x` in the unit ball lies at `p`-distance
strictly less than `2 * ε` from some `y ∈ F`. -/
theorem dual_sudakov_exists_finset_cover_of_pos (p : Seminorm ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E, F.Nonempty ∧ (∀ y ∈ F, ‖y‖ ≤ 1) ∧
      (F.card : ℝ) ≤ 2 * Real.exp (2 * ((∫ g, p g ∂stdGaussian E) / ε) ^ 2) ∧
      ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, p (x - y) < 2 * ε := by
  let B : ℝ := 2 * Real.exp (2 * ((∫ g, p g ∂stdGaussian E) / ε) ^ 2)
  obtain ⟨F, hne, hball, hsep, _, hcover⟩ := exists_maximal_separated_cover p (δ := 2 * ε)
    (by positivity) (N := Nat.floor B) fun G hGb hGs ↦
      Nat.le_floor (dual_sudakov_packing_card_le p hGb hε hGs)
  exact ⟨F, hne, hball, dual_sudakov_packing_card_le p hball hε hsep, hcover⟩

/-- Elementary bound `2 * exp (m / 3) < 2 ^ m + 1` for every positive integer `m ≥ 1`. -/
private lemma two_mul_exp_div_three_lt_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 * Real.exp ((m : ℝ) / 3) < (2 : ℝ) ^ m + 1 := by
  have hexp1 : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
    have hlt : (2 : ℝ) / 3 < Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_lt_exp (show -(1 / 3 : ℝ) ≠ 0 by norm_num)]
    have hrecip := (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2 / 3)).mpr hlt
    rw [← Real.exp_neg, neg_neg] at hrecip; norm_num at hrecip; exact hrecip
  have hpow : Real.exp ((m : ℝ) / 3) < (3 / 2 : ℝ) ^ m := by
    rw [show (m : ℝ) / 3 = (m : ℕ) * (1 / 3 : ℝ) by ring, exp_natCast_mul]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_nonneg _) (by omega)
  have haux : ∀ k : ℕ, 1 ≤ k → 2 * (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k + 1 := by
    intro k hk
    match k with
    | 0 => omega
    | 1 => norm_num
    | 2 => norm_num
    | k + 3 =>
      have hge : ∀ j : ℕ, 2 * (3 / 2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ (j + 3) := fun j ↦ by
        induction j with
        | zero => norm_num
        | succ j ih =>
          have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (j + 3) := by positivity
          calc 2 * (3 / 2 : ℝ) ^ (j + 1 + 3)
              = (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (j + 3)) := by
                rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]; ring
            _ ≤ 2 * (2 : ℝ) ^ (j + 3) := by nlinarith
            _ = (2 : ℝ) ^ (j + 1 + 3) := by
                rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]; ring
      linarith [hge k]
  linarith [haux m hm]

/-- **Dual Sudakov covering bound at dyadic entropy level `2 ^ (2 ^ h)`.** For every seminorm `p`
on a finite-dimensional real inner product space `E` and every `h : ℕ`, there exists a nonempty
finite subset `F ⊆ Metric.closedBall 0 1` of cardinality at most `2 ^ (2 ^ h)` such that every
`x ∈ Metric.closedBall 0 1` is within `p`-distance `2 √6 · 2 ^ (-h / 2) · 𝔼[p(g)]` of some
`y ∈ F`. Works in all dimensions, including `dim E = 0` and degenerate seminorms `p = 0`. -/
theorem dual_sudakov_exists_cover (p : Seminorm ℝ E) (h : ℕ) :
    ∃ F : Finset E, F.Nonempty ∧ (F : Set E) ⊆ Metric.closedBall 0 1 ∧
      F.card ≤ 2 ^ (2 ^ h) ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ∃ y ∈ F,
        p (x - y) ≤ 2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) *
          ∫ g, p g ∂stdGaussian E := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨{0}, Finset.singleton_nonempty 0, by simp, Nat.one_le_pow _ _ (by norm_num),
      fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, by simp⟩⟩
  set μp : ℝ := ∫ g, p g ∂stdGaussian E
  have hμp : 0 < μp := (integral_seminorm_stdGaussian_pos_iff p).mpr hp
  set m : ℕ := 2 ^ h
  have hm : 1 ≤ m := Nat.one_le_pow h 2 (by norm_num)
  have hm_pos : (0 : ℝ) < m := by positivity
  set ε : ℝ := Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) * μp
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(h : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨F, hne, hball, hcard_le, hcover⟩ :=
    dual_sudakov_exists_finset_cover_of_pos p (by positivity : 0 < ε)
  have hrpow_sq : ((2 : ℝ) ^ (-(h : ℝ) / 2)) ^ 2 = (m : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
      show (-(h : ℝ) / 2) * (2 : ℕ) = -(h : ℝ) by norm_num, Real.rpow_neg two_pos.le,
      Real.rpow_natCast]
    simp [m]
  have hexp_arg : 2 * (μp / ε) ^ 2 = (m : ℝ) / 3 := by
    have hdiv : μp / ε = (Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2))⁻¹ := by
      dsimp only [ε]; field_simp [hμp.ne', hrpow_pos.ne']
    rw [hdiv, inv_pow, mul_pow, Real.sq_sqrt (by norm_num), hrpow_sq]
    field_simp [hm_pos.ne']
    ring
  have hcard_lt : (F.card : ℝ) < (2 : ℝ) ^ m + 1 :=
    hcard_le.trans_lt (hexp_arg ▸ two_mul_exp_div_three_lt_two_pow_add_one hm)
  refine ⟨F, hne, fun y hy ↦ by simpa [Metric.mem_closedBall] using hball y hy, ?_, ?_⟩
  · exact Nat.lt_succ_iff.mp (by exact_mod_cast hcard_lt)
  · intro x hx
    obtain ⟨y, hy, hpxy⟩ := hcover x (by simpa [Metric.mem_closedBall] using hx)
    exact ⟨y, hy, hpxy.le.trans_eq (by dsimp only [ε]; ring)⟩

/-- **Dual Sudakov covering bound for arbitrary cardinality budget `N ≥ 2`.** For any seminorm `p`
and integer `N ≥ 2`, there exists a nonempty finite subset `F ⊆ Metric.closedBall 0 1` with
`F.card ≤ N` covering the unit ball at `p`-radius
`2 * √(3 / log ((N + 1) / 2)) * 𝔼[p(g)]`. -/
theorem dual_sudakov_exists_cover_card_le (p : Seminorm ℝ E) {N : ℕ} (hN : 2 ≤ N) :
    ∃ F : Finset E, F.Nonempty ∧ (F : Set E) ⊆ Metric.closedBall 0 1 ∧
      F.card ≤ N ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ∃ y ∈ F,
        p (x - y) ≤
          2 * Real.sqrt (3 / Real.log (((N : ℝ) + 1) / 2)) * ∫ g, p g ∂stdGaussian E := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨{0}, Finset.singleton_nonempty 0, by simp, by simp; omega,
      fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, by simp⟩⟩
  set μp : ℝ := ∫ g, p g ∂stdGaussian E
  have hμp : 0 < μp := (integral_seminorm_stdGaussian_pos_iff p).mpr hp
  have hratio : 1 < ((N : ℝ) + 1) / 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog_pos : 0 < Real.log (((N : ℝ) + 1) / 2) := Real.log_pos hratio
  set ε : ℝ := Real.sqrt (3 / Real.log (((N : ℝ) + 1) / 2)) * μp
  obtain ⟨F, hne, hball, hcard_le, hcover⟩ :=
    dual_sudakov_exists_finset_cover_of_pos p (by positivity : 0 < ε)
  have harg : 2 * (μp / ε) ^ 2 = (2 / 3) * Real.log (((N : ℝ) + 1) / 2) := by
    have hsr : 0 < Real.sqrt (3 / Real.log (((N : ℝ) + 1) / 2)) := by positivity
    have hdiv : μp / ε = (Real.sqrt (3 / Real.log (((N : ℝ) + 1) / 2)))⁻¹ := by
      dsimp only [ε]; field_simp [hμp.ne', hsr.ne']
    rw [hdiv, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hlog_pos.ne']
  have hcard_lt : (F.card : ℝ) < (N : ℝ) + 1 := by
    calc (F.card : ℝ) ≤ 2 * Real.exp (2 * (μp / ε) ^ 2) := hcard_le
      _ = 2 * Real.exp ((2 / 3) * Real.log (((N : ℝ) + 1) / 2)) := by rw [harg]
      _ < 2 * Real.exp (Real.log (((N : ℝ) + 1) / 2)) := by gcongr; linarith
      _ = (N : ℝ) + 1 := by rw [Real.exp_log (zero_lt_one.trans hratio)]; ring
  refine ⟨F, hne, fun y hy ↦ by simpa [Metric.mem_closedBall] using hball y hy, ?_, ?_⟩
  · exact Nat.lt_succ_iff.mp (by exact_mod_cast hcard_lt)
  · intro x hx
    obtain ⟨y, hy, hpxy⟩ := hcover x (by simpa [Metric.mem_closedBall] using hx)
    exact ⟨y, hy, hpxy.le.trans_eq (by dsimp only [ε]; ring)⟩

end DualSudakov

/-! ### 4. Gaussian Maximum Upper Bounds (1st & 2nd Moments) -/

section GaussianMaximum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every linear observable `g ↦ ⟪a, g⟫` under `stdGaussian E` is sub-Gaussian with variance
proxy `‖a‖₊ ^ 2`. -/
theorem hasSubgaussianMGF_inner_stdGaussian (a : E) :
    HasSubgaussianMGF (fun g ↦ ⟪a, g⟫) (‖a‖₊ ^ 2) (stdGaussian E) := by
  let L : StrongDual ℝ E := innerSL ℝ a
  have hL : (fun g ↦ ⟪a, g⟫) = L := rfl
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmem : t ∈ integrableExpSet L (stdGaussian E) := by
      simp [IsGaussian.integrableExpSet_dual L L.continuous.aemeasurable]
    simpa [integrableExpSet, hL] using hmem
  · have hmgf := IsGaussian.mgf_dual (μ := stdGaussian E) L t L.continuous.aemeasurable
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hmgf
    rw [hL, hmgf]
    apply le_of_eq
    congr 1
    simp only [NNReal.coe_pow, coe_nnNorm]
    ring

/-- Quadratic exponential integrability for the standard real Gaussian: `exp (c * x²)` is
integrable against `gaussianReal 0 1` whenever `c < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal_zero_one {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hb : 0 < 1 / 2 - c := by linarith
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
      fun x : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Quadratic exponential moment of the standard real Gaussian: for every `c < 1 / 2`,
`∫ x, exp (c * x²) ∂gaussianReal 0 1 = (√(1 - 2 c))⁻¹`. -/
theorem integral_exp_mul_sq_gaussianReal_zero_one {c : ℝ} (hc : c < 1 / 2) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 / 2 - c := by linarith
  have h12c : 0 < 1 - 2 * c := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
      fun x : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 - c)]
  have hratio : π / (1 / 2 - c) = 2 * π / (1 - 2 * c) := by
    field_simp [hb.ne', h12c.ne']
  rw [hratio, Real.sqrt_div (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne',
    (Real.sqrt_pos.mpr h12c).ne']

/-- Quadratic exponential integrability and bound `≤ 2` for `exp ((3/8) * (⟪a, g⟫ / M)²)`
when `‖a‖ ≤ M` and `0 < M`. -/
private lemma exp_three_eighths_inner_sq_stdGaussian (a : E) {M : ℝ} (hM : 0 < M)
    (ha : ‖a‖ ≤ M) :
    Integrable (fun g ↦ Real.exp (3 / 8 * (⟪a, g⟫ / M) ^ 2)) (stdGaussian E) ∧
      ∫ g, Real.exp (3 / 8 * (⟪a, g⟫ / M) ^ 2) ∂stdGaussian E ≤ 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨by simp, ?_⟩
    simp
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let u : E := ‖a‖⁻¹ • a
  have hnu : ‖u‖ = 1 := by
    simp [u, norm_smul, hna.ne']
  let L : StrongDual ℝ E := innerSL ℝ u
  have hmap : (stdGaussian E).map L = gaussianReal 0 1 := by
    have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hnu] at h
    simpa using h
  have hpt_le : ∀ g : E, Real.exp (3 / 8 * (⟪a, g⟫ / M) ^ 2) ≤
      Real.exp (3 / 8 * (L g) ^ 2) := by
    intro g
    apply Real.exp_le_exp.mpr
    have hinner : ⟪a, g⟫ = ‖a‖ * L g := by simp [L, u]; field_simp [hna.ne']
    have hratio : (‖a‖ / M) ^ 2 ≤ 1 := by
      have : ‖a‖ / M ≤ 1 := (div_le_one hM).mpr ha
      nlinarith [div_nonneg hna.le hM.le]
    have hsq : (‖a‖ / M) ^ 2 * (L g) ^ 2 ≤ (L g) ^ 2 := by nlinarith [sq_nonneg (L g)]
    have hrew : (‖a‖ * L g / M) ^ 2 = (‖a‖ / M) ^ 2 * (L g) ^ 2 := by ring
    rw [hinner, hrew]
    linarith
  have hint_u : Integrable (fun g ↦ Real.exp (3 / 8 * (L g) ^ 2)) (stdGaussian E) := by
    have h1 := integrable_exp_mul_sq_gaussianReal_zero_one (c := 3 / 8) (by norm_num)
    rw [← hmap] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable L.continuous.aemeasurable).mp h1
  have hint_a : Integrable (fun g ↦ Real.exp (3 / 8 * (⟪a, g⟫ / M) ^ 2)) (stdGaussian E) :=
    hint_u.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun g ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hpt_le g))
  refine ⟨hint_a, ?_⟩
  calc ∫ g, Real.exp (3 / 8 * (⟪a, g⟫ / M) ^ 2) ∂stdGaussian E
      ≤ ∫ g, Real.exp (3 / 8 * (L g) ^ 2) ∂stdGaussian E := integral_mono hint_a hint_u hpt_le
    _ = ∫ x : ℝ, Real.exp (3 / 8 * x ^ 2) ∂(stdGaussian E).map L :=
        (integral_map L.continuous.aemeasurable
          (Continuous.aestronglyMeasurable
            (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (3 / 8 * x ^ 2)))).symm
    _ = (Real.sqrt (1 - 2 * (3 / 8 : ℝ)))⁻¹ := by
        rw [hmap]; exact integral_exp_mul_sq_gaussianReal_zero_one (by norm_num)
    _ = 2 := by
        rw [show (1 : ℝ) - 2 * (3 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num

/-- Jensen's inequality for `exp (t * ·)` on a probability space. -/
private lemma exp_mul_integral_le_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) (t : ℝ)
    (hExp : Integrable (fun ω ↦ Real.exp (t * Z ω)) μ) :
    Real.exp (t * ∫ ω, Z ω ∂μ) ≤ ∫ ω, Real.exp (t * Z ω) ∂μ := by
  let m : ℝ := ∫ ω, Z ω ∂μ
  have hpt : ∀ ω, 1 + t * (Z ω - m) ≤ Real.exp (-t * m) * Real.exp (t * Z ω) := fun ω ↦ by
    calc 1 + t * (Z ω - m) = t * (Z ω - m) + 1 := add_comm _ _
      _ ≤ Real.exp (t * (Z ω - m)) := Real.add_one_le_exp _
      _ = Real.exp (-t * m) * Real.exp (t * Z ω) := by
          rw [← Real.exp_add]; congr 1; ring
  have hsub : Integrable (fun ω ↦ Z ω - m) μ := hZ.sub (integrable_const m)
  have hL : Integrable (fun ω ↦ 1 + t * (Z ω - m)) μ :=
    (integrable_const 1).add (hsub.const_mul t)
  have hle := integral_mono hL (hExp.const_mul (Real.exp (-t * m))) hpt
  have hLHS : ∫ ω, (1 + t * (Z ω - m)) ∂μ = 1 := by
    rw [integral_add (integrable_const 1) (hsub.const_mul t), integral_const_mul,
      integral_sub hZ (integrable_const m), integral_const, integral_const, probReal_univ]
    simp [m]
  rw [hLHS, integral_const_mul] at hle
  calc Real.exp (t * m)
      ≤ Real.exp (t * m) * (Real.exp (-t * m) * ∫ ω, Real.exp (t * Z ω) ∂μ) := by
        simpa using mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = ∫ ω, Real.exp (t * Z ω) ∂μ := by
        rw [← mul_assoc, ← Real.exp_add]; simp

variable {ι : Type*}

/-- Integrability of the pointwise maximum `g ↦ max_{i ∈ s} |⟪a i, g⟫|` under
`stdGaussian E`. -/
theorem integrable_sup'_abs_inner_stdGaussian {s : Finset ι} (hs : s.Nonempty) (a : ι → E) :
    Integrable (fun g ↦ s.sup' hs (fun i ↦ |⟪a i, g⟫|)) (stdGaussian E) := by
  have hcont : Continuous (fun g ↦ s.sup' hs (fun i ↦ |⟪a i, g⟫|)) :=
    Continuous.finset_sup'_apply hs (f := fun i g ↦ |⟪a i, g⟫|) fun i _ ↦ by fun_prop
  have hsum : Integrable (fun g ↦ ∑ i ∈ s, |⟪a i, g⟫|) (stdGaussian E) :=
    integrable_finsetSum s fun i _ ↦
      ((TauCeti.Probability.memLp_inner_stdGaussian (a i) 1 (by simp)).integrable le_rfl).abs
  refine hsum.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |⟪a i, g⟫|)
  rw [Real.norm_eq_abs, abs_of_nonneg (heq ▸ abs_nonneg _), heq]
  exact Finset.single_le_sum (f := fun i ↦ |⟪a i, g⟫|) (fun i _ ↦ abs_nonneg _) hi₀

/-- Integrability of the squared pointwise maximum `g ↦ (max_{i ∈ s} |⟪a i, g⟫|)²` under
`stdGaussian E`. -/
theorem integrable_sup'_abs_inner_sq_stdGaussian {s : Finset ι} (hs : s.Nonempty) (a : ι → E) :
    Integrable (fun g ↦ (s.sup' hs (fun i ↦ |⟪a i, g⟫|)) ^ 2) (stdGaussian E) := by
  have hcont : Continuous (fun g ↦ (s.sup' hs (fun i ↦ |⟪a i, g⟫|)) ^ 2) :=
    (Continuous.finset_sup'_apply hs (f := fun i g ↦ |⟪a i, g⟫|)
      fun i _ ↦ by fun_prop).pow 2
  have hsum : Integrable (fun g ↦ ∑ i ∈ s, ⟪a i, g⟫ ^ 2) (stdGaussian E) :=
    integrable_finsetSum s fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        (TauCeti.Probability.memLp_inner_stdGaussian (a i) 2 (by simp)).integrable_sq
  refine hsum.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |⟪a i, g⟫|)
  rw [Real.norm_of_nonneg (sq_nonneg _), heq, sq_abs]
  exact Finset.single_le_sum (f := fun i ↦ ⟪a i, g⟫ ^ 2) (fun i _ ↦ sq_nonneg _) hi₀

/-- **First-moment Gaussian maximum upper bound (indexed family).** For any nonempty finite index
set `s` and vectors `a : ι → E` with `‖a i‖ ≤ M` for all `i ∈ s`,
`∫ g, max_{i ∈ s} |⟪a i, g⟫| ∂stdGaussian E ≤ √(2 log (2 |s|)) * M`. -/
theorem integral_sup'_abs_inner_indexed_le {s : Finset ι} (hs : s.Nonempty) (a : ι → E)
    {M : ℝ} (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ∫ g, s.sup' hs (fun i ↦ |⟪a i, g⟫|) ∂stdGaussian E ≤
      Real.sqrt (2 * Real.log (2 * s.card)) * M := by
  obtain ⟨i₀, hi₀⟩ := hs
  rcases eq_or_lt_of_le ((norm_nonneg (a i₀)).trans (hM i₀ hi₀)) with rfl | hMpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      norm_eq_zero.mp (le_antisymm (hM i hi) (norm_nonneg _))
    have hz : ∀ g : E, s.sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|) = 0 := fun g ↦ by
      obtain ⟨j, hj, heq⟩ :=
        Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)
      simp [heq, ha0 j hj]
    simp [hz]
  have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
  have hlog : 0 < Real.log (2 * s.card) := Real.log_pos (by linarith)
  set Z : E → ℝ := fun g ↦ s.sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)
  have hZ_int := integrable_sup'_abs_inner_stdGaussian ⟨i₀, hi₀⟩ a
  set t : ℝ := Real.sqrt (2 * Real.log (2 * s.card)) / M
  have ht : 0 < t := by positivity
  have hpt : ∀ g : E, Real.exp (t * Z g) ≤
      ∑ i ∈ s, (Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫))) := fun g ↦ by
    obtain ⟨j, hj, heq⟩ :=
      Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)
    have hterm : Real.exp (t * |⟪a j, g⟫|) ≤
        Real.exp (t * ⟪a j, g⟫) + Real.exp (-(t * ⟪a j, g⟫)) := by
      rcases le_total 0 ⟪a j, g⟫ with hnn | hnp
      · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(t * ⟪a j, g⟫))]
      · rw [abs_of_nonpos hnp, mul_neg]; linarith [Real.exp_pos (t * ⟪a j, g⟫)]
    rw [show Z g = |⟪a j, g⟫| from heq]
    exact hterm.trans (Finset.single_le_sum
      (f := fun i ↦ Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫)))
      (fun i _ ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hj)
  have hsum_int : Integrable
      (fun g ↦ ∑ i ∈ s, (Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫))))
      (stdGaussian E) :=
    integrable_finsetSum s fun i _ ↦
      ((hasSubgaussianMGF_inner_stdGaussian (a i)).integrable_exp_mul t).add <| by
        simpa [neg_mul] using (hasSubgaussianMGF_inner_stdGaussian (a i)).integrable_exp_mul (-t)
  have hExp_int : Integrable (fun g ↦ Real.exp (t * Z g)) (stdGaussian E) :=
    hsum_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable
      (hZ_int.aestronglyMeasurable.const_mul t))
      (ae_of_all _ fun g ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hpt g))
  have hmgf_le : ∀ i ∈ s,
      ∫ g, (Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫))) ∂stdGaussian E ≤
        2 * Real.exp (t ^ 2 * M ^ 2 / 2) := fun i hi ↦ by
    have hsub := hasSubgaussianMGF_inner_stdGaussian (a i)
    have hsq : ‖a i‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg (a i)]) (hM i hi)
    have hbound : ∀ u : ℝ, u ^ 2 = t ^ 2 →
        ∫ g, Real.exp (u * ⟪a i, g⟫) ∂stdGaussian E ≤
          Real.exp (t ^ 2 * M ^ 2 / 2) := fun u hu ↦
      (hsub.mgf_le u).trans (Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg t]))
    rw [integral_add (hsub.integrable_exp_mul t)
      (by simpa [neg_mul] using hsub.integrable_exp_mul (-t))]
    linarith [hbound t rfl, show ∫ g, Real.exp (-(t * ⟪a i, g⟫)) ∂stdGaussian E ≤
      Real.exp (t ^ 2 * M ^ 2 / 2) by simpa [neg_mul] using hbound (-t) (by ring)]
  have hjensen : Real.exp (t * ∫ g, Z g ∂stdGaussian E) ≤
      (2 * s.card) * Real.exp (t ^ 2 * M ^ 2 / 2) := by
    calc Real.exp (t * ∫ g, Z g ∂stdGaussian E)
        ≤ ∫ g, Real.exp (t * Z g) ∂stdGaussian E :=
          exp_mul_integral_le_integral_exp_mul hZ_int t hExp_int
      _ ≤ ∫ g, (∑ i ∈ s, (Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫))))
            ∂stdGaussian E := integral_mono hExp_int hsum_int hpt
      _ = ∑ i ∈ s, ∫ g, (Real.exp (t * ⟪a i, g⟫) + Real.exp (-(t * ⟪a i, g⟫)))
            ∂stdGaussian E := integral_finsetSum s fun i _ ↦
              ((hasSubgaussianMGF_inner_stdGaussian (a i)).integrable_exp_mul t).add <| by
                simpa [neg_mul] using
                  (hasSubgaussianMGF_inner_stdGaussian (a i)).integrable_exp_mul (-t)
      _ ≤ ∑ _i ∈ s, (2 * Real.exp (t ^ 2 * M ^ 2 / 2)) := Finset.sum_le_sum hmgf_le
      _ = (2 * s.card) * Real.exp (t ^ 2 * M ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h2pos : (0 : ℝ) < 2 * s.card := by linarith
  have hlog_ineq : t * ∫ g, Z g ∂stdGaussian E ≤
      Real.log (2 * s.card) + t ^ 2 * M ^ 2 / 2 := by
    have h := (Real.log_le_log_iff (Real.exp_pos _) (mul_pos h2pos (Real.exp_pos _))).mpr hjensen
    rwa [Real.log_exp, Real.log_mul h2pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have htM : t ^ 2 * M ^ 2 / 2 = Real.log (2 * s.card) := by
    dsimp only [t]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hMpos.ne']
  have hprod : t * (Real.sqrt (2 * Real.log (2 * s.card)) * M) = 2 * Real.log (2 * s.card) := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    field_simp [hMpos.ne']
  exact le_of_mul_le_mul_left (by linarith) ht

/-- Elementary log bound: `log (2 k) ≤ 2 log k` for `2 ≤ k`. -/
private lemma log_two_mul_le_two_mul_log {k : ℕ} (hk : 2 ≤ k) :
    Real.log (2 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc Real.log (2 * (k : ℝ)) ≤ Real.log ((k : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num

/-- **First-moment Gaussian maximum upper bound (`2 ≤ |s|`, indexed family).** For any finite
index set `s` with `2 ≤ s.card` and vectors `a : ι → E` with `‖a i‖ ≤ M`,
`∫ g, max_{i ∈ s} |⟪a i, g⟫| ∂stdGaussian E ≤ 2 √(log |s|) * M`. -/
theorem integral_sup'_abs_inner_indexed_le_of_two_le_card {s : Finset ι} (hs : s.Nonempty)
    (hcard : 2 ≤ s.card) (a : ι → E) {M : ℝ} (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ∫ g, s.sup' hs (fun i ↦ |⟪a i, g⟫|) ∂stdGaussian E ≤
      2 * Real.sqrt (Real.log s.card) * M := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hM0 : 0 ≤ M := (norm_nonneg (a i₀)).trans (hM i₀ hi₀)
  have hsr : Real.sqrt (2 * Real.log (2 * s.card)) ≤ 2 * Real.sqrt (Real.log s.card) := by
    have h4 : 2 * Real.log (2 * (s.card : ℝ)) ≤ 4 * Real.log (s.card : ℝ) := by
      linarith [log_two_mul_le_two_mul_log hcard]
    calc Real.sqrt (2 * Real.log (2 * (s.card : ℝ)))
        ≤ Real.sqrt ((2 : ℝ) ^ 2 * Real.log (s.card : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log (s.card : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact (integral_sup'_abs_inner_indexed_le ⟨i₀, hi₀⟩ a hM).trans
    (mul_le_mul_of_nonneg_right hsr hM0)

/-- **Second-moment Gaussian maximum upper bound (indexed family).** For any nonempty finite index
set `s` and vectors `a : ι → E` with `‖a i‖ ≤ M` for all `i ∈ s`,
`∫ g, (max_{i ∈ s} |⟪a i, g⟫|)² ∂stdGaussian E ≤ (8 / 3) * log (2 |s|) * M²`. -/
theorem integral_sup'_abs_inner_indexed_sq_le {s : Finset ι} (hs : s.Nonempty) (a : ι → E)
    {M : ℝ} (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ∫ g, (s.sup' hs (fun i ↦ |⟪a i, g⟫|)) ^ 2 ∂stdGaussian E ≤
      (8 / 3) * Real.log (2 * s.card) * M ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hs
  rcases eq_or_lt_of_le ((norm_nonneg (a i₀)).trans (hM i₀ hi₀)) with rfl | hMpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      norm_eq_zero.mp (le_antisymm (hM i hi) (norm_nonneg _))
    have hz : ∀ g : E,
        (s.sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)) ^ 2 = 0 := fun g ↦ by
      obtain ⟨j, hj, heq⟩ :=
        Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)
      simp [heq, ha0 j hj]
    simp [hz]
  set Z2 : E → ℝ := fun g ↦ (s.sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)) ^ 2
  have hZ2_int := integrable_sup'_abs_inner_sq_stdGaussian ⟨i₀, hi₀⟩ a
  set lam : ℝ := 3 / (8 * M ^ 2)
  have hlam : 0 < lam := by positivity
  have hpt : ∀ g : E, Real.exp (lam * Z2 g) ≤
      ∑ i ∈ s, Real.exp (3 / 8 * (⟪a i, g⟫ / M) ^ 2) := fun g ↦ by
    obtain ⟨j, hj, heq⟩ :=
      Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ |⟪a i, g⟫|)
    rw [show lam * Z2 g = 3 / 8 * (⟪a j, g⟫ / M) ^ 2 by
      dsimp only [Z2, lam]; rw [heq, sq_abs, div_pow]; ring]
    exact Finset.single_le_sum
      (f := fun i ↦ Real.exp (3 / 8 * (⟪a i, g⟫ / M) ^ 2)) (fun i _ ↦ Real.exp_nonneg _) hj
  have hsum_int : Integrable (fun g ↦ ∑ i ∈ s, Real.exp (3 / 8 * (⟪a i, g⟫ / M) ^ 2))
      (stdGaussian E) :=
    integrable_finsetSum s fun i hi ↦
      (exp_three_eighths_inner_sq_stdGaussian (a i) hMpos (hM i hi)).1
  have hExp_int : Integrable (fun g ↦ Real.exp (lam * Z2 g)) (stdGaussian E) :=
    hsum_int.mono' (Real.continuous_exp.comp_aestronglyMeasurable
      (hZ2_int.aestronglyMeasurable.const_mul lam))
      (ae_of_all _ fun g ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hpt g))
  have hjensen : Real.exp (lam * ∫ g, Z2 g ∂stdGaussian E) ≤ 2 * (s.card : ℝ) := by
    calc Real.exp (lam * ∫ g, Z2 g ∂stdGaussian E)
        ≤ ∫ g, Real.exp (lam * Z2 g) ∂stdGaussian E :=
          exp_mul_integral_le_integral_exp_mul hZ2_int lam hExp_int
      _ ≤ ∫ g, (∑ i ∈ s, Real.exp (3 / 8 * (⟪a i, g⟫ / M) ^ 2)) ∂stdGaussian E :=
          integral_mono hExp_int hsum_int hpt
      _ = ∑ i ∈ s, ∫ g, Real.exp (3 / 8 * (⟪a i, g⟫ / M) ^ 2) ∂stdGaussian E :=
          integral_finsetSum s fun i hi ↦
            (exp_three_eighths_inner_sq_stdGaussian (a i) hMpos (hM i hi)).1
      _ ≤ ∑ _i ∈ s, (2 : ℝ) := Finset.sum_le_sum fun i hi ↦
          (exp_three_eighths_inner_sq_stdGaussian (a i) hMpos (hM i hi)).2
      _ = 2 * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h2pos : (0 : ℝ) < 2 * s.card := by
    have : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
    linarith
  have hlog : lam * ∫ g, Z2 g ∂stdGaussian E ≤ Real.log (2 * s.card) := by
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos _) h2pos).mpr hjensen
  have hmul : lam * ((8 / 3) * Real.log (2 * s.card) * M ^ 2) = Real.log (2 * s.card) := by
    dsimp only [lam]; field_simp [hMpos.ne']
  exact le_of_mul_le_mul_left (by linarith) hlam

/-- **Second-moment Gaussian maximum upper bound (`2 ≤ |s|`, indexed family).** For any finite
index set `s` with `2 ≤ s.card` and vectors `a : ι → E` with `‖a i‖ ≤ M`,
`∫ g, (max_{i ∈ s} |⟪a i, g⟫|)² ∂stdGaussian E ≤ (16 / 3) * log |s| * M²`. -/
theorem integral_sup'_abs_inner_indexed_sq_le_of_two_le_card {s : Finset ι} (hs : s.Nonempty)
    (hcard : 2 ≤ s.card) (a : ι → E) {M : ℝ} (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ∫ g, (s.sup' hs (fun i ↦ |⟪a i, g⟫|)) ^ 2 ∂stdGaussian E ≤
      (16 / 3) * Real.log s.card * M ^ 2 := by
  have hlog := log_two_mul_le_two_mul_log hcard
  calc ∫ g, (s.sup' hs (fun i ↦ |⟪a i, g⟫|)) ^ 2 ∂stdGaussian E
      ≤ (8 / 3) * Real.log (2 * s.card) * M ^ 2 := integral_sup'_abs_inner_indexed_sq_le hs a hM
    _ ≤ (8 / 3) * (2 * Real.log s.card) * M ^ 2 := by gcongr
    _ = (16 / 3) * Real.log s.card * M ^ 2 := by ring

/-- **First-moment Gaussian maximum upper bound (`Finset E`).** For a nonempty finite set `S` of
vectors in `E` with `‖a‖ ≤ M` for all `a ∈ S`,
`∫ g, max_{a ∈ S} |⟪a, g⟫| ∂stdGaussian E ≤ √(2 log (2 |S|)) * M`. -/
theorem integral_sup'_abs_inner_le {S : Finset E} (hS : S.Nonempty) {M : ℝ}
    (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, S.sup' hS (fun a ↦ |⟪a, g⟫|) ∂stdGaussian E ≤
      Real.sqrt (2 * Real.log (2 * S.card)) * M :=
  integral_sup'_abs_inner_indexed_le hS id hM

/-- **First-moment Gaussian maximum upper bound (`2 ≤ |S|`, `Finset E`).** For a finite set `S`
of vectors in `E` with `2 ≤ S.card` and `‖a‖ ≤ M` for all `a ∈ S`,
`∫ g, max_{a ∈ S} |⟪a, g⟫| ∂stdGaussian E ≤ 2 √(log |S|) * M`. -/
theorem integral_sup'_abs_inner_le_of_two_le_card {S : Finset E} (hS : S.Nonempty)
    (hcard : 2 ≤ S.card) {M : ℝ} (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, S.sup' hS (fun a ↦ |⟪a, g⟫|) ∂stdGaussian E ≤
      2 * Real.sqrt (Real.log S.card) * M :=
  integral_sup'_abs_inner_indexed_le_of_two_le_card hS hcard id hM

/-- **Second-moment Gaussian maximum upper bound (`Finset E`).** For a nonempty finite set `S` of
vectors in `E` with `‖a‖ ≤ M` for all `a ∈ S`,
`∫ g, (max_{a ∈ S} |⟪a, g⟫|)² ∂stdGaussian E ≤ (8 / 3) * log (2 |S|) * M²`. -/
theorem integral_sup'_abs_inner_sq_le {S : Finset E} (hS : S.Nonempty) {M : ℝ}
    (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, (S.sup' hS (fun a ↦ |⟪a, g⟫|)) ^ 2 ∂stdGaussian E ≤
      (8 / 3) * Real.log (2 * S.card) * M ^ 2 :=
  integral_sup'_abs_inner_indexed_sq_le hS id hM

/-- **Second-moment Gaussian maximum upper bound (`2 ≤ |S|`, `Finset E`).** For a finite set `S`
of vectors in `E` with `2 ≤ S.card` and `‖a‖ ≤ M` for all `a ∈ S`,
`∫ g, (max_{a ∈ S} |⟪a, g⟫|)² ∂stdGaussian E ≤ (16 / 3) * log |S| * M²`. -/
theorem integral_sup'_abs_inner_sq_le_of_two_le_card {S : Finset E} (hS : S.Nonempty)
    (hcard : 2 ≤ S.card) {M : ℝ} (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, (S.sup' hS (fun a ↦ |⟪a, g⟫|)) ^ 2 ∂stdGaussian E ≤
      (16 / 3) * Real.log S.card * M ^ 2 :=
  integral_sup'_abs_inner_indexed_sq_le_of_two_le_card hS hcard id hM

/-- **Zero-defaulted first-moment Gaussian maximum upper bound (allows `S = ∅`).** Uses
`max 1 (2 * S.card)` inside `Real.log` so the logarithm argument is strictly positive even when
`S = ∅`. -/
theorem integral_abs_inner_max_le (S : Finset E) {M : ℝ}
    (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, (if hS : S.Nonempty then S.sup' hS (fun a ↦ |⟪a, g⟫|) else 0) ∂stdGaussian E ≤
      Real.sqrt (2 * Real.log (max 1 (2 * (S.card : ℝ)))) * M := by
  by_cases hS : S.Nonempty
  · have h1 : (1 : ℝ) ≤ 2 * (S.card : ℝ) := by
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      linarith
    rw [show (fun g : E ↦ if hS' : S.Nonempty then S.sup' hS' (fun a ↦ |⟪a, g⟫|) else 0) =
        fun g ↦ S.sup' hS (fun a ↦ |⟪a, g⟫|) from funext fun _ ↦ by simp [hS],
      max_eq_right h1]
    exact integral_sup'_abs_inner_le hS hM
  · rw [show (fun g : E ↦ if hS' : S.Nonempty then S.sup' hS' (fun a ↦ |⟪a, g⟫|) else 0) =
      fun _ ↦ 0 from funext fun _ ↦ by simp [hS], integral_zero]
    have hcard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    simp [hcard]

/-- **Zero-defaulted second-moment Gaussian maximum upper bound (allows `S = ∅`).** Uses
`max 1 (2 * S.card)` inside `Real.log` so the logarithm argument is strictly positive even when
`S = ∅`. -/
theorem integral_abs_inner_max_sq_le (S : Finset E) {M : ℝ}
    (hM : ∀ a ∈ S, ‖a‖ ≤ M) :
    ∫ g, (if hS : S.Nonempty then S.sup' hS (fun a ↦ |⟪a, g⟫|) else 0) ^ 2
        ∂stdGaussian E ≤
      (8 / 3) * Real.log (max 1 (2 * (S.card : ℝ))) * M ^ 2 := by
  by_cases hS : S.Nonempty
  · have h1 : (1 : ℝ) ≤ 2 * (S.card : ℝ) := by
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      linarith
    rw [show (fun g : E ↦
        (if hS' : S.Nonempty then S.sup' hS' (fun a ↦ |⟪a, g⟫|) else 0) ^ 2) =
      fun g ↦ (S.sup' hS (fun a ↦ |⟪a, g⟫|)) ^ 2 from funext fun _ ↦ by simp [hS],
      max_eq_right h1]
    exact integral_sup'_abs_inner_sq_le hS hM
  · rw [show (fun g : E ↦
        (if hS' : S.Nonempty then S.sup' hS' (fun a ↦ |⟪a, g⟫|) else 0) ^ 2) =
      fun _ ↦ 0 from funext fun _ ↦ by simp [hS], integral_zero]
    have hcard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    simp [hcard]

end GaussianMaximum

/-! ### 5. Non-Vacuity and Edge-Case Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for the Gaussian shift lower bound on the nontrivial space
`EuclideanSpace ℝ (Fin 2)`: the closed unit ball `K = Metric.closedBall 0 1` is measurable,
negation-symmetric, has strictly positive Gaussian measure, and shifting by the first basis
vector `e₀` (with `‖e₀‖ = 1`) satisfies `exp (-1/2) * P(K) ≤ P(e₀ +ᵥ K)`. -/
theorem exists_stdGaussian_shift_witness_fin_two :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (y : EuclideanSpace ℝ (Fin 2)),
      MeasurableSet K ∧ (∀ x ∈ K, -x ∈ K) ∧ y ≠ 0 ∧ ‖y‖ = 1 ∧
      0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real K ∧
      Real.exp (-1 / 2) * (stdGaussian (EuclideanSpace ℝ (Fin 2))).real K ≤
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).real (y +ᵥ K) := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [y, Fin.sum_univ_two]
  have hy_norm : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy_norm; norm_num at hy_norm
  have hK_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hK_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      -x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    simpa [Metric.mem_closedBall] using hx
  refine ⟨Metric.closedBall 0 1, y, hK_meas, hK_sym, hy_ne, hy_norm, ?_, ?_⟩
  · have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).support := by
      rw [TauCeti.Probability.support_stdGaussian]; trivial
    have hball_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 2)) (Metric.ball 0 1) :=
      (Measure.mem_support_iff_forall 0).mp hmem _ (Metric.isOpen_ball.mem_nhds (by simp))
    exact ENNReal.toReal_pos
      (hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)).ne' (measure_ne_top _ _)
  · have hshift := exp_neg_norm_sq_div_two_mul_stdGaussian_real_le_vadd hK_meas hK_sym y
    rwa [hy_norm, one_pow, show -(1 : ℝ) / 2 = -1 / 2 by norm_num] at hshift

/-- Concrete non-vacuity witness for `dual_sudakov_packing_card_le` on
`EuclideanSpace ℝ (Fin 2)` using `normSeminorm` and the antipodal pair `{e₀, -e₀}` of
cardinality `2` separated by `2 = 2 * 1`. -/
theorem exists_dual_sudakov_witness_fin_two :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)),
      F.card = 2 ∧ (∀ x ∈ F, ‖x‖ ≤ 1) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
        2 * (1 : ℝ) ≤ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (x - y)) ∧
      0 < ∫ g, (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) g ∂
        stdGaussian (EuclideanSpace ℝ (Fin 2)) ∧
      (F.card : ℝ) ≤ 2 * Real.exp (2 * ((∫ g,
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) g
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) / 1) ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  have hne : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0; linarith
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
  have hball : ∀ x ∈ F, ‖x‖ ≤ 1 := fun x hx ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [he₀_norm]
  have hsep : ∀ x ∈ F, ∀ y ∈ F,
      x ≠ y → 2 * (1 : ℝ) ≤ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (x - y) := by
    intro x hx y hy hxy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [coe_normSeminorm,
        show e₀ - -e₀ = (2 : ℝ) • e₀ by rw [sub_neg_eq_add, two_smul],
        norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    · rw [coe_normSeminorm,
        show -e₀ - e₀ = -((2 : ℝ) • e₀) by rw [← neg_add', two_smul],
        norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    · exact absurd rfl hxy
  have hp_ne : normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h e₀; simp [he₀_norm] at this
  have hpos : 0 < ∫ g, (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) g ∂
      stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    (integral_seminorm_stdGaussian_pos_iff _).mpr hp_ne
  have hpack : (F.card : ℝ) ≤ 2 * Real.exp (2 * ((∫ g,
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) g
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) / 1) ^ 2) :=
    dual_sudakov_packing_card_le (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) hball one_pos hsep
  refine ⟨F, Finset.card_pair hne, hball, hsep, hpos, hpack⟩

/-- Zero-dimensional edge-case check: `dual_sudakov_exists_cover` holds cleanly on
`EuclideanSpace ℝ Empty` for every dyadic level `h : ℕ`. -/
theorem exists_dual_sudakov_cover_empty (p : Seminorm ℝ (EuclideanSpace ℝ Empty)) (h : ℕ) :
    ∃ F : Finset (EuclideanSpace ℝ Empty), F.Nonempty ∧
      (F : Set (EuclideanSpace ℝ Empty)) ⊆ Metric.closedBall 0 1 ∧
      F.card ≤ 2 ^ (2 ^ h) ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ Empty) 1, ∃ y ∈ F,
        p (x - y) ≤ 2 * Real.sqrt 6 * (2 : ℝ) ^ (-(h : ℝ) / 2) *
          ∫ g, p g ∂stdGaussian (EuclideanSpace ℝ Empty) :=
  dual_sudakov_exists_cover p h

end Witnesses

end ProbabilityTheory
