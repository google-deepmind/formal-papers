module

public import PaperLib.Probability.ConvexOrder.Increasing

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Decreasing Convex Stochastic Order, Put Payoffs, and Half-Line Extensions

This module develops the one-dimensional decreasing convex stochastic order
`ProbabilityTheory.IsDecreasingConvexOrder` on `Measure ℝ`, its dual relationship with
`ProbabilityTheory.IsIncreasingConvexOrder` under reflection `x ↦ -x`, European stop-loss put
payoffs and put-price transforms, Hardy–Littlewood–Pólya lower-tail quantile duality, uniqueness
from put-option prices, one-step supermartingale couplings, a half-line extension theorem to
antitone convex observables on `[0, ∞)`, and negative-part / fractional moment and variance
inequalities:

1. **Put payoffs, put prices, integrated CDFs, and lower-tail quantile duality**:
   `ProbabilityTheory.putPayoff`, `ProbabilityTheory.putPriceMeasure`, put–call parity and
   reflection identities, Tonelli's identity `putPriceMeasure μ x = ∫ t in Iic x, cdf μ t`,
   quantile representation `putPriceMeasure μ x = ∫ u in Ioo 0 1, putPayoff x (μ.quantile u)`,
   Hardy–Littlewood–Pólya lower-tail duality `p * x - putPriceMeasure μ x ≤ ∫ u in Ioo 0 p,
   μ.quantile u` with attainment at `x = μ.quantile p`, right-hand derivative recovery of `cdf μ`,
   and uniqueness of probability laws from `putPriceMeasure`.
2. **Decreasing convex order, reflection duality, and five-way equivalence**:
   `ProbabilityTheory.IsDecreasingConvexOrder`, preorder reflexivity and transitivity, exact
   reflection equivalence `IsDecreasingConvexOrder μ ν ↔ IsIncreasingConvexOrder (μ.map Neg.neg)
   (ν.map Neg.neg)`, the five-way `List.TFAE` equivalence (`tfae_isDecreasingConvexOrder_real`),
   bridges with reversed first-order stochastic dominance and `ProbabilityTheory.ConvexOrder`, and
   one-step supermartingale couplings (`ProbabilityTheory.IsSupermartingaleCoupling`).
3. **Half-line extension, moment/variance bounds, and witnesses**:
   `ProbabilityTheory.IsDecreasingConvexOrder.integral_le_of_nonneg` extending dominance from
   globally antitone convex functions to antitone convex functions on `[0, ∞)` via affine secant
   extensions and dominated convergence, negative-part `rpow` bounds (`1 ≤ p`), fractional-power
   bounds (`0 ≤ p ≤ 1`) on `[0, ∞)`, equal-mean variance bounds, and strict non-vacuity /
   sharpness witnesses.

## Main declarations

* `ProbabilityTheory.putPayoff`, `ProbabilityTheory.putPriceMeasure`: European stop-loss put
  payoff `(x - y)⁺` and put-price transform `∫ y, putPayoff x y ∂μ`.
* `ProbabilityTheory.putPriceMeasure_eq_setIntegral_cdf`,
  `ProbabilityTheory.putPriceMeasure_eq_setIntegral_quantile`,
  `ProbabilityTheory.le_setIntegral_quantile_Ioo`,
  `ProbabilityTheory.setIntegral_quantile_Ioo_eq`,
  `MeasureTheory.Measure.eq_of_putPriceMeasure_eq`: integrated-CDF and quantile representations of
  put prices, lower-tail quantile duality, and put-price uniqueness.
* `ProbabilityTheory.IsDecreasingConvexOrder`,
  `ProbabilityTheory.isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg`,
  `ProbabilityTheory.tfae_isDecreasingConvexOrder_real`: decreasing convex stochastic order,
  reflection duality, and five-way real characterization.
* `ProbabilityTheory.IsStochasticallyDominated.isDecreasingConvexOrder`,
  `ProbabilityTheory.isDecreasingConvexOrder_and_integral_eq_iff_convexOrder`,
  `ProbabilityTheory.IsSupermartingaleCoupling`,
  `ProbabilityTheory.IsSupermartingaleCoupling.isDecreasingConvexOrder_map`: order bridges and
  one-step supermartingale coupling dominance.
* `ProbabilityTheory.IsDecreasingConvexOrder.integral_le_of_nonneg`,
  `ProbabilityTheory.IsDecreasingConvexOrder.integral_neg_rpow_le`,
  `ProbabilityTheory.IsDecreasingConvexOrder.integral_rpow_ge_of_nonneg`,
  `ProbabilityTheory.IsDecreasingConvexOrder.variance_le_of_integral_eq`: half-line extension,
  moment inequalities, and equal-mean variance bound.

## References

* Suchandan Kayal, N. Balakrishnan, *Weighted fractional generalized cumulative past entropy and
  its properties*, arXiv:2106.10312 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Put payoffs, put prices, integrated CDFs, and quantile lower-tail duality -/

section PutPayoffAndQuantile

/-- Stop-loss put payoff `(x - y)⁺ = max (x - y) 0` at strike `x` and state `y`. -/
def putPayoff (x y : ℝ) : ℝ := max (x - y) 0

/-- Definitional unfolding of `ProbabilityTheory.putPayoff`. -/
lemma putPayoff_def (x : ℝ) : putPayoff x = fun y ↦ max (x - y) 0 := by rfl

/-- Evaluation formula for `ProbabilityTheory.putPayoff`. -/
@[simp, grind =]
lemma putPayoff_apply (x y : ℝ) : putPayoff x y = max (x - y) 0 := by rfl

/-- For all `x, y : ℝ`, the stop-loss put payoff `putPayoff x y` is nonnegative. -/
lemma putPayoff_nonneg (x y : ℝ) : 0 ≤ putPayoff x y := le_max_right (x - y) 0

/-- At strike equal to state, `putPayoff x x = 0`. -/
lemma putPayoff_self (x : ℝ) : putPayoff x x = 0 := by simp [putPayoff_apply]

/-- When `x ≤ y`, the stop-loss put payoff `putPayoff x y` vanishes. -/
lemma putPayoff_of_le {x y : ℝ} (h : x ≤ y) : putPayoff x y = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- When `y ≤ x`, the stop-loss put payoff `putPayoff x y` equals `x - y`. -/
lemma putPayoff_of_ge {x y : ℝ} (h : y ≤ x) : putPayoff x y = x - y :=
  max_eq_left (sub_nonneg.mpr h)

/-- For all `x, y : ℝ`, `x - y ≤ putPayoff x y`. -/
lemma sub_le_putPayoff (x y : ℝ) : x - y ≤ putPayoff x y := le_max_left (x - y) 0

/-- Reflection duality between put and call payoffs: `putPayoff x y = callPayoff (-x) (-y)`. -/
theorem putPayoff_eq_callPayoff_neg (x y : ℝ) : putPayoff x y = callPayoff (-x) (-y) := by
  simp only [putPayoff_apply, callPayoff_apply, sub_neg_eq_add, neg_add_eq_sub]

/-- Dual reflection identity: `callPayoff x y = putPayoff (-x) (-y)`. -/
theorem callPayoff_eq_putPayoff_neg (x y : ℝ) : callPayoff x y = putPayoff (-x) (-y) := by
  simpa only [neg_neg] using (putPayoff_eq_callPayoff_neg (-x) (-y)).symm

/-- Pointwise put–call parity: `putPayoff x y - callPayoff x y = x - y` for all `x, y : ℝ`. -/
theorem putPayoff_sub_callPayoff (x y : ℝ) : putPayoff x y - callPayoff x y = x - y := by
  rcases le_total x y with h | h
  · rw [putPayoff_of_le h, callPayoff_of_ge h]; ring
  · rw [putPayoff_of_ge h, callPayoff_of_le h]; ring

/-- For fixed state `y : ℝ`, the strike map `x ↦ putPayoff x y` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_putPayoff_left (y : ℝ) : LipschitzWith 1 (fun x ↦ putPayoff x y) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simp only [putPayoff_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by ring
  exact (abs_max_sub_max_le_abs (x₁ - y) (x₂ - y) 0).trans_eq (by rw [hsub])

/-- For fixed strike `x : ℝ`, the state map `y ↦ putPayoff x y` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_putPayoff_right (x : ℝ) : LipschitzWith 1 (putPayoff x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [putPayoff_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (x - y₁) - (x - y₂) = -(y₁ - y₂) := by ring
  exact (abs_max_sub_max_le_abs (x - y₁) (x - y₂) 0).trans_eq (by rw [hsub, abs_neg])

/-- For fixed state `y : ℝ`, the strike map `x ↦ putPayoff x y` is convex on `Set.univ`. -/
lemma convexOn_putPayoff_left (y : ℝ) : ConvexOn ℝ Set.univ (fun x ↦ putPayoff x y) :=
  ((convexOn_id convex_univ).sub (concaveOn_const y convex_univ)).sup (convexOn_const 0 convex_univ)

/-- For fixed strike `x : ℝ`, the state map `y ↦ putPayoff x y` is convex on `Set.univ`. -/
lemma convexOn_putPayoff_right (x : ℝ) : ConvexOn ℝ Set.univ (putPayoff x) :=
  ((convexOn_const x convex_univ).sub (concaveOn_id convex_univ)).sup (convexOn_const 0 convex_univ)

/-- For fixed state `y : ℝ`, the strike map `x ↦ putPayoff x y` is monotone on `ℝ`. -/
lemma monotone_putPayoff_left (y : ℝ) : Monotone (fun x ↦ putPayoff x y) :=
  fun _ _ hxy ↦ max_le_max_right 0 (sub_le_sub_right hxy y)

/-- For fixed strike `x : ℝ`, the state map `y ↦ putPayoff x y` is antitone on `ℝ`. -/
lemma antitone_putPayoff_right (x : ℝ) : Antitone (putPayoff x) :=
  fun _ _ hyz ↦ max_le_max_right 0 (sub_le_sub_left hyz x)

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `putPayoff x` is
`μ`-integrable for every strike `x : ℝ`. -/
lemma integrable_putPayoff_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : Integrable (putPayoff x) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_one_putPayoff_right x)

/-- Put-option price transform `P_μ(x) = ∫ y, putPayoff x y ∂μ` at strike `x`. -/
noncomputable def putPriceMeasure (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, putPayoff x y ∂μ

/-- Definitional unfolding of `ProbabilityTheory.putPriceMeasure`. -/
lemma putPriceMeasure_def (μ : Measure ℝ) :
    putPriceMeasure μ = fun x ↦ ∫ y, putPayoff x y ∂μ := by rfl

/-- Evaluation formula for `ProbabilityTheory.putPriceMeasure`. -/
@[simp, grind =]
lemma putPriceMeasure_apply (μ : Measure ℝ) (x : ℝ) :
    putPriceMeasure μ x = ∫ y, putPayoff x y ∂μ := by rfl

/-- For any Borel measure `μ` on `ℝ` and strike `x : ℝ`, `0 ≤ putPriceMeasure μ x`. -/
lemma putPriceMeasure_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ putPriceMeasure μ x :=
  integral_nonneg fun y ↦ putPayoff_nonneg x y

/-- For any finite Borel measure `μ` on `ℝ` with integrable identity, `putPriceMeasure μ` is
monotone non-decreasing on `ℝ`. -/
theorem monotone_putPriceMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Monotone (putPriceMeasure μ) :=
  fun x₁ x₂ hx ↦ integral_mono (integrable_putPayoff_of_integrable_id hμ x₁)
    (integrable_putPayoff_of_integrable_id hμ x₂) (fun y ↦ monotone_putPayoff_left y hx)

/-- For any finite Borel measure `μ` on `ℝ` with integrable identity, `putPriceMeasure μ` is
convex on `Set.univ`. -/
theorem convexOn_putPriceMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    ConvexOn ℝ Set.univ (putPriceMeasure μ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [putPriceMeasure_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_putPayoff_of_integrable_id hμ x₁).const_mul a)
    ((integrable_putPayoff_of_integrable_id hμ x₂).const_mul b)]
  exact integral_mono (integrable_putPayoff_of_integrable_id hμ (a * x₁ + b * x₂))
    (((integrable_putPayoff_of_integrable_id hμ x₁).const_mul a).add
      ((integrable_putPayoff_of_integrable_id hμ x₂).const_mul b))
    (fun y ↦ (convexOn_putPayoff_left y).2 (mem_univ x₁) (mem_univ x₂) ha hb hab)

/-- Jensen lower bound: for any Borel probability measure `μ` on `ℝ` with integrable identity and
any strike `x : ℝ`, `putPayoff x (∫ y, y ∂μ) ≤ putPriceMeasure μ x`. -/
theorem putPayoff_integral_le_putPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : putPayoff x (∫ y, y ∂μ) ≤ putPriceMeasure μ x := by
  have hμ' : Integrable (fun y : ℝ ↦ y) μ := hμ
  have hsub : x - (∫ y, y ∂μ) = ∫ y, (x - y) ∂μ := by
    rw [integral_sub (integrable_const x) hμ', integral_const, probReal_univ, one_smul]
  exact max_le (hsub.trans_le (integral_mono ((integrable_const x).sub hμ')
    (integrable_putPayoff_of_integrable_id hμ x) (sub_le_putPayoff x)))
    (putPriceMeasure_nonneg μ x)

/-- Put–call parity for Borel probability measures on `ℝ` with integrable identity:
`putPriceMeasure μ x - callPriceMeasure μ x = x - ∫ y, y ∂μ`. -/
theorem putPriceMeasure_sub_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    putPriceMeasure μ x - callPriceMeasure μ x = x - ∫ y, y ∂μ := by
  have hμ' : Integrable (fun y : ℝ ↦ y) μ := hμ
  rw [putPriceMeasure_apply, callPriceMeasure_apply,
    ← integral_sub (integrable_putPayoff_of_integrable_id hμ x)
      (integrable_callPayoff_of_integrable_id hμ x)]
  simp_rw [putPayoff_sub_callPayoff]
  rw [integral_sub (integrable_const x) hμ', integral_const, probReal_univ, one_smul]

/-- Reflection identity: `putPriceMeasure (μ.map Neg.neg) (-x) = callPriceMeasure μ x`. -/
theorem putPriceMeasure_map_neg (μ : Measure ℝ) (x : ℝ) :
    putPriceMeasure (μ.map Neg.neg) (-x) = callPriceMeasure μ x := by
  rw [putPriceMeasure_apply, callPriceMeasure_apply,
    integral_map measurable_neg.aemeasurable
      (lipschitzWith_one_putPayoff_right (-x)).continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact (callPayoff_eq_putPayoff_neg x y).symm

/-- Dual reflection identity: `callPriceMeasure (μ.map Neg.neg) (-x) = putPriceMeasure μ x`. -/
theorem callPriceMeasure_map_neg (μ : Measure ℝ) (x : ℝ) :
    callPriceMeasure (μ.map Neg.neg) (-x) = putPriceMeasure μ x := by
  rw [callPriceMeasure_apply, putPriceMeasure_apply,
    integral_map measurable_neg.aemeasurable
      (lipschitzWith_one_callPayoff_right (-x)).continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact (putPayoff_eq_callPayoff_neg x y).symm

/-- `cdf μ` is Lebesgue integrable on any bounded interval `Set.Ioc a b`. -/
private lemma integrableOn_cdf_Ioc (μ : Measure ℝ) (a b : ℝ) : IntegrableOn (cdf μ) (Set.Ioc a b) :=
  (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (monotone_cdf μ).measurable.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg μ _)]
      exact cdf_le_one μ _)

private lemma lintegral_ofReal_cdf_Iic_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∫⁻ t in Set.Iic x, ENNReal.ofReal (cdf μ t) = ∫⁻ y, ENNReal.ofReal (putPayoff x y) ∂μ := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hm : Measurable (({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hmeas
  have hswap : ∫⁻ t in Set.Iic x,
      (∫⁻ y, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) ∂μ) =
      ∫⁻ y, (∫⁻ t in Set.Iic x,
        ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) ∂μ := by
    rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
  have hLHS : ∫⁻ t in Set.Iic x,
      (∫⁻ y, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) ∂μ) =
      ∫⁻ t in Set.Iic x, ENNReal.ofReal (cdf μ t) := by
    refine setLIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    have hset : (fun y : ℝ ↦
        ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) =
        (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) := by
      ext y; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hset, lintegral_indicator_one measurableSet_Iic, ofReal_cdf]
  have hRHS : ∫⁻ y,
      (∫⁻ t in Set.Iic x, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) ∂μ =
      ∫⁻ y, ENNReal.ofReal (putPayoff x y) ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    have hset : (fun t : ℝ ↦
        ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) =
        (Set.Ici y).indicator (1 : ℝ → ℝ≥0∞) := by
      ext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hset, lintegral_indicator_one measurableSet_Ici,
      Measure.restrict_apply measurableSet_Ici, Set.Ici_inter_Iic, Real.volume_Icc, putPayoff_apply,
      ENNReal.ofReal_max]
    simp
  rw [← hLHS, ← hRHS]
  exact hswap

/-- For a Borel probability measure `μ` on `ℝ` with integrable identity, `cdf μ` is Lebesgue
integrable on `Set.Iic x` for every `x : ℝ`. -/
theorem integrableOn_cdf_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (x : ℝ) : IntegrableOn (cdf μ) (Set.Iic x) := by
  have hput := integrable_putPayoff_of_integrable_id hμ x
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (monotone_cdf μ).measurable.aestronglyMeasurable (ae_of_all _ fun t ↦ cdf_nonneg μ t),
    lintegral_ofReal_cdf_Iic_eq μ x]
  exact (lintegral_ofReal_ne_top_iff_integrable hput.aestronglyMeasurable
    (ae_of_all _ fun y ↦ putPayoff_nonneg x y)).mpr hput

/-- Integrated-CDF representation of put prices: for a Borel probability measure `μ` on `ℝ` with
integrable identity and strike `x`, `putPriceMeasure μ x = ∫ t in Iic x, cdf μ t`. -/
theorem putPriceMeasure_eq_setIntegral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    putPriceMeasure μ x = ∫ t in Set.Iic x, cdf μ t := by
  have hput := integrable_putPayoff_of_integrable_id hμ x
  rw [putPriceMeasure_apply,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ putPayoff_nonneg x y)
      hput.aestronglyMeasurable,
    ← lintegral_ofReal_cdf_Iic_eq μ x,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ cdf_nonneg μ t)
      (monotone_cdf μ).measurable.aestronglyMeasurable]

/-- Quantile representation of `putPriceMeasure`:
`putPriceMeasure μ x = ∫ u in Ioo 0 1, putPayoff x (μ.quantile u)`. -/
theorem putPriceMeasure_eq_setIntegral_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    putPriceMeasure μ x = ∫ u in Set.Ioo (0 : ℝ) 1, putPayoff x (μ.quantile u) := by
  conv_lhs => rw [putPriceMeasure_apply, ← Measure.map_quantile_volume_Ioo μ]
  exact integral_map (Measure.measurable_quantile μ).aemeasurable
    (lipschitzWith_one_putPayoff_right x).continuous.aestronglyMeasurable

private lemma putPriceMeasure_eq_sub_setIntegral_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hle : ∀ u ∈ Set.Ioc 0 p, μ.quantile u ≤ x)
    (hge : ∀ u ∈ Set.Ioo p 1, x ≤ μ.quantile u) :
    putPriceMeasure μ x = p * x - ∫ u in Set.Ioo 0 p, μ.quantile u := by
  have hput_int : IntegrableOn (fun u ↦ putPayoff x (μ.quantile u)) (Set.Ioo 0 1) :=
    (μ.measurePreserving_quantile).integrable_comp_of_integrable
      (integrable_putPayoff_of_integrable_id hμ x)
  have hsub₁ : Set.Ioc (0 : ℝ) p ⊆ Set.Ioo 0 1 := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hp1⟩
  have hsub₂ : Set.Ioo p 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_left hp0.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) p) (Set.Ioo p 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have hunion : Set.Ioc (0 : ℝ) p ∪ Set.Ioo p 1 = Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro (⟨h0, hp⟩ | ⟨hp, h1⟩)
      · exact ⟨h0, hp.trans_lt hp1⟩
      · exact ⟨hp0.trans hp, h1⟩
    · rintro ⟨h0, h1⟩
      rcases le_or_gt u p with hup | hpu
      · exact Or.inl ⟨h0, hup⟩
      · exact Or.inr ⟨hpu, h1⟩
  have hq_int : IntegrableOn μ.quantile (Set.Ioo 0 p) :=
    ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Set.Ioo_subset_Ioo_right hp1.le)
  rw [putPriceMeasure_eq_setIntegral_quantile μ x, ← hunion,
    setIntegral_union hdisj measurableSet_Ioo (hput_int.mono_set hsub₁) (hput_int.mono_set hsub₂),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ putPayoff_of_le (hge u hu)), add_zero,
    setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ putPayoff_of_ge (hle u hu)),
    integral_Ioc_eq_integral_Ioo,
    integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hq_int,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero]

/-- **Hardy–Littlewood–Pólya lower-tail quantile duality**: for `0 < p < 1` and `x : ℝ`,
`p * x - putPriceMeasure μ x ≤ ∫ u in Ioo 0 p, μ.quantile u`. -/
theorem le_setIntegral_quantile_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    p * x - putPriceMeasure μ x ≤ ∫ u in Set.Ioo 0 p, μ.quantile u := by
  have hq_int := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hput_int : IntegrableOn (fun u ↦ putPayoff x (μ.quantile u)) (Set.Ioo 0 1) :=
    (μ.measurePreserving_quantile).integrable_comp_of_integrable
      (integrable_putPayoff_of_integrable_id hμ x)
  have hsub : Set.Ioo (0 : ℝ) p ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hp1.le
  have hle₁ : ∫ u in Set.Ioo 0 p, (x - μ.quantile u) ≤
      ∫ u in Set.Ioo 0 p, putPayoff x (μ.quantile u) :=
    setIntegral_mono_on
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).sub (hq_int.mono_set hsub))
      (hput_int.mono_set hsub) measurableSet_Ioo fun _ _ ↦ sub_le_putPayoff x _
  have hle₂ : ∫ u in Set.Ioo 0 p, putPayoff x (μ.quantile u) ≤ putPriceMeasure μ x := by
    rw [putPriceMeasure_eq_setIntegral_quantile μ x]
    exact setIntegral_mono_set hput_int (ae_of_all _ fun _ ↦ putPayoff_nonneg x _)
      (Eventually.of_forall hsub)
  rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hq_int.mono_set hsub),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero] at hle₁
  linarith

/-- Dual rearrangement of `ProbabilityTheory.le_setIntegral_quantile_Ioo`:
`p * x - ∫ u in Ioo 0 p, μ.quantile u ≤ putPriceMeasure μ x`. -/
theorem setIntegral_quantile_Ioo_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    p * x - ∫ u in Set.Ioo 0 p, μ.quantile u ≤ putPriceMeasure μ x := by
  linarith [le_setIntegral_quantile_Ioo hμ hp0 hp1 x]

/-- **Hardy–Littlewood–Pólya lower-tail quantile duality (attainment)**: equality holds at
`x = μ.quantile p`:
`∫ u in Ioo 0 p, μ.quantile u = p * μ.quantile p - putPriceMeasure μ (μ.quantile p)`. -/
theorem setIntegral_quantile_Ioo_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in Set.Ioo 0 p, μ.quantile u =
      p * μ.quantile p - putPriceMeasure μ (μ.quantile p) := by
  have hput := putPriceMeasure_eq_sub_setIntegral_quantile hμ hp0 hp1
    (fun _ hu ↦ μ.monotoneOn_quantile ⟨hu.1, hu.2.trans_lt hp1⟩ ⟨hp0, hp1⟩ hu.2)
    (fun _ hu ↦ μ.monotoneOn_quantile ⟨hp0, hp1⟩ ⟨hp0.trans hu.1, hu.2⟩ hu.1.le)
  linarith

/-- Right-hand difference quotient of `putPriceMeasure μ` recovers `cdf μ x` as `h → 0⁺`. -/
theorem tendsto_putPriceMeasure_sub_div_nhdsGT {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ (putPriceMeasure μ (x + h) - putPriceMeasure μ x) / h)
      (𝓝[>] 0) (𝓝 (cdf μ x)) := by
  have hsplit {h : ℝ} (hh : 0 < h) : putPriceMeasure μ (x + h) - putPriceMeasure μ x =
      ∫ t in Set.Ioc x (x + h), cdf μ t := by
    rw [putPriceMeasure_eq_setIntegral_cdf hμ (x + h), putPriceMeasure_eq_setIntegral_cdf hμ x,
      ← Set.Iic_union_Ioc_eq_Iic (by linarith : x ≤ x + h),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_cdf_Iic hμ x) (integrableOn_cdf_Ioc μ x (x + h)),
      add_sub_cancel_left]
  have hconst {h : ℝ} (hh : 0 < h) (c : ℝ) : ∫ _ in Set.Ioc x (x + h), c = c * h := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
      add_sub_cancel_left, mul_comm]
  have h0 : Tendsto (fun h : ℝ ↦ x + h) (𝓝 0) (𝓝 (x + 0)) := tendsto_const_nhds.add tendsto_id
  have hadd : Tendsto (fun h : ℝ ↦ x + h) (𝓝[>] 0) (𝓝[≥] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (hh : 0 < _) ↦ by simp [hh.le])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (((cdf μ).right_continuous x).tendsto.comp hadd) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hsplit hh, le_div_iff₀ hh, ← hconst hh]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_cdf_Ioc μ x (x + h)) measurableSet_Ioc fun _ ht ↦ monotone_cdf μ ht.1.le
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hsplit hh, div_le_iff₀ hh, ← hconst hh]
    exact setIntegral_mono_on (integrableOn_cdf_Ioc μ x (x + h))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ ht ↦
      monotone_cdf μ ht.2

end PutPayoffAndQuantile

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- Uniqueness of a Borel probability measure on `ℝ` with integrable identity from its
put-option price transform `ProbabilityTheory.putPriceMeasure`. -/
theorem eq_of_putPriceMeasure_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hput : ∀ x : ℝ, ProbabilityTheory.putPriceMeasure μ x =
      ProbabilityTheory.putPriceMeasure ν x) : μ = ν := by
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  exact tendsto_nhds_unique (ProbabilityTheory.tendsto_putPriceMeasure_sub_div_nhdsGT hμ x)
    (by simpa only [← hput] using ProbabilityTheory.tendsto_putPriceMeasure_sub_div_nhdsGT hν x)

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Decreasing convex stochastic order, reflection duality, and five-way equivalence -/

section DecreasingConvexOrder

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **decreasing convex stochastic order**
(`IsDecreasingConvexOrder μ ν`) if both have finite first moments and
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every antitone convex function `f : ℝ → ℝ` integrable
under both `μ` and `ν`. -/
def IsDecreasingConvexOrder (μ ν : Measure ℝ) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : ℝ → ℝ, Antitone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.IsDecreasingConvexOrder`. -/
lemma isDecreasingConvexOrder_def (μ ν : Measure ℝ) :
    IsDecreasingConvexOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Antitone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by rfl

/-- Characterization of `ProbabilityTheory.IsDecreasingConvexOrder`. -/
@[simp, grind =]
lemma isDecreasingConvexOrder_iff {μ ν : Measure ℝ} :
    IsDecreasingConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Antitone f → ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by rfl

lemma IsDecreasingConvexOrder.hasFiniteFirstMoment_left {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) : HasFiniteFirstMoment μ := h.1

lemma IsDecreasingConvexOrder.hasFiniteFirstMoment_right {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) : HasFiniteFirstMoment ν := h.2.1

lemma IsDecreasingConvexOrder.integral_le {μ ν : Measure ℝ} (h : IsDecreasingConvexOrder μ ν)
    {f : ℝ → ℝ} (hf_anti : Antitone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := h.2.2 f hf_anti hf_conv hfμ hfν

/-- Reflexivity of `ProbabilityTheory.IsDecreasingConvexOrder`. -/
lemma IsDecreasingConvexOrder.refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    IsDecreasingConvexOrder μ μ := ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

private lemma hasFiniteFirstMoment_map_neg_iff (μ : Measure ℝ) :
    HasFiniteFirstMoment (μ.map Neg.neg) ↔ HasFiniteFirstMoment μ := by
  rw [hasFiniteFirstMoment_iff, hasFiniteFirstMoment_iff]
  have hprob : IsProbabilityMeasure (μ.map Neg.neg) ↔ IsProbabilityMeasure μ := by
    refine ⟨fun h ↦ ⟨?_⟩,
      fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance⟩
    have hu := h.measure_univ
    rwa [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ] at hu
  have hint : Integrable (id : ℝ → ℝ) (μ.map Neg.neg) ↔ Integrable (id : ℝ → ℝ) μ := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    change Integrable (fun x : ℝ ↦ -x) μ ↔ Integrable (fun x : ℝ ↦ x) μ
    exact ⟨fun h ↦ h.neg.congr (ae_of_all _ fun x ↦ neg_neg x), fun h ↦ h.neg⟩
  exact and_congr hprob hint

private lemma convexOn_comp_neg_iff {f : ℝ → ℝ} :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ f (-x)) ↔ ConvexOn ℝ Set.univ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : a * (-x) + b * (-y) = -(a * x + b * y) := by ring
    simpa only [smul_eq_mul, neg_neg, hpt] using h.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : -(a * x + b * y) = a * (-x) + b * (-y) := by ring
    simpa only [smul_eq_mul, hpt] using h.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab

private lemma monotone_comp_neg_iff {f : ℝ → ℝ} :
    Monotone (fun x : ℝ ↦ f (-x)) ↔ Antitone f :=
  ⟨fun h x y hxy ↦ by simpa only [neg_neg] using h (neg_le_neg hxy),
    fun h _ _ hxy ↦ h (neg_le_neg hxy)⟩

/-- **Reflection duality between `IsDecreasingConvexOrder` and `IsIncreasingConvexOrder`**:
`IsDecreasingConvexOrder μ ν ↔ IsIncreasingConvexOrder (μ.map Neg.neg) (ν.map Neg.neg)`. -/
theorem isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg (μ ν : Measure ℝ) :
    IsDecreasingConvexOrder μ ν ↔
      IsIncreasingConvexOrder (μ.map Neg.neg) (ν.map Neg.neg) := by
  constructor
  · intro h
    rw [isIncreasingConvexOrder_iff]
    refine ⟨(hasFiniteFirstMoment_map_neg_iff μ).mpr h.hasFiniteFirstMoment_left,
      (hasFiniteFirstMoment_map_neg_iff ν).mpr h.hasFiniteFirstMoment_right,
      fun g hg_mono hg_conv hgμ hgν ↦ ?_⟩
    have hgc : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
    have hcomp_anti : Antitone (fun x : ℝ ↦ g (-x)) :=
      fun _ _ hxy ↦ hg_mono (neg_le_neg hxy)
    have hcomp_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ g (-x)) :=
      convexOn_comp_neg_iff.mpr hg_conv
    have hcomp_μ : Integrable (fun x : ℝ ↦ g (-x)) μ :=
      (integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mp hgμ
    have hcomp_ν : Integrable (fun x : ℝ ↦ g (-x)) ν :=
      (integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mp hgν
    rw [integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable,
      integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable]
    exact h.integral_le hcomp_anti hcomp_conv hcomp_μ hcomp_ν
  · intro h
    rw [isDecreasingConvexOrder_iff]
    refine ⟨(hasFiniteFirstMoment_map_neg_iff μ).mp h.hasFiniteFirstMoment_left,
      (hasFiniteFirstMoment_map_neg_iff ν).mp h.hasFiniteFirstMoment_right,
      fun f hf_anti hf_conv hfμ hfν ↦ ?_⟩
    have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
    have hg_cont : Continuous (fun x : ℝ ↦ f (-x)) := hfc.comp continuous_neg
    have hcomp_eq : (fun x : ℝ ↦ f (-x)) ∘ Neg.neg = f := funext fun x ↦ by simp
    have hg_μ : Integrable (fun x : ℝ ↦ f (-x)) (μ.map Neg.neg) :=
      (integrable_map_measure hg_cont.aestronglyMeasurable measurable_neg.aemeasurable).mpr
        (by rw [hcomp_eq]; exact hfμ)
    have hg_ν : Integrable (fun x : ℝ ↦ f (-x)) (ν.map Neg.neg) :=
      (integrable_map_measure hg_cont.aestronglyMeasurable measurable_neg.aemeasurable).mpr
        (by rw [hcomp_eq]; exact hfν)
    have hle := h.integral_le (monotone_comp_neg_iff.mpr hf_anti)
      (convexOn_comp_neg_iff.mpr hf_conv) hg_μ hg_ν
    rwa [integral_map measurable_neg.aemeasurable hg_cont.aestronglyMeasurable,
      integral_map measurable_neg.aemeasurable hg_cont.aestronglyMeasurable,
      show (fun x : ℝ ↦ f (-(-x))) = f from hcomp_eq] at hle

/-- Dual reflection equivalence:
`IsIncreasingConvexOrder μ ν ↔ IsDecreasingConvexOrder (μ.map Neg.neg) (ν.map Neg.neg)`. -/
theorem isIncreasingConvexOrder_iff_isDecreasingConvexOrder_map_neg (μ ν : Measure ℝ) :
    IsIncreasingConvexOrder μ ν ↔
      IsDecreasingConvexOrder (μ.map Neg.neg) (ν.map Neg.neg) := by
  have hmap_self (ξ : Measure ℝ) : (ξ.map Neg.neg).map Neg.neg = ξ := by
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  rw [isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg, hmap_self, hmap_self]

/-- Transitivity of `ProbabilityTheory.IsDecreasingConvexOrder`. -/
theorem IsDecreasingConvexOrder.trans {μ ν η : Measure ℝ}
    (h₁ : IsDecreasingConvexOrder μ ν) (h₂ : IsDecreasingConvexOrder ν η) :
    IsDecreasingConvexOrder μ η :=
  (isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg μ η).mpr
    (((isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg μ ν).mp h₁).trans
      ((isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg ν η).mp h₂))

private lemma integral_id_ge_of_setIntegral_quantile_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in Set.Ioo 0 p, ν.quantile u ≤ ∫ u in Set.Ioo 0 p, μ.quantile u) :
    ∫ y, y ∂ν ≤ ∫ y, y ∂μ := by
  rw [← Measure.setIntegral_quantile_eq_integral μ, ← Measure.setIntegral_quantile_eq_integral ν]
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem (n : ℕ) : r n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by dsimp [r]; linarith [(div_lt_one hpos).mpr (by linarith : (1 : ℝ) < n + 2)],
      by dsimp [r]; linarith [div_pos zero_lt_one hpos]⟩
  have htend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) :
      Tendsto (fun n ↦ ∫ u in Set.Ioo 0 (r n), ξ.quantile u) atTop
        (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, ξ.quantile u)) := by
    have heq (n : ℕ) : ∫ u in Set.Ioo 0 (r n), ξ.quantile u =
        ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo 0 (r n)).indicator ξ.quantile u := by
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (hr_mem n).2.le)]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖ξ.quantile u‖)
      (fun _ ↦ (Measure.measurable_quantile ξ).aestronglyMeasurable.indicator measurableSet_Ioo)
      ((Measure.integrableOn_quantile_iff ξ).mpr hξ).norm
      (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - u))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : 1 / ((n : ℝ) + 2) < 1 - u := by
      rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' (sub_pos.mpr hu.2)]
      linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
    exact (Set.indicator_of_mem (mem_Ioo.mpr ⟨hu.1, by dsimp [r]; linarith⟩) _).symm
  exact le_of_tendsto_of_tendsto (htend hν) (htend hμ)
    (Eventually.of_forall fun n ↦ hq _ (hr_mem n))

private lemma putPriceMeasure_le_of_setIntegral_quantile_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in Set.Ioo 0 p, ν.quantile u ≤ ∫ u in Set.Ioo 0 p, μ.quantile u)
    (x : ℝ) : putPriceMeasure μ x ≤ putPriceMeasure ν x := by
  set p := cdf μ x
  rcases (cdf_nonneg μ x).eq_or_lt with hp_zero | hp_pos
  · rw [putPriceMeasure_eq_setIntegral_cdf hμ x,
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ x) ↦
        le_antisymm ((monotone_cdf μ ht).trans hp_zero.symm.le) (cdf_nonneg μ t)]
    exact putPriceMeasure_nonneg ν x
  · rcases (cdf_le_one μ x).eq_or_lt with hp_one | hp_lt
    · have hμ_put : putPriceMeasure μ x = x - ∫ y, y ∂μ := by
        rw [putPriceMeasure_eq_setIntegral_quantile μ x,
          ← Measure.setIntegral_quantile_eq_integral μ,
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
            putPayoff_of_ge ((Measure.quantile_le_iff μ hu.1 hu.2).mpr
              (show u ≤ cdf μ x by rw [show cdf μ x = 1 from hp_one]; exact hu.2.le)),
          integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            ((Measure.integrableOn_quantile_iff μ).mpr hμ),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul]
      calc putPriceMeasure μ x = x - ∫ y, y ∂μ := hμ_put
        _ ≤ x - ∫ y, y ∂ν :=
          sub_le_sub_left (integral_id_ge_of_setIntegral_quantile_le hμ hν hq) x
        _ ≤ putPayoff x (∫ y, y ∂ν) := sub_le_putPayoff x _
        _ ≤ putPriceMeasure ν x := putPayoff_integral_le_putPriceMeasure hν x
    · have hμ_put := putPriceMeasure_eq_sub_setIntegral_quantile hμ hp_pos hp_lt
        (fun u hu ↦ (Measure.quantile_le_iff μ hu.1 (hu.2.trans_lt hp_lt)).mpr hu.2)
        (fun u hu ↦ ((Measure.lt_quantile_iff μ (hp_pos.trans hu.1) hu.2).mpr hu.1).le)
      linarith [hq p ⟨hp_pos, hp_lt⟩, le_setIntegral_quantile_Ioo hν hp_pos hp_lt x]

/-- **Five-way characterization of decreasing convex stochastic order on `ℝ`**: for Borel
probability measures `μ` and `ν` on `ℝ` with integrable identities, `IsDecreasingConvexOrder μ ν`,
Lipschitz antitone convex expectation dominance, put-price dominance, integrated CDF dominance on
`(-∞, x]`, and reversed lower-quantile integral dominance on `(0, 1)` are equivalent. -/
theorem tfae_isDecreasingConvexOrder_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    List.TFAE [
      IsDecreasingConvexOrder μ ν,
      ∀ (K : ℝ≥0) (f : ℝ → ℝ), Antitone f → ConvexOn ℝ Set.univ f → LipschitzWith K f →
        ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν,
      ∀ x : ℝ, putPriceMeasure μ x ≤ putPriceMeasure ν x,
      ∀ x : ℝ, ∫ t in Set.Iic x, cdf μ t ≤ ∫ t in Set.Iic x, cdf ν t,
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∫ u in Set.Ioo 0 p, ν.quantile u ≤ ∫ u in Set.Ioo 0 p, μ.quantile u] := by
  tfae_have 1 → 2 := fun h _ _ hf_anti hf_conv hlip ↦ h.integral_le hf_anti hf_conv
    (integrable_of_lipschitzWith_of_integrable_id hμ hlip)
    (integrable_of_lipschitzWith_of_integrable_id hν hlip)
  tfae_have 2 → 3 := fun h x ↦ by
    rw [putPriceMeasure_apply, putPriceMeasure_apply]
    exact h 1 (putPayoff x) (antitone_putPayoff_right x) (convexOn_putPayoff_right x)
      (lipschitzWith_one_putPayoff_right x)
  tfae_have 3 → 4 := fun h x ↦ by
    rw [← putPriceMeasure_eq_setIntegral_cdf hμ x, ← putPriceMeasure_eq_setIntegral_cdf hν x]
    exact h x
  tfae_have 4 → 3 := fun h x ↦ by
    rw [putPriceMeasure_eq_setIntegral_cdf hμ x, putPriceMeasure_eq_setIntegral_cdf hν x]
    exact h x
  tfae_have 3 → 5 := fun h p hp ↦ by
    linarith [le_setIntegral_quantile_Ioo hμ hp.1 hp.2 (ν.quantile p),
      setIntegral_quantile_Ioo_eq hν hp.1 hp.2, h (ν.quantile p)]
  tfae_have 5 → 3 := fun h x ↦ putPriceMeasure_le_of_setIntegral_quantile_le hμ hν h x
  tfae_have 3 → 1 := fun h ↦ by
    rw [isDecreasingConvexOrder_iff_isIncreasingConvexOrder_map_neg]
    have hμ_neg : Integrable id (μ.map Neg.neg) :=
      ((hasFiniteFirstMoment_map_neg_iff μ).mpr
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ⟩)).integrable_id
    have hν_neg : Integrable id (ν.map Neg.neg) :=
      ((hasFiniteFirstMoment_map_neg_iff ν).mpr
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν⟩)).integrable_id
    refine ((tfae_isIncreasingConvexOrder_real hμ_neg hν_neg).out 3 1).mp fun y ↦ ?_
    rw [← neg_neg y, callPriceMeasure_map_neg, callPriceMeasure_map_neg]
    exact h (-y)
  tfae_finish

/-! ### Implication bridges and supermartingale couplings -/

/-- Reversed first-order stochastic dominance `IsStochasticallyDominated ν μ` between measures
with finite first moments implies decreasing convex stochastic order
`IsDecreasingConvexOrder μ ν`. -/
theorem IsStochasticallyDominated.isDecreasingConvexOrder {μ ν : Measure ℝ}
    (h : IsStochasticallyDominated ν μ) (hμ : HasFiniteFirstMoment μ)
    (hν : HasFiniteFirstMoment ν) : IsDecreasingConvexOrder μ ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact ⟨hμ, hν, fun _ hf_anti _ hfμ hfν ↦
    h.integral_le_of_antitone hf_anti hf_anti.measurable hfν hfμ⟩

/-- Convex stochastic order on `ℝ` implies decreasing convex stochastic order. -/
theorem ConvexOrder.isDecreasingConvexOrder {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    IsDecreasingConvexOrder μ ν :=
  ⟨h.hasFiniteFirstMoment_left, h.hasFiniteFirstMoment_right, fun _ _ hf_conv hfμ hfν ↦
    h.integral_le hf_conv (continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)) hfμ hfν⟩

/-- Decreasing convex stochastic order together with equal means is equivalent to `ConvexOrder` on
`ℝ`. -/
theorem isDecreasingConvexOrder_and_integral_eq_iff_convexOrder {μ ν : Measure ℝ} :
    (IsDecreasingConvexOrder μ ν ∧ ∫ x, x ∂μ = ∫ y, y ∂ν) ↔ ConvexOrder μ ν := by
  refine ⟨fun ⟨h_dcx, hmean⟩ ↦ ?_, fun h ↦ ⟨h.isDecreasingConvexOrder, h.integral_id_eq⟩⟩
  have := h_dcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h_dcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ := h_dcx.hasFiniteFirstMoment_left.integrable_id
  have hν := h_dcx.hasFiniteFirstMoment_right.integrable_id
  refine convexOrder_iff_isCallConvexOrder.mpr
    (isCallConvexOrder_iff.mpr ⟨hμ, hν, hmean, fun K ↦ ?_⟩)
  have hput : ∀ x : ℝ, putPriceMeasure μ x ≤ putPriceMeasure ν x :=
    ((tfae_isDecreasingConvexOrder_real hμ hν).out 1 3).mp h_dcx
  linarith [hput K, putPriceMeasure_sub_callPriceMeasure hμ K,
    putPriceMeasure_sub_callPriceMeasure hν K]

/-- Random variables `X, Y : Ω → ℝ` form a **one-step supermartingale coupling** under `P` if `P`
is a finite measure, `X` is measurable, both `X` and `Y` are `P`-integrable, and
`P[Y | MeasurableSpace.comap X _] ≤ᵐ[P] X`. -/
def IsSupermartingaleCoupling {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (X Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
    P[Y | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] X

/-- Definitional unfolding of `ProbabilityTheory.IsSupermartingaleCoupling`. -/
lemma isSupermartingaleCoupling_def {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (X Y : Ω → ℝ) (P : Measure Ω) :
    IsSupermartingaleCoupling X Y P =
      (IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        P[Y | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] X) := by rfl

/-- Characterization of `ProbabilityTheory.IsSupermartingaleCoupling`. -/
@[simp, grind =]
lemma isSupermartingaleCoupling_iff {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} :
    IsSupermartingaleCoupling X Y P ↔
      IsFiniteMeasure P ∧ Measurable X ∧ Integrable X P ∧ Integrable Y P ∧
        P[Y | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] X := by rfl

lemma IsSupermartingaleCoupling.isFiniteMeasure {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) : IsFiniteMeasure P := h.1

lemma IsSupermartingaleCoupling.measurable_left {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) : Measurable X := h.2.1

lemma IsSupermartingaleCoupling.integrable_left {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) : Integrable X P := h.2.2.1

lemma IsSupermartingaleCoupling.integrable_right {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) :
    Integrable Y P := h.2.2.2.1

lemma IsSupermartingaleCoupling.condExp_le_ae {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) :
    P[Y | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] X := h.2.2.2.2

/-- Every real random-variable martingale coupling is a supermartingale coupling. -/
theorem IsMartingaleCoupling.isSupermartingaleCoupling {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsMartingaleCoupling X Y P) :
    IsSupermartingaleCoupling X Y P :=
  ⟨h.isFiniteMeasure, h.measurable_left, h.integrable_left, h.integrable_right,
    h.condExp_ae_eq.le⟩

/-- Under a supermartingale coupling `(X, Y)`, `∫ ω, Y ω ∂P ≤ ∫ ω, X ω ∂P`. -/
theorem IsSupermartingaleCoupling.integral_ge {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} (h : IsSupermartingaleCoupling X Y P) :
    ∫ ω, Y ω ∂P ≤ ∫ ω, X ω ∂P := by
  have : IsFiniteMeasure P := h.isFiniteMeasure
  exact (integral_condExp h.measurable_left.comap_le).symm.trans_le
    (integral_mono_ae integrable_condExp h.integrable_left h.condExp_le_ae)

/-- Every one-step supermartingale coupling `(X, Y)` on a probability space `(Ω, P)` induces
`IsDecreasingConvexOrder (P.map X) (P.map Y)`. -/
theorem IsSupermartingaleCoupling.isDecreasingConvexOrder_map {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (h : IsSupermartingaleCoupling X Y P) :
    IsDecreasingConvexOrder (P.map X) (P.map Y) := by
  have hX_ae : AEMeasurable X P := h.measurable_left.aemeasurable
  have hY_ae : AEMeasurable Y P := h.integrable_right.aemeasurable
  refine ⟨hasFiniteFirstMoment_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hX_ae).mpr inferInstance,
        (integrable_map_measure aestronglyMeasurable_id hX_ae).mpr h.integrable_left⟩,
    hasFiniteFirstMoment_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hY_ae).mpr inferInstance,
        (integrable_map_measure aestronglyMeasurable_id hY_ae).mpr h.integrable_right⟩,
    fun f hf_anti hf_conv hfX hfY ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  have hfX' := (integrable_map_measure hfc.aestronglyMeasurable hX_ae).mp hfX
  have hfY' := (integrable_map_measure hfc.aestronglyMeasurable hY_ae).mp hfY
  rw [integral_map hX_ae hfc.aestronglyMeasurable, integral_map hY_ae hfc.aestronglyMeasurable]
  have h_ae : (f ∘ X) ≤ᵐ[P] P[f ∘ Y | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h.condExp_le_ae, hf_conv.map_condExp_le_univ h.measurable_left.comap_le
      hfc.lowerSemicontinuous h.integrable_right hfY'] with _ h1 h2
    exact (hf_anti h1).trans h2
  exact (integral_mono_ae hfX' integrable_condExp h_ae).trans_eq
    (integral_condExp h.measurable_left.comap_le)

/-! ### Half-line extension, moments, and variance -/

private lemma antitone_secantExt {τ : ℝ → ℝ} (hτ_anti : AntitoneOn τ (Set.Ici 0)) {ε : ℝ}
    (hε : 0 < ε) :
    Antitone (fun u : ℝ ↦ if u ≤ ε then τ 0 + ((τ ε - τ 0) / ε) * u else τ u) := by
  let m : ℝ := (τ ε - τ 0) / ε
  have hm : m ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hτ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε.le) hε.le)) hε.le
  intro x y hxy
  dsimp only
  by_cases hx : x ≤ ε <;> by_cases hy : y ≤ ε <;> simp only [hx, hy, ↓reduceIte]
  · exact add_le_add_right (mul_le_mul_of_nonpos_left hxy hm) (τ 0)
  · have hmy : τ y ≤ τ ε := hτ_anti (mem_Ici.mpr hε.le)
      (mem_Ici.mpr (hε.le.trans (not_le.mp hy).le)) (not_le.mp hy).le
    have hε_eq : τ 0 + m * ε = τ ε := by
      dsimp only [m]; rw [div_mul_cancel₀ _ hε.ne']; ring
    have hx_le : τ 0 + m * ε ≤ τ 0 + ((τ ε - τ 0) / ε) * x :=
      add_le_add_right (mul_le_mul_of_nonpos_left hx hm) (τ 0)
    exact hmy.trans (le_trans (le_of_eq hε_eq.symm) hx_le)
  · exact absurd (hx (hxy.trans hy)) False.elim
  · exact hτ_anti (mem_Ici.mpr (hε.le.trans (not_le.mp hx).le))
      (mem_Ici.mpr (hε.le.trans (not_le.mp hy).le)) hxy

private lemma convexOn_secantExt {τ : ℝ → ℝ} (hτ_conv : ConvexOn ℝ (Set.Ici 0) τ) {ε : ℝ}
    (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ if u ≤ ε then τ 0 + ((τ ε - τ 0) / ε) * u else τ u) := by
  let m : ℝ := (τ ε - τ 0) / ε
  let g : ℝ → ℝ := fun u ↦ if u ≤ ε then τ 0 + m * u else τ u
  change ConvexOn ℝ Set.univ g
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz : z ≤ ε
  · have hx : x ≤ ε := hxy.le.trans (hyz.le.trans hz)
    have hy : y ≤ ε := hyz.le.trans hz
    simp only [g, hx, hy, hz, ↓reduceIte]
    have h1 : ((τ 0 + m * y) - (τ 0 + m * x)) / (y - x) = m := by
      rw [show (τ 0 + m * y) - (τ 0 + m * x) = m * (y - x) by ring,
        mul_div_cancel_right₀ _ (sub_pos.mpr hxy).ne']
    have h2 : ((τ 0 + m * z) - (τ 0 + m * y)) / (z - y) = m := by
      rw [show (τ 0 + m * z) - (τ 0 + m * y) = m * (z - y) by ring,
        mul_div_cancel_right₀ _ (sub_pos.mpr hyz).ne']
    rw [h1, h2]
  · push Not at hz
    by_cases hx : x ≤ ε
    · by_cases hy : y ≤ ε
      · simp only [g, hx, hy, not_le.mpr hz, ↓reduceIte]
        have hLHS : ((τ 0 + m * y) - (τ 0 + m * x)) / (y - x) = m := by
          rw [show (τ 0 + m * y) - (τ 0 + m * x) = m * (y - x) by ring,
            mul_div_cancel_right₀ _ (sub_pos.mpr hxy).ne']
        have hsec := hτ_conv.secant_mono (a := (0 : ℝ)) (x := ε) (y := z)
          le_rfl hε.le (hε.trans hz).le hε.ne' (hε.trans hz).ne' hz.le
        simp only [sub_zero] at hsec
        have hz_ge : τ 0 + m * z ≤ τ z := by
          have hm_le := mul_le_mul_of_nonneg_right hsec (hε.trans hz).le
          rw [div_mul_cancel₀ _ (hε.trans hz).ne'] at hm_le
          dsimp only [m]; linarith
        rw [hLHS, le_div_iff₀ (sub_pos.mpr hyz)]
        linarith
      · push Not at hy
        simp only [g, hx, not_le.mpr hy, not_le.mpr hz, ↓reduceIte]
        have h1 := hτ_conv.slope_mono_adjacent (x := (0 : ℝ)) (y := ε) (z := y)
          le_rfl (hε.trans hy).le hε hy
        have h2 := hτ_conv.slope_mono_adjacent (x := ε) (y := y) (z := z)
          hε.le (hε.trans (hy.trans hyz)).le hy hyz
        simp only [sub_zero] at h1
        set s : ℝ := (τ z - τ y) / (z - y)
        have hms : m ≤ s := h1.trans h2
        have hyε : τ y - τ ε ≤ s * (y - ε) := by
          have := mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hy).le
          rwa [div_mul_cancel₀ _ (sub_pos.mpr hy).ne'] at this
        have hε0 : τ ε - τ 0 = m * ε := by
          dsimp only [m]; rw [div_mul_cancel₀ _ hε.ne']
        have hmεx : m * (ε - x) ≤ s * (ε - x) :=
          mul_le_mul_of_nonneg_right hms (sub_nonneg.mpr hx)
        rw [div_le_iff₀ (sub_pos.mpr hxy)]
        linarith
    · push Not at hx
      have hy : ε < y := hx.trans hxy
      simp only [g, not_le.mpr hx, not_le.mpr hy, not_le.mpr hz, ↓reduceIte]
      exact hτ_conv.slope_mono_adjacent (hε.le.trans hx.le) (hε.le.trans hz.le) hxy hyz

/-- **Half-line extension lemma**: if `IsDecreasingConvexOrder μ ν` holds between measures `μ` and
`ν` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`, `ν (Set.Iio 0) = 0`), then
`∫ x, τ x ∂μ ≤ ∫ y, τ y ∂ν` holds for every function `τ : ℝ → ℝ` that is antitone and convex on
`Set.Ici 0` and integrable under both `μ` and `ν`. -/
theorem IsDecreasingConvexOrder.integral_le_of_nonneg {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {τ : ℝ → ℝ} (hτ_anti : AntitoneOn τ (Set.Ici 0)) (hτ_conv : ConvexOn ℝ (Set.Ici 0) τ)
    (hτμ : Integrable τ μ) (hτν : Integrable τ ν) :
    ∫ x, τ x ∂μ ≤ ∫ y, τ y ∂ν := by
  have := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_le (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]; rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ → ℝ → ℝ := fun n u ↦ if u ≤ ε n then τ 0 + ((τ (ε n) - τ 0) / ε n) * u else τ u
  have hg_anti (n : ℕ) : Antitone (g n) := antitone_secantExt hτ_anti (hε_pos n)
  have hg_conv (n : ℕ) : ConvexOn ℝ Set.univ (g n) := convexOn_secantExt hτ_conv (hε_pos n)
  have hg_bound (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : ‖g n u‖ ≤ |τ 0| + |τ 1| + ‖τ u‖ := by
    dsimp only [g]
    by_cases huε : u ≤ ε n
    · rw [ite_eq_left huε, Real.norm_eq_abs]
      let t : ℝ := u / ε n
      have ht0 : 0 ≤ t := div_nonneg hu (hε_pos n).le
      have ht1 : t ≤ 1 := (div_le_one (hε_pos n)).mpr huε
      have hcomb : τ 0 + ((τ (ε n) - τ 0) / ε n) * u = (1 - t) * τ 0 + t * τ (ε n) := by
        dsimp only [t]; field_simp [(hε_pos n).ne']; ring
      have hτε_lo : τ 1 ≤ τ (ε n) := hτ_anti (mem_Ici.mpr (hε_pos n).le) (mem_Ici.mpr zero_le_one)
        (hε_le n)
      have hτε_hi : τ (ε n) ≤ τ 0 := hτ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hε_pos n).le)
        (hε_pos n).le
      have hτε_abs : |τ (ε n)| ≤ |τ 0| + |τ 1| := abs_le.mpr
        ⟨by linarith [neg_abs_le (τ 1), abs_nonneg (τ 0)],
          by linarith [le_abs_self (τ 0), abs_nonneg (τ 1)]⟩
      rw [hcomb]
      have htri : |(1 - t) * τ 0 + t * τ (ε n)| ≤ |τ 0| + |τ 1| :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
          nlinarith [abs_nonneg (τ 1)]
      exact htri.trans (le_add_of_nonneg_right (norm_nonneg (τ u)))
    · rw [ite_eq_right huε]
      linarith [abs_nonneg (τ 0), abs_nonneg (τ 1)]
  have hg_tend {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun n ↦ g n u) atTop (𝓝 (τ u)) := by
    rcases hu.eq_or_lt with rfl | hu_pos
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        simp only [g, ite_eq_left (hε_pos n).le, mul_zero, add_zero])
    · obtain ⟨N, hN⟩ := exists_nat_gt u⁻¹
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hεu : ¬ (u ≤ ε n) := not_le.mpr <| by
        dsimp only [ε]; rw [inv_lt_comm₀ (by positivity) hu_pos]
        exact hN.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      exact (ite_eq_right hεu).symm
  have hae_nonneg {ξ : Measure ℝ} (hξ0 : ξ (Set.Iio 0) = 0) : ∀ᵐ u ∂ξ, 0 ≤ u := by
    rw [ae_iff]; convert hξ0 using 2; ext x; simp
  have h_tend {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ0 : ξ (Set.Iio 0) = 0)
      (hτξ : Integrable τ ξ) :
      Tendsto (fun n ↦ ∫ x, g n x ∂ξ) atTop (𝓝 (∫ x, τ x ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |τ 0| + |τ 1| + ‖τ x‖)
      (fun n ↦ (hg_anti n).measurable.aestronglyMeasurable)
      ((integrable_const (|τ 0| + |τ 1|)).add hτξ.norm)
      (fun n ↦ (hae_nonneg hξ0).mono fun x hx ↦ hg_bound n hx)
      ((hae_nonneg hξ0).mono fun x hx ↦ hg_tend hx)
  refine le_of_tendsto_of_tendsto (h_tend hμ0 hτμ) (h_tend hν0 hτν)
    (Eventually.of_forall fun n ↦ ?_)
  have hg_int {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ0 : ξ (Set.Iio 0) = 0)
      (hτξ : Integrable τ ξ) : Integrable (g n) ξ :=
    ((integrable_const (|τ 0| + |τ 1|)).add hτξ.norm).mono'
      (hg_anti n).measurable.aestronglyMeasurable ((hae_nonneg hξ0).mono fun x hx ↦ hg_bound n hx)
  exact h.integral_le (hg_anti n) (hg_conv n) (hg_int hμ0 hτμ) (hg_int hν0 hτν)

/-- Decreasing convex order implies reversed ordering of expectations:
`∫ y, y ∂ν ≤ ∫ x, x ∂μ`. -/
theorem IsDecreasingConvexOrder.integral_id_ge {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) : ∫ y, y ∂ν ≤ ∫ x, x ∂μ := by
  have hle := h.integral_le (fun _ _ hxy ↦ neg_le_neg hxy)
    (concaveOn_id convex_univ).neg h.hasFiniteFirstMoment_left.integrable_id.neg
    h.hasFiniteFirstMoment_right.integrable_id.neg
  change ∫ x, -x ∂μ ≤ ∫ y, -y ∂ν at hle
  rw [integral_neg, integral_neg] at hle
  linarith

/-- Negative-part `rpow` moment monotonicity for `1 ≤ p` under `IsDecreasingConvexOrder`. -/
theorem IsDecreasingConvexOrder.integral_max_neg_zero_rpow_le {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) {p : ℝ} (hp : 1 ≤ p)
    (hμp : Integrable (fun x : ℝ ↦ (max (-x) 0) ^ p) μ)
    (hνp : Integrable (fun y : ℝ ↦ (max (-y) 0) ^ p) ν) :
    ∫ x, (max (-x) 0) ^ p ∂μ ≤ ∫ y, (max (-y) 0) ^ p ∂ν := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine h.integral_le (fun _ _ hxy ↦
      Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 (neg_le_neg hxy)) hp0)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ hμp hνp
  have hmax_conv : max (-(a * x + b * y)) 0 ≤ a * max (-x) 0 + b * max (-y) 0 := by
    have hc : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (-z) 0) :=
      (concaveOn_id convex_univ).neg.sup (convexOn_const 0 convex_univ)
    simpa only [smul_eq_mul] using hc.2 (mem_univ x) (mem_univ y) ha hb hab
  simpa only [smul_eq_mul] using (Real.rpow_le_rpow (le_max_right _ 0) hmax_conv hp0).trans
    ((convexOn_rpow hp).2 (le_max_right (-x) 0) (le_max_right (-y) 0) ha hb hab)

/-- Negative-half-line moment monotonicity: if `μ` and `ν` are supported on `(-∞, 0]` and stand
in `IsDecreasingConvexOrder μ ν`, then `∫ x, (-x) ^ p ∂μ ≤ ∫ y, (-y) ^ p ∂ν` for every `p ≥ 1`
with integrable `p`-th moments. -/
theorem IsDecreasingConvexOrder.integral_neg_rpow_le {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) (hμ0 : μ (Set.Ioi 0) = 0) (hν0 : ν (Set.Ioi 0) = 0)
    {p : ℝ} (hp : 1 ≤ p) (hμp : Integrable (fun x : ℝ ↦ (-x) ^ p) μ)
    (hνp : Integrable (fun y : ℝ ↦ (-y) ^ p) ν) : ∫ x, (-x) ^ p ∂μ ≤ ∫ y, (-y) ^ p ∂ν := by
  have hae {ξ : Measure ℝ} (hξ0 : ξ (Set.Ioi 0) = 0) :
      (fun x : ℝ ↦ (-x) ^ p) =ᵐ[ξ] fun x ↦ (max (-x) 0) ^ p :=
    (by rw [ae_iff]; convert hξ0 using 2; ext x; simp : ∀ᵐ x ∂ξ, x ≤ 0).mono
      fun _ hx ↦ by dsimp only; rw [max_eq_left (neg_nonneg.mpr hx)]
  rw [integral_congr_ae (hae hμ0), integral_congr_ae (hae hν0)]
  exact h.integral_max_neg_zero_rpow_le hp (hμp.congr (hae hμ0)) (hνp.congr (hae hν0))

/-- Fractional-power moment comparison on `[0, ∞)`: if `μ` and `ν` are supported on `[0, ∞)` and
stand in `IsDecreasingConvexOrder μ ν`, then `∫ y, y ^ p ∂ν ≤ ∫ x, x ^ p ∂μ` for every
`0 ≤ p ≤ 1` with integrable `p`-th moments. -/
theorem IsDecreasingConvexOrder.integral_rpow_ge_of_nonneg {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμp : Integrable (fun x : ℝ ↦ x ^ p) μ)
    (hνp : Integrable (fun y : ℝ ↦ y ^ p) ν) : ∫ y, y ^ p ∂ν ≤ ∫ x, x ^ p ∂μ := by
  have hle := h.integral_le_of_nonneg hμ0 hν0
    (fun _ hx _ _ hxy ↦ neg_le_neg (Real.rpow_le_rpow hx hxy hp0))
    (Real.concaveOn_rpow hp0 hp1).neg hμp.neg hνp.neg
  change ∫ x, -(x ^ p) ∂μ ≤ ∫ y, -(y ^ p) ∂ν at hle
  rw [integral_neg, integral_neg] at hle
  linarith

/-- Equal-mean variance comparison: if `IsDecreasingConvexOrder μ ν` holds with equal means and
finite second moments (`MemLp id 2 μ`, `MemLp id 2 ν`), then `Var[id; μ] ≤ Var[id; ν]`. -/
theorem IsDecreasingConvexOrder.variance_le_of_integral_eq {μ ν : Measure ℝ}
    (h : IsDecreasingConvexOrder μ ν) (hmean : ∫ x, x ∂μ = ∫ y, y ∂ν)
    (hμ2 : MemLp (id : ℝ → ℝ) 2 μ) (hν2 : MemLp (id : ℝ → ℝ) 2 ν) :
    Var[id; μ] ≤ Var[id; ν] := by
  have := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hcx := isDecreasingConvexOrder_and_integral_eq_iff_convexOrder.mp ⟨h, hmean⟩
  set m : ℝ := ∫ x, x ∂μ
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - m) ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hb1 : b = 1 - a := by linarith
      subst hb1; simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id]
  change ∫ x, (x - m) ^ 2 ∂μ ≤ ∫ y, (y - ∫ z, z ∂ν) ^ 2 ∂ν
  rw [← hmean]
  exact hcx.integral_le hconv (by fun_prop)
    (hμ2.sub (memLp_const m)).integrable_sq (hν2.sub (memLp_const m)).integrable_sq

/-! ### Non-vacuity and sharpness witnesses -/

/-- Reverse-ordered Dirac masses `b ≤ a` satisfy `IsDecreasingConvexOrder (dirac a) (dirac b)`. -/
theorem isDecreasingConvexOrder_dirac_of_ge {a b : ℝ} (hab : b ≤ a) :
    IsDecreasingConvexOrder (Measure.dirac a) (Measure.dirac b) :=
  (isStochasticallyDominated_dirac_of_le hab).isDecreasingConvexOrder
    (hasFiniteFirstMoment_dirac a) (hasFiniteFirstMoment_dirac b)

/-- Increasing Dirac masses `a < b` fail `IsDecreasingConvexOrder`. -/
theorem not_isDecreasingConvexOrder_dirac_of_lt {a b : ℝ} (hab : a < b) :
    ¬ IsDecreasingConvexOrder (Measure.dirac a) (Measure.dirac b) := fun h ↦ by
  have hge := h.integral_id_ge; simp only [integral_dirac] at hge; linarith

/-- Strict non-vacuity witness for `ProbabilityTheory.IsDecreasingConvexOrder`. -/
theorem exists_ne_isDecreasingConvexOrder :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ IsDecreasingConvexOrder μ ν :=
  ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance,
    fun h ↦ by have hv := congrArg (fun m : Measure ℝ ↦ m ({1} : Set ℝ)) h; simp at hv,
    isDecreasingConvexOrder_dirac_of_ge zero_le_one⟩

/-- Non-tautology witness for `ProbabilityTheory.IsDecreasingConvexOrder`. -/
theorem exists_not_isDecreasingConvexOrder :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsDecreasingConvexOrder μ ν :=
  ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance,
    not_isDecreasingConvexOrder_dirac_of_lt zero_lt_one⟩

/-- Separation witness: `IsDecreasingConvexOrder` holds for `dirac 1` and `dirac 0`, whereas
`ConvexOrder` fails because their means differ. -/
theorem exists_isDecreasingConvexOrder_not_convexOrder :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsDecreasingConvexOrder μ ν ∧ ¬ ConvexOrder μ ν :=
  ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance,
    isDecreasingConvexOrder_dirac_of_ge zero_le_one, not_convexOrder_dirac_of_ne one_ne_zero⟩

/-- Separation witness: `IsDecreasingConvexOrder` holds between `dirac 0` and
`barycentricBalayageMeasure (-1) 0 1`, whereas reversed first-order stochastic dominance fails. -/
theorem exists_isDecreasingConvexOrder_not_isStochasticallyDominated :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsDecreasingConvexOrder μ ν ∧ ¬ IsStochasticallyDominated ν μ := by
  let ν := barycentricBalayageMeasure (-1) 0 1
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Measure.dirac 0, ν, inferInstance, this,
    (convexOrder_dirac_barycentricBalayageMeasure
      (by norm_num) (by norm_num) (by norm_num)).isDecreasingConvexOrder,
    fun hst ↦ ?_⟩
  have hcdf := (isStochasticallyDominated_iff_cdf_le ν (Measure.dirac 0)).mp hst (1 / 2)
  have h1 : cdf (Measure.dirac (0 : ℝ)) (1 / 2) = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2)), Pi.one_apply,
      ENNReal.toReal_one]
  have h2 : cdf ν (1 / 2) = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def,
      barycentricBalayageMeasure_apply (-1) 0 1 measurableSet_Iic,
      Set.indicator_of_mem (by norm_num : (-1 : ℝ) ∈ Set.Iic (1 / 2)),
      Set.indicator_of_notMem (by norm_num : ¬ ((1 : ℝ) ∈ Set.Iic (1 / 2))),
      Pi.one_apply, mul_one, mul_zero, add_zero,
      baryWeightLeft_apply, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

/-- Constant random variables `b ≤ a` form a supermartingale coupling under any finite measure. -/
theorem isSupermartingaleCoupling_const_of_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {a b : ℝ} (hab : b ≤ a) :
    IsSupermartingaleCoupling (fun _ : Ω ↦ a) (fun _ : Ω ↦ b) P := by
  refine ⟨inferInstance, measurable_const, integrable_const a, integrable_const b, ?_⟩
  rw [condExp_const measurable_const.comap_le b]; exact ae_of_all P fun _ ↦ hab

/-- Non-tautology witness for `ProbabilityTheory.IsSupermartingaleCoupling`. -/
theorem not_isSupermartingaleCoupling_const_zero_one :
    ¬ IsSupermartingaleCoupling (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac 0) :=
  fun h ↦ by have hge := h.integral_ge; simp only [integral_dirac] at hge; linarith

/-- Strict non-vacuity witness for `ProbabilityTheory.IsSupermartingaleCoupling`. -/
theorem exists_ne_isSupermartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧ X ≠ Y ∧ IsSupermartingaleCoupling X Y P :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, Measure.dirac 0, inferInstance, fun h ↦ one_ne_zero (congrFun h 0),
    isSupermartingaleCoupling_const_of_ge (Measure.dirac 0) zero_le_one⟩

/-- Existential non-tautology witness for `ProbabilityTheory.IsSupermartingaleCoupling`. -/
theorem exists_not_isSupermartingaleCoupling :
    ∃ (X Y : ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧ ¬ IsSupermartingaleCoupling X Y P :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, Measure.dirac 0, inferInstance,
    not_isSupermartingaleCoupling_const_zero_one⟩

end DecreasingConvexOrder

end ProbabilityTheory
