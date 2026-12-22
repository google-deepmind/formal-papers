/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.BetaPrime.Moments
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.Sums

/-!
# Multivariate Pareto Type II Distributions and Gamma Scale Mixtures

This module develops the univariate Pareto Type II (Lomax) distribution and the multivariate
Pareto Type II distribution $\mathcal{P}_2^{(N)}(m, h)$ on `Fin N → ℝ` (Arnold 2014;
Kotz–Balakrishnan–Johnson 2000, §52.4; Lindley–Singpurwalla 1986), unified through their latent
Gamma–exponential scale-mixture representation.

## Main declarations

* `ProbabilityTheory.paretoTypeIIPDFReal`, `ProbabilityTheory.paretoTypeIIPDF`,
  `ProbabilityTheory.paretoTypeIIMeasure`, `ProbabilityTheory.paretoTypeIISurvival`:
  univariate Pareto Type II density, law, and survival function, bridged to
  `TauCeti.Probability.generalizedParetoMeasure` via
  `paretoTypeIIPDFReal_eq_generalizedParetoPDFReal` and
  `paretoTypeIIMeasure_eq_generalizedParetoMeasure`, together with normalization, CDF, tail and
  interval integrals, sharp first-moment threshold, mean, variance, and Gamma Laplace-mixture
  identity (`setIntegral_rpow_mul_exp_Ioi`, `setIntegral_expPDFReal_mul_gammaPDFReal_Ioi`).
* `ProbabilityTheory.risingFactorialReal`, `ProbabilityTheory.multivariateParetoPDFReal`,
  `ProbabilityTheory.multivariateParetoPDF`, `ProbabilityTheory.multivariateParetoMeasure`:
  Pochhammer rising factorial `(m)_N` and multivariate Pareto Type II density and measure on
  `Fin N → ℝ`.
* `ProbabilityTheory.setIntegral_prod_exp_mul_gammaPDFReal_Ioi`,
  `ProbabilityTheory.map_div_gammaMeasure_multivariateParetoMeasure`,
  `ProbabilityTheory.hasLaw_div_gammaMeasure_multivariateParetoMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_multivariateParetoMeasure`,
  `ProbabilityTheory.integral_multivariateParetoPDFReal_eq_one`:
  Gamma–exponential scale-mixture representation and normalization.
* `ProbabilityTheory.map_subvector_multivariateParetoMeasure`,
  `ProbabilityTheory.map_eval_multivariateParetoMeasure`,
  `ProbabilityTheory.map_pair_multivariateParetoMeasure`,
  `ProbabilityTheory.multivariateParetoPDFReal_two_eq_mul_right`,
  `ProbabilityTheory.multivariateParetoPDFReal_two_eq_mul_left`,
  `ProbabilityTheory.integral_snd_multivariateParetoPDFReal_two`,
  `ProbabilityTheory.integral_fst_multivariateParetoPDFReal_two`,
  `ProbabilityTheory.map_mul_multivariateParetoMeasure`,
  `ProbabilityTheory.measureReal_Ici_multivariateParetoMeasure`:
  subvector closure, marginals, bivariate conditional factorization, standardization, and joint
  survival function.
* `ProbabilityTheory.integral_mul_cond_paretoTypeIIPDFReal`,
  `ProbabilityTheory.integral_eval_multivariateParetoMeasure`,
  `ProbabilityTheory.variance_eval_multivariateParetoMeasure`,
  `ProbabilityTheory.covariance_eval_multivariateParetoMeasure`,
  `ProbabilityTheory.correlation_eval_multivariateParetoMeasure`,
  `ProbabilityTheory.map_sum_mul_multivariateParetoMeasure`,
  `ProbabilityTheory.HasLaw.sum_mul_multivariateParetoMeasure`:
  linear conditional regression, moments, equicorrelation `1 / m`, and beta-prime weighted-sum law.

## References

* Akbar Asgharzadeh, Éric Marchand, Ali Saadati Nik, *Bayesian prediction regions and density
  estimation with type-2 censored data*, arXiv:2403.06718 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Univariate Pareto Type II (Lomax) distribution -/

section Univariate

variable {ℓ h t a b : ℝ}

/-- Real-valued density of the univariate Pareto Type II (Lomax) distribution with shape `ℓ` and
inverse-scale `h`, equal to `ℓ * h * (1 + h * t) ^ (-(ℓ + 1))` when `0 < ℓ`, `0 < h`, and `0 < t`,
and `0` otherwise. -/
noncomputable def paretoTypeIIPDFReal (ℓ h t : ℝ) : ℝ :=
  if 0 < ℓ ∧ 0 < h ∧ 0 < t then ℓ * h * (1 + h * t) ^ (-(ℓ + 1)) else 0

/-- Extended nonnegative density of the univariate Pareto Type II distribution. -/
noncomputable def paretoTypeIIPDF (ℓ h t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (paretoTypeIIPDFReal ℓ h t)

/-- Univariate Pareto Type II (Lomax) measure on `ℝ` with shape `ℓ` and inverse-scale `h`, equal to
Lebesgue measure weighted by `paretoTypeIIPDF ℓ h` when `0 < ℓ` and `0 < h`, and `0` otherwise. -/
noncomputable def paretoTypeIIMeasure (ℓ h : ℝ) : Measure ℝ :=
  if 0 < ℓ ∧ 0 < h then volume.withDensity (paretoTypeIIPDF ℓ h) else 0

/-- Survival function of the univariate Pareto Type II distribution with shape `ℓ` and
inverse-scale `h`, equal to `(1 + h * t) ^ (-ℓ)` for `t > 0` and `1` for `t ≤ 0` when `0 < ℓ` and
`0 < h`, and `0` otherwise. -/
noncomputable def paretoTypeIISurvival (ℓ h t : ℝ) : ℝ :=
  if 0 < ℓ ∧ 0 < h then if 0 < t then (1 + h * t) ^ (-ℓ) else 1 else 0

/-- Unfolding lemma for `paretoTypeIIPDFReal`. -/
theorem paretoTypeIIPDFReal_def (ℓ h t : ℝ) :
    paretoTypeIIPDFReal ℓ h t =
      if 0 < ℓ ∧ 0 < h ∧ 0 < t then ℓ * h * (1 + h * t) ^ (-(ℓ + 1)) else 0 := by rfl

/-- Unfolding lemma for `paretoTypeIIPDF`. -/
theorem paretoTypeIIPDF_def (ℓ h t : ℝ) :
    paretoTypeIIPDF ℓ h t = ENNReal.ofReal (paretoTypeIIPDFReal ℓ h t) := by rfl

/-- Unfolding lemma for `paretoTypeIIMeasure`. -/
theorem paretoTypeIIMeasure_def (ℓ h : ℝ) :
    paretoTypeIIMeasure ℓ h =
      if 0 < ℓ ∧ 0 < h then volume.withDensity (paretoTypeIIPDF ℓ h) else 0 := by rfl

/-- Unfolding lemma for `paretoTypeIISurvival`. -/
theorem paretoTypeIISurvival_def (ℓ h t : ℝ) :
    paretoTypeIISurvival ℓ h t =
      if 0 < ℓ ∧ 0 < h then if 0 < t then (1 + h * t) ^ (-ℓ) else 1 else 0 := by rfl

@[simp, grind =] theorem paretoTypeIIPDFReal_of_pos (hℓ : 0 < ℓ) (hh : 0 < h) (ht : 0 < t) :
    paretoTypeIIPDFReal ℓ h t = ℓ * h * (1 + h * t) ^ (-(ℓ + 1)) :=
  ite_eq_left ⟨hℓ, hh, ht⟩

@[simp, grind =] theorem paretoTypeIIPDFReal_of_nonpos (ht : t ≤ 0) (ℓ h : ℝ) :
    paretoTypeIIPDFReal ℓ h t = 0 :=
  ite_eq_right fun hp ↦ (not_lt.mpr ht) hp.2.2

@[simp, grind =] theorem paretoTypeIIPDFReal_of_not_pos (hpar : ¬ (0 < ℓ ∧ 0 < h)) (t : ℝ) :
    paretoTypeIIPDFReal ℓ h t = 0 :=
  ite_eq_right fun hp ↦ hpar ⟨hp.1, hp.2.1⟩

@[simp, grind =] theorem paretoTypeIIPDF_of_pos (hℓ : 0 < ℓ) (hh : 0 < h) (ht : 0 < t) :
    paretoTypeIIPDF ℓ h t = ENNReal.ofReal (ℓ * h * (1 + h * t) ^ (-(ℓ + 1))) := by
  rw [paretoTypeIIPDF_def, paretoTypeIIPDFReal_of_pos hℓ hh ht]

@[simp, grind =] theorem paretoTypeIIPDF_of_nonpos (ht : t ≤ 0) (ℓ h : ℝ) :
    paretoTypeIIPDF ℓ h t = 0 := by
  rw [paretoTypeIIPDF_def, paretoTypeIIPDFReal_of_nonpos ht, ENNReal.ofReal_zero]

@[simp, grind =] theorem paretoTypeIIPDF_of_not_pos (hpar : ¬ (0 < ℓ ∧ 0 < h)) (t : ℝ) :
    paretoTypeIIPDF ℓ h t = 0 := by
  rw [paretoTypeIIPDF_def, paretoTypeIIPDFReal_of_not_pos hpar, ENNReal.ofReal_zero]

/-- At positive shape and inverse-scale, `paretoTypeIIMeasure` is Lebesgue measure weighted by
`paretoTypeIIPDF`. -/
theorem paretoTypeIIMeasure_of_pos (hℓ : 0 < ℓ) (hh : 0 < h) :
    paretoTypeIIMeasure ℓ h = volume.withDensity (paretoTypeIIPDF ℓ h) :=
  ite_eq_left ⟨hℓ, hh⟩

@[simp, grind =] theorem paretoTypeIIMeasure_of_not_pos (hpar : ¬ (0 < ℓ ∧ 0 < h)) :
    paretoTypeIIMeasure ℓ h = 0 :=
  ite_eq_right hpar

/-- At all parameter values, `paretoTypeIIMeasure` equals `volume.withDensity (paretoTypeIIPDF)`. -/
theorem paretoTypeIIMeasure_eq_withDensity (ℓ h : ℝ) :
    paretoTypeIIMeasure ℓ h = volume.withDensity (paretoTypeIIPDF ℓ h) := by
  by_cases hp : 0 < ℓ ∧ 0 < h
  · exact paretoTypeIIMeasure_of_pos hp.1 hp.2
  · have hzero : paretoTypeIIPDF ℓ h = 0 := by ext t; exact paretoTypeIIPDF_of_not_pos hp t
    rw [paretoTypeIIMeasure_of_not_pos hp, hzero, withDensity_zero]

@[simp, grind =] theorem paretoTypeIISurvival_of_pos (hℓ : 0 < ℓ) (hh : 0 < h) (ht : 0 < t) :
    paretoTypeIISurvival ℓ h t = (1 + h * t) ^ (-ℓ) := by
  simp [paretoTypeIISurvival, hℓ, hh, ht]

@[simp, grind =] theorem paretoTypeIISurvival_of_nonpos (hℓ : 0 < ℓ) (hh : 0 < h) (ht : t ≤ 0) :
    paretoTypeIISurvival ℓ h t = 1 := by
  simp [paretoTypeIISurvival, hℓ, hh, not_lt.mpr ht]

@[simp, grind =] theorem paretoTypeIISurvival_of_not_pos (hpar : ¬ (0 < ℓ ∧ 0 < h)) (t : ℝ) :
    paretoTypeIISurvival ℓ h t = 0 :=
  ite_eq_right hpar

/-- On `[0, ∞)`, the Pareto Type II survival function equals `(1 + h * t) ^ (-ℓ)` for `0 < ℓ` and
`0 < h`. -/
theorem paretoTypeIISurvival_of_nonneg (hℓ : 0 < ℓ) (hh : 0 < h) (ht : 0 ≤ t) :
    paretoTypeIISurvival ℓ h t = (1 + h * t) ^ (-ℓ) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [hℓ, hh]
  · exact paretoTypeIISurvival_of_pos hℓ hh ht'

/-- The real Pareto Type II density is nonnegative everywhere. -/
theorem paretoTypeIIPDFReal_nonneg (ℓ h t : ℝ) : 0 ≤ paretoTypeIIPDFReal ℓ h t := by
  rw [paretoTypeIIPDFReal_def]
  split_ifs with hp
  · obtain ⟨hℓ, hh, ht⟩ := hp; positivity
  · exact le_rfl

/-- The real Pareto Type II density is strictly positive on `(0, ∞)` when `0 < ℓ` and `0 < h`. -/
theorem paretoTypeIIPDFReal_pos (hℓ : 0 < ℓ) (hh : 0 < h) (ht : 0 < t) :
    0 < paretoTypeIIPDFReal ℓ h t := by
  rw [paretoTypeIIPDFReal_of_pos hℓ hh ht]; positivity

@[simp] theorem paretoTypeIIPDFReal_pos_iff :
    0 < paretoTypeIIPDFReal ℓ h t ↔ 0 < ℓ ∧ 0 < h ∧ 0 < t := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hℓ, hh, ht⟩ ↦ paretoTypeIIPDFReal_pos hℓ hh ht⟩
  by_contra hc; rw [paretoTypeIIPDFReal_def, ite_eq_right hc] at hpos; exact lt_irrefl 0 hpos

@[simp, grind =] theorem toReal_paretoTypeIIPDF (ℓ h t : ℝ) :
    (paretoTypeIIPDF ℓ h t).toReal = paretoTypeIIPDFReal ℓ h t :=
  ENNReal.toReal_ofReal (paretoTypeIIPDFReal_nonneg ℓ h t)

/-- Joint measurability of `paretoTypeIIPDFReal` in `(ℓ, h, t)`. -/
@[fun_prop] theorem measurable_uncurry_paretoTypeIIPDFReal :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ paretoTypeIIPDFReal p.1.1 p.1.2 p.2 := by
  unfold paretoTypeIIPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Measurability of `paretoTypeIIPDFReal ℓ h`. -/
@[fun_prop] theorem measurable_paretoTypeIIPDFReal (ℓ h : ℝ) :
    Measurable (paretoTypeIIPDFReal ℓ h) :=
  measurable_uncurry_paretoTypeIIPDFReal.comp (measurable_prodMk_left (x := (ℓ, h)))

/-- Measurability of `paretoTypeIIPDF ℓ h`. -/
@[fun_prop] theorem measurable_paretoTypeIIPDF (ℓ h : ℝ) : Measurable (paretoTypeIIPDF ℓ h) :=
  (measurable_paretoTypeIIPDFReal ℓ h).ennreal_ofReal

/-- Measurability of `paretoTypeIISurvival ℓ h`. -/
@[fun_prop] theorem measurable_paretoTypeIISurvival (ℓ h : ℝ) :
    Measurable (paretoTypeIISurvival ℓ h) := by
  unfold paretoTypeIISurvival
  by_cases hp : 0 < ℓ ∧ 0 < h
  · simp only [hp, and_self, ↓reduceIte]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · simp only [hp, ↓reduceIte]; exact measurable_const

/-- Bridge from the Pareto Type II density to the generalized Pareto density with scale
`(ℓ * h)⁻¹` and positive shape `ℓ⁻¹`. -/
theorem paretoTypeIIPDFReal_eq_generalizedParetoPDFReal (hℓ : 0 < ℓ) (hh : 0 < h) (t : ℝ) :
    paretoTypeIIPDFReal ℓ h t = TauCeti.Probability.generalizedParetoPDFReal (ℓ * h)⁻¹ ℓ⁻¹ t := by
  have hs : 0 < (ℓ * h)⁻¹ := inv_pos.mpr (mul_pos hℓ hh)
  have hξ : (ℓ⁻¹ : ℝ) ≠ 0 := inv_ne_zero hℓ.ne'
  rcases le_or_gt t 0 with ht | ht
  · rw [paretoTypeIIPDFReal_of_nonpos ht,
      TauCeti.Probability.generalizedParetoPDFReal_of_nonpos ht]
  · have harg : 1 + ℓ⁻¹ * t / (ℓ * h)⁻¹ = 1 + h * t := by field_simp
    rw [paretoTypeIIPDFReal_of_pos hℓ hh ht,
      TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hξ ht (harg ▸ by positivity),
      harg, inv_inv, show -ℓ - 1 = -(ℓ + 1) by ring]
    field_simp

/-- Bridge from `paretoTypeIIMeasure ℓ h` to `TauCeti.Probability.generalizedParetoMeasure` at
scale `(ℓ * h)⁻¹` and shape `ℓ⁻¹`. -/
theorem paretoTypeIIMeasure_eq_generalizedParetoMeasure (hℓ : 0 < ℓ) (hh : 0 < h) :
    paretoTypeIIMeasure ℓ h = TauCeti.Probability.generalizedParetoMeasure (ℓ * h)⁻¹ ℓ⁻¹ := by
  rw [paretoTypeIIMeasure_of_pos hℓ hh,
    TauCeti.Probability.generalizedParetoMeasure_eq_withDensity]
  congr 1; funext t
  rw [paretoTypeIIPDF_def, TauCeti.Probability.generalizedParetoPDF_eq_ofReal,
    paretoTypeIIPDFReal_eq_generalizedParetoPDFReal hℓ hh t]

/-- At positive shape and inverse-scale, `paretoTypeIIMeasure ℓ h` is a probability measure. -/
theorem isProbabilityMeasure_paretoTypeIIMeasure (hℓ : 0 < ℓ) (hh : 0 < h) :
    IsProbabilityMeasure (paretoTypeIIMeasure ℓ h) := by
  rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ hh]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (inv_pos.mpr (mul_pos hℓ hh)) ℓ⁻¹

/-- The real Pareto Type II density integrates to `1` over `ℝ` when `0 < ℓ` and `0 < h`. -/
theorem integral_paretoTypeIIPDFReal_eq_one (hℓ : 0 < ℓ) (hh : 0 < h) :
    ∫ t, paretoTypeIIPDFReal ℓ h t = 1 := by
  simp_rw [paretoTypeIIPDFReal_eq_generalizedParetoPDFReal hℓ hh]
  exact TauCeti.Probability.integral_generalizedParetoPDFReal_eq_one
    (inv_pos.mpr (mul_pos hℓ hh)) ℓ⁻¹

/-- The real Pareto Type II density is Lebesgue integrable for all parameter values. -/
theorem integrable_paretoTypeIIPDFReal (ℓ h : ℝ) : Integrable (paretoTypeIIPDFReal ℓ h) := by
  by_cases hp : 0 < ℓ ∧ 0 < h
  · exact (TauCeti.Probability.integrable_generalizedParetoPDFReal (ℓ * h)⁻¹ ℓ⁻¹).congr
      (Filter.Eventually.of_forall fun t ↦
        (paretoTypeIIPDFReal_eq_generalizedParetoPDFReal hp.1 hp.2 t).symm)
  · rw [funext (paretoTypeIIPDFReal_of_not_pos hp)]; exact integrable_zero ℝ ℝ volume

/-- Cumulative distribution function of `paretoTypeIIMeasure ℓ h` for `0 < ℓ` and `0 < h`. -/
theorem cdf_paretoTypeIIMeasure (hℓ : 0 < ℓ) (hh : 0 < h) (t : ℝ) :
    cdf (paretoTypeIIMeasure ℓ h) t = if t ≤ 0 then 0 else 1 - (1 + h * t) ^ (-ℓ) := by
  have hs : 0 < (ℓ * h)⁻¹ := inv_pos.mpr (mul_pos hℓ hh)
  rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ hh]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht]
    exact TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos hs ℓ⁻¹ ht
  · have htpos : 0 < t := lt_of_not_ge ht
    have harg : 1 + ℓ⁻¹ * t / (ℓ * h)⁻¹ = 1 + h * t := by field_simp
    rw [ite_eq_right ht, TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs
      (inv_ne_zero hℓ.ne') htpos.le (harg ▸ by positivity), harg]
    congr 2; field_simp

/-- Tail integral of `paretoTypeIIPDFReal ℓ h` over `(a, ∞)` for `0 ≤ a`. -/
theorem setIntegral_paretoTypeIIPDFReal_Ioi (hℓ : 0 < ℓ) (hh : 0 < h) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, paretoTypeIIPDFReal ℓ h t = paretoTypeIISurvival ℓ h a := by
  have _ : IsProbabilityMeasure (paretoTypeIIMeasure ℓ h) :=
    isProbabilityMeasure_paretoTypeIIMeasure hℓ hh
  have hint : ∫ t in Set.Ioi a, paretoTypeIIPDFReal ℓ h t =
      (paretoTypeIIMeasure ℓ h).real (Set.Ioi a) := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (paretoTypeIIPDFReal_nonneg ℓ h))
        (measurable_paretoTypeIIPDFReal ℓ h).aestronglyMeasurable,
      measureReal_def, paretoTypeIIMeasure_of_pos hℓ hh, withDensity_apply _ measurableSet_Ioi]
    rfl
  rw [hint, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_paretoTypeIIMeasure hℓ hh a, paretoTypeIISurvival_of_nonneg hℓ hh ha]
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · rw [ite_eq_right hapos.not_ge]; ring

/-- Interval integral of `paretoTypeIIPDFReal ℓ h` over `a..b` for `0 ≤ a ≤ b`. -/
theorem intervalIntegral_paretoTypeIIPDFReal (hℓ : 0 < ℓ) (hh : 0 < h) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ∫ t in a..b, paretoTypeIIPDFReal ℓ h t =
      paretoTypeIISurvival ℓ h a - paretoTypeIISurvival ℓ h b := by
  have hint_a : IntegrableOn (paretoTypeIIPDFReal ℓ h) (Set.Ioi a) :=
    (integrable_paretoTypeIIPDFReal ℓ h).integrableOn
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_a.mono_set Set.Ioc_subset_Ioi_self) (hint_a.mono_set (Set.Ioi_subset_Ioi hab))
  rw [Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_paretoTypeIIPDFReal_Ioi hℓ hh ha,
    setIntegral_paretoTypeIIPDFReal_Ioi hℓ hh (ha.trans hab)] at hsplit
  rw [intervalIntegral.integral_of_le hab]; linarith

/-- Sharp first-moment integrability criterion for `paretoTypeIIMeasure ℓ h`: the identity is
integrable if and only if `1 < ℓ`. -/
@[simp] theorem integrable_id_paretoTypeIIMeasure_iff (hℓ : 0 < ℓ) (hh : 0 < h) :
    Integrable id (paretoTypeIIMeasure ℓ h) ↔ 1 < ℓ := by
  rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ hh,
    TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff
      (inv_pos.mpr (mul_pos hℓ hh)), inv_lt_one_iff₀]
  exact ⟨fun h ↦ h.resolve_left hℓ.not_ge, Or.inr⟩

/-- Expectation of `paretoTypeIIMeasure ℓ h` on its integrability domain `1 < ℓ`, `0 < h`. -/
@[simp] theorem integral_id_paretoTypeIIMeasure (hℓ : 1 < ℓ) (hh : 0 < h) :
    ∫ t, t ∂paretoTypeIIMeasure ℓ h = 1 / (h * (ℓ - 1)) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ0 hh,
    TauCeti.Probability.integral_id_generalizedParetoMeasure
      (inv_pos.mpr (mul_pos hℓ0 hh)) (inv_lt_one_of_one_lt₀ hℓ)]
  have : ℓ - 1 ≠ 0 := sub_ne_zero.mpr hℓ.ne'
  field_simp

/-- Density-weighted first moment `∫ t, t * paretoTypeIIPDFReal ℓ h t = 1 / (h * (ℓ - 1))` for
`1 < ℓ` and `0 < h`. -/
theorem integral_mul_paretoTypeIIPDFReal (hℓ : 1 < ℓ) (hh : 0 < h) :
    ∫ t, t * paretoTypeIIPDFReal ℓ h t = 1 / (h * (ℓ - 1)) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  rw [← integral_id_paretoTypeIIMeasure hℓ hh,
    paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ0 hh,
    TauCeti.Probability.integral_generalizedParetoMeasure_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← paretoTypeIIPDFReal_eq_generalizedParetoPDFReal hℓ0 hh t, mul_comm]

/-- Variance of `paretoTypeIIMeasure ℓ h` on its second-moment domain `2 < ℓ`, `0 < h`. -/
@[simp] theorem variance_id_paretoTypeIIMeasure (hℓ : 2 < ℓ) (hh : 0 < h) :
    variance id (paretoTypeIIMeasure ℓ h) = ℓ / (h ^ 2 * (ℓ - 1) ^ 2 * (ℓ - 2)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hξ2 : 2 * ℓ⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hℓ0]
  rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hℓ0 hh,
    TauCeti.Probability.variance_id_generalizedParetoMeasure
      (inv_pos.mpr (mul_pos hℓ0 hh)) hξ2]
  have : ℓ - 1 ≠ 0 := by linarith
  have : ℓ - 2 ≠ 0 := by linarith
  field_simp

/-- Euler–Laplace Gamma integral on `(0, ∞)`:
`∫ θ in Ioi 0, θ ^ (a - 1) * exp (-θ * B) = Gamma a * B ^ (-a)` for `0 < a` and `0 < B`. -/
theorem setIntegral_rpow_mul_exp_Ioi {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∫ θ in Set.Ioi (0 : ℝ), θ ^ (a - 1) * Real.exp (-θ * B) = Real.Gamma a * B ^ (-a) := by
  have hcongr : ∀ θ ∈ Set.Ioi (0 : ℝ),
      θ ^ (a - 1) * Real.exp (-θ * B) = θ ^ (a - 1) * Real.exp (-(B * θ)) := fun θ _ ↦ by
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hB, one_div, Real.rpow_neg hB.le, mul_comm,
    Real.inv_rpow hB.le]

/-- Exponential–Gamma Laplace scale-mixture identity producing the univariate Pareto Type II
density `paretoTypeIIPDFReal ℓ (c / β) t` for `0 < ℓ`, `0 < β`, `0 < c`, and `0 < t`. -/
theorem setIntegral_expPDFReal_mul_gammaPDFReal_Ioi {ℓ β c t : ℝ} (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hc : 0 < c) (ht : 0 < t) :
    ∫ θ in Set.Ioi (0 : ℝ), (c * θ * Real.exp (-θ * c * t)) * gammaPDFReal ℓ β θ =
      paretoTypeIIPDFReal ℓ (c / β) t := by
  have hcongr : ∀ θ ∈ Set.Ioi (0 : ℝ),
      (c * θ * Real.exp (-θ * c * t)) * gammaPDFReal ℓ β θ =
        (c * β ^ ℓ / Real.Gamma ℓ) * (θ ^ (ℓ + 1 - 1) * Real.exp (-θ * (β + c * t))) := by
    intro θ hθ
    have hθpos : 0 < θ := hθ
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hθpos.le]
    have hpow : θ * θ ^ (ℓ - 1) = θ ^ (ℓ + 1 - 1) := by
      calc θ * θ ^ (ℓ - 1) = θ ^ (1 : ℝ) * θ ^ (ℓ - 1) := by rw [Real.rpow_one]
        _ = θ ^ (ℓ + 1 - 1) := by rw [← Real.rpow_add hθpos]; congr 1; ring
    have hexp : Real.exp (-θ * c * t) * Real.exp (-(β * θ)) = Real.exp (-θ * (β + c * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (c * θ * Real.exp (-θ * c * t)) *
          (β ^ ℓ / Real.Gamma ℓ * θ ^ (ℓ - 1) * Real.exp (-(β * θ))) =
          (c * β ^ ℓ / Real.Gamma ℓ) *
            ((θ * θ ^ (ℓ - 1)) * (Real.exp (-θ * c * t) * Real.exp (-(β * θ)))) := by ring
      _ = (c * β ^ ℓ / Real.Gamma ℓ) * (θ ^ (ℓ + 1 - 1) * Real.exp (-θ * (β + c * t))) := by
        rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    setIntegral_rpow_mul_exp_Ioi (by positivity) (by positivity),
    paretoTypeIIPDFReal_of_pos hℓ (div_pos hc hβ) ht, Real.Gamma_add_one hℓ.ne',
    show β + c * t = β * (1 + c / β * t) by field_simp,
    Real.mul_rpow hβ.le (by positivity)]
  have hβpow : β ^ ℓ * β ^ (-(ℓ + 1)) = β⁻¹ := by
    rw [← Real.rpow_add hβ, show ℓ + -(ℓ + 1) = -1 by ring, Real.rpow_neg_one]
  have hΓ : Real.Gamma ℓ ≠ 0 := (Real.Gamma_pos_of_pos hℓ).ne'
  calc c * β ^ ℓ / Real.Gamma ℓ *
        ((ℓ * Real.Gamma ℓ) * (β ^ (-(ℓ + 1)) * (1 + c / β * t) ^ (-(ℓ + 1)))) =
        ℓ * c * (β ^ ℓ * β ^ (-(ℓ + 1))) * (1 + c / β * t) ^ (-(ℓ + 1)) := by field_simp
    _ = ℓ * (c / β) * (1 + c / β * t) ^ (-(ℓ + 1)) := by rw [hβpow]; ring

end Univariate

/-! ### 2. Multivariate Pareto Type II distribution $\mathcal{P}_2^{(N)}(m, h)$ -/

section RisingFactorial

/-- Real rising factorial (Pochhammer symbol) `(m)_N = ∏ k ∈ Finset.range N, (m + k)`. -/
def risingFactorialReal (m : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (m + k)

/-- Unfolding lemma for `risingFactorialReal`. -/
theorem risingFactorialReal_def (m : ℝ) (N : ℕ) :
    risingFactorialReal m N = ∏ k ∈ Finset.range N, (m + k) := by rfl

@[simp] theorem risingFactorialReal_zero (m : ℝ) : risingFactorialReal m 0 = 1 := by
  simp [risingFactorialReal]

@[simp] theorem risingFactorialReal_succ (m : ℝ) (N : ℕ) :
    risingFactorialReal m (N + 1) = risingFactorialReal m N * (m + N) :=
  Finset.prod_range_succ _ N

/-- At length `1`, the rising Pochhammer product `(m)_1` equals `m`. -/
theorem risingFactorialReal_one (m : ℝ) : risingFactorialReal m 1 = m := by
  simp [risingFactorialReal]

/-- At length `2`, the rising Pochhammer product `(m)_2` equals `m * (m + 1)`. -/
theorem risingFactorialReal_two (m : ℝ) : risingFactorialReal m 2 = m * (m + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, risingFactorialReal_succ, risingFactorialReal_one,
    Nat.cast_one]

/-- For `0 < m`, the rising factorial `risingFactorialReal m N` is strictly positive. -/
theorem risingFactorialReal_pos {m : ℝ} (hm : 0 < m) (N : ℕ) : 0 < risingFactorialReal m N :=
  Finset.prod_pos fun k _ ↦ by positivity

/-- Gamma-quotient identity `(m)_N = Gamma (m + N) / Gamma m` for `0 < m`. -/
theorem risingFactorialReal_eq_gamma_div {m : ℝ} (hm : 0 < m) (N : ℕ) :
    risingFactorialReal m N = Real.Gamma (m + N) / Real.Gamma m := by
  have hΓ : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  induction N with
  | zero => simp [div_self hΓ]
  | succ N ih =>
    rw [risingFactorialReal_succ, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity)]
    ring

end RisingFactorial

section MultivariateDensity

variable {N K : ℕ} {m : ℝ} {h z : Fin N → ℝ}

/-- Real-valued density of the multivariate Pareto Type II distribution $\mathcal{P}_2^{(N)}(m, h)$
on `Fin N → ℝ`, equal to `(m)_N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N))` when `0 < m`,
`∀ i, 0 < h i`, and `∀ i, 0 < z i`, and `0` otherwise. -/
noncomputable def multivariateParetoPDFReal {N : ℕ} (m : ℝ) (h z : Fin N → ℝ) : ℝ :=
  if 0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i) then
    risingFactorialReal m N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N))
  else 0

/-- Extended nonnegative density of the multivariate Pareto Type II distribution on
`Fin N → ℝ`. -/
noncomputable def multivariateParetoPDF {N : ℕ} (m : ℝ) (h z : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateParetoPDFReal m h z)

/-- Multivariate Pareto Type II measure $\mathcal{P}_2^{(N)}(m, h)$ on `Fin N → ℝ` with shape `m`
and inverse-scale vector `h`, equal to Lebesgue measure weighted by `multivariateParetoPDF m h`
when `0 < m` and `∀ i, 0 < h i`, and `0` otherwise. -/
noncomputable def multivariateParetoMeasure {N : ℕ} (m : ℝ) (h : Fin N → ℝ) :
    Measure (Fin N → ℝ) :=
  if 0 < m ∧ ∀ i, 0 < h i then volume.withDensity (multivariateParetoPDF m h) else 0

/-- Unfolding lemma for `multivariateParetoPDFReal`. -/
theorem multivariateParetoPDFReal_def (m : ℝ) (h z : Fin N → ℝ) :
    multivariateParetoPDFReal m h z =
      if 0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i) then
        risingFactorialReal m N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N))
      else 0 := by rfl

/-- Unfolding lemma for `multivariateParetoPDF`. -/
theorem multivariateParetoPDF_def (m : ℝ) (h z : Fin N → ℝ) :
    multivariateParetoPDF m h z = ENNReal.ofReal (multivariateParetoPDFReal m h z) := by rfl

/-- Unfolding lemma for `multivariateParetoMeasure`. -/
theorem multivariateParetoMeasure_def (m : ℝ) (h : Fin N → ℝ) :
    multivariateParetoMeasure m h =
      if 0 < m ∧ ∀ i, 0 < h i then volume.withDensity (multivariateParetoPDF m h) else 0 := by rfl

@[simp, grind =] theorem multivariateParetoPDFReal_of_pos (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (hz : ∀ i, 0 < z i) :
    multivariateParetoPDFReal m h z =
      risingFactorialReal m N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N)) :=
  ite_eq_left ⟨hm, hh, hz⟩

@[simp, grind =] theorem multivariateParetoPDFReal_of_not_pos
    (hnot : ¬ (0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i))) :
    multivariateParetoPDFReal m h z = 0 :=
  ite_eq_right hnot

/-- Outside the positive orthant `{z | ∀ i, 0 < z i}`, `multivariateParetoPDFReal m h z`
vanishes. -/
theorem multivariateParetoPDFReal_of_not_forall_pos (hz : ¬ ∀ i, 0 < z i) :
    multivariateParetoPDFReal m h z = 0 :=
  ite_eq_right fun hp ↦ hz hp.2.2

@[simp, grind =] theorem multivariateParetoPDF_of_pos (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (hz : ∀ i, 0 < z i) :
    multivariateParetoPDF m h z = ENNReal.ofReal
      (risingFactorialReal m N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N))) := by
  rw [multivariateParetoPDF_def, multivariateParetoPDFReal_of_pos hm hh hz]

@[simp, grind =] theorem multivariateParetoPDF_of_not_pos
    (hnot : ¬ (0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i))) :
    multivariateParetoPDF m h z = 0 := by
  rw [multivariateParetoPDF_def, multivariateParetoPDFReal_of_not_pos hnot, ENNReal.ofReal_zero]

/-- At valid parameters `0 < m` and `∀ i, 0 < h i`, `multivariateParetoMeasure m h` is Lebesgue
measure weighted by `multivariateParetoPDF m h`. -/
theorem multivariateParetoMeasure_of_pos (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    multivariateParetoMeasure m h = volume.withDensity (multivariateParetoPDF m h) :=
  ite_eq_left ⟨hm, hh⟩

@[simp, grind =] theorem multivariateParetoMeasure_of_not_pos (hnot : ¬ (0 < m ∧ ∀ i, 0 < h i)) :
    multivariateParetoMeasure m h = 0 :=
  ite_eq_right hnot

/-- At all parameter values, `multivariateParetoMeasure m h` equals Lebesgue measure weighted by
`multivariateParetoPDF m h`. -/
theorem multivariateParetoMeasure_eq_withDensity (m : ℝ) (h : Fin N → ℝ) :
    multivariateParetoMeasure m h = volume.withDensity (multivariateParetoPDF m h) := by
  by_cases hp : 0 < m ∧ ∀ i, 0 < h i
  · exact multivariateParetoMeasure_of_pos hp.1 hp.2
  · have hzero : multivariateParetoPDF m h = 0 := by
      ext z; exact multivariateParetoPDF_of_not_pos fun hc ↦ hp ⟨hc.1, hc.2.1⟩
    rw [multivariateParetoMeasure_of_not_pos hp, hzero, withDensity_zero]

/-- Strict positivity of `multivariateParetoPDFReal m h z` on `{z | ∀ i, 0 < z i}` for `0 < m` and
`∀ i, 0 < h i`. -/
theorem multivariateParetoPDFReal_pos (hm : 0 < m) (hh : ∀ i, 0 < h i) (hz : ∀ i, 0 < z i) :
    0 < multivariateParetoPDFReal m h z := by
  rw [multivariateParetoPDFReal_of_pos hm hh hz]
  have : 0 < risingFactorialReal m N := risingFactorialReal_pos hm N
  have : 0 < ∏ i, h i := Finset.prod_pos fun i _ ↦ hh i
  have : 0 ≤ ∑ i, h i * z i := Finset.sum_nonneg fun i _ ↦ (mul_pos (hh i) (hz i)).le
  positivity

/-- Nonnegativity of `multivariateParetoPDFReal` at all parameters and arguments. -/
theorem multivariateParetoPDFReal_nonneg (m : ℝ) (h z : Fin N → ℝ) :
    0 ≤ multivariateParetoPDFReal m h z := by
  by_cases hp : 0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i)
  · exact (multivariateParetoPDFReal_pos hp.1 hp.2.1 hp.2.2).le
  · simp [multivariateParetoPDFReal_of_not_pos hp]

@[simp] theorem multivariateParetoPDFReal_pos_iff :
    0 < multivariateParetoPDFReal m h z ↔ 0 < m ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 < z i) := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hm, hh, hz⟩ ↦ multivariateParetoPDFReal_pos hm hh hz⟩
  by_contra hc; rw [multivariateParetoPDFReal_of_not_pos hc] at hpos; exact lt_irrefl 0 hpos

@[simp, grind =] theorem toReal_multivariateParetoPDF (m : ℝ) (h z : Fin N → ℝ) :
    (multivariateParetoPDF m h z).toReal = multivariateParetoPDFReal m h z :=
  ENNReal.toReal_ofReal (multivariateParetoPDFReal_nonneg m h z)

private lemma measurableSet_forall_pos :
    MeasurableSet {z : Fin N → ℝ | ∀ i, 0 < z i} := by
  have heq : {z : Fin N → ℝ | ∀ i, 0 < z i} = ⋂ i : Fin N, (fun z ↦ z i) ⁻¹' Set.Ioi 0 := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)

/-- Measurability of `multivariateParetoPDFReal m h`. -/
@[fun_prop] theorem measurable_multivariateParetoPDFReal (m : ℝ) (h : Fin N → ℝ) :
    Measurable (multivariateParetoPDFReal m h) := by
  by_cases hp : 0 < m ∧ ∀ i, 0 < h i
  · have heq : multivariateParetoPDFReal m h = fun z ↦
        if z ∈ {w : Fin N → ℝ | ∀ i, 0 < w i} then
          risingFactorialReal m N * (∏ i, h i) * (1 + ∑ i, h i * z i) ^ (-(m + N))
        else 0 := by
      funext z; simp [multivariateParetoPDFReal_def, hp.1, hp.2]
    rw [heq]
    exact Measurable.ite measurableSet_forall_pos (by fun_prop) measurable_const
  · have hzero : multivariateParetoPDFReal m h = 0 :=
      funext fun z ↦ multivariateParetoPDFReal_of_not_pos fun hc ↦ hp ⟨hc.1, hc.2.1⟩
    rw [hzero]; exact measurable_const

/-- Measurability of `multivariateParetoPDF m h`. -/
@[fun_prop] theorem measurable_multivariateParetoPDF (m : ℝ) (h : Fin N → ℝ) :
    Measurable (multivariateParetoPDF m h) :=
  (measurable_multivariateParetoPDFReal m h).ennreal_ofReal

/-! ### Gamma–exponential scale-mixture representation and normalization -/

/-- Gamma–exponential mixture density integral on `(0, ∞)`: integrating the product of conditional
exponential densities `∏ i, c i * θ * exp (-θ * c i * z i)` against `gammaPDFReal m β θ` produces
`multivariateParetoPDFReal m (fun i ↦ c i / β) z` for `0 < m`, `0 < β`, `∀ i, 0 < c i`, and
`∀ i, 0 < z i`. -/
theorem setIntegral_prod_exp_mul_gammaPDFReal_Ioi {β : ℝ} {c z : Fin N → ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hc : ∀ i, 0 < c i) (hz : ∀ i, 0 < z i) :
    ∫ θ in Set.Ioi (0 : ℝ),
        (∏ i : Fin N, (c i * θ * Real.exp (-θ * c i * z i))) * gammaPDFReal m β θ =
      multivariateParetoPDFReal m (fun i ↦ c i / β) z := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, c i * z i :=
    Finset.sum_nonneg fun i _ ↦ (mul_pos (hc i) (hz i)).le
  have hB : 0 < β + ∑ i : Fin N, c i * z i := add_pos_of_pos_of_nonneg hβ hsum_nonneg
  have hcongr : ∀ θ ∈ Set.Ioi (0 : ℝ),
      (∏ i : Fin N, (c i * θ * Real.exp (-θ * c i * z i))) * gammaPDFReal m β θ =
        ((∏ i, c i) * β ^ m / Real.Gamma m) *
          (θ ^ (m + (N : ℝ) - 1) * Real.exp (-θ * (β + ∑ i, c i * z i))) := by
    intro θ hθ
    have hθpos : 0 < θ := hθ
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hθpos.le]
    have hprod : ∏ i : Fin N, (c i * θ * Real.exp (-θ * c i * z i)) =
        (∏ i, c i) * θ ^ N * Real.exp (-θ * ∑ i, c i * z i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum]
      congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hpow : θ ^ N * θ ^ (m - 1) = θ ^ (m + (N : ℝ) - 1) := by
      rw [← Real.rpow_natCast θ N, ← Real.rpow_add hθpos]; congr 1; ring
    have hexp : Real.exp (-θ * ∑ i, c i * z i) * Real.exp (-(β * θ)) =
        Real.exp (-θ * (β + ∑ i, c i * z i)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]
    calc (∏ i, c i) * θ ^ N * Real.exp (-θ * ∑ i, c i * z i) *
          (β ^ m / Real.Gamma m * θ ^ (m - 1) * Real.exp (-(β * θ))) =
          ((∏ i, c i) * β ^ m / Real.Gamma m) *
            ((θ ^ N * θ ^ (m - 1)) *
              (Real.exp (-θ * ∑ i, c i * z i) * Real.exp (-(β * θ)))) := by ring
      _ = ((∏ i, c i) * β ^ m / Real.Gamma m) *
            (θ ^ (m + (N : ℝ) - 1) * Real.exp (-θ * (β + ∑ i, c i * z i))) := by rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    setIntegral_rpow_mul_exp_Ioi (by positivity) hB,
    multivariateParetoPDFReal_of_pos hm (fun i ↦ div_pos (hc i) hβ) hz,
    risingFactorialReal_eq_gamma_div hm N]
  have hsum_div : ∑ i : Fin N, c i / β * z i = (∑ i : Fin N, c i * z i) / β := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfac : β + ∑ i : Fin N, c i * z i = β * (1 + ∑ i : Fin N, c i / β * z i) := by
    rw [hsum_div]; field_simp
  have hpos1 : 0 < 1 + ∑ i : Fin N, c i / β * z i := by
    have : 0 ≤ ∑ i : Fin N, c i / β * z i :=
      Finset.sum_nonneg fun i _ ↦ (mul_pos (div_pos (hc i) hβ) (hz i)).le
    linarith
  rw [hfac, Real.mul_rpow hβ.le hpos1.le]
  have hβpow : β ^ m * β ^ (-(m + (N : ℝ))) = (β⁻¹) ^ N := by
    rw [← Real.rpow_add hβ, show m + -(m + (N : ℝ)) = -(N : ℝ) by ring,
      Real.rpow_neg hβ.le, Real.rpow_natCast, inv_pow]
  have hprod_div : ∏ i : Fin N, (c i / β) = (∏ i : Fin N, c i) * (β⁻¹) ^ N := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hprod_div]
  calc (∏ i, c i) * β ^ m / Real.Gamma m *
        (Real.Gamma (m + N) * (β ^ (-(m + (N : ℝ))) * (1 + ∑ i, c i / β * z i) ^ (-(m + N)))) =
        (Real.Gamma (m + N) / Real.Gamma m) * (∏ i, c i) * (β ^ m * β ^ (-(m + (N : ℝ)))) *
          (1 + ∑ i, c i / β * z i) ^ (-(m + N)) := by ring
    _ = Real.Gamma (m + N) / Real.Gamma m * ((∏ i, c i) * (β⁻¹) ^ N) *
          (1 + ∑ i, c i / β * z i) ^ (-(m + N)) := by rw [hβpow]; ring

private def expProductComponent (h : Fin N → ℝ) (θ : ℝ) (z : Fin N → ℝ) : ℝ :=
  if 0 < θ ∧ ∀ i, 0 < z i then ∏ i : Fin N, (h i * θ * Real.exp (-θ * h i * z i)) else 0

private lemma measurable_uncurry_expProductComponent (h : Fin N → ℝ) :
    Measurable (Function.uncurry (expProductComponent h)) := by
  have heq : Function.uncurry (expProductComponent h) = fun p : ℝ × (Fin N → ℝ) ↦
      if p ∈ Set.Ioi (0 : ℝ) ×ˢ {z : Fin N → ℝ | ∀ i, 0 < z i} then
        ∏ i : Fin N, (h i * p.1 * Real.exp (-p.1 * h i * p.2 i))
      else 0 := by
    funext p; simp [Function.uncurry, expProductComponent, Set.mem_prod]
  rw [heq]
  exact Measurable.ite (measurableSet_Ioi.prod measurableSet_forall_pos)
    (by fun_prop) measurable_const

private lemma expProductComponent_nonneg (hh : ∀ i, 0 < h i) (θ : ℝ) (z : Fin N → ℝ) :
    0 ≤ expProductComponent h θ z := by
  unfold expProductComponent
  split_ifs with hp
  · exact Finset.prod_nonneg fun i _ ↦ (mul_pos (mul_pos (hh i) hp.1) (Real.exp_pos _)).le
  · exact le_rfl

private lemma volume_coord_eq_null (i : Fin N) (c : ℝ) :
    (volume : Measure (Fin N → ℝ)) {z | z i = c} = 0 := by
  classical
  have hset : {z : Fin N → ℝ | z i = c} =
      Set.pi Set.univ (Function.update (fun _ : Fin N ↦ (Set.univ : Set ℝ)) i {c}) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun hz j ↦ ?_, fun hz ↦ by simpa using hz i⟩
    by_cases hj : j = i
    · subst hj; simpa using hz
    · simp [Function.update_of_ne hj]
  rw [hset, volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; simp

private lemma ae_forall_ne_zero_volume : ∀ᵐ z : Fin N → ℝ ∂volume, ∀ i, z i ≠ 0 := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  simpa [Classical.not_not] using volume_coord_eq_null i 0

private lemma map_pi_expMeasure_div (hh : ∀ i, 0 < h i) {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin N ↦ expMeasure 1).map (fun e i ↦ e i / (h i * θ)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (expProductComponent h θ z)) := by
  have hfun : (fun e : Fin N → ℝ ↦ fun i ↦ e i / (h i * θ)) =
      fun e i ↦ (h i * θ)⁻¹ * e i := by
    funext e i; exact div_eq_inv_mul (e i) (h i * θ)
  have _ : ∀ i : Fin N, SigmaFinite ((expMeasure 1).map fun x : ℝ ↦ (h i * θ)⁻¹ * x) := fun i ↦ by
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr (mul_pos (hh i) hθ))]
    change SigmaFinite (gammaMeasure 1 _); infer_instance
  rw [hfun, Measure.pi_map_pi fun i ↦ (measurable_const_mul (h i * θ)⁻¹).aemeasurable]
  have hfactor : (fun i : Fin N ↦ (expMeasure 1).map fun x : ℝ ↦ (h i * θ)⁻¹ * x) =
      fun i ↦ gammaMeasure 1 (h i * θ) := by
    funext i
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr (mul_pos (hh i) hθ)),
      div_inv_eq_mul, one_mul]
    rfl
  rw [hfactor, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_ne_zero_volume] with z hz0
  by_cases hz : ∀ i, 0 < z i
  · rw [expProductComponent, ite_eq_left ⟨hθ, hz⟩,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (mul_pos (mul_pos (hh i) hθ) (Real.exp_pos _)).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gammaPDF, TauCeti.Probability.gammaPDFReal_of_nonneg (hz i).le]
    congr 1
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    congr 2; ring
  · rw [expProductComponent, ite_eq_right (fun hp ↦ hz hp.2), ENNReal.ofReal_zero]
    push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    exact gammaPDF_of_neg (lt_of_le_of_ne hi₀ (hz0 i₀))

private lemma lintegral_expProductComponent_gammaMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (z : Fin N → ℝ) :
    ∫⁻ θ, ENNReal.ofReal (expProductComponent h θ z) ∂gammaMeasure m 1 =
      multivariateParetoPDF m h z := by
  by_cases hz : ∀ i, 0 < z i
  · let g : ℝ → ℝ := fun θ ↦ gammaPDFReal m 1 θ * expProductComponent h θ z
    have hg_int_val : ∫ θ, g θ = multivariateParetoPDFReal m h z := by
      have hcompl : ∀ θ ∉ Set.Ici (0 : ℝ), g θ = 0 := fun θ hθ ↦ by
        rw [Set.mem_Ici] at hθ
        simp only [g, gammaPDFReal, ite_eq_right hθ, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
      have hcongr : ∀ θ ∈ Set.Ioi (0 : ℝ),
          g θ = (∏ i : Fin N, (h i * θ * Real.exp (-θ * h i * z i))) * gammaPDFReal m 1 θ := by
        intro θ hθ
        have hθpos : 0 < θ := hθ
        dsimp only [g, expProductComponent]; rw [ite_eq_left ⟨hθpos, hz⟩, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      simpa only [div_one] using setIntegral_prod_exp_mul_gammaPDFReal_Ioi hm one_pos hh hz
    have hg_int : Integrable g := Integrable.of_integral_ne_zero <| by
      rw [hg_int_val]; exact (multivariateParetoPDFReal_pos hm hh hz).ne'
    have hg_nonneg : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun θ ↦
      mul_nonneg (gammaPDFReal_nonneg hm one_pos θ) (expProductComponent_nonneg hh θ z)
    have hmeas : Measurable fun θ ↦ ENNReal.ofReal (expProductComponent h θ z) :=
      ((measurable_uncurry_expProductComponent h).comp
        (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hmeas_g : Measurable (gammaPDF m 1) := by
      unfold gammaPDF
      exact (ProbabilityTheory.measurable_gammaPDFReal m 1).ennreal_ofReal
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_g hmeas,
      multivariateParetoPDF_def, ← hg_int_val,
      ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg]
    refine lintegral_congr fun θ ↦ ?_
    simp only [Pi.mul_apply, g, gammaPDF]
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg hm one_pos θ)]
  · have hzero : ∀ θ, expProductComponent h θ z = 0 := fun θ ↦ ite_eq_right fun hp ↦ hz hp.2
    simp [hzero, multivariateParetoPDF_def, multivariateParetoPDFReal_of_not_forall_pos hz]

private lemma measurable_scaleMixtureMap (h : Fin N → ℝ) :
    Measurable fun p : (Fin N → ℝ) × ℝ ↦ fun i : Fin N ↦ p.1 i / (h i * p.2) :=
  Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).div (measurable_const.mul measurable_snd)

/-- Measure-level Gamma–exponential scale-mixture representation: pushing
`(Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)` forward under
`(e, θ) ↦ fun i ↦ e i / (h i * θ)` yields `multivariateParetoMeasure m h`. -/
theorem map_div_gammaMeasure_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    ((Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)).map
        (fun p i ↦ p.1 i / (h i * p.2)) =
      multivariateParetoMeasure m h := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  let Φ : (Fin N → ℝ) × ℝ → (Fin N → ℝ) := fun p i ↦ p.1 i / (h i * p.2)
  have hΦ : Measurable Φ := measurable_scaleMixtureMap h
  let K : ℝ → Measure (Fin N → ℝ) := fun θ ↦
    (Measure.pi fun _ : Fin N ↦ expMeasure 1).map (fun e i ↦ e i / (h i * θ))
  have hK : Measurable K :=
    TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
      (ν := Measure.pi fun _ : Fin N ↦ expMeasure 1)
      (f := fun (θ : ℝ) (e : Fin N → ℝ) (i : Fin N) ↦ e i / (h i * θ))
      (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).div (measurable_const.mul measurable_fst))
  have hbind : ((Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)).map Φ =
      (gammaMeasure m 1).bind K := by
    ext s hs
    rw [Measure.map_apply hΦ hs, Measure.prod_apply_symm (hΦ hs),
      Measure.bind_apply hs hK.aemeasurable]
    refine lintegral_congr fun θ ↦ ?_
    have hgθ : Measurable (fun e : Fin N → ℝ ↦ fun i : Fin N ↦ e i / (h i * θ)) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).div measurable_const
    dsimp only [K]; rw [Measure.map_apply hgθ hs]; rfl
  rw [hbind, Measure.bind_eq_withDensity_of_ae_eq (gammaMeasure m 1) volume
      (f := fun θ z ↦ ENNReal.ofReal (expProductComponent h θ z))
      ((measurable_uncurry_expProductComponent h).ennreal_ofReal).aemeasurable ?_,
    multivariateParetoMeasure_of_pos hm hh]
  · congr 1; funext z; exact lintegral_expProductComponent_gammaMeasure hm hh z
  · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with θ hθ
    exact map_pi_expMeasure_div hh hθ

/-- Random-variable Gamma–exponential scale-mixture construction: if `E : Fin N → Ω → ℝ` are
mutually independent `expMeasure 1` random variables independent of `G : Ω → ℝ` with law
`gammaMeasure m 1`, then `fun ω i ↦ E i ω / (h i * G ω)` has law
`multivariateParetoMeasure m h`. -/
theorem hasLaw_div_gammaMeasure_multivariateParetoMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Fin N → Ω → ℝ} {G : Ω → ℝ}
    (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (hE_indep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P)
    (hG : HasLaw G (gammaMeasure m 1) P) (hEG : IndepFun (fun ω i ↦ E i ω) G P) :
    HasLaw (fun ω i ↦ E i ω / (h i * G ω)) (multivariateParetoMeasure m h) P := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hmap : HasLaw (fun p : (Fin N → ℝ) × ℝ ↦ fun i : Fin N ↦ p.1 i / (h i * p.2))
      (multivariateParetoMeasure m h)
      ((Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)) :=
    ⟨(measurable_scaleMixtureMap h).aemeasurable,
      map_div_gammaMeasure_multivariateParetoMeasure hm hh⟩
  exact hmap.fun_comp (hEG.hasLaw_prod (hE_indep.hasLaw_pi hE) hG)

/-- At positive shape `0 < m` and positive inverse-scales `∀ i, 0 < h i`,
`multivariateParetoMeasure m h` is a probability measure. -/
theorem isProbabilityMeasure_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    IsProbabilityMeasure (multivariateParetoMeasure m h) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  rw [← map_div_gammaMeasure_multivariateParetoMeasure hm hh]
  infer_instance

/-- The extended density `multivariateParetoPDF m h` integrates to `1` when `0 < m` and
`∀ i, 0 < h i`. -/
theorem lintegral_multivariateParetoPDF_eq_one (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    ∫⁻ z, multivariateParetoPDF m h z = 1 := by
  have _ : IsProbabilityMeasure (multivariateParetoMeasure m h) :=
    isProbabilityMeasure_multivariateParetoMeasure hm hh
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateParetoMeasure_of_pos hm hh, measure_univ]

/-- The real density `multivariateParetoPDFReal m h` integrates to `1` over `Fin N → ℝ` when
`0 < m` and `∀ i, 0 < h i`. -/
theorem integral_multivariateParetoPDFReal_eq_one (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    ∫ z, multivariateParetoPDFReal m h z = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (multivariateParetoPDFReal_nonneg m h))
      (measurable_multivariateParetoPDFReal m h).aestronglyMeasurable]
  simp_rw [← multivariateParetoPDF_def]
  rw [lintegral_multivariateParetoPDF_eq_one hm hh, ENNReal.toReal_one]

/-! ### Structural properties: subvectors, marginals, conditionals, survival, weighted sum -/

private lemma map_subvector_pi_expMeasure (e : Fin K ↪ Fin N) :
    (Measure.pi fun _ : Fin N ↦ expMeasure 1).map (fun x k ↦ x (e k)) =
      Measure.pi fun _ : Fin K ↦ expMeasure 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hindep : iIndepFun (fun (i : Fin N) (x : Fin N → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin N ↦ expMeasure 1) := iIndepFun_pi fun _ ↦ aemeasurable_id
  exact ((hindep.precomp e.injective).hasLaw_pi fun k ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ expMeasure 1) (e k)).hasLaw).map_eq

/-- Subvector closure of `multivariateParetoMeasure`: projecting coordinates along any embedding
`e : Fin K ↪ Fin N` preserves the multivariate Pareto Type II family with shape `m` and restricted
inverse-scale vector `fun k ↦ h (e k)`. -/
theorem map_subvector_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (e : Fin K ↪ Fin N) :
    (multivariateParetoMeasure m h).map (fun z k ↦ z (e k)) =
      multivariateParetoMeasure m (fun k ↦ h (e k)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  have hproj : Measurable (fun z : Fin N → ℝ ↦ fun k : Fin K ↦ z (e k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
  rw [← map_div_gammaMeasure_multivariateParetoMeasure hm hh,
    ← map_div_gammaMeasure_multivariateParetoMeasure hm (fun k ↦ hh (e k)),
    ← map_subvector_pi_expMeasure e, ← Measure.map_id (μ := gammaMeasure m 1),
    Measure.map_prod_map _ _ hproj measurable_id, Measure.map_id,
    Measure.map_map hproj (measurable_scaleMixtureMap h),
    Measure.map_map (measurable_scaleMixtureMap (fun k ↦ h (e k))) (hproj.prodMap measurable_id)]
  rfl

/-- Joint survival function of `multivariateParetoMeasure m h`: for `0 < m`, `∀ i, 0 < h i`, and
`∀ i, 0 ≤ z i`, the probability of `{w | ∀ i, z i ≤ w i}` equals `(1 + ∑ i, h i * z i) ^ (-m)`. -/
theorem measureReal_Ici_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i)
    (hz : ∀ i, 0 ≤ z i) :
    (multivariateParetoMeasure m h).real {w : Fin N → ℝ | ∀ i, z i ≤ w i} =
      (1 + ∑ i, h i * z i) ^ (-m) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  have hS : MeasurableSet {w : Fin N → ℝ | ∀ i, z i ≤ w i} := by
    have heq : {w : Fin N → ℝ | ∀ i, z i ≤ w i} = ⋂ i : Fin N, (fun w ↦ w i) ⁻¹' Set.Ici (z i) := by
      ext w; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)
  let Φ : (Fin N → ℝ) × ℝ → (Fin N → ℝ) := fun p i ↦ p.1 i / (h i * p.2)
  have hΦ : Measurable Φ := measurable_scaleMixtureMap h
  rw [← map_div_gammaMeasure_multivariateParetoMeasure hm hh,
    map_measureReal_apply hΦ hS, measureReal_def, Measure.prod_apply_symm (hΦ hS)]
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, h i * z i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i).le (hz i)
  have hae : (fun θ : ℝ ↦ (Measure.pi fun _ : Fin N ↦ expMeasure 1)
        ((fun e : Fin N → ℝ ↦ (e, θ)) ⁻¹' (Φ ⁻¹' {w : Fin N → ℝ | ∀ i, z i ≤ w i})))
        =ᵐ[gammaMeasure m 1]
      fun θ ↦ ENNReal.ofReal (Real.exp ((-(∑ i, h i * z i)) * θ)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with θ hθ
    have hset : (fun e : Fin N → ℝ ↦ (e, θ)) ⁻¹' (Φ ⁻¹' {w : Fin N → ℝ | ∀ i, z i ≤ w i}) =
        Set.pi Set.univ fun i ↦ Set.Ici (h i * z i * θ) := by
      ext e
      simp only [Φ, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
      refine forall_congr' fun i ↦ ?_
      rw [le_div_iff₀ (mul_pos (hh i) hθ)]
      exact ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩
    rw [hset, Measure.pi_pi]
    have hfac : ∀ i : Fin N, expMeasure 1 (Set.Ici (h i * z i * θ)) =
        ENNReal.ofReal (Real.exp (-(h i * z i * θ))) := fun i ↦ by
      rw [← measure_congr Ioi_ae_eq_Ici, TauCeti.Probability.measure_Ioi_expMeasure one_pos,
        ite_eq_left (mul_nonneg (mul_nonneg (hh i).le (hz i)) hθ.le), one_mul]
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  have hint : Integrable (fun θ : ℝ ↦ Real.exp ((-(∑ i, h i * z i)) * θ)) (gammaMeasure m 1) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hm one_pos (by linarith)
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  simpa only [mgf, id_eq, div_one, sub_neg_eq_add] using
    TauCeti.Probability.mgf_id_gammaMeasure hm one_pos (t := -(∑ i, h i * z i)) (by linarith)

private lemma ae_forall_pos_multivariateParetoMeasure (m : ℝ) (h : Fin N → ℝ) :
    ∀ᵐ z ∂multivariateParetoMeasure m h, ∀ i, 0 < z i := by
  rw [multivariateParetoMeasure_eq_withDensity,
    ae_withDensity_iff (measurable_multivariateParetoPDF m h)]
  exact Filter.Eventually.of_forall fun z hpdf ↦ by
    by_contra hz
    exact hpdf (by simp [multivariateParetoPDF_def, multivariateParetoPDFReal_of_not_forall_pos hz])

/-- Univariate marginal closure: each coordinate `z ↦ z i` of `multivariateParetoMeasure m h` has
law `paretoTypeIIMeasure m (h i)`. -/
theorem map_eval_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ k, 0 < h k) (i : Fin N) :
    (multivariateParetoMeasure m h).map (fun z ↦ z i) = paretoTypeIIMeasure m (h i) := by
  classical
  have _ : IsProbabilityMeasure (multivariateParetoMeasure m h) :=
    isProbabilityMeasure_multivariateParetoMeasure hm hh
  have _ : IsProbabilityMeasure (paretoTypeIIMeasure m (h i)) :=
    isProbabilityMeasure_paretoTypeIIMeasure hm (hh i)
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_paretoTypeIIMeasure hm (hh i) t]
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_left ht, cdf_eq_real,
      map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic, measureReal_def]
    have h0 : multivariateParetoMeasure m h {z | ¬ ∀ k, 0 < z k} = 0 :=
      ae_iff.mp (ae_forall_pos_multivariateParetoMeasure m h)
    have hsub : ((fun z : Fin N → ℝ ↦ z i) ⁻¹' Set.Iic t) ⊆ {z | ¬ ∀ k, 0 < z k} :=
      fun z hz hall ↦ (not_lt.mpr (le_trans hz ht)) (hall i)
    simp [measure_mono_null hsub h0]
  · rw [ite_eq_right ht.not_ge, cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi,
      probReal_univ, sub_right_inj, map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]
    let z' : Fin N → ℝ := fun k ↦ if k = i then t else 0
    have hz' : ∀ k, 0 ≤ z' k := fun k ↦ by dsimp [z']; split_ifs <;> positivity
    have hae_set : ((fun z : Fin N → ℝ ↦ z i) ⁻¹' Set.Ioi t : Set (Fin N → ℝ))
        =ᵐ[multivariateParetoMeasure m h] {w : Fin N → ℝ | ∀ k, z' k ≤ w k} := by
      have hne_t : ∀ᵐ z ∂multivariateParetoMeasure m h, z i ≠ t := by
        rw [multivariateParetoMeasure_of_pos hm hh, ae_iff]
        have h0 : volume {z : Fin N → ℝ | ¬ z i ≠ t} = 0 := by
          simpa [Classical.not_not] using volume_coord_eq_null i t
        exact withDensity_absolutelyContinuous volume _ h0
      filter_upwards [ae_forall_pos_multivariateParetoMeasure m h, hne_t] with w hwpos hwne
      simp only [Set.mem_preimage, Set.mem_Ioi]
      refine ⟨fun hwt k ↦ ?_, fun hall ↦ lt_of_le_of_ne (by simpa [z'] using hall i) hwne.symm⟩
      dsimp [z']; split_ifs with hki
      · exact hki ▸ hwt.le
      · exact (hwpos k).le
    rw [measureReal_congr hae_set, measureReal_Ici_multivariateParetoMeasure hm hh hz']
    congr 2; simp [z']

/-- Pairwise bivariate marginal closure: for distinct indices `i ≠ j : Fin N`, the pair
`z ↦ ![z i, z j]` under `multivariateParetoMeasure m h` has law
`multivariateParetoMeasure m ![h i, h j]`. -/
theorem map_pair_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ k, 0 < h k)
    {i j : Fin N} (hij : i ≠ j) :
    (multivariateParetoMeasure m h).map (fun z ↦ ![z i, z j]) =
      multivariateParetoMeasure m ![h i, h j] := by
  let e : Fin 2 ↪ Fin N := ⟨![i, j], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hfun_z : (fun z : Fin N → ℝ ↦ ![z i, z j]) = fun z k ↦ z (e k) := by
    funext z k; fin_cases k <;> rfl
  have hfun_h : (![h i, h j] : Fin 2 → ℝ) = fun k ↦ h (e k) := by
    funext k; fin_cases k <;> rfl
  rw [hfun_z, hfun_h]; exact map_subvector_multivariateParetoMeasure hm hh e

/-- Bivariate conditional density factorization on `Fin 2 → ℝ`: for `0 < m`, `0 < h₁`, `0 < h₂`,
`0 < z₁`, and every `z₂ : ℝ`, the joint density factors as the `paretoTypeIIPDFReal m h₁` marginal
at `z₁` times the shifted-shape conditional density
`paretoTypeIIPDFReal (m + 1) (h₂ / (1 + h₁ * z₁))` at `z₂`. -/
theorem multivariateParetoPDFReal_two_eq_mul_right {h₁ h₂ z₁ : ℝ}
    (hm : 0 < m) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hz₁ : 0 < z₁) (z₂ : ℝ) :
    multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] =
      paretoTypeIIPDFReal m h₁ z₁ * paretoTypeIIPDFReal (m + 1) (h₂ / (1 + h₁ * z₁)) z₂ := by
  rcases le_or_gt z₂ 0 with hz₂ | hz₂
  · rw [multivariateParetoPDFReal_of_not_forall_pos fun hall ↦ (not_lt.mpr hz₂) (hall 1),
      paretoTypeIIPDFReal_of_nonpos hz₂, mul_zero]
  · have hh_vec : ∀ k : Fin 2, 0 < (![h₁, h₂] : Fin 2 → ℝ) k := fun k ↦ by
      fin_cases k <;> assumption
    have hz_vec : ∀ k : Fin 2, 0 < (![z₁, z₂] : Fin 2 → ℝ) k := fun k ↦ by
      fin_cases k <;> assumption
    have hc1 : 0 < 1 + h₁ * z₁ := by positivity
    have hc12 : 0 < 1 + h₁ * z₁ + h₂ * z₂ := by positivity
    rw [multivariateParetoPDFReal_of_pos hm hh_vec hz_vec,
      paretoTypeIIPDFReal_of_pos hm hh₁ hz₁,
      paretoTypeIIPDFReal_of_pos (by positivity) (div_pos hh₂ hc1) hz₂, risingFactorialReal_two]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat]
    have harg : 1 + h₂ / (1 + h₁ * z₁) * z₂ = (1 + h₁ * z₁ + h₂ * z₂) / (1 + h₁ * z₁) := by
      field_simp
    rw [harg, show -(m + 1 + 1) = -(m + 2) by ring, Real.div_rpow hc12.le hc1.le]
    have hpow : (1 + h₁ * z₁) ^ (-(m + 1)) / (1 + h₁ * z₁) ^ (-(m + 2)) / (1 + h₁ * z₁) = 1 := by
      rw [Real.rpow_neg hc1.le (m + 2), div_inv_eq_mul, ← Real.rpow_add hc1,
        show -(m + 1) + (m + 2) = 1 by ring, Real.rpow_one, div_self hc1.ne']
    rw [show 1 + (h₁ * z₁ + h₂ * z₂) = 1 + h₁ * z₁ + h₂ * z₂ by ring]
    calc
      m * (m + 1) * (h₁ * h₂) * (1 + h₁ * z₁ + h₂ * z₂) ^ (-(m + 2)) =
          m * (m + 1) * (h₁ * h₂) * (1 + h₁ * z₁ + h₂ * z₂) ^ (-(m + 2)) *
            ((1 + h₁ * z₁) ^ (-(m + 1)) / (1 + h₁ * z₁) ^ (-(m + 2)) / (1 + h₁ * z₁)) := by
        rw [hpow, mul_one]
      _ = m * h₁ * (1 + h₁ * z₁) ^ (-(m + 1)) *
            ((m + 1) * (h₂ / (1 + h₁ * z₁)) *
              ((1 + h₁ * z₁ + h₂ * z₂) ^ (-(m + 2)) / (1 + h₁ * z₁) ^ (-(m + 2)))) := by
        field_simp

private lemma multivariateParetoPDFReal_two_swap (m h₁ h₂ z₁ z₂ : ℝ) :
    multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] =
      multivariateParetoPDFReal m ![h₂, h₁] ![z₂, z₁] := by
  have hcond : (0 < m ∧ (∀ i : Fin 2, 0 < (![h₁, h₂] : Fin 2 → ℝ) i) ∧
        (∀ i : Fin 2, 0 < (![z₁, z₂] : Fin 2 → ℝ) i)) ↔
      (0 < m ∧ (∀ i : Fin 2, 0 < (![h₂, h₁] : Fin 2 → ℝ) i) ∧
        (∀ i : Fin 2, 0 < (![z₂, z₁] : Fin 2 → ℝ) i)) := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  rw [multivariateParetoPDFReal_def, multivariateParetoPDFReal_def]
  by_cases hp : 0 < m ∧ (∀ i : Fin 2, 0 < (![h₁, h₂] : Fin 2 → ℝ) i) ∧
      (∀ i : Fin 2, 0 < (![z₁, z₂] : Fin 2 → ℝ) i)
  · rw [ite_eq_left hp, ite_eq_left (hcond.mp hp)]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  · rw [ite_eq_right hp, ite_eq_right (mt hcond.mpr hp)]

/-- Symmetric bivariate conditional density factorization on `Fin 2 → ℝ`: for `0 < m`, `0 < h₁`,
`0 < h₂`, `0 < z₂`, and every `z₁ : ℝ`, the joint density factors as the marginal at `z₂` times
`paretoTypeIIPDFReal (m + 1) (h₁ / (1 + h₂ * z₂)) z₁`. -/
theorem multivariateParetoPDFReal_two_eq_mul_left {h₁ h₂ z₂ : ℝ}
    (hm : 0 < m) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hz₂ : 0 < z₂) (z₁ : ℝ) :
    multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] =
      paretoTypeIIPDFReal m h₂ z₂ * paretoTypeIIPDFReal (m + 1) (h₁ / (1 + h₂ * z₂)) z₁ := by
  rw [multivariateParetoPDFReal_two_swap]
  exact multivariateParetoPDFReal_two_eq_mul_right hm hh₂ hh₁ hz₂ z₁

/-- Explicit bivariate marginalization integral over the second coordinate for all `z₁ : ℝ`. -/
theorem integral_snd_multivariateParetoPDFReal_two {h₁ h₂ : ℝ}
    (hm : 0 < m) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (z₁ : ℝ) :
    ∫ z₂, multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] = paretoTypeIIPDFReal m h₁ z₁ := by
  rcases le_or_gt z₁ 0 with hz₁ | hz₁
  · have hzero : ∀ z₂ : ℝ, multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] = 0 := fun z₂ ↦
      multivariateParetoPDFReal_of_not_forall_pos fun hall ↦ (not_lt.mpr hz₁) (hall 0)
    simp [hzero, paretoTypeIIPDFReal_of_nonpos hz₁]
  · simp_rw [multivariateParetoPDFReal_two_eq_mul_right hm hh₁ hh₂ hz₁]
    rw [integral_const_mul,
      integral_paretoTypeIIPDFReal_eq_one (by positivity) (div_pos hh₂ (by positivity)), mul_one]

/-- Explicit bivariate marginalization integral over the first coordinate for all `z₂ : ℝ`. -/
theorem integral_fst_multivariateParetoPDFReal_two {h₁ h₂ : ℝ}
    (hm : 0 < m) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (z₂ : ℝ) :
    ∫ z₁, multivariateParetoPDFReal m ![h₁, h₂] ![z₁, z₂] = paretoTypeIIPDFReal m h₂ z₂ := by
  simp_rw [multivariateParetoPDFReal_two_swap m h₁ h₂ _ z₂]
  exact integral_snd_multivariateParetoPDFReal_two hm hh₂ hh₁ z₂

/-- Coordinate standardization: rescaling each coordinate `z i` by `h i` transforms
`multivariateParetoMeasure m h` into the unit-scale law
`multivariateParetoMeasure m (fun _ ↦ 1)`. -/
theorem map_mul_multivariateParetoMeasure (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    (multivariateParetoMeasure m h).map (fun z i ↦ h i * z i) =
      multivariateParetoMeasure m (fun _ ↦ 1) := by
  have hscale : Measurable (fun z : Fin N → ℝ ↦ fun i : Fin N ↦ h i * z i) :=
    Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [← map_div_gammaMeasure_multivariateParetoMeasure hm hh,
    ← map_div_gammaMeasure_multivariateParetoMeasure hm (fun _ : Fin N ↦ one_pos),
    Measure.map_map hscale (measurable_scaleMixtureMap h)]
  congr 1; funext p i
  have hne : h i ≠ 0 := (hh i).ne'
  simp only [Function.comp_apply, one_mul]; field_simp

/-- Weighted sum law: for `0 < N` (`[NeZero N]`), `0 < m`, and `∀ i : Fin N, 0 < h i`, the
inverse-scale weighted sum `z ↦ ∑ i, h i * z i` under `multivariateParetoMeasure m h` has the
beta-prime distribution `TauCeti.Probability.betaPrimeMeasure N m`. -/
theorem map_sum_mul_multivariateParetoMeasure [NeZero N] (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    (multivariateParetoMeasure m h).map (fun z ↦ ∑ i, h i * z i) =
      TauCeti.Probability.betaPrimeMeasure N m := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gammaMeasure m 1) := isProbabilityMeasure_gammaMeasure hm one_pos
  have hsum_meas : Measurable (fun e : Fin N → ℝ ↦ ∑ i, e i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hsum_h : Measurable (fun z : Fin N → ℝ ↦ ∑ i, h i * z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hdiv_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 / q.2) := measurable_fst.div measurable_snd
  rw [← map_div_gammaMeasure_multivariateParetoMeasure hm hh,
    Measure.map_map hsum_h (measurable_scaleMixtureMap h)]
  have hcongr : ((Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)).map
        ((fun z : Fin N → ℝ ↦ ∑ i, h i * z i) ∘ fun p : (Fin N → ℝ) × ℝ ↦
          fun i : Fin N ↦ p.1 i / (h i * p.2)) =
      ((Measure.pi fun _ : Fin N ↦ expMeasure 1).prod (gammaMeasure m 1)).map
        ((fun q : ℝ × ℝ ↦ q.1 / q.2) ∘ Prod.map (fun e : Fin N → ℝ ↦ ∑ i, e i) id) := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_gammaMeasure m 1)] with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhi : h i ≠ 0 := (hh i).ne'
    have hp2 : p.2 ≠ 0 := hp.ne'
    field_simp
  have hsum_exp : (Measure.pi fun _ : Fin N ↦ expMeasure 1).map (fun e : Fin N → ℝ ↦ ∑ i, e i) =
      gammaMeasure N 1 := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.map_sum_pi_expMeasure (ι := Fin N) one_pos
  rw [hcongr, ← Measure.map_map hdiv_meas (hsum_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hsum_meas measurable_id, Measure.map_id, hsum_exp]
  exact TauCeti.Probability.map_div_gammaMeasure hN hm one_pos

/-- Random-variable form of the weighted-sum beta-prime law: if `Z` has law
`multivariateParetoMeasure m h` (`[NeZero N]`, `0 < m`, `∀ i, 0 < h i`), then `∑ i, h i * Z ω i`
has law `TauCeti.Probability.betaPrimeMeasure N m`. -/
theorem HasLaw.sum_mul_multivariateParetoMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin N → ℝ} [NeZero N]
    (hZ : HasLaw Z (multivariateParetoMeasure m h) P)
    (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    HasLaw (fun ω ↦ ∑ i, h i * Z ω i) (TauCeti.Probability.betaPrimeMeasure N m) P := by
  have hsum_h : Measurable (fun z : Fin N → ℝ ↦ ∑ i, h i * z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  rw [← map_sum_mul_multivariateParetoMeasure hm hh]
  exact (hasLaw_map hsum_h.aemeasurable).comp hZ

/-! ### Linear conditional regression, moments, and equicorrelation -/

/-- Affine conditional regression mean: for ALL `0 < m` (even when `m ≤ 1` so unconditional first
moments diverge), the conditional density `paretoTypeIIPDFReal (m + 1) (h₂ / (1 + h₁ * z₁))` of
`Z₂` given `Z₁ = z₁ > 0` has finite expectation `(1 + h₁ * z₁) / (h₂ * m)`. -/
theorem integral_mul_cond_paretoTypeIIPDFReal {h₁ h₂ z₁ : ℝ}
    (hm : 0 < m) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hz₁ : 0 < z₁) :
    ∫ z₂, z₂ * paretoTypeIIPDFReal (m + 1) (h₂ / (1 + h₁ * z₁)) z₂ =
      (1 + h₁ * z₁) / (h₂ * m) := by
  rw [integral_mul_paretoTypeIIPDFReal (by linarith) (div_pos hh₂ (by positivity)),
    add_sub_cancel_right]
  field_simp

/-- Marginal expectation of coordinate `i` under `multivariateParetoMeasure m h` for `1 < m`. -/
theorem integral_eval_multivariateParetoMeasure (hm : 1 < m) (hh : ∀ k, 0 < h k) (i : Fin N) :
    ∫ z, z i ∂multivariateParetoMeasure m h = 1 / (h i * (m - 1)) := by
  rw [← integral_id_paretoTypeIIMeasure hm (hh i),
    ← map_eval_multivariateParetoMeasure (zero_lt_one.trans hm) hh i]
  exact (integral_map (φ := fun z : Fin N → ℝ ↦ z i) (f := id)
    (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm

private lemma memLp_two_eval_multivariateParetoMeasure (hm : 2 < m) (hh : ∀ k, 0 < h k)
    (i : Fin N) :
    MemLp (fun z : Fin N → ℝ ↦ z i) 2 (multivariateParetoMeasure m h) := by
  have hm0 : 0 < m := by linarith
  have hξ2 : (2 : ℝ) * m⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hm0]
  have hmem_id : MemLp id (2 : ℝ≥0) (paretoTypeIIMeasure m (h i)) := by
    rw [paretoTypeIIMeasure_eq_generalizedParetoMeasure hm0 (hh i),
      TauCeti.Probability.memLp_id_generalizedParetoMeasure_iff
        (inv_pos.mpr (mul_pos hm0 (hh i))) 2]
    exact_mod_cast hξ2
  have hmem_map : MemLp id 2 ((multivariateParetoMeasure m h).map (fun z ↦ z i)) := by
    rw [map_eval_multivariateParetoMeasure hm0 hh i]; exact hmem_id
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp
    hmem_map

/-- Marginal variance of coordinate `i` under `multivariateParetoMeasure m h` for `2 < m`. -/
theorem variance_eval_multivariateParetoMeasure (hm : 2 < m) (hh : ∀ k, 0 < h k) (i : Fin N) :
    variance (fun z ↦ z i) (multivariateParetoMeasure m h) =
      m / (h i ^ 2 * (m - 1) ^ 2 * (m - 2)) := by
  rw [← variance_id_map (measurable_pi_apply i).aemeasurable,
    map_eval_multivariateParetoMeasure (by linarith) hh i,
    variance_id_paretoTypeIIMeasure hm (hh i)]

/-- Pairwise covariance between distinct coordinates `i ≠ j` under `multivariateParetoMeasure m h`
for `2 < m`. -/
theorem covariance_eval_multivariateParetoMeasure (hm : 2 < m) (hh : ∀ k, 0 < h k)
    {i j : Fin N} (hij : i ≠ j) :
    covariance (fun z ↦ z i) (fun z ↦ z j) (multivariateParetoMeasure m h) =
      1 / (h i * h j * (m - 1) ^ 2 * (m - 2)) := by
  have hm0 : 0 < m := by linarith
  have _ : IsProbabilityMeasure (multivariateParetoMeasure m h) :=
    isProbabilityMeasure_multivariateParetoMeasure hm0 hh
  let U : (Fin N → ℝ) → ℝ := fun z ↦ h i * z i
  let V : (Fin N → ℝ) → ℝ := fun z ↦ h j * z j
  have hU : MemLp U 2 (multivariateParetoMeasure m h) :=
    (memLp_two_eval_multivariateParetoMeasure hm hh i).const_mul (h i)
  have hV : MemLp V 2 (multivariateParetoMeasure m h) :=
    (memLp_two_eval_multivariateParetoMeasure hm hh j).const_mul (h j)
  have hsum_law : (multivariateParetoMeasure m h).map (fun z ↦ U z + V z) =
      TauCeti.Probability.betaPrimeMeasure 2 m := by
    have hcomp : (fun z : Fin N → ℝ ↦ U z + V z) =
        (fun w : Fin 2 → ℝ ↦ ∑ k, (![h i, h j] : Fin 2 → ℝ) k * w k) ∘
          (fun z : Fin N → ℝ ↦ ![z i, z j]) := by
      funext z; simp [U, V, Fin.sum_univ_two]
    have hh2 : ∀ k : Fin 2, 0 < (![h i, h j] : Fin 2 → ℝ) k := fun k ↦ by
      fin_cases k
      · exact hh i
      · exact hh j
    have hmeas_sum2 : Measurable fun w : Fin 2 → ℝ ↦
        ∑ k, (![h i, h j] : Fin 2 → ℝ) k * w k :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    have hmeas_pair : Measurable fun z : Fin N → ℝ ↦ ![z i, z j] :=
      Measurable.of_eval fun k ↦ by fin_cases k <;> exact measurable_pi_apply _
    rw [hcomp, ← Measure.map_map hmeas_sum2 hmeas_pair,
      map_pair_multivariateParetoMeasure hm0 hh hij]
    simpa only [Nat.cast_ofNat] using map_sum_mul_multivariateParetoMeasure hm0 hh2
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm2 : m - 2 ≠ 0 := by linarith
  have hmeas_UV : Measurable fun z : Fin N → ℝ ↦ U z + V z :=
    (measurable_const.mul (measurable_pi_apply i)).add
      (measurable_const.mul (measurable_pi_apply j))
  have hvar_sum : variance (fun z ↦ U z + V z) (multivariateParetoMeasure m h) =
      (2 * m + 2) / ((m - 1) ^ 2 * (m - 2)) := by
    rw [← variance_id_map hmeas_UV.aemeasurable, hsum_law,
      TauCeti.Probability.variance_id_betaPrimeMeasure two_pos hm]
    field_simp; ring
  have hvar_U : variance U (multivariateParetoMeasure m h) = m / ((m - 1) ^ 2 * (m - 2)) := by
    have : h i ≠ 0 := (hh i).ne'
    rw [show U = fun z ↦ h i * z i from rfl, variance_const_mul,
      variance_eval_multivariateParetoMeasure hm hh i]; field_simp
  have hvar_V : variance V (multivariateParetoMeasure m h) = m / ((m - 1) ^ 2 * (m - 2)) := by
    have : h j ≠ 0 := (hh j).ne'
    rw [show V = fun z ↦ h j * z j from rfl, variance_const_mul,
      variance_eval_multivariateParetoMeasure hm hh j]; field_simp
  have hpol := variance_fun_add hU hV
  rw [hvar_sum, hvar_U, hvar_V, show U = fun z ↦ h i * z i from rfl,
    show V = fun z ↦ h j * z j from rfl, covariance_const_mul_left,
    covariance_const_mul_right] at hpol
  have hcov_scaled : h i * h j *
      covariance (fun z ↦ z i) (fun z ↦ z j) (multivariateParetoMeasure m h) =
      1 / ((m - 1) ^ 2 * (m - 2)) := by
    have hassoc : 2 * (h i * (h j *
        covariance (fun z ↦ z i) (fun z ↦ z j) (multivariateParetoMeasure m h))) =
        2 * (h i * h j *
          covariance (fun z ↦ z i) (fun z ↦ z j) (multivariateParetoMeasure m h)) := by ring
    have hdiff : (2 * m + 2) / ((m - 1) ^ 2 * (m - 2)) -
        2 * (m / ((m - 1) ^ 2 * (m - 2))) = 2 * (1 / ((m - 1) ^ 2 * (m - 2))) := by
      field_simp; ring
    linarith
  have hhi : h i ≠ 0 := (hh i).ne'
  have hhj : h j ≠ 0 := (hh j).ne'
  refine mul_left_cancel₀ (mul_ne_zero hhi hhj) ?_
  rw [hcov_scaled]; field_simp

/-- Scale-free equicorrelation: for `2 < m`, `∀ k, 0 < h k`, and distinct coordinates `i ≠ j`, the
Pearson correlation between `z i` and `z j` under `multivariateParetoMeasure m h` equals `1 / m`,
independently of the inverse-scale vector `h`. -/
theorem correlation_eval_multivariateParetoMeasure (hm : 2 < m) (hh : ∀ k, 0 < h k)
    {i j : Fin N} (hij : i ≠ j) :
    covariance (fun z ↦ z i) (fun z ↦ z j) (multivariateParetoMeasure m h) /
        Real.sqrt (variance (fun z ↦ z i) (multivariateParetoMeasure m h) *
          variance (fun z ↦ z j) (multivariateParetoMeasure m h)) =
      1 / m := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hhi : 0 < h i := hh i
  have hhj : 0 < h j := hh j
  rw [covariance_eval_multivariateParetoMeasure hm hh hij,
    variance_eval_multivariateParetoMeasure hm hh i,
    variance_eval_multivariateParetoMeasure hm hh j]
  have hprod : m / (h i ^ 2 * (m - 1) ^ 2 * (m - 2)) *
        (m / (h j ^ 2 * (m - 1) ^ 2 * (m - 2))) =
      (m / (h i * h j * (m - 1) ^ 2 * (m - 2))) ^ 2 := by field_simp
  rw [hprod, Real.sqrt_sq (by positivity)]; field_simp

end MultivariateDensity

/-! ### Positive and negative benchmark witnesses -/

section Witnesses

/-- Concrete `Fin 2` survival benchmark: at shape `m = 3` and inverse-scales `h = ![1, 2]`, the
joint survival probability at `z = ![1, 1]` equals `1 / 64`. -/
theorem measureReal_Ici_multivariateParetoMeasure_three_example :
    (multivariateParetoMeasure 3 (![1, 2] : Fin 2 → ℝ)).real
        {w : Fin 2 → ℝ | ∀ i, (![1, 1] : Fin 2 → ℝ) i ≤ w i} = 1 / 64 := by
  have hh : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hz : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  rw [measureReal_Ici_multivariateParetoMeasure (by norm_num : (0 : ℝ) < 3) hh hz]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Concrete `Fin 2` equicorrelation benchmark: at shape `m = 3` and inverse-scales `h = ![1, 2]`,
the Pearson correlation between `z 0` and `z 1` equals `1 / 3`. -/
theorem correlation_eval_multivariateParetoMeasure_three_example :
    covariance (fun z : Fin 2 → ℝ ↦ z 0) (fun z : Fin 2 → ℝ ↦ z 1)
        (multivariateParetoMeasure 3 (![1, 2] : Fin 2 → ℝ)) /
      Real.sqrt (variance (fun z : Fin 2 → ℝ ↦ z 0)
          (multivariateParetoMeasure 3 (![1, 2] : Fin 2 → ℝ)) *
        variance (fun z : Fin 2 → ℝ ↦ z 1)
          (multivariateParetoMeasure 3 (![1, 2] : Fin 2 → ℝ))) = 1 / 3 := by
  have hh : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  exact correlation_eval_multivariateParetoMeasure (by norm_num : (2 : ℝ) < 3) hh (by decide)

/-- Sharpness of the first-moment threshold `1 < m`: at boundary shape `m = 1` with `h = ![1, 1]`,
the coordinate projection `z ↦ z 0` is not integrable under
`multivariateParetoMeasure 1 ![1, 1]`. -/
theorem not_integrable_eval_multivariateParetoMeasure_one :
    ¬ Integrable (fun z : Fin 2 → ℝ ↦ z 0)
        (multivariateParetoMeasure 1 (![1, 1] : Fin 2 → ℝ)) := by
  intro hint
  have hh : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hmap : Integrable id
      ((multivariateParetoMeasure 1 (![1, 1] : Fin 2 → ℝ)).map (fun z ↦ z 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mpr hint
  rw [map_eval_multivariateParetoMeasure one_pos hh 0, Matrix.cons_val_zero,
    integrable_id_paretoTypeIIMeasure_iff one_pos one_pos] at hmap
  exact lt_irrefl (1 : ℝ) hmap

end Witnesses

end ProbabilityTheory
