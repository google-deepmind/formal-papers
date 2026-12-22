module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Kibble's Bivariate Gamma Distribution

This module defines Kibble's bivariate Gamma distribution on `ℝ × ℝ` as a negative-binomial
mixture of independent product Gamma laws, following W. F. Kibble (*Sankhyā* 5(2), 1941,
pp. 137–150) and T. Piboongungon, V. A. Aalo, and G. P. Efthymoglou (*IEEE Electron. Lett.*
41(12), 2005).

## Main definitions and results

* `ProbabilityTheory.kibbleBivariateGammaMeasure`: Kibble's bivariate Gamma measure with shape
  `α > 0`, marginal rate `r > 0`, and correlation parameter `ρ ∈ [0, 1)`.
* `ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure`: the distribution is a
  probability measure for valid parameters.
* `ProbabilityTheory.kibbleBivariateGammaMeasure_zero_corr`: at `ρ = 0` it reduces to the
  independent product `(gammaMeasure α r).prod (gammaMeasure α r)`.
* `ProbabilityTheory.kibbleBivariateGammaMeasure_swap`: exchangeability under `Prod.swap`.
* `ProbabilityTheory.map_fst_kibbleBivariateGammaMeasure` and
  `ProbabilityTheory.map_snd_kibbleBivariateGammaMeasure`: both marginals equal `gammaMeasure α r`.
* `ProbabilityTheory.integrable_pow_mul_kibbleBivariateGammaMeasure` and
  `ProbabilityTheory.integral_pow_mul_kibbleBivariateGammaMeasure`: exact joint product moments
  expressed via the Gauss hypergeometric polynomial `₂F₁ (-n) (-n) α ρ`.
* `ProbabilityTheory.integral_fst_mul_snd_kibbleBivariateGammaMeasure`,
  `ProbabilityTheory.covariance_kibbleBivariateGammaMeasure`,
  `ProbabilityTheory.variance_fst_kibbleBivariateGammaMeasure`,
  `ProbabilityTheory.variance_snd_kibbleBivariateGammaMeasure`, and
  `ProbabilityTheory.correlation_kibbleBivariateGammaMeasure`: exact mixed first moment,
  covariance `α * ρ / r ^ 2`, marginal variances `α / r ^ 2`, and Pearson correlation `ρ`.

All results are proved under standard Lean axioms.

## References

* Hyung-Joo Moon, Chan-Byoung Chae, Mohamed-Slim Alouini, *Performance Analysis of Passive
  Retro-Reflector Based Tracking in Free-Space Optical Communications with Pointing Errors*,
  arXiv:2303.09151 (2023) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Nat

namespace ProbabilityTheory

public section

/-- Kibble's bivariate Gamma distribution on `ℝ × ℝ` with shape `α > 0`, marginal rate `r > 0`,
and correlation parameter `ρ ∈ [0, 1)`, represented as a negative-binomial mixture of independent
product Gamma measures. For parameters outside the valid domain, it returns the zero measure. -/
noncomputable def kibbleBivariateGammaMeasure (α r ρ : ℝ) : Measure (ℝ × ℝ) :=
  if 0 < α ∧ 0 < r ∧ 0 ≤ ρ ∧ ρ < 1 then
    Measure.sum fun k : ℕ ↦
      TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
        (gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ)))
  else 0

/-- Definitional unfolding of `kibbleBivariateGammaMeasure`. -/
theorem kibbleBivariateGammaMeasure_def (α r ρ : ℝ) :
    kibbleBivariateGammaMeasure α r ρ =
      if 0 < α ∧ 0 < r ∧ 0 ≤ ρ ∧ ρ < 1 then
        Measure.sum fun k : ℕ ↦
          TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
            (gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ)))
      else 0 := by
  rw [kibbleBivariateGammaMeasure]

/-- Evaluation of `kibbleBivariateGammaMeasure` on valid parameters. -/
theorem kibbleBivariateGammaMeasure_of_valid {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    kibbleBivariateGammaMeasure α r ρ =
      Measure.sum fun k : ℕ ↦
        TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
          (gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ))) := by
  rw [kibbleBivariateGammaMeasure_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hα, hr, hρ0, hρ1⟩).elim)]

/-- Outside its valid parameter domain, `kibbleBivariateGammaMeasure` vanishes. -/
theorem kibbleBivariateGammaMeasure_of_not_valid {α r ρ : ℝ}
    (h : ¬ (0 < α ∧ 0 < r ∧ 0 ≤ ρ ∧ ρ < 1)) :
    kibbleBivariateGammaMeasure α r ρ = 0 := by
  rw [kibbleBivariateGammaMeasure_def, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]

private theorem negativeBinomialWeightReal_nonneg {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    0 ≤ TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne' k, sub_sub_cancel]
  have hG1 : 0 ≤ Real.Gamma ((k : ℝ) + α) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hG2 : 0 ≤ (k ! : ℝ) * Real.Gamma α :=
    mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos hα).le
  exact mul_nonneg (mul_nonneg (div_nonneg hG1 hG2) (Real.rpow_nonneg h1.le α)) (pow_nonneg hρ0 k)

private theorem negativeBinomialWeight_eq_ofReal {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k =
      ENNReal.ofReal (TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h2 : 1 - ρ ≤ 1 := sub_le_self 1 hρ0
  have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hα.le h1 h2
  have hne : TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k ≠ ⊤ := by
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hα.le h1 h2 k]
    exact measure_ne_top _ _
  rw [← TauCeti.Probability.negativeBinomialWeight_toReal hα.le h1.le h2 k,
    ENNReal.ofReal_toReal hne]

private theorem tsum_negativeBinomialWeight {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' k : ℕ, TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k = 1 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h2 : 1 - ρ ≤ 1 := sub_le_self 1 hρ0
  have hprob := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hα.le h1 h2
  have h := hprob.measure_univ
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hα.le h1 h2,
    Measure.sum_apply _ MeasurableSet.univ] at h
  simpa using h

private theorem hasSum_negativeBinomialWeightReal {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun k : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k) 1 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h2 : 1 - ρ ≤ 1 := sub_le_self 1 hρ0
  have hnonneg : ∀ k : ℕ, 0 ≤ TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k :=
    negativeBinomialWeightReal_nonneg hα hρ0 hρ1
  have htsum :
      ∑' k : ℕ, ENNReal.ofReal
        (TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k) = 1 := by
    simpa only [← negativeBinomialWeight_eq_ofReal hα hρ0 hρ1] using
      tsum_negativeBinomialWeight hα hρ0 hρ1
  have hs_toReal :
      Summable (fun k : ℕ ↦ (TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [tsum_negativeBinomialWeight hα hρ0 hρ1]
    exact ENNReal.one_ne_top
  have hs : Summable (fun k : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k) := by
    simpa only [TauCeti.Probability.negativeBinomialWeight_toReal hα.le h1.le h2] using hs_toReal
  have heq :
      ENNReal.ofReal (∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k) =
        ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs, htsum, ENNReal.ofReal_one]
  have hval : ∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg) zero_le_one).mp heq
  simpa only [hval] using hs.hasSum

/-- For `α > 0`, `r > 0`, and `ρ ∈ [0, 1)`, Kibble's bivariate Gamma measure is a probability
measure. -/
theorem isProbabilityMeasure_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (kibbleBivariateGammaMeasure α r ρ) := by
  refine ⟨?_⟩
  rw [kibbleBivariateGammaMeasure_of_valid hα hr hρ0 hρ1,
    Measure.sum_apply _ MeasurableSet.univ]
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hterm : ∀ k : ℕ,
      (TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
        (gammaMeasure (α + k) (r / (1 - ρ))).prod
          (gammaMeasure (α + k) (r / (1 - ρ)))) Set.univ =
      TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k := by
    intro k
    have hαk : 0 < α + k := by positivity
    have hr' : 0 < r / (1 - ρ) := div_pos hr h1
    have := isProbabilityMeasure_gammaMeasure hαk hr'
    simp
  simp_rw [hterm]
  exact tsum_negativeBinomialWeight hα hρ0 hρ1

/-- At correlation parameter `ρ = 0`, Kibble's bivariate Gamma distribution reduces to the
independent product of two identical Gamma distributions. -/
theorem kibbleBivariateGammaMeasure_zero_corr {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    kibbleBivariateGammaMeasure α r 0 = (gammaMeasure α r).prod (gammaMeasure α r) := by
  rw [kibbleBivariateGammaMeasure_of_valid hα hr le_rfl zero_lt_one]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hw0 : TauCeti.Probability.negativeBinomialWeight α 1 0 = 1 := by
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hα.le zero_lt_one le_rfl 0,
      TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le]
    simp
  have hw_pos : ∀ k : ℕ, k ≠ 0 → TauCeti.Probability.negativeBinomialWeight α 1 k = 0 := by
    intro k hk
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hα.le zero_lt_one le_rfl k,
      TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le]
    simp [hk]
  rw [tsum_eq_single 0]
  · simp [hw0]
  · intro k hk
    simp [hw_pos k hk]

/-- Kibble's bivariate Gamma distribution is symmetric under exchanging coordinates. -/
theorem kibbleBivariateGammaMeasure_swap (α r ρ : ℝ) :
    (kibbleBivariateGammaMeasure α r ρ).map Prod.swap = kibbleBivariateGammaMeasure α r ρ := by
  by_cases h : 0 < α ∧ 0 < r ∧ 0 ≤ ρ ∧ ρ < 1
  · rcases h with ⟨hα, hr, hρ0, hρ1⟩
    rw [kibbleBivariateGammaMeasure_of_valid hα hr hρ0 hρ1,
      Measure.map_sum measurable_swap.aemeasurable]
    congr 1
    ext k
    rw [Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]
  · rw [kibbleBivariateGammaMeasure_of_not_valid h, Measure.map_zero]

private theorem tsum_weight_mul_gammaPDF {α r ρ x : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : 0 < x) :
    ∑' k : ℕ,
      TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k *
        gammaPDF (α + k) (r / (1 - ρ)) x =
      gammaPDF α r x := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr' : 0 < r / (1 - ρ) := div_pos hr h1
  have hterm : ∀ k : ℕ,
      TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k *
        gammaPDFReal (α + k) (r / (1 - ρ)) x =
      (r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r / (1 - ρ) * x))) *
        ((ρ * r * x / (1 - ρ)) ^ k / (k ! : ℝ)) := by
    intro k
    have hαk : 0 < α + k := by positivity
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne' k, sub_sub_cancel,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
    have hGαk : Real.Gamma (α + k) ≠ 0 := (Real.Gamma_pos_of_pos hαk).ne'
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h1ne : (1 - ρ) ≠ 0 := h1.ne'
    have hrpow : (r / (1 - ρ)) ^ (α + k) =
        r ^ α * r ^ k / ((1 - ρ) ^ α * (1 - ρ) ^ k) := by
      rw [Real.div_rpow hr.le h1.le, Real.rpow_add hr, Real.rpow_add h1,
        Real.rpow_natCast, Real.rpow_natCast]
    have hxpow : x ^ (α + k - 1) = x ^ (α - 1) * x ^ k := by
      have : α + (k : ℝ) - 1 = (α - 1) + (k : ℝ) := by ring
      rw [this, Real.rpow_add hx, Real.rpow_natCast]
    have hGcomm : Real.Gamma ((k : ℝ) + α) = Real.Gamma (α + k) := by rw [add_comm]
    rw [hGcomm, hrpow, hxpow, div_pow, mul_pow, mul_pow]
    have h1pow : (1 - ρ) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1 α).ne'
    have h1k : (1 - ρ) ^ k ≠ 0 := pow_ne_zero k h1ne
    change Real.Gamma (α + ↑k) / (↑k ! * Real.Gamma α) * (1 - ρ) ^ α * ρ ^ k *
      (r ^ α * r ^ k / ((1 - ρ) ^ α * (1 - ρ) ^ k) / Real.Gamma (α + ↑k) *
        (x ^ (α - 1) * x ^ k) * Real.exp (-(r / (1 - ρ) * x))) = _
    field_simp
  have hhasSum :
      HasSum (fun k : ℕ ↦
        TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k *
          gammaPDFReal (α + k) (r / (1 - ρ)) x)
        (gammaPDFReal α r x) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (ρ * r * x / (1 - ρ))
    have hmul := hexp.mul_left
      (r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r / (1 - ρ) * x)))
    have hrhs :
        (r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r / (1 - ρ) * x))) *
          NormedSpace.exp (ρ * r * x / (1 - ρ)) = gammaPDFReal α r x := by
      rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add,
        TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
      congr 2
      have h1ne : (1 - ρ) ≠ 0 := h1.ne'
      field_simp
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    exact hterm k
  have hnonneg : ∀ k : ℕ,
      0 ≤ TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k *
        gammaPDFReal (α + k) (r / (1 - ρ)) x := by
    intro k
    have hαk : 0 < α + k := by positivity
    exact mul_nonneg (negativeBinomialWeightReal_nonneg hα hρ0 hρ1 k)
      (gammaPDFReal_nonneg hαk hr' x)
  have hcongr : ∀ k : ℕ,
      TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k *
        gammaPDF (α + k) (r / (1 - ρ)) x =
      ENNReal.ofReal (TauCeti.Probability.negativeBinomialWeightReal α (1 - ρ) k *
        gammaPDFReal (α + k) (r / (1 - ρ)) x) := by
    intro k
    rw [negativeBinomialWeight_eq_ofReal hα hρ0 hρ1 k, gammaPDF_of_nonneg hx.le,
      ← TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
      ENNReal.ofReal_mul (negativeBinomialWeightReal_nonneg hα hρ0 hρ1 k)]
  simp_rw [hcongr]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhasSum.summable, hhasSum.tsum_eq,
    gammaPDF_of_nonneg hx.le, ← TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]

/-- The first marginal of Kibble's bivariate Gamma distribution is `gammaMeasure α r`. -/
theorem map_fst_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (kibbleBivariateGammaMeasure α r ρ).map Prod.fst = gammaMeasure α r := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr' : 0 < r / (1 - ρ) := div_pos hr h1
  rw [kibbleBivariateGammaMeasure_of_valid hα hr hρ0 hρ1,
    Measure.map_sum measurable_fst.aemeasurable]
  have hmap : ∀ k : ℕ,
      (TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
        (gammaMeasure (α + k) (r / (1 - ρ))).prod
          (gammaMeasure (α + k) (r / (1 - ρ)))).map Prod.fst =
      TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
        gammaMeasure (α + k) (r / (1 - ρ)) := by
    intro k
    have hαk : 0 < α + k := by positivity
    have := isProbabilityMeasure_gammaMeasure hαk hr'
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod]
    simp
  simp_rw [hmap]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hmeas_pdf : ∀ k : ℕ, Measurable (gammaPDF (α + k) (r / (1 - ρ))) := fun k ↦ by
    have : gammaPDF (α + k) (r / (1 - ρ)) =
        fun x ↦ ENNReal.ofReal (gammaPDFReal (α + k) (r / (1 - ρ)) x) := by
      ext x
      rw [gammaPDF_eq]
      rfl
    rw [this]
    exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hterm : ∀ k : ℕ,
      (TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
        gammaMeasure (α + k) (r / (1 - ρ))) s =
      ∫⁻ x in s,
        TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k *
          gammaPDF (α + k) (r / (1 - ρ)) x ∂(volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    rw [smul_apply, smul_eq_mul,
      TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      withDensity_apply _ hs, lintegral_const_mul _ (hmeas_pdf k)]
  simp_rw [hterm]
  rw [← lintegral_tsum (μ := (volume.restrict (Ioi (0 : ℝ))).restrict s)
    (f := fun k x ↦ TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k *
      gammaPDF (α + k) (r / (1 - ρ)) x)
    (fun k ↦ ((hmeas_pdf k).const_mul _).aemeasurable)]
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi, withDensity_apply _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _
  exact tsum_weight_mul_gammaPDF hα hr hρ0 hρ1 hx

/-- The second marginal of Kibble's bivariate Gamma distribution is `gammaMeasure α r`. -/
theorem map_snd_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (kibbleBivariateGammaMeasure α r ρ).map Prod.snd = gammaMeasure α r := by
  have hcomp : (Prod.snd : ℝ × ℝ → ℝ) = Prod.fst ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap,
    kibbleBivariateGammaMeasure_swap, map_fst_kibbleBivariateGammaMeasure hα hr hρ0 hρ1]

/-! ### Combinatorial identities for joint product moments -/

private theorem ascPochhammer_succ_left_eval (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private theorem ascPochhammer_succ_right_eval (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval x = (ascPochhammer ℝ n).eval x * (x + n) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast]

private theorem ascPochhammer_eval_add (m n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (m + n)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ n).eval (x + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ascPochhammer_succ_right_eval, ascPochhammer_succ_right_eval, ih]
    push_cast
    ring

private theorem descFactorial_cast_mul_sub (k j : ℕ) :
    (k.descFactorial j : ℝ) * ((k : ℝ) - j) = (k.descFactorial (j + 1) : ℝ) := by
  by_cases h : j ≤ k
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, mul_comm]
  · push Not at h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt h)]
    simp

private theorem ascPochhammer_eval_add_nat_eq_sum_descFactorial (n k : ℕ) (α : ℝ) :
    (ascPochhammer ℝ n).eval (α + k) =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
          (k.descFactorial j : ℝ) := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    have hsucc : (ascPochhammer ℝ (n + 1)).eval (α + k) =
        (α + k) * (ascPochhammer ℝ n).eval ((α + 1) + k) := by
      rw [ascPochhammer_succ_left_eval]
      congr 2
      ring
    rw [hsucc, ih (α + 1), Finset.mul_sum]
    have hsplit : ∀ j ∈ range (n + 1),
        (α + k) * ((n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + 1 + j) *
          (k.descFactorial j : ℝ)) =
        (n.choose j : ℝ) * (ascPochhammer ℝ (n + 1 - j)).eval (α + j) *
          (k.descFactorial j : ℝ) +
        (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + (j + 1 : ℕ)) *
          (k.descFactorial (j + 1) : ℝ) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := Nat.sub_add_comm hjn
      have hpoch : (α + j) * (ascPochhammer ℝ (n - j)).eval (α + 1 + j) =
          (ascPochhammer ℝ (n + 1 - j)).eval (α + j) := by
        rw [hsub, ascPochhammer_succ_left_eval]
        congr 2
        ring
      have hcast : α + (j + 1 : ℕ) = α + 1 + j := by push_cast; ring
      calc
        (α + k) * ((n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + 1 + j) *
            (k.descFactorial j : ℝ))
          = (n.choose j : ℝ) * ((α + j) * (ascPochhammer ℝ (n - j)).eval (α + 1 + j)) *
              (k.descFactorial j : ℝ) +
            (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + 1 + j) *
              ((k.descFactorial j : ℝ) * ((k : ℝ) - j)) := by ring
        _ = (n.choose j : ℝ) * (ascPochhammer ℝ (n + 1 - j)).eval (α + j) *
              (k.descFactorial j : ℝ) +
            (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + (j + 1 : ℕ)) *
              (k.descFactorial (j + 1) : ℝ) := by
          rw [hpoch, descFactorial_cast_mul_sub, hcast]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hR :
        ∑ j ∈ range (n + 2),
          ((n + 1).choose j : ℝ) * (ascPochhammer ℝ (n + 1 - j)).eval (α + j) *
            (k.descFactorial j : ℝ) =
        (∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * (ascPochhammer ℝ (n + 1 - j)).eval (α + j) *
            (k.descFactorial j : ℝ)) +
        (∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + (j + 1 : ℕ)) *
            (k.descFactorial (j + 1) : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.cast_zero, add_zero,
        Nat.descFactorial_zero, one_mul, mul_one]
      have hchoose : ∀ j ∈ range (n + 1),
          ((n + 1).choose (j + 1) : ℝ) *
            (ascPochhammer ℝ (n + 1 - (j + 1))).eval (α + (j + 1 : ℕ)) *
            (k.descFactorial (j + 1) : ℝ) =
          (n.choose (j + 1) : ℝ) *
            (ascPochhammer ℝ (n + 1 - (j + 1))).eval (α + (j + 1 : ℕ)) *
            (k.descFactorial (j + 1) : ℝ) +
          (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + (j + 1 : ℕ)) *
            (k.descFactorial (j + 1) : ℝ) := by
        intro j _
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
        ring
      rw [Finset.sum_congr rfl hchoose, Finset.sum_add_distrib]
      have hfirst :
          (∑ j ∈ range (n + 1),
            (n.choose (j + 1) : ℝ) *
              (ascPochhammer ℝ (n + 1 - (j + 1))).eval (α + (j + 1 : ℕ)) *
              (k.descFactorial (j + 1) : ℝ)) +
          (ascPochhammer ℝ (n + 1)).eval α =
          ∑ j ∈ range (n + 1),
            (n.choose j : ℝ) * (ascPochhammer ℝ (n + 1 - j)).eval (α + j) *
              (k.descFactorial j : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
          add_zero]
        rw [Finset.sum_range_succ' (fun j ↦ (n.choose j : ℝ) *
          (ascPochhammer ℝ (n + 1 - j)).eval (α + j) * (k.descFactorial j : ℝ)) n]
        simp
      linarith
    exact hR.symm

private theorem pfaff_inner_sum (i n : ℕ) (α : ℝ) :
    ∑ j ∈ range (i + 1),
      (i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
        (ascPochhammer ℝ j).eval (α + n) *
        (ascPochhammer ℝ (i - j)).eval (α + j) =
      (n.descFactorial i : ℝ) := by
  induction i generalizing α with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, ascPochhammer_zero,
      Polynomial.eval_one, Nat.cast_zero, add_zero, one_mul, mul_one]
    have hsplit : ∀ j ∈ range (i + 1),
        ((i + 1).choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i + 1 - (j + 1)) *
          (ascPochhammer ℝ (j + 1)).eval (α + n) *
          (ascPochhammer ℝ (i + 1 - (j + 1))).eval (α + (j + 1 : ℕ)) =
        -(α + i) * ((i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - (j + 1)) *
          (ascPochhammer ℝ (j + 1)).eval (α + n) *
          (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ))) +
        (α + n) * ((i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
          (ascPochhammer ℝ j).eval ((α + 1) + n) *
          (ascPochhammer ℝ (i - j)).eval ((α + 1) + j)) := by
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      have hB : (i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
          (ascPochhammer ℝ (j + 1)).eval (α + n) *
          (ascPochhammer ℝ (i - j)).eval (α + (j + 1 : ℕ)) =
        (α + n) * ((i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
          (ascPochhammer ℝ j).eval ((α + 1) + n) *
          (ascPochhammer ℝ (i - j)).eval ((α + 1) + j)) := by
        have h1 : (ascPochhammer ℝ (j + 1)).eval (α + n) =
            (α + n) * (ascPochhammer ℝ j).eval ((α + 1) + n) := by
          rw [ascPochhammer_succ_left_eval]
          congr 2
          ring
        have h2 : α + (j + 1 : ℕ) = (α + 1) + j := by push_cast; ring
        rw [h1, h2]
        ring
      have hA : (i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - j) *
          (ascPochhammer ℝ (j + 1)).eval (α + n) *
          (ascPochhammer ℝ (i - j)).eval (α + (j + 1 : ℕ)) =
        -(α + i) * ((i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - (j + 1)) *
          (ascPochhammer ℝ (j + 1)).eval (α + n) *
          (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ))) := by
        by_cases hji : j + 1 ≤ i
        · have hsub : i - j = (i - (j + 1)) + 1 := by omega
          have hpow : (-1 : ℝ) ^ (i - j) = -((-1 : ℝ) ^ (i - (j + 1))) := by
            rw [hsub, pow_succ]
            ring
          have hpoch : (ascPochhammer ℝ (i - j)).eval (α + (j + 1 : ℕ)) =
              (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ)) * (α + i) := by
            rw [hsub, ascPochhammer_succ_right_eval]
            congr 1
            have : ((i - (j + 1) : ℕ) : ℝ) = (i : ℝ) - ((j + 1 : ℕ) : ℝ) := Nat.cast_sub hji
            linarith
          rw [hpow, hpoch]
          ring
        · have hzero : i.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hzero]
      linarith
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ih (α + 1)]
    have h0 : (-1 : ℝ) ^ (i + 1) * (ascPochhammer ℝ (i + 1)).eval α =
        -(α + i) * ((-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval α) := by
      rw [pow_succ, ascPochhammer_succ_right_eval]
      ring
    have hcomb :
        (∑ j ∈ range (i + 1),
          (i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - (j + 1)) *
            (ascPochhammer ℝ (j + 1)).eval (α + n) *
            (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ))) +
        (-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval α =
        (n.descFactorial i : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
        zero_mul, add_zero]
      have := ih α
      rw [Finset.sum_range_succ'] at this
      simpa using this
    calc
      -(α + i) * (∑ j ∈ range (i + 1),
            (i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - (j + 1)) *
              (ascPochhammer ℝ (j + 1)).eval (α + n) *
              (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ))) +
          (α + n) * (n.descFactorial i : ℝ) +
          (-1 : ℝ) ^ (i + 1) * (ascPochhammer ℝ (i + 1)).eval α
        = -(α + i) * ((∑ j ∈ range (i + 1),
            (i.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (i - (j + 1)) *
              (ascPochhammer ℝ (j + 1)).eval (α + n) *
              (ascPochhammer ℝ (i - (j + 1))).eval (α + (j + 1 : ℕ))) +
            (-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval α) +
          (α + n) * (n.descFactorial i : ℝ) := by rw [h0]; ring
      _ = (n.descFactorial i : ℝ) * ((n : ℝ) - i) := by rw [hcomb]; ring
      _ = (n.descFactorial (i + 1) : ℝ) := descFactorial_cast_mul_sub n i

private theorem pfaff_poly_identity (n : ℕ) {α : ℝ} (hα : 0 < α) (ρ : ℝ) :
    ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
          (ascPochhammer ℝ j).eval (α + n) * ρ ^ j * (1 - ρ) ^ (n - j) =
      (ascPochhammer ℝ n).eval α *
        ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) ^ 2 * (i ! : ℝ) / (ascPochhammer ℝ i).eval α * ρ ^ i := by
  have hexpand : ∀ j ∈ range (n + 1),
      (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
        (ascPochhammer ℝ j).eval (α + n) * ρ ^ j * (1 - ρ) ^ (n - j) =
      ∑ i ∈ range (n + 1),
        if j ≤ i then
          (n.choose j : ℝ) * ((n - j).choose (i - j) : ℝ) * (-1 : ℝ) ^ (i - j) *
            (ascPochhammer ℝ (n - j)).eval (α + j) *
            (ascPochhammer ℝ j).eval (α + n) * ρ ^ i
        else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbin : (1 - ρ) ^ (n - j) =
        ∑ m ∈ range (n - j + 1), ((n - j).choose m : ℝ) * (-1 : ℝ) ^ m * ρ ^ m := by
      have : 1 - ρ = (-ρ) + 1 := by ring
      rw [this, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have : (-ρ) ^ m = (-1 : ℝ) ^ m * ρ ^ m := by rw [← mul_pow]; simp
      rw [this, one_pow, mul_one]
      ring
    rw [hbin, Finset.mul_sum]
    rw [← Finset.sum_filter]
    have hfilt : (range (n + 1)).filter (j ≤ ·) = Finset.Ico j (n + 1) := by
      ext i
      simp [Finset.mem_Ico, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_Ico_eq_sum_range]
    have hlen : n + 1 - j = n - j + 1 := Nat.sub_add_comm hjn
    rw [hlen]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_sub_cancel_left, pow_add]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_filter]
  have hfilt : (range (n + 1)).filter (· ≤ i) = range (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  have hterm : ∀ j ∈ range (i + 1),
      (n.choose j : ℝ) * ((n - j).choose (i - j) : ℝ) * (-1 : ℝ) ^ (i - j) *
        (ascPochhammer ℝ (n - j)).eval (α + j) *
        (ascPochhammer ℝ j).eval (α + n) * ρ ^ i =
      ((n.choose i : ℝ) * (ascPochhammer ℝ (n - i)).eval (α + i) * ρ ^ i) *
        ((i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
          (ascPochhammer ℝ j).eval (α + n) *
          (ascPochhammer ℝ (i - j)).eval (α + j)) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : n.choose j * (n - j).choose (i - j) = n.choose i * i.choose j :=
      (Nat.choose_mul hji).symm
    have hchR : (n.choose j : ℝ) * ((n - j).choose (i - j) : ℝ) =
        (n.choose i : ℝ) * (i.choose j : ℝ) := by
      exact_mod_cast hch
    have hpoch : (ascPochhammer ℝ (n - j)).eval (α + j) =
        (ascPochhammer ℝ (i - j)).eval (α + j) * (ascPochhammer ℝ (n - i)).eval (α + i) := by
      have hsub : n - j = (i - j) + (n - i) := by omega
      rw [hsub, ascPochhammer_eval_add]
      congr 2
      have : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub hji
      linarith
    rw [hpoch]
    calc
      (n.choose j : ℝ) * ((n - j).choose (i - j) : ℝ) * (-1 : ℝ) ^ (i - j) *
          ((ascPochhammer ℝ (i - j)).eval (α + j) * (ascPochhammer ℝ (n - i)).eval (α + i)) *
          (ascPochhammer ℝ j).eval (α + n) * ρ ^ i
        = ((n.choose j : ℝ) * ((n - j).choose (i - j) : ℝ)) *
            ((-1 : ℝ) ^ (i - j) * (ascPochhammer ℝ (i - j)).eval (α + j) *
              (ascPochhammer ℝ (n - i)).eval (α + i) *
              (ascPochhammer ℝ j).eval (α + n) * ρ ^ i) := by ring
      _ = ((n.choose i : ℝ) * (i.choose j : ℝ)) *
            ((-1 : ℝ) ^ (i - j) * (ascPochhammer ℝ (i - j)).eval (α + j) *
              (ascPochhammer ℝ (n - i)).eval (α + i) *
              (ascPochhammer ℝ j).eval (α + n) * ρ ^ i) := by rw [hchR]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, pfaff_inner_sum i n α]
  have hdesc : (n.descFactorial i : ℝ) = (n.choose i : ℝ) * (i ! : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hpoch_split : (ascPochhammer ℝ n).eval α =
      (ascPochhammer ℝ i).eval α * (ascPochhammer ℝ (n - i)).eval (α + i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hin]
    rw [ascPochhammer_eval_add]
  have hpoch_ne : (ascPochhammer ℝ i).eval α ≠ 0 := by
    rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα i]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (Real.Gamma_pos_of_pos hα).ne'
  rw [hdesc, hpoch_split]
  field_simp

private theorem sum_choose_sq_eq_ordinaryHypergeometric (n : ℕ) (α ρ : ℝ) :
    ∑ i ∈ range (n + 1),
        (n.choose i : ℝ) ^ 2 * (i ! : ℝ) / (ascPochhammer ℝ i).eval α * ρ ^ i =
      (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ) := by
  rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  clear hi
  have hneg : (ascPochhammer ℝ i).eval (-(n : ℝ)) = (-1 : ℝ) ^ i * (n.descFactorial i : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hin' : i ≤ n := Nat.le_of_succ_le hin
      rw [ascPochhammer_succ_right_eval, ih hin', pow_succ, ← descFactorial_cast_mul_sub n i]
      ring
  have hdesc : (n.descFactorial i : ℝ) = (n.choose i : ℝ) * (i ! : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    simp
  rw [hneg, hdesc]
  calc
    (n.choose i : ℝ) ^ 2 * (i ! : ℝ) / (ascPochhammer ℝ i).eval α * ρ ^ i
      = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
          ((n.choose i : ℝ) ^ 2 * (i ! : ℝ) / (ascPochhammer ℝ i).eval α * ρ ^ i) := by
        rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          ((-1 : ℝ) ^ i * ((n.choose i : ℝ) * (i ! : ℝ)) / (ascPochhammer ℝ i).eval α) * ρ ^ i := by
        ring

private theorem hasSum_ascPochhammer_div_factorial {c ρ : ℝ}
    (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval c / (m ! : ℝ) * ρ ^ m)
      ((1 - ρ) ^ (-c)) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum := (hasSum_negativeBinomialWeightReal hc hρ0 hρ1).mul_left ((1 - ρ) ^ (-c))
  rw [mul_one] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hc.ne' m, sub_sub_cancel,
    Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hc m]
  have hcomm : Real.Gamma ((m : ℝ) + c) = Real.Gamma (c + m) := by rw [add_comm]
  have hrpow : (1 - ρ) ^ (-c) * (1 - ρ) ^ c = 1 := by
    rw [← Real.rpow_add h1, neg_add_cancel, Real.rpow_zero]
  rw [hcomm]
  symm
  change (1 - ρ) ^ (-c) *
    (Real.Gamma (c + ↑m) / (↑m ! * Real.Gamma c) * (1 - ρ) ^ c * ρ ^ m) = _
  calc
    (1 - ρ) ^ (-c) * (Real.Gamma (c + ↑m) / (↑m ! * Real.Gamma c) * (1 - ρ) ^ c * ρ ^ m)
      = ((1 - ρ) ^ (-c) * (1 - ρ) ^ c) *
          (Real.Gamma (c + ↑m) / Real.Gamma c / (m ! : ℝ) * ρ ^ m) := by ring
    _ = Real.Gamma (c + ↑m) / Real.Gamma c / (m ! : ℝ) * ρ ^ m := by rw [hrpow, one_mul]

private theorem hasSum_kibble_moment_series {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℝ k).eval α / (k ! : ℝ) *
          ((ascPochhammer ℝ n).eval (α + k)) ^ 2 * ρ ^ k)
      ((1 - ρ) ^ (-(α + 2 * n)) * ((ascPochhammer ℝ n).eval α) ^ 2 *
        (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ)) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hinner : ∀ j ∈ range (n + 1),
      HasSum
        (fun k : ℕ ↦
          (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
            ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ n).eval (α + k) *
              (k.descFactorial j : ℝ) / (k ! : ℝ) * ρ ^ k))
        ((1 - ρ) ^ (-(α + 2 * n)) * (ascPochhammer ℝ n).eval α *
          ((n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
            (ascPochhammer ℝ j).eval (α + n) * ρ ^ j * (1 - ρ) ^ (n - j))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc : 0 < α + n + j := by positivity
    have hbase := hasSum_ascPochhammer_div_factorial hc hρ0 hρ1
    set C : ℝ := (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
      (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ j).eval (α + n) * ρ ^ j
    have hscaled := hbase.mul_left C
    have hshift :
        HasSum
          (fun k : ℕ ↦
            (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
              ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ n).eval (α + k) *
                (k.descFactorial j : ℝ) / (k ! : ℝ) * ρ ^ k))
          (C * (1 - ρ) ^ (-(α + n + j))) := by
      rw [← hasSum_nat_add_iff' j]
      have hfin : ∑ k ∈ range j,
          (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
            ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ n).eval (α + k) *
              (k.descFactorial j : ℝ) / (k ! : ℝ) * ρ ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k < j := Finset.mem_range.mp hk
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
        simp
      rw [hfin, sub_zero]
      refine hscaled.congr_fun fun m ↦ ?_
      have hdesc_div : (((m + j).descFactorial j : ℝ) / ((m + j) ! : ℝ)) = 1 / (m ! : ℝ) := by
        have hfac : (m + j).descFactorial j * m ! = (m + j) ! := by
          have := Nat.factorial_mul_descFactorial (n := m + j) (k := j) (Nat.le_add_left j m)
          simpa [Nat.add_sub_cancel, mul_comm] using this
        have hfacR : ((m + j).descFactorial j : ℝ) * (m ! : ℝ) = ((m + j) ! : ℝ) := by
          exact_mod_cast hfac
        have hmne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hmjne : ((m + j) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
        field_simp
        linarith
      have hpoch1 : (ascPochhammer ℝ (m + j)).eval α * (ascPochhammer ℝ n).eval (α + (m + j : ℕ)) =
          (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ (m + j)).eval (α + n) := by
        rw [← ascPochhammer_eval_add, add_comm (m + j) n, ascPochhammer_eval_add]
      have hpoch2 : (ascPochhammer ℝ (m + j)).eval (α + n) =
          (ascPochhammer ℝ j).eval (α + n) * (ascPochhammer ℝ m).eval (α + n + j) := by
        rw [add_comm m j, ascPochhammer_eval_add]
      rw [hpoch1, hpoch2]
      have hpow : ρ ^ (m + j) = ρ ^ j * ρ ^ m := by rw [pow_add, mul_comm]
      rw [hpow]
      dsimp only [C]
      symm
      calc
        (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
            (ascPochhammer ℝ n).eval α * (ascPochhammer ℝ j).eval (α + n) * ρ ^ j *
            ((ascPochhammer ℝ m).eval (α + n + j) / (m ! : ℝ) * ρ ^ m)
          = (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
              ((ascPochhammer ℝ n).eval α *
                ((ascPochhammer ℝ j).eval (α + n) * (ascPochhammer ℝ m).eval (α + n + j)) *
                (1 / (m ! : ℝ)) * (ρ ^ j * ρ ^ m)) := by ring
        _ = (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
              ((ascPochhammer ℝ n).eval α *
                ((ascPochhammer ℝ j).eval (α + n) * (ascPochhammer ℝ m).eval (α + n + j)) *
                ((m + j).descFactorial j : ℝ) / ((m + j) ! : ℝ) * (ρ ^ j * ρ ^ m)) := by
            rw [← hdesc_div]
            ring
    have hrpow : (1 - ρ) ^ (-(α + n + j)) = (1 - ρ) ^ (-(α + 2 * n)) * (1 - ρ) ^ (n - j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h1]
      congr 1
      have : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hjn
      linarith
    convert hshift using 1
    rw [hrpow]
    dsimp only [C]
    ring
  have hsum := hasSum_sum hinner
  rw [← Finset.mul_sum, pfaff_poly_identity n hα ρ, sum_choose_sq_eq_ordinaryHypergeometric n α ρ]
    at hsum
  have hrhs :
      (1 - ρ) ^ (-(α + 2 * n)) * (ascPochhammer ℝ n).eval α *
        ((ascPochhammer ℝ n).eval α * (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ)) =
      (1 - ρ) ^ (-(α + 2 * n)) * ((ascPochhammer ℝ n).eval α) ^ 2 *
        (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ) := by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hcv := ascPochhammer_eval_add_nat_eq_sum_descFactorial n k α
  symm
  calc
    ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
          ((ascPochhammer ℝ k).eval α * (ascPochhammer ℝ n).eval (α + k) *
            (k.descFactorial j : ℝ) / (k ! : ℝ) * ρ ^ k)
      = (ascPochhammer ℝ k).eval α / (k ! : ℝ) * (ascPochhammer ℝ n).eval (α + k) *
          (∑ j ∈ range (n + 1),
            (n.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval (α + j) *
              (k.descFactorial j : ℝ)) * ρ ^ k := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (ascPochhammer ℝ k).eval α / (k ! : ℝ) *
          ((ascPochhammer ℝ n).eval (α + k)) ^ 2 * ρ ^ k := by
        rw [← hcv]
        ring

/-! ### Joint product moments, covariance, and correlation -/

private theorem ae_pos_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ᵐ p : ℝ × ℝ ∂kibbleBivariateGammaMeasure α r ρ, 0 < p.1 ∧ 0 < p.2 := by
  rw [kibbleBivariateGammaMeasure_of_valid hα hr hρ0 hρ1, Measure.ae_sum_iff]
  intro k
  have hprod := TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
    (a := α + k) (r := r / (1 - ρ)) (b := α + k) (s := r / (1 - ρ))
  rw [ae_iff, smul_apply, smul_eq_mul]
  have hzero : ((gammaMeasure (α + k) (r / (1 - ρ))).prod
      (gammaMeasure (α + k) (r / (1 - ρ)))) {p : ℝ × ℝ | ¬ (0 < p.1 ∧ 0 < p.2)} = 0 := by
    simpa only [ae_iff, Set.mem_prod, Set.mem_Ioi] using hprod
  rw [hzero, mul_zero]

private theorem lintegral_pow_mul_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 * p.2) ^ n) ∂kibbleBivariateGammaMeasure α r ρ =
      ENNReal.ofReal
        ((Real.Gamma (α + n) / Real.Gamma α) ^ 2 * r ^ (-2 * (n : ℝ)) *
          (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ)) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hr' : 0 < r / (1 - ρ) := div_pos hr h1
  rw [kibbleBivariateGammaMeasure_of_valid hα hr hρ0 hρ1, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 * p.2) ^ n)
        ∂(TauCeti.Probability.negativeBinomialWeight α (1 - ρ) k •
          (gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ)))) =
      ENNReal.ofReal
        (((1 - ρ) ^ (α + 2 * n) / r ^ (2 * n)) *
          ((ascPochhammer ℝ k).eval α / (k ! : ℝ) *
            ((ascPochhammer ℝ n).eval (α + k)) ^ 2 * ρ ^ k)) := by
    intro k
    have hαk : 0 < α + k := by positivity
    rw [lintegral_smul_measure, smul_eq_mul, negativeBinomialWeight_eq_ofReal hα hρ0 hρ1 k]
    have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ n)
        ((gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ)))) := by
      have hmul := (TauCeti.Probability.integrable_pow_gammaMeasure hαk hr' n).mul_prod
        (TauCeti.Probability.integrable_pow_gammaMeasure hαk hr' n)
      simpa only [mul_pow] using hmul
    have hnn : 0 ≤ᵐ[(gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ)))]
        (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ n) := by
      filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
        (a := α + k) (r := r / (1 - ρ)) (b := α + k) (s := r / (1 - ρ))] with p hp
      exact pow_nonneg (mul_nonneg hp.1.le hp.2.le) n
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← ENNReal.ofReal_mul (negativeBinomialWeightReal_nonneg hα hρ0 hρ1 k)]
    congr 1
    have hint_val :
        ∫ p : ℝ × ℝ, (p.1 * p.2) ^ n
          ∂(gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ))) =
        ((ascPochhammer ℝ n).eval (α + k)) ^ 2 * ((1 - ρ) ^ (2 * n) / r ^ (2 * n)) := by
      have hprod :
          ∫ p : ℝ × ℝ, (p.1 * p.2) ^ n
            ∂(gammaMeasure (α + k) (r / (1 - ρ))).prod (gammaMeasure (α + k) (r / (1 - ρ))) =
          (∫ x : ℝ, x ^ n ∂gammaMeasure (α + k) (r / (1 - ρ))) *
            (∫ y : ℝ, y ^ n ∂gammaMeasure (α + k) (r / (1 - ρ))) := by
        simpa only [mul_pow] using integral_prod_mul
          (μ := gammaMeasure (α + k) (r / (1 - ρ))) (ν := gammaMeasure (α + k) (r / (1 - ρ)))
          (fun x : ℝ ↦ x ^ n) (fun y : ℝ ↦ y ^ n)
      rw [hprod, TauCeti.Probability.integral_pow_gammaMeasure hαk hr' n,
        Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hαk n, div_pow]
      have hGne : Real.Gamma (α + k) ≠ 0 := (Real.Gamma_pos_of_pos hαk).ne'
      have h1ne : (1 - ρ) ^ n ≠ 0 := pow_ne_zero n h1.ne'
      have hrne : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
      rw [mul_comm 2 n, pow_mul, pow_mul]
      field_simp
    rw [hint_val, TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne' k,
      sub_sub_cancel, Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα k]
    have hcomm : Real.Gamma ((k : ℝ) + α) = Real.Gamma (α + k) := by rw [add_comm]
    have hrpow : (1 - ρ) ^ (α + 2 * (n : ℝ)) = (1 - ρ) ^ α * (1 - ρ) ^ (2 * n) := by
      rw [Real.rpow_add h1, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hcomm, hrpow]
    change Real.Gamma (α + ↑k) / (↑k ! * Real.Gamma α) * (1 - ρ) ^ α * ρ ^ k *
      (((ascPochhammer ℝ n).eval (α + ↑k)) ^ 2 * ((1 - ρ) ^ (2 * n) / r ^ (2 * n))) = _
    ring
  simp_rw [hterm]
  have hhasSum := (hasSum_kibble_moment_series hα hρ0 hρ1 n).mul_left
    ((1 - ρ) ^ (α + 2 * n) / r ^ (2 * n))
  have hnonneg : ∀ k : ℕ,
      0 ≤ ((1 - ρ) ^ (α + 2 * n) / r ^ (2 * n)) *
        ((ascPochhammer ℝ k).eval α / (k ! : ℝ) *
          ((ascPochhammer ℝ n).eval (α + k)) ^ 2 * ρ ^ k) := by
    intro k
    have hpoch_k : 0 ≤ (ascPochhammer ℝ k).eval α := by
      rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα k]
      exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hα).le
    have hpow1 : 0 ≤ (1 - ρ) ^ (α + 2 * (n : ℝ)) := Real.rpow_nonneg h1.le _
    exact mul_nonneg (div_nonneg hpow1 (pow_nonneg hr.le _))
      (mul_nonneg (mul_nonneg (div_nonneg hpoch_k (Nat.cast_nonneg _)) (sq_nonneg _))
        (pow_nonneg hρ0 k))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhasSum.summable, hhasSum.tsum_eq]
  congr 1
  have hrpow1 : (1 - ρ) ^ (α + 2 * (n : ℝ)) * (1 - ρ) ^ (-(α + 2 * (n : ℝ))) = 1 := by
    rw [← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero]
  have hrpow2 : r ^ (-2 * (n : ℝ)) = (r ^ (2 * n))⁻¹ := by
    rw [show (-2 * (n : ℝ)) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα n, hrpow2]
  calc
    (1 - ρ) ^ (α + 2 * (n : ℝ)) / r ^ (2 * n) *
        ((1 - ρ) ^ (-(α + 2 * (n : ℝ))) * (Real.Gamma (α + n) / Real.Gamma α) ^ 2 *
          (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ))
      = ((1 - ρ) ^ (α + 2 * (n : ℝ)) * (1 - ρ) ^ (-(α + 2 * (n : ℝ)))) *
          ((Real.Gamma (α + n) / Real.Gamma α) ^ 2 * (r ^ (2 * n))⁻¹ *
            (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ)) := by ring
    _ = (Real.Gamma (α + n) / Real.Gamma α) ^ 2 * (r ^ (2 * n))⁻¹ *
          (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ) := by rw [hrpow1, one_mul]

/-- All nonnegative integer powers `(p.1 * p.2) ^ n` are integrable with respect to Kibble's
bivariate Gamma distribution. -/
theorem integrable_pow_mul_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ n) (kibbleBivariateGammaMeasure α r ρ) := by
  refine ⟨((continuous_fst.mul continuous_snd).pow n).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ p : ℝ × ℝ, ‖(p.1 * p.2) ^ n‖ₑ ∂kibbleBivariateGammaMeasure α r ρ =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 * p.2) ^ n) ∂kibbleBivariateGammaMeasure α r ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_kibbleBivariateGammaMeasure hα hr hρ0 hρ1] with p hp
    have hnn : 0 ≤ (p.1 * p.2) ^ n := pow_nonneg (mul_nonneg hp.1.le hp.2.le) n
    rw [Real.eNorm_eq_ofReal hnn]
  rw [hcongr, lintegral_pow_mul_kibbleBivariateGammaMeasure hα hr hρ0 hρ1 n]
  exact ENNReal.ofReal_lt_top

/-- Exact `n`-th joint product moment of Kibble's bivariate Gamma distribution, expressed in terms
of the terminating Gauss hypergeometric series `₂F₁ (-n) (-n) α ρ`. -/
theorem integral_pow_mul_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∫ p : ℝ × ℝ, (p.1 * p.2) ^ n ∂kibbleBivariateGammaMeasure α r ρ =
      (Real.Gamma (α + n) / Real.Gamma α) ^ 2 * r ^ (-2 * (n : ℝ)) *
        (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ) := by
  have hnn : 0 ≤ᵐ[kibbleBivariateGammaMeasure α r ρ] (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ n) := by
    filter_upwards [ae_pos_kibbleBivariateGammaMeasure hα hr hρ0 hρ1] with p hp
    exact pow_nonneg (mul_nonneg hp.1.le hp.2.le) n
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((continuous_fst.mul continuous_snd).pow n).aestronglyMeasurable,
    lintegral_pow_mul_kibbleBivariateGammaMeasure hα hr hρ0 hρ1 n,
    ENNReal.toReal_ofReal]
  have hF_nonneg : 0 ≤ (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α ρ : ℝ) := by
    rw [← sum_choose_sq_eq_ordinaryHypergeometric n α ρ]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpoch : 0 ≤ (ascPochhammer ℝ i).eval α := by
      rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα i]
      exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hα).le
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hpoch)
      (pow_nonneg hρ0 i)
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _)) hF_nonneg

/-- Mixed first moment `𝔼[X Y] = α (α + ρ) / r ^ 2` of Kibble's bivariate Gamma distribution. -/
theorem integral_fst_mul_snd_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂kibbleBivariateGammaMeasure α r ρ = α * (α + ρ) / r ^ 2 := by
  have h := integral_pow_mul_kibbleBivariateGammaMeasure hα hr hρ0 hρ1 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h]
  have hG : Real.Gamma (α + 1) / Real.Gamma α = α := by
    rw [Real.Gamma_add_one hα.ne', mul_div_cancel_right₀ α (Real.Gamma_pos_of_pos hα).ne']
  have hF : (₂F₁ (-(1 : ℝ)) (-(1 : ℝ)) α ρ : ℝ) = 1 + ρ / α := by
    have h1 := sum_choose_sq_eq_ordinaryHypergeometric 1 α ρ
    simp only [Nat.cast_one] at h1
    rw [← h1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ascPochhammer_one]
    ring
  have hrpow : r ^ (-2 * (1 : ℝ)) = (r ^ 2)⁻¹ := by
    rw [mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast]
  rw [hG, hF, hrpow]
  have hαne : α ≠ 0 := hα.ne'
  have hrne : r ≠ 0 := hr.ne'
  field_simp

/-- Variance of the first coordinate of Kibble's bivariate Gamma distribution is `α / r ^ 2`. -/
theorem variance_fst_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    variance Prod.fst (kibbleBivariateGammaMeasure α r ρ) = α / r ^ 2 := by
  rw [← variance_id_map measurable_fst.aemeasurable,
    map_fst_kibbleBivariateGammaMeasure hα hr hρ0 hρ1,
    TauCeti.Probability.variance_id_gammaMeasure hα hr]

/-- Variance of the second coordinate of Kibble's bivariate Gamma distribution is `α / r ^ 2`. -/
theorem variance_snd_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    variance Prod.snd (kibbleBivariateGammaMeasure α r ρ) = α / r ^ 2 := by
  rw [← variance_id_map measurable_snd.aemeasurable,
    map_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1,
    TauCeti.Probability.variance_id_gammaMeasure hα hr]

/-- Covariance of the coordinates under Kibble's bivariate Gamma distribution is `α * ρ / r ^ 2`. -/
theorem covariance_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ p : ℝ × ℝ, (p.1 - α / r) * (p.2 - α / r) ∂kibbleBivariateGammaMeasure α r ρ =
      α * ρ / r ^ 2 := by
  set μ := kibbleBivariateGammaMeasure α r ρ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_kibbleBivariateGammaMeasure hα hr hρ0 hρ1
  have hint_id : Integrable (fun x : ℝ ↦ x) (gammaMeasure α r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hα hr 1
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1) μ := by
    have hmap := map_fst_kibbleBivariateGammaMeasure hα hr hρ0 hρ1
    rw [← hmap] at hint_id
    exact (integrable_map_measure hint_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
      hint_id
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2) μ := by
    have hmap := map_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1
    rw [← hmap] at hint_id
    exact (integrable_map_measure hint_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
      hint_id
  have hint12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) μ := by
    simpa only [pow_one] using integrable_pow_mul_kibbleBivariateGammaMeasure hα hr hρ0 hρ1 1
  have hm1 : ∫ p : ℝ × ℝ, p.1 ∂μ = α / r := by
    have := integral_map measurable_fst.aemeasurable (aestronglyMeasurable_id (μ := μ.map Prod.fst))
    rw [show μ.map Prod.fst = gammaMeasure α r from
      map_fst_kibbleBivariateGammaMeasure hα hr hρ0 hρ1] at this
    simpa only [id_eq, TauCeti.Probability.integral_id_gammaMeasure hα hr] using this.symm
  have hm2 : ∫ p : ℝ × ℝ, p.2 ∂μ = α / r := by
    have := integral_map measurable_snd.aemeasurable (aestronglyMeasurable_id (μ := μ.map Prod.snd))
    rw [show μ.map Prod.snd = gammaMeasure α r from
      map_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1] at this
    simpa only [id_eq, TauCeti.Probability.integral_id_gammaMeasure hα hr] using this.symm
  have hexpand : (fun p : ℝ × ℝ ↦ (p.1 - α / r) * (p.2 - α / r)) =
      fun p : ℝ × ℝ ↦ p.1 * p.2 - (α / r) * p.1 - (α / r) * p.2 + (α / r) ^ 2 := by
    ext p
    ring
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2 - (α / r) * p.1) μ :=
    hint12.sub (hint1.const_mul (α / r))
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2 - (α / r) * p.1 - (α / r) * p.2) μ :=
    hint_a.sub (hint2.const_mul (α / r))
  rw [hexpand, integral_add hint_b (integrable_const _),
    integral_sub hint_a (hint2.const_mul (α / r)),
    integral_sub hint12 (hint1.const_mul (α / r)),
    integral_const_mul, integral_const_mul, integral_const,
    show ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ = α * (α + ρ) / r ^ 2 from
      integral_fst_mul_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1, hm1, hm2]
  simp only [probReal_univ, one_smul]
  ring

/-- The Pearson correlation coefficient of Kibble's bivariate Gamma distribution equals `ρ`. -/
theorem correlation_kibbleBivariateGammaMeasure {α r ρ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∫ p : ℝ × ℝ, (p.1 - α / r) * (p.2 - α / r) ∂kibbleBivariateGammaMeasure α r ρ) /
      Real.sqrt (variance Prod.fst (kibbleBivariateGammaMeasure α r ρ) *
        variance Prod.snd (kibbleBivariateGammaMeasure α r ρ)) = ρ := by
  rw [covariance_kibbleBivariateGammaMeasure hα hr hρ0 hρ1,
    variance_fst_kibbleBivariateGammaMeasure hα hr hρ0 hρ1,
    variance_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1,
    Real.sqrt_mul_self (div_nonneg hα.le (sq_nonneg r))]
  have hαne : α ≠ 0 := hα.ne'
  have hrne : r ≠ 0 := hr.ne'
  field_simp

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `(α, r, ρ) = (2, 2, 1/2)`: the measure is a probability measure with
mixed first moment `5/4` and covariance `1/4`. -/
theorem kibbleBivariateGammaMeasure_witness :
    IsProbabilityMeasure (kibbleBivariateGammaMeasure 2 2 (1 / 2)) ∧
      (∫ p : ℝ × ℝ, p.1 * p.2 ∂kibbleBivariateGammaMeasure 2 2 (1 / 2) = 5 / 4) ∧
      (∫ p : ℝ × ℝ, (p.1 - 1) * (p.2 - 1) ∂kibbleBivariateGammaMeasure 2 2 (1 / 2) = 1 / 4) := by
  have hα : (0 : ℝ) < 2 := by norm_num
  have hr : (0 : ℝ) < 2 := by norm_num
  have hρ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨isProbabilityMeasure_kibbleBivariateGammaMeasure hα hr hρ0 hρ1, ?_, ?_⟩
  · rw [integral_fst_mul_snd_kibbleBivariateGammaMeasure hα hr hρ0 hρ1]
    norm_num
  · have hcov := covariance_kibbleBivariateGammaMeasure hα hr hρ0 hρ1
    norm_num at hcov
    exact hcov

/-- Sharpness witness: positive correlation `ρ = 1/2` produces a measure strictly distinct from
the independent product at `ρ = 0`. -/
theorem kibbleBivariateGammaMeasure_ne_zero_corr_witness :
    kibbleBivariateGammaMeasure 2 2 (1 / 2) ≠ kibbleBivariateGammaMeasure 2 2 0 := by
  intro heq
  have h1 := integral_fst_mul_snd_kibbleBivariateGammaMeasure
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h0 := integral_fst_mul_snd_kibbleBivariateGammaMeasure
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    le_rfl zero_lt_one
  rw [heq] at h1
  linarith

end

end ProbabilityTheory
