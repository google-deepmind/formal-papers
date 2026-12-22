/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import TauCeti.Probability.Distributions.HalfStudentT.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Distributions.Scheffe
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.BetaPrime.Moments
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma Scale Mixtures, Half-Cauchy Shrinkage, and Generalized Inverse Gaussian Conjugacy

This module develops continuous scale-mixture and conjugate posterior identities linking Gamma,
beta-prime, half-Cauchy (`TauCeti.Probability.halfStudentTMeasure 1`), symmetric-threshold
truncated normal (`TauCeti.Probability.truncatedNormalPDFReal`), and generalized inverse Gaussian
(`ProbabilityTheory.gigMeasure`) distributions on `ℝ`, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.gammaRateMixtureMeasure`: hierarchical Gamma–Gamma rate mixture law
  `ν ~ Gamma(b, 1)`, `τ | ν ~ Gamma(a, ν)`.
* `PaperLib.ProbabilityTheory.truncatedNormalGammaNormConst`: marginal normalizing constant for
  single-observation symmetric-threshold truncated-normal–Gamma GIG conjugacy.
* `PaperLib.ProbabilityTheory.truncatedNormalProdGammaKernel` and
  `PaperLib.ProbabilityTheory.truncatedNormalProdGammaNormConst`: multi-factor product
  truncated-normal–Gamma global-shrinkage kernel and normalizing constant.

## Main results

* **Gamma–Gamma rate mixture & beta-prime conjugacy**:
  `PaperLib.ProbabilityTheory.gammaRateMixtureMeasure_of_pos`,
  `PaperLib.ProbabilityTheory.gammaRateMixtureMeasure_of_not_pos`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_mul_gammaPDFReal_rate`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_mul_gammaPDFReal_rate_of_ne_zero`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_mul_gammaPDFReal_rate_ae`,
  `PaperLib.ProbabilityTheory.integrable_gammaPDFReal_mul_gammaPDFReal_rate`,
  `PaperLib.ProbabilityTheory.integral_gammaPDFReal_mul_gammaPDFReal_rate`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_mul_gammaPDFReal_rate_div_integral`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_mul_gammaPDFReal_rate_div_integral_ae`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_half_mul_gammaPDFReal_one_div_integral`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_half_mul_gammaPDFReal_half_div_integral`,
  `PaperLib.ProbabilityTheory.gammaRateMixtureMeasure_eq_betaPrimeMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_gammaRateMixtureMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_gammaRateMixtureMeasure_iff`.
* **Half-Cauchy representation, origin spike, and tail heaviness**:
  `PaperLib.ProbabilityTheory.map_sqrt_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.map_mul_sqrt_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.hasLaw_sqrt_of_hasLaw_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.hasLaw_mul_sqrt_of_hasLaw_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.halfStudentTPDFReal_one_one`,
  `PaperLib.ProbabilityTheory.tendsto_gammaPDFReal_half_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.not_integrable_id_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.not_integrable_sqrt_gammaRateMixtureMeasure_half`,
  `PaperLib.ProbabilityTheory.not_integrable_id_halfStudentTMeasure_one_one`.
* **Symmetric-threshold truncated-normal–Gamma GIG conjugacy**:
  `PaperLib.ProbabilityTheory.measureReal_gaussianReal_Ici_self`,
  `PaperLib.ProbabilityTheory.truncatedNormalPDFReal_Ici_self`,
  `PaperLib.ProbabilityTheory.truncatedNormalGammaNormConst_pos`,
  `PaperLib.ProbabilityTheory.truncatedNormalPDFReal_mul_gammaPDFReal_eq`,
  `PaperLib.ProbabilityTheory.integrable_truncatedNormalPDFReal_mul_gammaPDFReal`,
  `PaperLib.ProbabilityTheory.integral_truncatedNormalPDFReal_mul_gammaPDFReal`,
  `PaperLib.ProbabilityTheory.integral_truncatedNormalPDFReal_mul_gammaPDFReal_pos`,
  `PaperLib.ProbabilityTheory.truncatedNormalPDFReal_mul_gammaPDFReal_div_integral`,
  `PaperLib.ProbabilityTheory.truncatedNormalProdGammaNormConst_pos`,
  `PaperLib.ProbabilityTheory.truncatedNormalProdGammaKernel_eq_mul_gigPDFReal`,
  `PaperLib.ProbabilityTheory.integrable_truncatedNormalProdGammaKernel`,
  `PaperLib.ProbabilityTheory.integral_truncatedNormalProdGammaKernel`,
  `PaperLib.ProbabilityTheory.integral_truncatedNormalProdGammaKernel_pos`,
  `PaperLib.ProbabilityTheory.truncatedNormalProdGammaKernel_div_integral`.
* **Small-`b` Gamma limit of GIG laws and boundary sharpness**:
  `PaperLib.ProbabilityTheory.tendsto_gigNormConst_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_gigPDFReal_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_gigPDFReal_nhdsGT_zero_of_ne_zero`,
  `PaperLib.ProbabilityTheory.ae_tendsto_gigPDFReal_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_integral_abs_gigPDFReal_sub_gammaPDFReal`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_gigMeasure_of_tendsto_zero`,
  `PaperLib.ProbabilityTheory.tendsto_gigNormConst_neg_one_half_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_gigPDFReal_neg_one_half_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.not_tendsto_gigPDFReal_neg_one_half_gammaPDFReal`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_one_half_one_ne_two_one_half`,
  `PaperLib.ProbabilityTheory.gammaMeasure_one_half_one_ne_two_one_half`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_gigMeasure_one_half_two_inv_succ`.

## References

* N. G. Polson and J. G. Scott, *On the Half-Cauchy Prior for a Global Scale Parameter*,
  Bayesian Anal. **7** (2012), no. 4, 887–902, doi:10.1214/12-BA730.
* C. M. Carvalho, N. G. Polson, and J. G. Scott, *The horseshoe estimator for sparse signals*,
  Biometrika **97** (2010), no. 2, 465–480, doi:10.1093/biomet/asq017.
* O. Barndorff-Nielsen and C. Halgreen, *Infinite divisibility of the hyperbolic and generalized
  inverse Gaussian distributions*, Z. Wahrscheinlichkeitstheor. Verw. Geb. **38** (1977),
  309–311, doi:10.1007/BF00533162.
* B. Jørgensen, *Statistical Properties of the Generalized Inverse Gaussian Distribution*, Lecture
  Notes in Statistics **9**, Springer, New York, 1982, doi:10.1007/978-1-4612-5698-4.
* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, New York,
  2004, doi:10.1007/978-1-4757-4145-2.
* Yuto Miyatake, Kaoru Irie, Takeru Matsuda, *Quantifying uncertainty in the numerical
  integration of evolution equations based on Bayesian isotonic regression*, arXiv:2411.08338
  (2024) (source licensed under CC BY 4.0).

## Tags

half-Cauchy prior, horseshoe prior, Gamma scale mixture, beta-prime distribution,
truncated normal, generalized inverse Gaussian, Scheffé's lemma, conjugate posterior
-/

public section

noncomputable section

open Filter MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gamma–Gamma rate mixture, beta-prime law, and conjugate posterior -/

private lemma gammaPDFReal_of_neg {a r x : ℝ} (hx : x < 0) : gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h := TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simpa using h.symm

private lemma tendsto_inv_sqrt_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (Real.sqrt (c * x))⁻¹) (𝓝[>] 0) atTop := by
  have hsqrt_0 : Tendsto (fun x : ℝ ↦ Real.sqrt (c * x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero, Real.sqrt_zero] using
      ((show Continuous fun x : ℝ ↦ Real.sqrt (c * x) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (c * x)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt_0
      (eventually_nhdsWithin_of_forall fun _ hx ↦ Real.sqrt_pos.mpr (mul_pos hc hx))
  exact tendsto_inv_nhdsGT_zero.comp hsqrt

private lemma tendsto_gigNumerator_nhdsGT_zero (q a x : ℝ) :
    Tendsto (fun b : ℝ ↦ x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2)) (𝓝[>] 0)
      (𝓝 (x ^ (q - 1) * Real.exp (-(a / 2 * x)))) := by
  have hcont : Continuous fun b : ℝ ↦ x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) := by
    fun_prop
  have h0 : -(a * x + 0 / x) / 2 = -(a / 2 * x) := by ring
  simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Hierarchical Gamma–Gamma rate mixture measure on `ℝ`: for `0 < a` and `0 < b`, the marginal
law of `τ | ν ~ gammaMeasure a ν` mixed over `ν ~ gammaMeasure b 1`, and `0` otherwise. -/
@[expose] def gammaRateMixtureMeasure (a b : ℝ) : Measure ℝ :=
  if 0 < a ∧ 0 < b then (gammaMeasure b 1).bind (fun ν ↦ gammaMeasure a ν) else 0

/-- At positive shapes `0 < a` and `0 < b`, `gammaRateMixtureMeasure a b` is the `Measure.bind`
rate mixture `(gammaMeasure b 1).bind (fun ν ↦ gammaMeasure a ν)`. -/
theorem gammaRateMixtureMeasure_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaRateMixtureMeasure a b = (gammaMeasure b 1).bind (fun ν ↦ gammaMeasure a ν) :=
  ite_eq_left ⟨ha, hb⟩

/-- Outside `0 < a ∧ 0 < b`, `gammaRateMixtureMeasure a b` is the zero measure. -/
@[simp]
theorem gammaRateMixtureMeasure_of_not_pos {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    gammaRateMixtureMeasure a b = 0 :=
  ite_eq_right h

/-- Pointwise Gamma–Gamma rate joint-density factorization on `(0, ∞)`: for `0 < a`, `0 < b`,
`0 < τ`, and `0 < ν`, the product `gammaPDFReal b 1 ν * gammaPDFReal a ν τ` factors into the
marginal beta-prime density at `τ` times the posterior `Gamma(a + b, 1 + τ)` density at `ν`. -/
theorem gammaPDFReal_mul_gammaPDFReal_rate {a b τ ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hν : 0 < ν) :
    gammaPDFReal b 1 ν * gammaPDFReal a ν τ =
      TauCeti.Probability.betaPrimePDFReal a b τ * gammaPDFReal (a + b) (1 + τ) ν := by
  -- Step 1: Combine powers of `ν` and exponential rate factors, and insert `(1 + τ) ^ (±(a + b))`.
  have h1τ : 0 < 1 + τ := by linarith
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hpow_ν : ν ^ (b - 1) * ν ^ a = ν ^ (a + b - 1) := by
    rw [← Real.rpow_add hν]; congr 1; ring
  have hexp : Real.exp (-(1 * ν)) * Real.exp (-(ν * τ)) = Real.exp (-((1 + τ) * ν)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_1τ : (1 + τ) ^ (-a - b) * (1 + τ) ^ (a + b) = 1 := by
    rw [← Real.rpow_add h1τ, show -a - b + (a + b) = 0 by ring, Real.rpow_zero]
  -- Step 2: Expand all densities on `(0, ∞)` and regroup as `Beta'(a, b)` times `Gamma`.
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hν.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hτ.le,
    TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hτ,
    TauCeti.Probability.gammaPDFReal_of_nonneg hν.le,
    Real.one_rpow, _root_.ProbabilityTheory.beta]
  calc
    1 / Real.Gamma b * ν ^ (b - 1) * Real.exp (-(1 * ν)) *
        (ν ^ a / Real.Gamma a * τ ^ (a - 1) * Real.exp (-(ν * τ)))
      = τ ^ (a - 1) / (Real.Gamma a * Real.Gamma b) *
          (ν ^ (b - 1) * ν ^ a) * (Real.exp (-(1 * ν)) * Real.exp (-(ν * τ))) := by ring
    _ = τ ^ (a - 1) / (Real.Gamma a * Real.Gamma b) *
          ν ^ (a + b - 1) * Real.exp (-((1 + τ) * ν)) := by rw [hpow_ν, hexp]
    _ = τ ^ (a - 1) / (Real.Gamma a * Real.Gamma b) *
          ((1 + τ) ^ (-a - b) * (1 + τ) ^ (a + b)) *
          ν ^ (a + b - 1) * Real.exp (-((1 + τ) * ν)) := by rw [hpow_1τ, mul_one]
    _ = τ ^ (a - 1) * (1 + τ) ^ (-a - b) /
          (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
          ((1 + τ) ^ (a + b) / Real.Gamma (a + b) * ν ^ (a + b - 1) *
            Real.exp (-((1 + τ) * ν))) := by
        field_simp [hGa, hGb, hGab]

/-- Pointwise Gamma–Gamma rate joint-density factorization for all `ν ≠ 0` (`ν < 0` gives `0 = 0`,
avoiding only Mathlib's `0 ^ 0 = 1` convention in `gammaPDFReal 1 (1 + τ) 0` when `a + b = 1`). -/
theorem gammaPDFReal_mul_gammaPDFReal_rate_of_ne_zero {a b τ ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hν : ν ≠ 0) :
    gammaPDFReal b 1 ν * gammaPDFReal a ν τ =
      TauCeti.Probability.betaPrimePDFReal a b τ * gammaPDFReal (a + b) (1 + τ) ν := by
  rcases lt_or_gt_of_ne hν with hneg | hpos
  · rw [gammaPDFReal_of_neg hneg, gammaPDFReal_of_neg hneg, zero_mul, mul_zero]
  · exact gammaPDFReal_mul_gammaPDFReal_rate ha hb hτ hpos

/-- Almost-everywhere Gamma–Gamma rate joint-density factorization on `ℝ`. -/
theorem gammaPDFReal_mul_gammaPDFReal_rate_ae {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    (fun ν ↦ gammaPDFReal b 1 ν * gammaPDFReal a ν τ) =ᵐ[volume]
      fun ν ↦ TauCeti.Probability.betaPrimePDFReal a b τ * gammaPDFReal (a + b) (1 + τ) ν := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with ν hν
  exact gammaPDFReal_mul_gammaPDFReal_rate_of_ne_zero ha hb hτ hν

/-- Lebesgue integrability of the joint rate density `ν ↦ gammaPDFReal b 1 ν * gammaPDFReal a ν τ`
for `0 < a`, `0 < b`, and `0 < τ`. -/
theorem integrable_gammaPDFReal_mul_gammaPDFReal_rate {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    Integrable (fun ν ↦ gammaPDFReal b 1 ν * gammaPDFReal a ν τ) := by
  refine Integrable.congr ?_ (gammaPDFReal_mul_gammaPDFReal_rate_ae ha hb hτ).symm
  exact (TauCeti.Probability.integrable_gammaPDFReal (add_pos ha hb) (by linarith)).const_mul _

/-- Marginal integral of the Gamma–Gamma rate joint density: integrating out the mixing rate `ν`
yields `TauCeti.Probability.betaPrimePDFReal a b τ`. -/
theorem integral_gammaPDFReal_mul_gammaPDFReal_rate {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    (∫ ν, gammaPDFReal b 1 ν * gammaPDFReal a ν τ) =
      TauCeti.Probability.betaPrimePDFReal a b τ := by
  rw [integral_congr_ae (gammaPDFReal_mul_gammaPDFReal_rate_ae ha hb hτ), integral_const_mul,
    integral_gammaPDFReal_eq_one (add_pos ha hb) (by linarith), mul_one]

/-- Normalized conjugate posterior density of `ν` given `τ > 0` in the Gamma–Gamma rate hierarchy:
for `0 < a`, `0 < b`, `0 < τ`, and `0 < ν`, the conditional density equals
`gammaPDFReal (a + b) (1 + τ) ν`. -/
theorem gammaPDFReal_mul_gammaPDFReal_rate_div_integral {a b τ ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hν : 0 < ν) :
    (gammaPDFReal b 1 ν * gammaPDFReal a ν τ) /
        (∫ u, gammaPDFReal b 1 u * gammaPDFReal a u τ) =
      gammaPDFReal (a + b) (1 + τ) ν := by
  have hbp_pos : 0 < TauCeti.Probability.betaPrimePDFReal a b τ := by
    rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hτ]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hτ _)
      (Real.rpow_pos_of_pos (by linarith) _)) (beta_pos ha hb)
  rw [gammaPDFReal_mul_gammaPDFReal_rate ha hb hτ hν,
    integral_gammaPDFReal_mul_gammaPDFReal_rate ha hb hτ, mul_div_cancel_left₀ _ hbp_pos.ne']

/-- Almost-everywhere form of the normalized conjugate posterior density in the Gamma–Gamma rate
hierarchy. -/
theorem gammaPDFReal_mul_gammaPDFReal_rate_div_integral_ae {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    (fun ν ↦ (gammaPDFReal b 1 ν * gammaPDFReal a ν τ) /
        (∫ u, gammaPDFReal b 1 u * gammaPDFReal a u τ)) =ᵐ[volume]
      gammaPDFReal (a + b) (1 + τ) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with ν hν
  rcases lt_or_gt_of_ne hν with hneg | hpos
  · rw [gammaPDFReal_of_neg hneg, gammaPDFReal_of_neg hneg, zero_mul, zero_div]
  · exact gammaPDFReal_mul_gammaPDFReal_rate_div_integral ha hb hτ hpos

/-- Conjugate posterior specialization at `(a, b) = (1, 1 / 2)`: mixing an exponential rate law
`Gamma(1, ν)` over `ν ~ Gamma(1 / 2, 1)` yields conditional density `Gamma(3 / 2, 1 + τ)`. -/
theorem gammaPDFReal_half_mul_gammaPDFReal_one_div_integral {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) :
    (gammaPDFReal (1 / 2) 1 ν * gammaPDFReal 1 ν τ) /
        (∫ u, gammaPDFReal (1 / 2) 1 u * gammaPDFReal 1 u τ) =
      gammaPDFReal (3 / 2) (1 + τ) ν := by
  simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    gammaPDFReal_mul_gammaPDFReal_rate_div_integral one_pos (by norm_num : (0 : ℝ) < 1 / 2) hτ hν

/-- Conjugate posterior specialization at `(a, b) = (1 / 2, 1 / 2)`: mixing `Gamma(1 / 2, ν)` over
`ν ~ Gamma(1 / 2, 1)` yields the exponential conditional density `Gamma(1, 1 + τ)`. -/
theorem gammaPDFReal_half_mul_gammaPDFReal_half_div_integral {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) :
    (gammaPDFReal (1 / 2) 1 ν * gammaPDFReal (1 / 2) ν τ) /
        (∫ u, gammaPDFReal (1 / 2) 1 u * gammaPDFReal (1 / 2) u τ) =
      gammaPDFReal 1 (1 + τ) ν := by
  simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using
    gammaPDFReal_mul_gammaPDFReal_rate_div_integral
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hτ hν

/-- **Beta-prime law of the Gamma–Gamma rate mixture**: for `0 < a` and `0 < b`,
`gammaRateMixtureMeasure a b` equals `TauCeti.Probability.betaPrimeMeasure a b`. -/
theorem gammaRateMixtureMeasure_eq_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaRateMixtureMeasure a b = TauCeti.Probability.betaPrimeMeasure a b := by
  -- Step 1: Identify `betaPrimeMeasure a b` as the quotient pushforward `(x, ν) ↦ x / ν` of
  -- `gammaMeasure a 1 ⊗ gammaMeasure b 1` and disintegrate via Tonelli's theorem.
  rw [gammaRateMixtureMeasure_of_pos ha hb,
    ← TauCeti.Probability.map_div_gammaMeasure ha hb one_pos]
  have hK : Measurable fun ν : ℝ ↦ gammaMeasure a ν := by
    change Measurable ((fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2) ∘ fun ν : ℝ ↦ (a, ν))
    exact TauCeti.Probability.measurable_gammaMeasure.comp (by fun_prop)
  have hdiv : Measurable fun z : ℝ × ℝ ↦ z.1 / z.2 := by fun_prop
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.map_apply hdiv hs,
    Measure.prod_apply_symm (hdiv hs)]
  -- Step 2: Match fiberwise `gammaMeasure b 1`-almost surely via positive Gamma scaling by `ν⁻¹`.
  refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure b 1] with ν (hν : 0 < ν)
  have hscale := TauCeti.Probability.gammaMeasure_map_const_mul (a := a) (r := 1) (inv_pos.mpr hν)
  rw [div_inv_eq_mul, one_mul] at hscale
  rw [← hscale, Measure.map_apply (measurable_const_mul ν⁻¹) hs]
  congr 1; ext x; simp only [mem_preimage, div_eq_inv_mul]

/-- For `0 < a` and `0 < b`, `gammaRateMixtureMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_gammaRateMixtureMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gammaRateMixtureMeasure a b) := by
  rw [gammaRateMixtureMeasure_eq_betaPrimeMeasure ha hb]
  exact TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb

/-- `gammaRateMixtureMeasure a b` is a probability measure if and only if `0 < a ∧ 0 < b`. -/
theorem isProbabilityMeasure_gammaRateMixtureMeasure_iff {a b : ℝ} :
    IsProbabilityMeasure (gammaRateMixtureMeasure a b) ↔ 0 < a ∧ 0 < b := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [gammaRateMixtureMeasure_eq_betaPrimeMeasure h.1 h.2,
      TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure_iff]
  · refine ⟨fun hprob ↦ False.elim ?_, fun h' ↦ False.elim (h h')⟩
    rw [gammaRateMixtureMeasure_of_not_pos h] at hprob
    exact not_isProbabilityMeasure_zero hprob

/-! ### 2. Carvalho–Polson–Scott half-Cauchy representation, origin spike, and polynomial tail -/

/-- **Carvalho–Polson–Scott half-Cauchy representation**: pushing
`gammaRateMixtureMeasure (1 / 2) (1 / 2)` forward along `Real.sqrt` yields the standard half-Cauchy
law `TauCeti.Probability.halfStudentTMeasure 1 1`. -/
theorem map_sqrt_gammaRateMixtureMeasure_half :
    (gammaRateMixtureMeasure (1 / 2) (1 / 2)).map Real.sqrt =
      TauCeti.Probability.halfStudentTMeasure 1 1 := by
  rw [gammaRateMixtureMeasure_eq_betaPrimeMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.halfStudentTMeasure_eq_map_betaPrimeMeasure one_pos one_pos]
  simp only [one_div, one_mul]

/-- Scaled Carvalho–Polson–Scott half-Cauchy representation: for `0 < s`, pushing
`gammaRateMixtureMeasure (1 / 2) (1 / 2)` forward along `x ↦ s * √x` yields
`TauCeti.Probability.halfStudentTMeasure 1 s`. -/
theorem map_mul_sqrt_gammaRateMixtureMeasure_half {s : ℝ} (hs : 0 < s) :
    (gammaRateMixtureMeasure (1 / 2) (1 / 2)).map (fun x ↦ s * Real.sqrt x) =
      TauCeti.Probability.halfStudentTMeasure 1 s := by
  conv_rhs => rw [← mul_one s]
  rw [← TauCeti.Probability.halfStudentTMeasure_map_const_mul (ν := 1) (s := 1) hs,
    ← map_sqrt_gammaRateMixtureMeasure_half, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Random-variable form of the Carvalho–Polson–Scott half-Cauchy representation: if `X` has law
`gammaRateMixtureMeasure (1 / 2) (1 / 2)`, then `√X` has the standard half-Cauchy law
`TauCeti.Probability.halfStudentTMeasure 1 1`. -/
theorem hasLaw_sqrt_of_hasLaw_gammaRateMixtureMeasure_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gammaRateMixtureMeasure (1 / 2) (1 / 2)) P) :
    HasLaw (fun ω ↦ Real.sqrt (X ω)) (TauCeti.Probability.halfStudentTMeasure 1 1) P :=
  (HasLaw.mk Real.continuous_sqrt.measurable.aemeasurable
    map_sqrt_gammaRateMixtureMeasure_half).comp hX

/-- Scaled random-variable form of the Carvalho–Polson–Scott half-Cauchy representation. -/
theorem hasLaw_mul_sqrt_of_hasLaw_gammaRateMixtureMeasure_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hX : HasLaw X (gammaRateMixtureMeasure (1 / 2) (1 / 2)) P) :
    HasLaw (fun ω ↦ s * Real.sqrt (X ω)) (TauCeti.Probability.halfStudentTMeasure 1 s) P := by
  simpa only [mul_one] using TauCeti.Probability.hasLaw_mul_halfStudentTMeasure hs
    (hasLaw_sqrt_of_hasLaw_gammaRateMixtureMeasure_half hX)

/-- Closed-form standard half-Cauchy density on `(0, ∞)`:
`halfStudentTPDFReal 1 1 x = 2 / (π * (1 + x ^ 2))` for `0 < x`. -/
theorem halfStudentTPDFReal_one_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.halfStudentTPDFReal 1 1 x = 2 / (Real.pi * (1 + x ^ 2)) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  rw [TauCeti.Probability.halfStudentTPDFReal_of_pos one_pos hx, div_one, div_one,
    TauCeti.Probability.studentTPDFReal_of_pos one_pos x,
    show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, one_mul, div_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le, Real.rpow_neg_one]
  field_simp [Real.pi_pos.ne', h1x2.ne']

/-- **Origin shrinkage spike**: for every positive rate `0 < ν`, the conditional variance prior
density `gammaPDFReal (1 / 2) ν` diverges to `+∞` as `x → 0⁺`. -/
theorem tendsto_gammaPDFReal_half_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (gammaPDFReal (1 / 2) ν) (𝓝[>] 0) Filter.atTop := by
  have hc_pos : 0 < ν ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * Real.exp (-(ν * 0)) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hν _) (Real.Gamma_pos_of_pos (by norm_num)))
      (Real.exp_pos _)
  have hcont : Continuous fun x : ℝ ↦
      ν ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * Real.exp (-(ν * x)) := by fun_prop
  have hf : Tendsto (fun x : ℝ ↦ ν ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * Real.exp (-(ν * x)))
      (𝓝[>] 0) (𝓝 (ν ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * Real.exp (-(ν * 0)))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [one_mul] using tendsto_inv_sqrt_mul_nhdsGT_zero one_pos
  refine (Filter.Tendsto.pos_mul_atTop hc_pos hf hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow x]
  ring

/-- **Heavy polynomial tail (variance scale)**: the identity function is not integrable under
`gammaRateMixtureMeasure (1 / 2) (1 / 2)`. -/
theorem not_integrable_id_gammaRateMixtureMeasure_half :
    ¬ Integrable id (gammaRateMixtureMeasure (1 / 2) (1 / 2)) := by
  rw [gammaRateMixtureMeasure_eq_betaPrimeMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integrable_id_betaPrimeMeasure_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Heavy polynomial tail (scale parameter)**: `Real.sqrt` is not integrable under
`gammaRateMixtureMeasure (1 / 2) (1 / 2)`. -/
theorem not_integrable_sqrt_gammaRateMixtureMeasure_half :
    ¬ Integrable Real.sqrt (gammaRateMixtureMeasure (1 / 2) (1 / 2)) := by
  have heq : Real.sqrt = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  rw [heq, gammaRateMixtureMeasure_eq_betaPrimeMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integrable_rpow_betaPrimeMeasure_iff (by norm_num) (by norm_num)]
  norm_num

/-- The standard half-Cauchy law `halfStudentTMeasure 1 1` does not have a finite first moment. -/
theorem not_integrable_id_halfStudentTMeasure_one_one :
    ¬ Integrable id (TauCeti.Probability.halfStudentTMeasure 1 1) := by
  rw [← map_sqrt_gammaRateMixtureMeasure_half,
    integrable_map_measure aestronglyMeasurable_id Real.continuous_sqrt.measurable.aemeasurable]
  exact not_integrable_sqrt_gammaRateMixtureMeasure_half

/-! ### 3. Symmetric-threshold truncated-normal–Gamma GIG conjugacy -/

/-- For nonzero variance `v ≠ 0`, the upper half-line `[μ, ∞)` has Gaussian mass `1 / 2` under
`gaussianReal μ v`. -/
theorem measureReal_gaussianReal_Ici_self (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Set.Ici μ) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self μ hv]
  norm_num

/-- At nonzero variance `v ≠ 0`, the density of `gaussianReal μ v` truncated to `[μ, ∞)` is twice
the Gaussian density on `[μ, ∞)` and zero below `μ`. -/
theorem truncatedNormalPDFReal_Ici_self (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    TauCeti.Probability.truncatedNormalPDFReal μ v (Set.Ici μ) x =
      if μ ≤ x then 2 * gaussianPDFReal μ v x else 0 := by
  by_cases hx : μ ≤ x
  · have hmem : x ∈ Set.Ici μ := hx
    rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hmem,
      measureReal_gaussianReal_Ici_self μ hv, ite_eq_left hx]
    ring
  · have hnot : x ∉ Set.Ici μ := hx
    rw [TauCeti.Probability.truncatedNormalPDFReal_of_notMem hnot, ite_eq_right hx]

private lemma truncatedNormalPDFReal_Ici_self_toNNReal_mul {μ x c τ : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hx : μ ≤ x) :
    TauCeti.Probability.truncatedNormalPDFReal μ (c * τ).toNNReal (Set.Ici μ) x =
      (2 / Real.sqrt (2 * Real.pi * c)) * τ ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(((x - μ) ^ 2 / c) / τ) / 2) := by
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have hv : (c * τ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hcτ).ne'
  have hsqrt : (Real.sqrt (2 * Real.pi * c * τ))⁻¹ =
      (Real.sqrt (2 * Real.pi * c))⁻¹ * τ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * c), mul_inv,
      Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  rw [truncatedNormalPDFReal_Ici_self μ hv x, ite_eq_left hx, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ hcτ.le, ← mul_assoc (2 * Real.pi) c τ, hsqrt,
    show -(x - μ) ^ 2 / (2 * (c * τ)) = -(((x - μ) ^ 2 / c) / τ) / 2 by
      field_simp [hc.ne', hτ.ne']]
  ring

/-- Marginal normalizing constant for single-observation symmetric-threshold truncated-normal–Gamma
conjugacy to a GIG distribution. -/
@[expose] def truncatedNormalGammaNormConst (a ν c μ x : ℝ) : ℝ :=
  (2 / Real.sqrt (2 * Real.pi * c)) * (ν ^ a / Real.Gamma a) *
    gigNormConst (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c)

/-- Strict positivity of `truncatedNormalGammaNormConst a ν c μ x` for `0 < a`, `0 < ν`, `0 < c`,
and `μ < x`. -/
theorem truncatedNormalGammaNormConst_pos {a ν c μ x : ℝ}
    (ha : 0 < a) (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) :
    0 < truncatedNormalGammaNormConst a ν c μ x := by
  dsimp only [truncatedNormalGammaNormConst]
  have hb : 0 < (x - μ) ^ 2 / c := div_pos (sq_pos_of_pos (sub_pos.mpr hx)) hc
  exact mul_pos
    (mul_pos (div_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
      (div_pos (Real.rpow_pos_of_pos hν a) (Real.Gamma_pos_of_pos ha)))
    (gigNormConst_pos (a - 1 / 2) (by linarith) hb)

/-- **Single-observation truncated-normal–Gamma GIG conjugacy (unnormalized factorization)**:
for `0 < ν`, `0 < c`, `μ < x`, and all `a, τ : ℝ`, the joint factor
`truncatedNormalPDFReal μ (c * τ).toNNReal (Set.Ici μ) x * gammaPDFReal a ν τ` equals
`truncatedNormalGammaNormConst a ν c μ x * gigPDFReal (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) τ`. -/
theorem truncatedNormalPDFReal_mul_gammaPDFReal_eq {a ν c μ x : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) (τ : ℝ) :
    TauCeti.Probability.truncatedNormalPDFReal μ (c * τ).toNNReal (Set.Ici μ) x *
        gammaPDFReal a ν τ =
      truncatedNormalGammaNormConst a ν c μ x *
        gigPDFReal (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) τ := by
  -- Step 1: On `τ ≤ 0`, both the zero-variance truncated normal density and `gigPDFReal` vanish.
  rcases le_or_gt τ 0 with hτ | hτ
  · have hv0 : (c * τ).toNNReal = 0 :=
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hτ)
    rw [hv0, TauCeti.Probability.truncatedNormalPDFReal_zero_var, Pi.zero_apply, zero_mul,
      gigPDFReal_of_nonpos _ _ _ hτ, mul_zero]
  -- Step 2: On `τ > 0`, combine `τ ^ (-1/2)` and `τ ^ (a - 1)` with the exponential factors to
  -- isolate `gigNormConst (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c)`.
  · have hA : 0 < 2 * ν := by linarith
    have hB : 0 < (x - μ) ^ 2 / c := div_pos (sq_pos_of_pos (sub_pos.mpr hx)) hc
    have hZ : gigNormConst (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) ≠ 0 :=
      (gigNormConst_pos (a - 1 / 2) hA hB).ne'
    have hpow : τ ^ (-(1 / 2 : ℝ)) * τ ^ (a - 1) = τ ^ (a - 1 / 2 - 1) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    have hexp : Real.exp (-(((x - μ) ^ 2 / c) / τ) / 2) * Real.exp (-(ν * τ)) =
        Real.exp (-(2 * ν * τ + ((x - μ) ^ 2 / c) / τ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [truncatedNormalPDFReal_Ici_self_toNNReal_mul hc hτ hx.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hτ.le,
      gigPDFReal_of_pos (a - 1 / 2) hA hB hτ]
    dsimp only [truncatedNormalGammaNormConst]
    calc
      2 / Real.sqrt (2 * Real.pi * c) * τ ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(((x - μ) ^ 2 / c) / τ) / 2) *
          (ν ^ a / Real.Gamma a * τ ^ (a - 1) * Real.exp (-(ν * τ)))
        = 2 / Real.sqrt (2 * Real.pi * c) * (ν ^ a / Real.Gamma a) *
            (τ ^ (-(1 / 2 : ℝ)) * τ ^ (a - 1)) *
            (Real.exp (-(((x - μ) ^ 2 / c) / τ) / 2) * Real.exp (-(ν * τ))) := by ring
      _ = 2 / Real.sqrt (2 * Real.pi * c) * (ν ^ a / Real.Gamma a) *
            (τ ^ (a - 1 / 2 - 1) * Real.exp (-(2 * ν * τ + ((x - μ) ^ 2 / c) / τ) / 2)) := by
          rw [hpow, hexp]; ring
      _ = 2 / Real.sqrt (2 * Real.pi * c) * (ν ^ a / Real.Gamma a) *
            gigNormConst (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) *
            (τ ^ (a - 1 / 2 - 1) * Real.exp (-(2 * ν * τ + ((x - μ) ^ 2 / c) / τ) / 2) /
              gigNormConst (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c)) := by
          rw [mul_assoc (_ * _), mul_div_cancel₀ _ hZ]

/-- Lebesgue integrability of the single-observation truncated-normal–Gamma joint kernel in `τ`. -/
theorem integrable_truncatedNormalPDFReal_mul_gammaPDFReal {a ν c μ x : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) :
    Integrable (fun τ ↦ TauCeti.Probability.truncatedNormalPDFReal μ (c * τ).toNNReal
      (Set.Ici μ) x * gammaPDFReal a ν τ) := by
  simp_rw [truncatedNormalPDFReal_mul_gammaPDFReal_eq hν hc hx]
  exact (integrable_gigPDFReal (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c)).const_mul _

/-- Exact marginal integral of the single-observation truncated-normal–Gamma joint kernel. -/
theorem integral_truncatedNormalPDFReal_mul_gammaPDFReal {a ν c μ x : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) :
    (∫ u, TauCeti.Probability.truncatedNormalPDFReal μ (c * u).toNNReal (Set.Ici μ) x *
      gammaPDFReal a ν u) = truncatedNormalGammaNormConst a ν c μ x := by
  have hA : 0 < 2 * ν := by linarith
  have hB : 0 < (x - μ) ^ 2 / c := div_pos (sq_pos_of_pos (sub_pos.mpr hx)) hc
  simp_rw [truncatedNormalPDFReal_mul_gammaPDFReal_eq hν hc hx]
  rw [integral_const_mul, integral_gigPDFReal_eq_one (a - 1 / 2) hA hB, mul_one]

/-- Strict positivity of the marginal integral of the single-observation truncated-normal–Gamma
joint kernel. -/
theorem integral_truncatedNormalPDFReal_mul_gammaPDFReal_pos {a ν c μ x : ℝ}
    (ha : 0 < a) (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) :
    0 < ∫ u, TauCeti.Probability.truncatedNormalPDFReal μ (c * u).toNNReal (Set.Ici μ) x *
      gammaPDFReal a ν u := by
  rw [integral_truncatedNormalPDFReal_mul_gammaPDFReal hν hc hx]
  exact truncatedNormalGammaNormConst_pos ha hν hc hx

/-- **Single-observation truncated-normal–Gamma GIG conjugacy (normalized posterior)**:
for `0 < a`, `0 < ν`, `0 < c`, `μ < x`, and every `τ : ℝ`, normalizing the joint kernel in `τ`
yields `gigPDFReal (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) τ`. -/
theorem truncatedNormalPDFReal_mul_gammaPDFReal_div_integral {a ν c μ x : ℝ}
    (ha : 0 < a) (hν : 0 < ν) (hc : 0 < c) (hx : μ < x) (τ : ℝ) :
    (TauCeti.Probability.truncatedNormalPDFReal μ (c * τ).toNNReal (Set.Ici μ) x *
        gammaPDFReal a ν τ) /
      (∫ u, TauCeti.Probability.truncatedNormalPDFReal μ (c * u).toNNReal (Set.Ici μ) x *
        gammaPDFReal a ν u) =
      gigPDFReal (a - 1 / 2) (2 * ν) ((x - μ) ^ 2 / c) τ := by
  rw [truncatedNormalPDFReal_mul_gammaPDFReal_eq hν hc hx τ,
    integral_truncatedNormalPDFReal_mul_gammaPDFReal hν hc hx,
    mul_div_cancel_left₀ _ (truncatedNormalGammaNormConst_pos ha hν hc hx).ne']

section ProductConjugacy

variable {ι : Type*}

/-- Unnormalized global-shrinkage posterior kernel for a finite product of zero-truncated normal
factors `N₊(0, lam * τ j)` at `η j` combined with a `Gamma(a, ξ)` prior on `lam`. -/
@[expose] def truncatedNormalProdGammaKernel (s : Finset ι) (τ η : ι → ℝ) (a ξ lam : ℝ) : ℝ :=
  (∏ j ∈ s, TauCeti.Probability.truncatedNormalPDFReal 0 (lam * τ j).toNNReal (Set.Ici 0) (η j)) *
    gammaPDFReal a ξ lam

/-- Normalizing constant for multi-factor product truncated-normal–Gamma GIG conjugacy. -/
@[expose] def truncatedNormalProdGammaNormConst (s : Finset ι) (τ η : ι → ℝ) (a ξ : ℝ) : ℝ :=
  (∏ j ∈ s, (2 / Real.sqrt (2 * Real.pi * τ j))) * (ξ ^ a / Real.Gamma a) *
    gigNormConst (a - (s.card : ℝ) / 2) (2 * ξ) (∑ j ∈ s, (η j) ^ 2 / τ j)

/-- Strict positivity of `truncatedNormalProdGammaNormConst` under positive local scales, positive
weighted sum of squares, and positive Gamma hyperparameters. -/
theorem truncatedNormalProdGammaNormConst_pos {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j)
    (ha : 0 < a) (hξ : 0 < ξ) :
    0 < truncatedNormalProdGammaNormConst s τ η a ξ := by
  dsimp only [truncatedNormalProdGammaNormConst]
  have hprod : 0 < ∏ j ∈ s, (2 / Real.sqrt (2 * Real.pi * τ j)) :=
    Finset.prod_pos fun j hj ↦ div_pos two_pos (Real.sqrt_pos.mpr (by have := hτ j hj; positivity))
  exact mul_pos
    (mul_pos hprod (div_pos (Real.rpow_pos_of_pos hξ a) (Real.Gamma_pos_of_pos ha)))
    (gigNormConst_pos (a - (s.card : ℝ) / 2) (by linarith) hsum)

/-- **Multi-factor product truncated-normal–Gamma GIG conjugacy (unnormalized factorization)**:
for `∀ j ∈ s, 0 < τ j`, `∀ j ∈ s, 0 ≤ η j`, `0 < ∑ j ∈ s, (η j) ^ 2 / τ j`, `0 < ξ`, and all
`a, lam : ℝ`, `truncatedNormalProdGammaKernel s τ η a ξ lam` equals
`truncatedNormalProdGammaNormConst s τ η a ξ *
  gigPDFReal (a - s.card / 2) (2 * ξ) (∑ j ∈ s, η j ^ 2 / τ j) lam`. -/
theorem truncatedNormalProdGammaKernel_eq_mul_gigPDFReal {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hη : ∀ j ∈ s, 0 ≤ η j)
    (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j) (hξ : 0 < ξ) (lam : ℝ) :
    truncatedNormalProdGammaKernel s τ η a ξ lam =
      truncatedNormalProdGammaNormConst s τ η a ξ *
        gigPDFReal (a - (s.card : ℝ) / 2) (2 * ξ) (∑ j ∈ s, (η j) ^ 2 / τ j) lam := by
  -- Step 1: Non-emptiness of `s` follows from `0 < ∑ j ∈ s, η j ^ 2 / τ j`; on `lam ≤ 0`, some
  -- zero-variance factor annihilates the product while `gigPDFReal` also vanishes.
  have hs_ne : s.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp ?_
    rintro rfl
    rw [Finset.sum_empty] at hsum
    exact lt_irrefl _ hsum
  rcases le_or_gt lam 0 with hlam | hlam
  · obtain ⟨j₀, hj₀⟩ := hs_ne
    have hv0 : (lam * τ j₀).toNNReal = 0 :=
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam (hτ j₀ hj₀).le)
    have hprod0 : (∏ j ∈ s, TauCeti.Probability.truncatedNormalPDFReal 0
        (lam * τ j).toNNReal (Set.Ici 0) (η j)) = 0 :=
      Finset.prod_eq_zero hj₀
        (by rw [hv0, TauCeti.Probability.truncatedNormalPDFReal_zero_var, Pi.zero_apply])
    dsimp only [truncatedNormalProdGammaKernel]
    rw [hprod0, zero_mul, gigPDFReal_of_nonpos _ _ _ hlam, mul_zero]
  -- Step 2: On `lam > 0`, multiply the `|s|` half-normal factors to collapse `lam ^ (-|s| / 2)`
  -- and `exp (-S / (2 * lam))`, then combine with `gammaPDFReal a ξ lam`.
  · have hA : 0 < 2 * ξ := by linarith
    have hZ : gigNormConst (a - (s.card : ℝ) / 2) (2 * ξ) (∑ j ∈ s, (η j) ^ 2 / τ j) ≠ 0 :=
      (gigNormConst_pos (a - (s.card : ℝ) / 2) hA hsum).ne'
    have hfactors : (∏ j ∈ s, TauCeti.Probability.truncatedNormalPDFReal 0
          (lam * τ j).toNNReal (Set.Ici 0) (η j)) =
        (∏ j ∈ s, (2 / Real.sqrt (2 * Real.pi * τ j))) *
          lam ^ (-(s.card : ℝ) / 2) *
          Real.exp (-((∑ j ∈ s, (η j) ^ 2 / τ j) / lam) / 2) := by
      have hcongr : (∏ j ∈ s, TauCeti.Probability.truncatedNormalPDFReal 0
            (lam * τ j).toNNReal (Set.Ici 0) (η j)) =
          ∏ j ∈ s, ((2 / Real.sqrt (2 * Real.pi * τ j)) * lam ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(((η j) ^ 2 / τ j) / lam) / 2)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [mul_comm lam (τ j),
          truncatedNormalPDFReal_Ici_self_toNNReal_mul (hτ j hj) hlam (hη j hj), sub_zero]
      have hpow_card : (∏ _j ∈ s, lam ^ (-(1 / 2 : ℝ))) = lam ^ (-(s.card : ℝ) / 2) := by
        rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        congr 1; ring
      have hexp_sum : (∏ j ∈ s, Real.exp (-(((η j) ^ 2 / τ j) / lam) / 2)) =
          Real.exp (-((∑ j ∈ s, (η j) ^ 2 / τ j) / lam) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        have hpull : ∀ j : ι, -(((η j) ^ 2 / τ j) / lam) / 2 =
            ((η j) ^ 2 / τ j) * (-(lam⁻¹ / 2)) := fun j ↦ by ring
        simp_rw [hpull, ← Finset.sum_mul]
        ring
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow_card, hexp_sum]
    have hpow_lam : lam ^ (-(s.card : ℝ) / 2) * lam ^ (a - 1) =
        lam ^ (a - (s.card : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have hexp_lam : Real.exp (-((∑ j ∈ s, (η j) ^ 2 / τ j) / lam) / 2) * Real.exp (-(ξ * lam)) =
        Real.exp (-(2 * ξ * lam + (∑ j ∈ s, (η j) ^ 2 / τ j) / lam) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    -- Step 3: Introduce and cancel `gigNormConst` to recover `gigPDFReal`.
    dsimp only [truncatedNormalProdGammaKernel, truncatedNormalProdGammaNormConst]
    rw [hfactors, TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      gigPDFReal_of_pos (a - (s.card : ℝ) / 2) hA hsum hlam]
    set P := ∏ j ∈ s, (2 / Real.sqrt (2 * Real.pi * τ j))
    set S := ∑ j ∈ s, (η j) ^ 2 / τ j
    set Z := gigNormConst (a - (s.card : ℝ) / 2) (2 * ξ) S
    calc
      P * lam ^ (-(s.card : ℝ) / 2) * Real.exp (-(S / lam) / 2) *
          (ξ ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(ξ * lam)))
        = P * (ξ ^ a / Real.Gamma a) * (lam ^ (-(s.card : ℝ) / 2) * lam ^ (a - 1)) *
            (Real.exp (-(S / lam) / 2) * Real.exp (-(ξ * lam))) := by ring
      _ = P * (ξ ^ a / Real.Gamma a) *
            (lam ^ (a - (s.card : ℝ) / 2 - 1) * Real.exp (-(2 * ξ * lam + S / lam) / 2)) := by
          rw [hpow_lam, hexp_lam]; ring
      _ = P * (ξ ^ a / Real.Gamma a) * Z *
            (lam ^ (a - (s.card : ℝ) / 2 - 1) * Real.exp (-(2 * ξ * lam + S / lam) / 2) / Z) := by
          rw [mul_assoc (_ * _), mul_div_cancel₀ _ hZ]

/-- Lebesgue integrability of `truncatedNormalProdGammaKernel s τ η a ξ`. -/
theorem integrable_truncatedNormalProdGammaKernel {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hη : ∀ j ∈ s, 0 ≤ η j)
    (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j) (hξ : 0 < ξ) :
    Integrable (truncatedNormalProdGammaKernel s τ η a ξ) := by
  rw [funext (truncatedNormalProdGammaKernel_eq_mul_gigPDFReal hτ hη hsum hξ)]
  exact (integrable_gigPDFReal (a - (s.card : ℝ) / 2) (2 * ξ)
    (∑ j ∈ s, (η j) ^ 2 / τ j)).const_mul _

/-- Exact marginal integral of `truncatedNormalProdGammaKernel s τ η a ξ`. -/
theorem integral_truncatedNormalProdGammaKernel {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hη : ∀ j ∈ s, 0 ≤ η j)
    (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j) (hξ : 0 < ξ) :
    (∫ u, truncatedNormalProdGammaKernel s τ η a ξ u) =
      truncatedNormalProdGammaNormConst s τ η a ξ := by
  have hA : 0 < 2 * ξ := by linarith
  simp_rw [truncatedNormalProdGammaKernel_eq_mul_gigPDFReal hτ hη hsum hξ]
  rw [integral_const_mul, integral_gigPDFReal_eq_one (a - (s.card : ℝ) / 2) hA hsum, mul_one]

/-- Strict positivity of the marginal integral of `truncatedNormalProdGammaKernel s τ η a ξ`. -/
theorem integral_truncatedNormalProdGammaKernel_pos {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hη : ∀ j ∈ s, 0 ≤ η j)
    (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j) (ha : 0 < a) (hξ : 0 < ξ) :
    0 < ∫ u, truncatedNormalProdGammaKernel s τ η a ξ u := by
  rw [integral_truncatedNormalProdGammaKernel hτ hη hsum hξ]
  exact truncatedNormalProdGammaNormConst_pos hτ hsum ha hξ

/-- **Multi-factor product truncated-normal–Gamma GIG conjugacy (normalized posterior)**:
normalizing `truncatedNormalProdGammaKernel s τ η a ξ` yields
`gigPDFReal (a - s.card / 2) (2 * ξ) (∑ j ∈ s, η j ^ 2 / τ j)`. -/
theorem truncatedNormalProdGammaKernel_div_integral {s : Finset ι} {τ η : ι → ℝ} {a ξ : ℝ}
    (hτ : ∀ j ∈ s, 0 < τ j) (hη : ∀ j ∈ s, 0 ≤ η j)
    (hsum : 0 < ∑ j ∈ s, (η j) ^ 2 / τ j) (ha : 0 < a) (hξ : 0 < ξ) (lam : ℝ) :
    truncatedNormalProdGammaKernel s τ η a ξ lam /
        (∫ u, truncatedNormalProdGammaKernel s τ η a ξ u) =
      gigPDFReal (a - (s.card : ℝ) / 2) (2 * ξ) (∑ j ∈ s, (η j) ^ 2 / τ j) lam := by
  rw [truncatedNormalProdGammaKernel_eq_mul_gigPDFReal hτ hη hsum hξ lam,
    integral_truncatedNormalProdGammaKernel hτ hη hsum hξ,
    mul_div_cancel_left₀ _ (truncatedNormalProdGammaNormConst_pos hτ hsum ha hξ).ne']

end ProductConjugacy

/-! ### 4. Small-`b` Gamma limit of `gigMeasure q a b` and boundary sharpness -/

/-- **Small-`b` limit of the GIG normalizing constant**: for `0 < q` and `0 < a`,
`gigNormConst q a b → Γ(q) / (a / 2) ^ q` as `b → 0⁺`, proved via dominated convergence of
`gigKernel q a b` under `x ^ (q - 1) * exp (-(a / 2) * x)` on `(0, ∞)`. -/
theorem tendsto_gigNormConst_nhdsGT_zero {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    Filter.Tendsto (gigNormConst q a) (𝓝[>] 0) (𝓝 (Real.Gamma q / (a / 2) ^ q)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  -- Step 1: Set up the dominating envelope `G x = x ^ (q - 1) * exp (-(a / 2 * x))`.
  let G : ℝ → ℝ := fun x ↦ x ^ (q - 1) * Real.exp (-(a / 2 * x))
  have hG_int : IntegrableOn G (Ioi 0) := by
    simpa only [G, Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := q - 1) (b := a / 2) (by linarith) one_pos ha2
  have hG_val : ∫ x in Ioi (0 : ℝ), G x = Real.Gamma q / (a / 2) ^ q := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq ha2, one_div, Real.inv_rpow ha2.le]; ring
  -- Step 2: Verify `‖gigKernel q a b x‖ ≤ G x` and pointwise convergence as `b → 0⁺` on `(0, ∞)`.
  have hdom : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖gigKernel q a b x‖ ≤ G x := by
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (gigKernel_nonneg q a b x), gigKernel_of_pos q a b hx]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx.le _)
    have hbx : 0 ≤ b / x := div_nonneg hb.le hx.le
    linarith
  have hpt : ∀ᵐ x ∂volume.restrict (Ioi 0),
      Tendsto (fun b ↦ gigKernel q a b x) (𝓝[>] 0) (𝓝 (G x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    refine (tendsto_gigNumerator_nhdsGT_zero q a x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b _
    exact (gigKernel_of_pos q a b hx).symm
  -- Step 3: Apply dominated convergence along `𝓝[>] 0` and substitute `∫ x in Ioi 0, gigKernel`.
  have hint := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun b ↦ (measurable_gigKernel q a b).aestronglyMeasurable)
    hdom hG_int hpt
  rw [hG_val] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  exact integral_gigKernel_Ioi q ha hb

/-- **Small-`b` pointwise Gamma limit of `gigPDFReal`** on `(0, ∞)`: for `0 < q`, `0 < a`, and
`0 < x`, `gigPDFReal q a b x → gammaPDFReal q (a / 2) x` as `b → 0⁺`. -/
theorem tendsto_gigPDFReal_nhdsGT_zero {q a x : ℝ} (hq : 0 < q) (ha : 0 < a) (hx : 0 < x) :
    Filter.Tendsto (fun b ↦ gigPDFReal q a b x) (𝓝[>] 0) (𝓝 (gammaPDFReal q (a / 2) x)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hZ_pos : 0 < Real.Gamma q / (a / 2) ^ q :=
    div_pos (Real.Gamma_pos_of_pos hq) (Real.rpow_pos_of_pos ha2 q)
  have hquot := (tendsto_gigNumerator_nhdsGT_zero q a x).div
    (tendsto_gigNormConst_nhdsGT_zero hq ha) hZ_pos.ne'
  have hlim_eq : (x ^ (q - 1) * Real.exp (-(a / 2 * x))) / (Real.Gamma q / (a / 2) ^ q) =
      gammaPDFReal q (a / 2) x := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
    field_simp [(Real.Gamma_pos_of_pos hq).ne', (Real.rpow_pos_of_pos ha2 q).ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  exact (gigPDFReal_of_pos q ha hb hx).symm

/-- Small-`b` pointwise Gamma limit of `gigPDFReal` for all `x ≠ 0` (at `x < 0` both sides vanish,
avoiding only Mathlib's `gammaPDFReal 1 (a / 2) 0 = a / 2` value at `x = 0` when `q = 1`). -/
theorem tendsto_gigPDFReal_nhdsGT_zero_of_ne_zero {q a x : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hx : x ≠ 0) :
    Filter.Tendsto (fun b ↦ gigPDFReal q a b x) (𝓝[>] 0) (𝓝 (gammaPDFReal q (a / 2) x)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp_rw [gigPDFReal_of_nonpos q a _ hneg.le, gammaPDFReal_of_neg hneg]
    exact tendsto_const_nhds
  · exact tendsto_gigPDFReal_nhdsGT_zero hq ha hpos

/-- Almost-everywhere convergence `gigPDFReal q a b → gammaPDFReal q (a / 2)` as `b → 0⁺` for
`0 < q` and `0 < a`. -/
theorem ae_tendsto_gigPDFReal_nhdsGT_zero {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    ∀ᵐ x ∂volume, Filter.Tendsto (fun b ↦ gigPDFReal q a b x) (𝓝[>] 0)
      (𝓝 (gammaPDFReal q (a / 2) x)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  exact tendsto_gigPDFReal_nhdsGT_zero_of_ne_zero hq ha hx

/-- **Small-`b` `L¹` density convergence**: for `0 < q` and `0 < a`,
`∫ x, |gigPDFReal q a b x - gammaPDFReal q (a / 2) x| → 0` as `b → 0⁺` by Scheffé's lemma. -/
theorem tendsto_integral_abs_gigPDFReal_sub_gammaPDFReal {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    Filter.Tendsto (fun b ↦ ∫ x, |gigPDFReal q a b x - gammaPDFReal q (a / 2) x|)
      (𝓝[>] 0) (𝓝 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hint_mass : Tendsto (fun b ↦ ∫ x, gigPDFReal q a b x) (𝓝[>] 0)
      (𝓝 (∫ x, gammaPDFReal q (a / 2) x)) := by
    rw [integral_gammaPDFReal_eq_one hq ha2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact (integral_gigPDFReal_eq_one q ha hb).symm
  have hL1 := MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
    (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (fun b ↦ integrable_gigPDFReal q a b)
    (TauCeti.Probability.integrable_gammaPDFReal hq ha2)
    (fun b ↦ ae_of_all _ (gigPDFReal_nonneg q a b))
    (ae_tendsto_gigPDFReal_nhdsGT_zero hq ha)
    hint_mass
  simpa only [Real.norm_eq_abs] using hL1

/-- **Weak convergence of `gigMeasure q a (b n)` to `gammaMeasure q (a / 2)`**: for `0 < q`,
`0 < a`, and any positive sequence `b : ℕ → ℝ` converging to `0`, the GIG probability measures
converge weakly in `ProbabilityMeasure ℝ` to `gammaMeasure q (a / 2)`. -/
theorem tendsto_probabilityMeasure_gigMeasure_of_tendsto_zero {q a : ℝ} (hq : 0 < q) (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_lim : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _ (gigMeasure q a (b n))
        (isProbabilityMeasure_gigMeasure q ha (hb_pos n)))
      Filter.atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (gammaMeasure q (a / 2))
        (isProbabilityMeasure_gammaMeasure hq (half_pos ha)))) := by
  have ha2 : 0 < a / 2 := half_pos ha
  -- Step 1: Pull `b n → 0` into `𝓝[>] 0` to inherit almost-everywhere density convergence.
  have hb_gt : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb_lim (Eventually.of_forall hb_pos)
  have hae_seq : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ gigPDFReal q a (b n) x) atTop (𝓝 (gammaPDFReal q (a / 2) x)) :=
    (ae_tendsto_gigPDFReal_nhdsGT_zero hq ha).mono fun _ hx ↦ hx.comp hb_gt
  -- Step 2: Apply Scheffé density-to-weak convergence and identify `withDensity` measures.
  have hweak := MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (μ := volume) (l := atTop)
    (fun n ↦ integrable_gigPDFReal q a (b n))
    (TauCeti.Probability.integrable_gammaPDFReal hq ha2)
    (fun n ↦ ae_of_all _ (gigPDFReal_nonneg q a (b n)))
    (ae_of_all _ (gammaPDFReal_nonneg hq ha2))
    (fun n ↦ integral_gigPDFReal_eq_one q ha (hb_pos n))
    (integral_gammaPDFReal_eq_one hq ha2)
    hae_seq
  have htarget : @Measure.toProbabilityMeasure ℝ _
      (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal q (a / 2) x))
      (MeasureTheory.isProbabilityMeasure_withDensity_ofReal
        (TauCeti.Probability.integrable_gammaPDFReal hq ha2)
        (ae_of_all _ (gammaPDFReal_nonneg hq ha2))
        (integral_gammaPDFReal_eq_one hq ha2)) =
      @Measure.toProbabilityMeasure ℝ _ (gammaMeasure q (a / 2))
        (isProbabilityMeasure_gammaMeasure hq ha2) :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal])
  rw [htarget] at hweak
  refine hweak.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    gigMeasure_eq_withDensity]
  rfl

/-! ### 5. Boundary sharpness and concrete non-vacuity witnesses -/

/-- **Sharpness of `0 < q` (normalizing-constant blowup)**: at `q = -1 / 2` and `a = 2`,
`gigNormConst (-1 / 2) 2 b → +∞` as `b → 0⁺`. -/
theorem tendsto_gigNormConst_neg_one_half_nhdsGT_zero :
    Filter.Tendsto (gigNormConst (-1 / 2) 2) (𝓝[>] 0) Filter.atTop := by
  -- Step 1: Show `2 * √π * exp (-√(2 * b)) * (√(2 * b))⁻¹ → +∞` as `b → 0⁺`.
  have hc_pos : 0 < 2 * Real.sqrt Real.pi * Real.exp (-Real.sqrt (2 * 0)) := by positivity
  have hcont : Continuous fun b : ℝ ↦ 2 * Real.sqrt Real.pi * Real.exp (-Real.sqrt (2 * b)) := by
    fun_prop
  have hf : Tendsto (fun b : ℝ ↦ 2 * Real.sqrt Real.pi * Real.exp (-Real.sqrt (2 * b)))
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt Real.pi * Real.exp (-Real.sqrt (2 * 0)))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinv := tendsto_inv_sqrt_mul_nhdsGT_zero two_pos
  -- Step 2: Evaluate `gigNormConst (-1 / 2) 2 b = 2 * √π * exp (-t) / t` via `K_{-1/2} = K_{1/2}`.
  refine (Filter.Tendsto.pos_mul_atTop hc_pos hf hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  set t := Real.sqrt (2 * b)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hb_eq : b / 2 = (t / 2) ^ 2 := by
    have ht2 : t ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
    linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
  have hpow : (b / 2) ^ ((-1 / 2 : ℝ) / 2) = (Real.sqrt (t / 2))⁻¹ := by
    rw [hb_eq, ← Real.rpow_natCast (t / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((-1 / 2 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hrad : (Real.sqrt (t / 2))⁻¹ * Real.sqrt (Real.pi / (2 * t)) = Real.sqrt Real.pi * t⁻¹ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr ht).ne', ht.ne']
    exact (Real.sq_sqrt ht.le).symm
  have hbessel : Real.besselK (-1 / 2) t = Real.besselK (1 / 2) t := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.besselK_neg_left]
  rw [gigNormConst_def, hpow, hbessel, Real.besselK_one_half ht]
  linear_combination -2 * Real.exp (-t) * hrad

/-- At `q = -1 / 2` and `a = 2`, the GIG density at every fixed `x > 0` converges to `0` as
`b → 0⁺` because all mass concentrates near `0⁺`. -/
theorem tendsto_gigPDFReal_neg_one_half_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun b ↦ gigPDFReal (-1 / 2) 2 b x) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_gigNumerator_nhdsGT_zero (-1 / 2) 2 x).div_atTop
    tendsto_gigNormConst_neg_one_half_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  exact (gigPDFReal_of_pos (-1 / 2) two_pos hb hx).symm

/-- **Sharpness of `0 < q`**: at `q = -1 / 2` and `a = 2`, `gigPDFReal (-1 / 2) 2 b 1` does NOT
converge as `b → 0⁺` to `gammaPDFReal (-1 / 2) (2 / 2) 1`. -/
theorem not_tendsto_gigPDFReal_neg_one_half_gammaPDFReal :
    ¬ Filter.Tendsto (fun b ↦ gigPDFReal (-1 / 2) 2 b 1) (𝓝[>] 0)
      (𝓝 (gammaPDFReal (-1 / 2) (2 / 2) 1)) := by
  intro htend
  have h0 := tendsto_nhds_unique (tendsto_gigPDFReal_neg_one_half_nhdsGT_zero one_pos) htend
  have hGamma : Real.Gamma (-1 / 2) < 0 := by
    have hstep := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hstep
    have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    nlinarith
  have hneg : gammaPDFReal (-1 / 2) (2 / 2) 1 < 0 := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one, div_self two_ne_zero,
      Real.one_rpow, Real.one_rpow, mul_one, one_mul]
    exact mul_neg_of_neg_of_pos (one_div_neg.mpr hGamma) (Real.exp_pos _)
  linarith

/-- Distinctness of the origin-spiked `Gamma(1 / 2, 1)` density and the origin-vanishing
`Gamma(2, 1 / 2)` density. -/
theorem gammaPDFReal_one_half_one_ne_two_one_half :
    gammaPDFReal (1 / 2) 1 ≠ gammaPDFReal 2 (1 / 2) := by
  intro heq
  have htop : Tendsto (gammaPDFReal 2 (1 / 2)) (𝓝[>] 0) atTop := by
    rw [← heq]
    exact tendsto_gammaPDFReal_half_nhdsGT_zero one_pos
  have hcont : Continuous fun x : ℝ ↦
      (1 / 2 : ℝ) ^ (2 : ℝ) / Real.Gamma 2 * x * Real.exp (-(1 / 2 * x)) := by fun_prop
  have hzero : Tendsto (gammaPDFReal 2 (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (1 / 2 : ℝ) ^ (2 : ℝ) / Real.Gamma 2 * 0 * Real.exp (-(1 / 2 * 0)) = 0 := by ring
    refine ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by rw [h0])
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hzero

/-- Distinctness of `gammaMeasure (1 / 2) 1` and `gammaMeasure 2 (1 / 2)`. -/
theorem gammaMeasure_one_half_one_ne_two_one_half :
    gammaMeasure (1 / 2) 1 ≠ gammaMeasure 2 (1 / 2) := by
  intro heq
  have h1 := TauCeti.Probability.integral_id_gammaMeasure
    (a := 1 / 2) (r := 1) (by norm_num) one_pos
  have h2 := TauCeti.Probability.integral_id_gammaMeasure
    (a := 2) (r := 1 / 2) two_pos (by norm_num)
  rw [heq, h2] at h1
  norm_num at h1

/-- Concrete two-factor non-vacuity check for multi-factor product GIG conjugacy on `Fin 2`:
with `τ = 1`, `η = 1`, `a = 3 / 2`, and `ξ = 1`, the normalized posterior density is
`gigPDFReal (1 / 2) 2 2`. -/
private theorem truncatedNormalProdGammaKernel_div_integral_fin_two_witness (lam : ℝ) :
    truncatedNormalProdGammaKernel (Finset.univ : Finset (Fin 2))
        (fun _ ↦ 1) (fun _ ↦ 1) (3 / 2) 1 lam /
      (∫ u, truncatedNormalProdGammaKernel (Finset.univ : Finset (Fin 2))
        (fun _ ↦ 1) (fun _ ↦ 1) (3 / 2) 1 u) =
      gigPDFReal (1 / 2) 2 2 lam := by
  have h := truncatedNormalProdGammaKernel_div_integral
    (s := (Finset.univ : Finset (Fin 2))) (τ := fun _ ↦ (1 : ℝ)) (η := fun _ ↦ (1 : ℝ))
    (a := 3 / 2) (ξ := 1) (fun _ _ ↦ one_pos) (fun _ _ ↦ zero_le_one) (by norm_num)
    (by norm_num) one_pos lam
  convert h using 2 <;> norm_num

/-- Concrete sequential weak-convergence witness: `gigMeasure (1 / 2) 2 (1 / (n + 1))` converges
weakly in `ProbabilityMeasure ℝ` to `gammaMeasure (1 / 2) 1` as `n → ∞`. -/
theorem tendsto_probabilityMeasure_gigMeasure_one_half_two_inv_succ :
    Filter.Tendsto
      (fun n : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
        (gigMeasure (1 / 2) 2 (1 / ((n : ℝ) + 1)))
        (isProbabilityMeasure_gigMeasure (1 / 2) two_pos (by positivity)))
      Filter.atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (gammaMeasure (1 / 2) 1)
        (isProbabilityMeasure_gammaMeasure (by norm_num) one_pos))) := by
  have hb_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht := tendsto_probabilityMeasure_gigMeasure_of_tendsto_zero (q := 1 / 2) (a := 2)
    (by norm_num) two_pos (fun n ↦ by positivity) hb_lim
  have heq : @Measure.toProbabilityMeasure ℝ _ (gammaMeasure (1 / 2) (2 / 2))
      (isProbabilityMeasure_gammaMeasure (by norm_num) (half_pos two_pos)) =
      @Measure.toProbabilityMeasure ℝ _ (gammaMeasure (1 / 2) 1)
        (isProbabilityMeasure_gammaMeasure (by norm_num) one_pos) :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, div_self two_ne_zero])
  rwa [heq] at ht

end PaperLib.ProbabilityTheory

end
