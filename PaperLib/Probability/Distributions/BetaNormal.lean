/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Beta-Normal Probability Distributions

Defines the four-parameter Beta-Normal distribution introduced by Eugene, Lee, and Famoye (2002)
as the pushforward of `ProbabilityTheory.betaMeasure α β` under the normal quantile map
`(ProbabilityTheory.gaussianReal μ v).quantile`, together with its real and extended-real
probability density functions, closed-form cumulative distribution function, derivative, strict
monotonicity, and Gaussian specialization.

## Main declarations

`ProbabilityTheory.betaNormalMeasure`, `ProbabilityTheory.betaNormalMeasure_def`,
`ProbabilityTheory.betaNormalPDFReal`, `ProbabilityTheory.betaNormalPDFReal_def`,
`ProbabilityTheory.betaNormalPDFReal_apply`, `ProbabilityTheory.betaNormalPDF`,
`ProbabilityTheory.betaNormalPDF_def`, `ProbabilityTheory.betaNormalPDF_apply`,
`ProbabilityTheory.betaNormalPDFReal_nonneg`, `ProbabilityTheory.betaNormalPDFReal_pos`,
`ProbabilityTheory.measurable_betaNormalPDFReal`, `ProbabilityTheory.measurable_betaNormalPDF`,
`ProbabilityTheory.isProbabilityMeasure_betaNormalMeasure`,
`ProbabilityTheory.betaNormalMeasure_one_one`, `ProbabilityTheory.cdf_betaNormalMeasure_eq`,
`ProbabilityTheory.continuous_cdf_betaNormalMeasure`,
`ProbabilityTheory.strictMono_cdf_betaNormalMeasure`,
`ProbabilityTheory.hasDerivAt_cdf_betaNormalMeasure`,
`ProbabilityTheory.hasLaw_quantile_gaussianReal_betaMeasure`.

## References

* Andrius Grigutis, *Probabilistic Overview of Probabilities of Default for Low Default
  Portfolios by K. Pluto and D. Tasche*, arXiv:2303.06148 (2023) (source licensed under CC0
  1.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section BetaNormal

variable {α β μ : ℝ} {v : ℝ≥0}

/-- The four-parameter Beta-Normal distribution with shape parameters `α, β > 0` and base
normal parameters `(μ, v)`, defined as the pushforward of `betaMeasure α β` under the quantile
function of `gaussianReal μ v`. -/
noncomputable def betaNormalMeasure (α β μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (betaMeasure α β).map (gaussianReal μ v).quantile

/-- Definitional unfolding of `betaNormalMeasure`. -/
theorem betaNormalMeasure_def (α β μ : ℝ) (v : ℝ≥0) :
    betaNormalMeasure α β μ v = (betaMeasure α β).map (gaussianReal μ v).quantile := rfl

/-- Real-valued probability density function of the Beta-Normal distribution with shapes `α, β`
and base normal parameters `(μ, v)`. -/
noncomputable def betaNormalPDFReal (α β μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  betaPDFReal α β (cdf (gaussianReal μ v) x) * gaussianPDFReal μ v x

/-- Definitional unfolding of `betaNormalPDFReal`. -/
theorem betaNormalPDFReal_def (α β μ : ℝ) (v : ℝ≥0) :
    betaNormalPDFReal α β μ v =
      fun x ↦ betaPDFReal α β (cdf (gaussianReal μ v) x) * gaussianPDFReal μ v x := rfl

/-- Pointwise evaluation of `betaNormalPDFReal`. -/
@[simp, grind =]
theorem betaNormalPDFReal_apply (α β μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    betaNormalPDFReal α β μ v x =
      betaPDFReal α β (cdf (gaussianReal μ v) x) * gaussianPDFReal μ v x := rfl

/-- Extended-nonnegative-real probability density function of the Beta-Normal distribution. -/
noncomputable def betaNormalPDF (α β μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (betaNormalPDFReal α β μ v x)

/-- Definitional unfolding of `betaNormalPDF`. -/
theorem betaNormalPDF_def (α β μ : ℝ) (v : ℝ≥0) :
    betaNormalPDF α β μ v = fun x ↦ ENNReal.ofReal (betaNormalPDFReal α β μ v x) := rfl

/-- Pointwise evaluation of `betaNormalPDF`. -/
@[simp, grind =]
theorem betaNormalPDF_apply (α β μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    betaNormalPDF α β μ v x = ENNReal.ofReal (betaNormalPDFReal α β μ v x) := rfl

/-- Nonnegativity of `betaNormalPDFReal` for positive shape parameters. -/
theorem betaNormalPDFReal_nonneg (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    0 ≤ betaNormalPDFReal α β μ v x :=
  mul_nonneg (TauCeti.Probability.betaPDFReal_nonneg hα hβ _) (gaussianPDFReal_nonneg μ v x)

/-- Strict positivity of `betaNormalPDFReal` for positive shape parameters and `v ≠ 0`. -/
theorem betaNormalPDFReal_pos (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (hv : v ≠ 0) (x : ℝ) :
    0 < betaNormalPDFReal α β μ v x :=
  mul_pos
    (betaPDFReal_pos
      (TauCeti.Probability.cdf_gaussianReal_pos μ hv x)
      (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x) hα hβ)
    (gaussianPDFReal_pos μ v x hv)

/-- Measurability of `betaNormalPDFReal α β μ v`. -/
@[fun_prop]
theorem measurable_betaNormalPDFReal (α β μ : ℝ) (v : ℝ≥0) :
    Measurable (betaNormalPDFReal α β μ v) :=
  ((measurable_betaPDFReal α β).comp (cdf (gaussianReal μ v)).mono.measurable).mul
    (measurable_gaussianPDFReal μ v)

/-- Measurability of `betaNormalPDF α β μ v`. -/
@[fun_prop]
theorem measurable_betaNormalPDF (α β μ : ℝ) (v : ℝ≥0) :
    Measurable (betaNormalPDF α β μ v) :=
  (measurable_betaNormalPDFReal α β μ v).ennreal_ofReal

/-- For `0 < α` and `0 < β`, `betaNormalMeasure α β μ v` is a probability measure. -/
theorem isProbabilityMeasure_betaNormalMeasure (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (betaNormalMeasure α β μ v) :=
  (Measure.isProbabilityMeasure_map_iff
    (gaussianReal μ v).measurable_quantile.aemeasurable).mpr (isProbabilityMeasureBeta hα hβ)

/-- When `α = 1`, `β = 1`, and `v ≠ 0`, `betaNormalMeasure 1 1 μ v` reduces to `gaussianReal μ v`.
-/
theorem betaNormalMeasure_one_one (μ : ℝ) (hv : v ≠ 0) :
    betaNormalMeasure 1 1 μ v = gaussianReal μ v := by
  have _ := hv
  rw [betaNormalMeasure_def, TauCeti.Probability.betaMeasure_one_one,
    TauCeti.Probability.uniformMeasure_eq_smul]
  have hvol : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ • volume.restrict (Ioc (0 : ℝ) 1) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    simp [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hvol]
  exact (gaussianReal μ v).map_quantile_volume_Ioo

/-- Closed-form cumulative distribution function of `betaNormalMeasure α β μ v` for `0 < α`,
`0 < β`, and `v ≠ 0`. -/
theorem cdf_betaNormalMeasure_eq (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (hv : v ≠ 0) (x : ℝ) :
    cdf (betaNormalMeasure α β μ v) x =
      TauCeti.regularizedIncompleteBeta α β (cdf (gaussianReal μ v) x) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaNormalMeasure_def,
    Measure.cdf_map (betaMeasure α β) _ (gaussianReal μ v).measurable_quantile.aemeasurable x,
    ← TauCeti.Probability.cdf_betaMeasure_eq hα hβ]
  have hcdf0 : 0 < cdf (gaussianReal μ v) x := TauCeti.Probability.cdf_gaussianReal_pos μ hv x
  have hcdf1 : cdf (gaussianReal μ v) x < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x
  have hae : (gaussianReal μ v).quantile ⁻¹' Iic x =ᵐ[betaMeasure α β]
      Iic (cdf (gaussianReal μ v) x) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with u hu
    simp only [mem_preimage, mem_Iic]
    exact (gaussianReal μ v).quantile_le_iff hu.1 hu.2
  simp only [cdf_eq_real, Measure.real, measure_congr hae]

/-- Continuity of the cumulative distribution function of `betaNormalMeasure α β μ v` for
`0 < α`, `0 < β`, and `v ≠ 0`. -/
theorem continuous_cdf_betaNormalMeasure (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (hv : v ≠ 0) :
    Continuous (cdf (betaNormalMeasure α β μ v)) := by
  have _ : NullSingletonClass (gaussianReal μ v) :=
    nullSingletonClass_gaussianReal hv
  have hfun : (cdf (betaNormalMeasure α β μ v) : ℝ → ℝ) =
      fun x ↦ TauCeti.regularizedIncompleteBeta α β (cdf (gaussianReal μ v) x) :=
    funext (cdf_betaNormalMeasure_eq hα hβ μ hv)
  rw [hfun]
  exact (TauCeti.continuous_regularizedIncompleteBeta hα.ne' β).comp
    (Measure.continuous_cdf_of_noAtoms (gaussianReal μ v))

/-- Strict monotonicity of the cumulative distribution function of `betaNormalMeasure α β μ v`
for `0 < α`, `0 < β`, and `v ≠ 0`. -/
theorem strictMono_cdf_betaNormalMeasure (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (hv : v ≠ 0) :
    StrictMono (cdf (betaNormalMeasure α β μ v)) := by
  intro x y hxy
  rw [cdf_betaNormalMeasure_eq hα hβ μ hv x, cdf_betaNormalMeasure_eq hα hβ μ hv y]
  refine TauCeti.strictMonoOn_regularizedIncompleteBeta hα hβ
    ⟨(TauCeti.Probability.cdf_gaussianReal_pos μ hv x).le,
      (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x).le⟩
    ⟨(TauCeti.Probability.cdf_gaussianReal_pos μ hv y).le,
      (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv y).le⟩ ?_
  exact TauCeti.Probability.strictMono_cdf_gaussianReal μ hv hxy

/-- Derivative of the cumulative distribution function of `betaNormalMeasure α β μ v` for
`0 < α`, `0 < β`, and `v ≠ 0`. -/
theorem hasDerivAt_cdf_betaNormalMeasure (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (betaNormalMeasure α β μ v)) (betaNormalPDFReal α β μ v x) x := by
  have hfun : (cdf (betaNormalMeasure α β μ v) : ℝ → ℝ) =
      fun t ↦ TauCeti.regularizedIncompleteBeta α β (cdf (gaussianReal μ v) t) :=
    funext (cdf_betaNormalMeasure_eq hα hβ μ hv)
  rw [hfun, betaNormalPDFReal_apply]
  have h0 : 0 < cdf (gaussianReal μ v) x := TauCeti.Probability.cdf_gaussianReal_pos μ hv x
  have h1 : cdf (gaussianReal μ v) x < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x
  have hbeta := TauCeti.hasDerivAt_regularizedIncompleteBeta hα hβ h0 h1
  have hgauss := TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv x
  have hcomp := hbeta.comp x hgauss
  have hpdf : (cdf (gaussianReal μ v) x) ^ (α - 1) * (1 - cdf (gaussianReal μ v) x) ^ (β - 1) /
      beta α β = betaPDFReal α β (cdf (gaussianReal μ v) x) := by
    simp only [betaPDFReal, h0, h1, and_self, ↓reduceIte]
    ring
  rwa [hpdf] at hcomp

/-- If `W` has law `betaMeasure α β`, then `(gaussianReal μ v).quantile ∘ W` has law
`betaNormalMeasure α β μ v`. -/
theorem hasLaw_quantile_gaussianReal_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (betaMeasure α β) P) (μ : ℝ) (v : ℝ≥0) :
    HasLaw (fun ω ↦ (gaussianReal μ v).quantile (W ω)) (betaNormalMeasure α β μ v) P :=
  (hasLaw_map (gaussianReal μ v).measurable_quantile.aemeasurable).fun_comp hW

end BetaNormal

end ProbabilityTheory
