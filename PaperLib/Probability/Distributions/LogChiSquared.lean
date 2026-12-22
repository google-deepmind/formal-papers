/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Log-Chi-Squared Distribution and Gaussian Log-Square Laws

This module develops the one-parameter log-chi-squared distribution
`ProbabilityTheory.logChiSquaredMeasure ν` on `ℝ` with degrees of freedom `ν > 0`, defined as
Lebesgue measure weighted by `ProbabilityTheory.logChiSquaredPDF ν`, together with its
normalization, strict global unimodality, logarithmic pushforward bridge from
`TauCeti.Probability.chiSquaredMeasure ν`, centered Gaussian log-square location family, pointwise
Jacobian identity, exact exponential-integrability domain, moment- and cumulant-generating
functions, digamma mean, and trigamma variance.

Nonpositive degrees of freedom (`ν ≤ 0`) yield the zero density and zero measure, making
`logChiSquaredMeasure` a total family of finite atomless Borel measures on `ℝ` whose probability
laws occur precisely when `0 < ν`.

## Main declarations

* `ProbabilityTheory.logChiSquaredPDFReal`, `ProbabilityTheory.logChiSquaredPDF`,
  `ProbabilityTheory.logChiSquaredMeasure`: real- and `ℝ≥0∞`-valued log-chi-squared densities and
  associated Borel measure on `ℝ`, with `logChiSquaredPDFReal_def`, `logChiSquaredPDF_def`,
  `logChiSquaredMeasure_def`, `logChiSquaredPDFReal_of_pos`, `logChiSquaredPDFReal_of_nonpos`,
  `logChiSquaredPDFReal_one`, `logChiSquaredPDFReal_nonneg`, `logChiSquaredPDFReal_pos`,
  `continuous_logChiSquaredPDFReal`, `measurable_logChiSquaredPDFReal`,
  `measurable_logChiSquaredPDF`, `logChiSquaredMeasure_of_nonpos`,
  `integrable_logChiSquaredMeasure_iff`, `integral_logChiSquaredMeasure_eq`,
  `hasPDF_of_hasLaw_logChiSquaredMeasure`, `pdf_eq_logChiSquaredPDF_of_hasLaw_logChiSquaredMeasure`,
  and `rnDeriv_logChiSquaredMeasure`.
* `ProbabilityTheory.logChiSquaredPDFReal_eq_exp_mul_chiSquaredPDFReal`,
  `ProbabilityTheory.integrable_logChiSquaredPDFReal`,
  `ProbabilityTheory.integral_logChiSquaredPDFReal`,
  `ProbabilityTheory.lintegral_logChiSquaredPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_logChiSquaredMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_logChiSquaredMeasure_iff`,
  `ProbabilityTheory.nullSingletonClass_logChiSquaredMeasure`,
  `ProbabilityTheory.logChiSquaredPDFReal_lt_mode`,
  `ProbabilityTheory.isMaxOn_logChiSquaredPDFReal`,
  `ProbabilityTheory.logChiSquaredPDFReal_one_lt_zero`, and
  `ProbabilityTheory.isMaxOn_logChiSquaredPDFReal_one`: normalization via `u = Real.exp x` onto
  `(0, ∞)`, probability-law characterization, atomlessness, and strict global unimodality at
  `Real.log ν` (at `0` for `ν = 1`).
* `ProbabilityTheory.chiSquaredMeasure_map_log`, `ProbabilityTheory.logChiSquaredMeasure_map_exp`,
  `ProbabilityTheory.hasLaw_log_of_hasLaw_chiSquaredMeasure`,
  `ProbabilityTheory.cdf_logChiSquaredMeasure_eq`,
  `ProbabilityTheory.continuous_cdf_logChiSquaredMeasure`,
  `ProbabilityTheory.gaussianReal_zero_one_map_log_sq`,
  `ProbabilityTheory.hasLaw_log_sq_of_hasLaw_gaussianReal_zero_one`,
  `ProbabilityTheory.logChiSquaredMeasure_map_add_left`,
  `ProbabilityTheory.logChiSquaredMeasure_map_add_right`,
  `ProbabilityTheory.gaussianReal_zero_map_log_sq_eq_map_add`,
  `ProbabilityTheory.gaussianReal_zero_map_log_sq`,
  `ProbabilityTheory.hasLaw_log_sq_of_hasLaw_gaussianReal_zero`, and
  `ProbabilityTheory.logChiSquaredPDFReal_one_log_sq_sub`: pushforward laws, CDF, variance-scaled
  Gaussian log-square location family, and pointwise Jacobian bridge.
* `ProbabilityTheory.mem_integrableExpSet_id_logChiSquaredMeasure_iff`,
  `ProbabilityTheory.integrableExpSet_id_logChiSquaredMeasure`,
  `ProbabilityTheory.memLp_id_logChiSquaredMeasure`,
  `ProbabilityTheory.mgf_id_logChiSquaredMeasure`,
  `ProbabilityTheory.cgf_id_logChiSquaredMeasure`,
  `ProbabilityTheory.integral_id_logChiSquaredMeasure`,
  `ProbabilityTheory.integral_id_logChiSquaredMeasure_one`,
  `ProbabilityTheory.integral_id_logChiSquaredMeasure_two`,
  `ProbabilityTheory.variance_id_logChiSquaredMeasure`,
  `ProbabilityTheory.variance_id_logChiSquaredMeasure_one`,
  `ProbabilityTheory.variance_id_logChiSquaredMeasure_two`,
  `ProbabilityTheory.integral_of_hasLaw_logChiSquaredMeasure`, and
  `ProbabilityTheory.variance_of_hasLaw_logChiSquaredMeasure`: exact MGF domain `(-ν / 2, ∞)`,
  closed-form MGF and CGF, digamma mean, and trigamma variance.
* `ProbabilityTheory.exists_isProbabilityMeasure_logChiSquaredMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_logChiSquaredMeasure_zero`,
  `ProbabilityTheory.chiSquaredMeasure_zero_map_log_ne_logChiSquaredMeasure_zero`,
  `ProbabilityTheory.neg_div_two_notMem_integrableExpSet_id_logChiSquaredMeasure`, and
  `ProbabilityTheory.neg_one_half_notMem_integrableExpSet_id_logChiSquaredMeasure_one`: positive
  non-vacuity and boundary sharpness witnesses.

## References

* Yuto Miyatake, Kaoru Irie, Takeru Matsuda, *Quantifying uncertainty in the numerical
  integration of evolution equations based on Bayesian isotonic regression*, arXiv:2411.08338
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Density and measure -/

/-- The real-valued log-chi-squared density on `ℝ` with `ν` degrees of freedom.

For `0 < ν` it equals `(2 ^ (ν / 2) * Γ(ν / 2))⁻¹ * exp ((ν * x - exp x) / 2)`; for `ν ≤ 0` it is
identically zero. -/
def logChiSquaredPDFReal (ν x : ℝ) : ℝ :=
  if 0 < ν then (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ * Real.exp ((ν * x - Real.exp x) / 2) else 0

/-- The `ℝ≥0∞`-valued log-chi-squared density on `ℝ` with `ν` degrees of freedom. -/
def logChiSquaredPDF (ν x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (logChiSquaredPDFReal ν x)

/-- The log-chi-squared distribution on `ℝ` with `ν` degrees of freedom.

For `ν ≤ 0` this equals the zero measure. -/
def logChiSquaredMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (logChiSquaredPDF ν)

/-- Definitional unfolding of `logChiSquaredPDFReal`. -/
theorem logChiSquaredPDFReal_def (ν x : ℝ) :
    logChiSquaredPDFReal ν x =
      if 0 < ν then (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ * Real.exp ((ν * x - Real.exp x) / 2)
      else 0 := by
  rfl

/-- Definitional unfolding of `logChiSquaredPDF` in terms of `logChiSquaredPDFReal`. -/
theorem logChiSquaredPDF_def (ν x : ℝ) :
    logChiSquaredPDF ν x = ENNReal.ofReal (logChiSquaredPDFReal ν x) := by
  rfl

/-- Definitional unfolding of `logChiSquaredMeasure` as Lebesgue measure weighted by
`logChiSquaredPDF ν`. -/
theorem logChiSquaredMeasure_def (ν : ℝ) :
    logChiSquaredMeasure ν = volume.withDensity (logChiSquaredPDF ν) := by
  rfl

/-- For `0 < ν`, `logChiSquaredPDFReal ν x` equals its explicit exponentially tilted formula. -/
@[simp, grind =]
theorem logChiSquaredPDFReal_of_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    logChiSquaredPDFReal ν x =
      (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ * Real.exp ((ν * x - Real.exp x) / 2) := by
  rw [logChiSquaredPDFReal, ite_eq_left hν]

/-- For `ν ≤ 0`, `logChiSquaredPDFReal ν` vanishes identically. -/
@[simp, grind =]
theorem logChiSquaredPDFReal_of_nonpos {ν : ℝ} (hν : ν ≤ 0) (x : ℝ) :
    logChiSquaredPDFReal ν x = 0 := by
  rw [logChiSquaredPDFReal, ite_eq_right (not_lt.mpr hν)]

/-- At one degree of freedom (`ν = 1`), the log-chi-squared density simplifies to
`(√(2 * π))⁻¹ * exp ((x - exp x) / 2)`. -/
theorem logChiSquaredPDFReal_one (x : ℝ) :
    logChiSquaredPDFReal 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((x - Real.exp x) / 2) := by
  rw [logChiSquaredPDFReal_of_pos zero_lt_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), one_mul]

/-- For `0 < ν`, `logChiSquaredPDF ν x` is `ENNReal.ofReal` of the explicit density formula. -/
@[simp, grind =]
theorem logChiSquaredPDF_of_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    logChiSquaredPDF ν x =
      ENNReal.ofReal
        ((2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ * Real.exp ((ν * x - Real.exp x) / 2)) := by
  rw [logChiSquaredPDF_def, logChiSquaredPDFReal_of_pos hν]

/-- For `ν ≤ 0`, `logChiSquaredPDF ν` vanishes identically. -/
@[simp, grind =]
theorem logChiSquaredPDF_of_nonpos {ν : ℝ} (hν : ν ≤ 0) (x : ℝ) :
    logChiSquaredPDF ν x = 0 := by
  rw [logChiSquaredPDF_def, logChiSquaredPDFReal_of_nonpos hν, ENNReal.ofReal_zero]

/-- `logChiSquaredPDF` is everywhere finite. -/
@[simp]
theorem logChiSquaredPDF_ne_top (ν x : ℝ) : logChiSquaredPDF ν x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The real-valued log-chi-squared density is everywhere nonnegative for all `ν, x : ℝ`. -/
theorem logChiSquaredPDFReal_nonneg (ν x : ℝ) : 0 ≤ logChiSquaredPDFReal ν x := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [logChiSquaredPDFReal_of_nonpos hν]
  · rw [logChiSquaredPDFReal_of_pos hν]
    have hΓ : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
    positivity

/-- For `0 < ν`, `logChiSquaredPDFReal ν x` is strictly positive at every `x : ℝ`. -/
theorem logChiSquaredPDFReal_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 < logChiSquaredPDFReal ν x := by
  rw [logChiSquaredPDFReal_of_pos hν]
  have hΓ : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  positivity

/-- For `0 < ν`, `logChiSquaredPDF ν x` is strictly positive at every `x : ℝ`. -/
theorem logChiSquaredPDF_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 < logChiSquaredPDF ν x := by
  rw [logChiSquaredPDF_def, ENNReal.ofReal_pos]
  exact logChiSquaredPDFReal_pos hν x

/-- Converting `logChiSquaredPDF` to `ℝ` recovers `logChiSquaredPDFReal`. -/
@[simp]
theorem toReal_logChiSquaredPDF (ν x : ℝ) :
    (logChiSquaredPDF ν x).toReal = logChiSquaredPDFReal ν x :=
  ENNReal.toReal_ofReal (logChiSquaredPDFReal_nonneg ν x)

/-- For every `ν : ℝ`, `logChiSquaredPDFReal ν` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_logChiSquaredPDFReal (ν : ℝ) : Continuous (logChiSquaredPDFReal ν) := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [funext (logChiSquaredPDFReal_of_nonpos hν)]
    exact continuous_const
  · rw [funext (logChiSquaredPDFReal_of_pos hν)]
    fun_prop

/-- For every `ν : ℝ`, `logChiSquaredPDFReal ν` is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_logChiSquaredPDFReal (ν : ℝ) : Measurable (logChiSquaredPDFReal ν) :=
  (continuous_logChiSquaredPDFReal ν).measurable

/-- For every `ν : ℝ`, `logChiSquaredPDF ν` is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_logChiSquaredPDF (ν : ℝ) : Measurable (logChiSquaredPDF ν) :=
  (measurable_logChiSquaredPDFReal ν).ennreal_ofReal

/-- For `ν ≤ 0`, `logChiSquaredMeasure ν` is the zero measure. -/
@[simp]
theorem logChiSquaredMeasure_of_nonpos {ν : ℝ} (hν : ν ≤ 0) : logChiSquaredMeasure ν = 0 := by
  have h0 : logChiSquaredPDF ν = 0 := funext fun x ↦ logChiSquaredPDF_of_nonpos hν x
  rw [logChiSquaredMeasure_def, h0, withDensity_zero]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `logChiSquaredMeasure ν` iff its
density-weighted version is Lebesgue integrable on `ℝ`. -/
theorem integrable_logChiSquaredMeasure_iff (ν : ℝ) {g : ℝ → E} :
    Integrable g (logChiSquaredMeasure ν) ↔
      Integrable (fun x ↦ logChiSquaredPDFReal ν x • g x) := by
  rw [logChiSquaredMeasure_def, funext (logChiSquaredPDF_def ν)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_logChiSquaredPDFReal ν).aemeasurable
    (ae_of_all _ (logChiSquaredPDFReal_nonneg ν))

/-- **Integral transfer.** An integral against `logChiSquaredMeasure ν` equals the density-weighted
Lebesgue integral on `ℝ`. -/
theorem integral_logChiSquaredMeasure_eq (ν : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂logChiSquaredMeasure ν = ∫ x, logChiSquaredPDFReal ν x • g x := by
  rw [logChiSquaredMeasure_def, funext (logChiSquaredPDF_def ν)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_logChiSquaredPDFReal ν).aemeasurable
    (ae_of_all _ (logChiSquaredPDFReal_nonneg ν)) g

end Transfer

section HasPDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Any random variable with law `logChiSquaredMeasure ν` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_logChiSquaredMeasure {ν : ℝ} (hX : HasLaw X (logChiSquaredMeasure ν) P) :
    HasPDF X P :=
  HasLaw.hasPDF (by simpa only [logChiSquaredMeasure_def] using hX)
    (measurable_logChiSquaredPDF ν).aemeasurable

/-- The Lebesgue density of a random variable with law `logChiSquaredMeasure ν` is
`logChiSquaredPDF ν` almost everywhere. -/
theorem pdf_eq_logChiSquaredPDF_of_hasLaw_logChiSquaredMeasure {ν : ℝ}
    (hX : HasLaw X (logChiSquaredMeasure ν) P) : pdf X P =ᵐ[volume] logChiSquaredPDF ν :=
  HasLaw.pdf_eq (by simpa only [logChiSquaredMeasure_def] using hX)
    (measurable_logChiSquaredPDF ν).aemeasurable

/-- The Radon–Nikodym derivative of `logChiSquaredMeasure ν` with respect to Lebesgue measure is
`logChiSquaredPDF ν`. -/
theorem rnDeriv_logChiSquaredMeasure (ν : ℝ) :
    (logChiSquaredMeasure ν).rnDeriv volume =ᵐ[volume] logChiSquaredPDF ν := by
  rw [logChiSquaredMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_logChiSquaredPDF ν)

end HasPDF

/-! ### 2. Normalization, probability law, atomlessness, and unimodality -/

/-- **Exponential Jacobian identity.** For `0 < ν` and `x : ℝ`, `logChiSquaredPDFReal ν x` equals
`exp x * chiSquaredPDFReal ν (exp x)`. -/
theorem logChiSquaredPDFReal_eq_exp_mul_chiSquaredPDFReal {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    logChiSquaredPDFReal ν x =
      Real.exp x * TauCeti.Probability.chiSquaredPDFReal ν (Real.exp x) := by
  rw [logChiSquaredPDFReal_of_pos hν,
    TauCeti.Probability.chiSquaredPDFReal_of_nonneg (Real.exp_pos x).le,
    Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  have hexp : Real.exp x * (Real.exp (x * (ν / 2 - 1)) * Real.exp (-Real.exp x / 2)) =
      Real.exp ((ν * x - Real.exp x) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ * Real.exp ((ν * x - Real.exp x) / 2)
        = (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ *
            (Real.exp x * (Real.exp (x * (ν / 2 - 1)) * Real.exp (-Real.exp x / 2))) := by
          rw [hexp]
    _ = Real.exp x * (Real.exp (x * (ν / 2 - 1)) * Real.exp (-Real.exp x / 2) /
          (2 ^ (ν / 2) * Real.Gamma (ν / 2))) := by ring

private lemma image_exp_univ : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) := by
  rw [Set.image_univ, Real.range_exp]

private lemma abs_exp_smul_chiSquaredPDFReal {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    |Real.exp x| • TauCeti.Probability.chiSquaredPDFReal ν (Real.exp x) =
      logChiSquaredPDFReal ν x := by
  rw [abs_of_pos (Real.exp_pos x), smul_eq_mul,
    ← logChiSquaredPDFReal_eq_exp_mul_chiSquaredPDFReal hν]

/-- The real-valued log-chi-squared density is Lebesgue integrable on `ℝ` for every `ν : ℝ`. -/
theorem integrable_logChiSquaredPDFReal (ν : ℝ) : Integrable (logChiSquaredPDFReal ν) := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [funext (logChiSquaredPDFReal_of_nonpos hν)]
    exact integrable_zero ℝ ℝ volume
  · rw [← integrableOn_univ]
    have hchi : IntegrableOn (TauCeti.Probability.chiSquaredPDFReal ν) (Real.exp '' univ) := by
      rw [image_exp_univ, funext (TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal ν)]
      exact (TauCeti.Probability.integrable_gammaPDFReal (half_pos hν) one_half_pos).integrableOn
    have himg := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (TauCeti.Probability.chiSquaredPDFReal ν)).mp hchi
    exact himg.congr_fun (fun x _ ↦ abs_exp_smul_chiSquaredPDFReal hν x) MeasurableSet.univ

/-- For `0 < ν`, `logChiSquaredPDFReal ν` integrates to `1` over `ℝ`. -/
theorem integral_logChiSquaredPDFReal {ν : ℝ} (hν : 0 < ν) :
    ∫ x, logChiSquaredPDFReal ν x = 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure (ν / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (half_pos hν) one_half_pos
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (TauCeti.Probability.chiSquaredPDFReal ν)
  rw [image_exp_univ] at hcov
  have hlhs : ∫ x, logChiSquaredPDFReal ν x =
      ∫ x in (univ : Set ℝ),
        |Real.exp x| • TauCeti.Probability.chiSquaredPDFReal ν (Real.exp x) := by
    rw [setIntegral_univ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (abs_exp_smul_chiSquaredPDFReal hν x).symm)
  have hgamma : ∫ u in Ioi (0 : ℝ), TauCeti.Probability.chiSquaredPDFReal ν u = 1 := by
    rw [funext (TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal ν),
      ← integral_Ici_eq_integral_Ioi,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ by
        rw [gammaPDFReal, ite_eq_right (by simpa using hu)])]
    have hprob := TauCeti.Probability.integral_gammaMeasure_eq (half_pos hν) one_half_pos
      (fun _ : ℝ ↦ (1 : ℝ))
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] using hprob.symm
  rw [hlhs, ← hcov, hgamma]

/-- For `0 < ν`, `logChiSquaredPDF ν` has Lebesgue integral `1`. -/
theorem lintegral_logChiSquaredPDF_eq_one {ν : ℝ} (hν : 0 < ν) :
    ∫⁻ x, logChiSquaredPDF ν x = 1 := by
  simp_rw [logChiSquaredPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_logChiSquaredPDFReal ν)
      (ae_of_all _ (logChiSquaredPDFReal_nonneg ν)),
    integral_logChiSquaredPDFReal hν, ENNReal.ofReal_one]

/-- For `0 < ν`, `logChiSquaredMeasure ν` is a probability measure. -/
theorem isProbabilityMeasure_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (logChiSquaredMeasure ν) where
  measure_univ := by
    rw [logChiSquaredMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_logChiSquaredPDF_eq_one hν]

/-- `logChiSquaredMeasure ν` is a probability measure if and only if `0 < ν`. -/
@[simp]
theorem isProbabilityMeasure_logChiSquaredMeasure_iff {ν : ℝ} :
    IsProbabilityMeasure (logChiSquaredMeasure ν) ↔ 0 < ν := by
  constructor
  · intro hp
    by_contra hν
    rw [logChiSquaredMeasure_of_nonpos (not_lt.mp hν)] at hp
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    exact zero_ne_one hone
  · exact isProbabilityMeasure_logChiSquaredMeasure

/-- Every log-chi-squared measure is finite, including the zero measure for `ν ≤ 0`. -/
instance instIsFiniteMeasureLogChiSquaredMeasure (ν : ℝ) :
    IsFiniteMeasure (logChiSquaredMeasure ν) := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [logChiSquaredMeasure_of_nonpos hν]
    infer_instance
  · let _ := isProbabilityMeasure_logChiSquaredMeasure hν
    infer_instance

/-- Every log-chi-squared measure has null singletons (is atomless). -/
instance nullSingletonClass_logChiSquaredMeasure (ν : ℝ) :
    NullSingletonClass (logChiSquaredMeasure ν) := by
  rw [logChiSquaredMeasure_def]
  infer_instance

/-- **Strict global unimodality.** For `0 < ν`, `logChiSquaredPDFReal ν` attains a strict global
maximum at `Real.log ν`: for every `x ≠ Real.log ν`,
`logChiSquaredPDFReal ν x < logChiSquaredPDFReal ν (Real.log ν)`. -/
theorem logChiSquaredPDFReal_lt_mode {ν x : ℝ} (hν : 0 < ν) (hx : x ≠ Real.log ν) :
    logChiSquaredPDFReal ν x < logChiSquaredPDFReal ν (Real.log ν) := by
  rw [logChiSquaredPDFReal_of_pos hν, logChiSquaredPDFReal_of_pos hν]
  have hconst : 0 < (2 ^ (ν / 2) * Real.Gamma (ν / 2))⁻¹ := by
    have hΓ : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
    positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hconst
  set d : ℝ := x - Real.log ν
  have hd : d ≠ 0 := sub_ne_zero.mpr hx
  have hx_eq : x = Real.log ν + d := by simp [d]
  have hexp_x : Real.exp x = ν * Real.exp d := by
    rw [hx_eq, Real.exp_add, Real.exp_log hν]
  have hexp_d : d + 1 < Real.exp d := Real.add_one_lt_exp hd
  rw [hexp_x, Real.exp_log hν, hx_eq]
  nlinarith

/-- For `0 < ν`, `Real.log ν` is a global maximizer of `logChiSquaredPDFReal ν` on `ℝ`. -/
theorem isMaxOn_logChiSquaredPDFReal {ν : ℝ} (hν : 0 < ν) :
    IsMaxOn (logChiSquaredPDFReal ν) Set.univ (Real.log ν) := by
  intro x _
  rcases eq_or_ne x (Real.log ν) with rfl | hx
  · exact le_rfl
  · exact (logChiSquaredPDFReal_lt_mode hν hx).le

/-- Specialization of strict global unimodality to `ν = 1`: for every `x ≠ 0`,
`logChiSquaredPDFReal 1 x < logChiSquaredPDFReal 1 0`. -/
theorem logChiSquaredPDFReal_one_lt_zero {x : ℝ} (hx : x ≠ 0) :
    logChiSquaredPDFReal 1 x < logChiSquaredPDFReal 1 0 := by
  simpa only [Real.log_one] using logChiSquaredPDFReal_lt_mode zero_lt_one
    (by rwa [Real.log_one])

/-- Specialization of `isMaxOn_logChiSquaredPDFReal` to `ν = 1`: `0` is a global maximizer of
`logChiSquaredPDFReal 1` on `ℝ`. -/
theorem isMaxOn_logChiSquaredPDFReal_one : IsMaxOn (logChiSquaredPDFReal 1) Set.univ 0 := by
  simpa only [Real.log_one] using isMaxOn_logChiSquaredPDFReal zero_lt_one

/-! ### 3. Pushforward laws and Gaussian log-square location family -/

private lemma image_log_Ioi : Real.log '' Ioi (0 : ℝ) = Set.univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨Real.exp x, Real.exp_pos x, Real.log_exp x⟩

/-- **Logarithmic pushforward of the chi-squared law.** For `0 < ν`, pushing
`TauCeti.Probability.chiSquaredMeasure ν` forward along `Real.log` yields
`logChiSquaredMeasure ν`. -/
theorem chiSquaredMeasure_map_log {ν : ℝ} (hν : 0 < ν) :
    (TauCeti.Probability.chiSquaredMeasure ν).map Real.log = logChiSquaredMeasure ν := by
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (s := Ioi (0 : ℝ)) (φ := Real.log) (φ' := fun u : ℝ ↦ u⁻¹) (f := logChiSquaredPDF ν)
    measurableSet_Ioi (fun u hu ↦ (Real.hasDerivAt_log hu.ne').hasDerivWithinAt)
    Real.log_injOn_pos
  have hweight : (fun u : ℝ ↦ ENNReal.ofReal |u⁻¹| * logChiSquaredPDF ν (Real.log u))
      =ᵐ[volume.restrict (Ioi 0)] gammaPDF (ν / 2) (1 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [abs_of_pos (inv_pos.mpr hu), logChiSquaredPDF_def,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hu.le),
      logChiSquaredPDFReal_eq_exp_mul_chiSquaredPDFReal hν (Real.log u), Real.exp_log hu,
      inv_mul_cancel_left₀ hu.ne', TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal,
      gammaPDF]
  rw [withDensity_congr_ae hweight, image_log_Ioi, Measure.restrict_univ] at hmap
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hν,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi, hmap, logChiSquaredMeasure_def]

/-- **Exponential pushforward of the log-chi-squared law.** For `0 < ν`, pushing
`logChiSquaredMeasure ν` forward along `Real.exp` recovers
`TauCeti.Probability.chiSquaredMeasure ν`. -/
theorem logChiSquaredMeasure_map_exp {ν : ℝ} (hν : 0 < ν) :
    (logChiSquaredMeasure ν).map Real.exp = TauCeti.Probability.chiSquaredMeasure ν := by
  rw [← chiSquaredMeasure_map_log hν, Measure.map_map Real.measurable_exp Real.measurable_log]
  have hae : (Real.exp ∘ Real.log) =ᵐ[TauCeti.Probability.chiSquaredMeasure ν] id := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hν] with u hu
    exact Real.exp_log hu
  rw [Measure.map_congr hae, Measure.map_id]

/-- If `X` has law `chiSquaredMeasure ν` with `0 < ν`, then `Real.log ∘ X` has law
`logChiSquaredMeasure ν`. -/
theorem hasLaw_log_of_hasLaw_chiSquaredMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hX : HasLaw X (TauCeti.Probability.chiSquaredMeasure ν) P) :
    HasLaw (fun ω ↦ Real.log (X ω)) (logChiSquaredMeasure ν) P := by
  have hlog : HasLaw Real.log (logChiSquaredMeasure ν)
      (TauCeti.Probability.chiSquaredMeasure ν) :=
    ⟨Real.measurable_log.aemeasurable, chiSquaredMeasure_map_log hν⟩
  simpa [Function.comp_def] using hlog.comp hX

/-- Closed-form CDF of `logChiSquaredMeasure ν` (`0 < ν`) in terms of the regularized lower
incomplete gamma function: `cdf (logChiSquaredMeasure ν) x = P(ν / 2, exp x / 2)`. -/
theorem cdf_logChiSquaredMeasure_eq {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    cdf (logChiSquaredMeasure ν) x = TauCeti.regularizedGamma (ν / 2) (Real.exp x / 2) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν.le
  rw [← chiSquaredMeasure_map_log hν, Measure.cdf_map _ _ Real.measurable_log.aemeasurable,
    ← TauCeti.Probability.cdf_chiSquaredMeasure_eq hν (Real.exp x), cdf_eq_real]
  refine measureReal_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hν] with u hu
  simp only [mem_preimage, mem_Iic]
  exact Real.log_le_iff_le_exp hu

/-- For `0 < ν`, the cumulative distribution function of `logChiSquaredMeasure ν` is continuous on
`ℝ`. -/
theorem continuous_cdf_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    Continuous (cdf (logChiSquaredMeasure ν)) := by
  let _ := isProbabilityMeasure_logChiSquaredMeasure hν
  exact Measure.continuous_cdf_of_noAtoms (logChiSquaredMeasure ν)

/-- **Standard Gaussian log-square law.** Pushing `gaussianReal 0 1` forward along
`x ↦ Real.log (x ^ 2)` yields `logChiSquaredMeasure 1`. -/
theorem gaussianReal_zero_one_map_log_sq :
    (gaussianReal 0 1).map (fun x : ℝ ↦ Real.log (x ^ 2)) = logChiSquaredMeasure 1 := by
  have hcomp : (fun x : ℝ ↦ Real.log (x ^ 2)) = Real.log ∘ fun x : ℝ ↦ x ^ 2 := rfl
  rw [hcomp, ← Measure.map_map Real.measurable_log (by fun_prop),
    TauCeti.Probability.gaussianReal_map_sq, chiSquaredMeasure_map_log zero_lt_one]

/-- If `X` has the standard Gaussian law `gaussianReal 0 1`, then `Real.log (X ^ 2)` has law
`logChiSquaredMeasure 1`. -/
theorem hasLaw_log_sq_of_hasLaw_gaussianReal_zero_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Real.log (X ω ^ 2)) (logChiSquaredMeasure 1) P := by
  have hmap : HasLaw (fun x : ℝ ↦ Real.log (x ^ 2)) (logChiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ Real.log (x ^ 2)).aemeasurable,
      gaussianReal_zero_one_map_log_sq⟩
  simpa [Function.comp_def] using hmap.comp hX

/-- Left-translating `logChiSquaredMeasure ν` by `c` shifts its Lebesgue density to
`z ↦ logChiSquaredPDFReal ν (z - c)`. -/
theorem logChiSquaredMeasure_map_add_left (ν c : ℝ) :
    (logChiSquaredMeasure ν).map (fun u ↦ c + u) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logChiSquaredPDFReal ν (z - c))) := by
  have hcomm : (fun u : ℝ ↦ c + u) = fun u : ℝ ↦ u + c := funext fun u ↦ add_comm c u
  rw [hcomm, logChiSquaredMeasure_def, Measure.map_add_right_withDensity]
  rfl

/-- Right-translating `logChiSquaredMeasure ν` by `c` shifts its Lebesgue density to
`z ↦ logChiSquaredPDFReal ν (z - c)`. -/
theorem logChiSquaredMeasure_map_add_right (ν c : ℝ) :
    (logChiSquaredMeasure ν).map (fun u ↦ u + c) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logChiSquaredPDFReal ν (z - c))) := by
  rw [logChiSquaredMeasure_def, Measure.map_add_right_withDensity]
  rfl

/-- **Variance-scaled Gaussian log-square location law (pushforward form).** For `0 < σSq`,
pushing `gaussianReal 0 σSq.toNNReal` forward along `r ↦ Real.log (r ^ 2)` equals the additive
location shift `(logChiSquaredMeasure 1).map (fun u ↦ Real.log σSq + u)`. -/
theorem gaussianReal_zero_map_log_sq_eq_map_add {σSq : ℝ} (hσ : 0 < σSq) :
    (gaussianReal 0 σSq.toNNReal).map (fun r : ℝ ↦ Real.log (r ^ 2)) =
      (logChiSquaredMeasure 1).map (fun u ↦ Real.log σSq + u) := by
  have hscale : gaussianReal 0 σSq.toNNReal =
      (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ √σSq * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal σSq hσ.le, Real.sq_sqrt hσ.le]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using
      measure_singleton (μ := gaussianReal 0 1) (0 : ℝ)
  have hae : ((fun r : ℝ ↦ Real.log (r ^ 2)) ∘ fun x : ℝ ↦ √σSq * x) =ᵐ[gaussianReal 0 1]
      ((fun u : ℝ ↦ Real.log σSq + u) ∘ fun x : ℝ ↦ Real.log (x ^ 2)) := by
    filter_upwards [hne] with x hx
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt hσ.le]
    exact Real.log_mul hσ.ne' (pow_ne_zero 2 hx)
  rw [hscale, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_congr hae,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_zero_one_map_log_sq]

/-- **Variance-scaled Gaussian log-square location law (density form).** For `0 < σSq`, pushing
`gaussianReal 0 σSq.toNNReal` forward along `r ↦ Real.log (r ^ 2)` yields Lebesgue measure on `ℝ`
weighted by the shifted density `z ↦ logChiSquaredPDFReal 1 (z - Real.log σSq)`. -/
theorem gaussianReal_zero_map_log_sq {σSq : ℝ} (hσ : 0 < σSq) :
    (gaussianReal 0 σSq.toNNReal).map (fun r : ℝ ↦ Real.log (r ^ 2)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (logChiSquaredPDFReal 1 (z - Real.log σSq))) := by
  rw [gaussianReal_zero_map_log_sq_eq_map_add hσ, logChiSquaredMeasure_map_add_left]

/-- If `X` has the centered Gaussian law `gaussianReal 0 σSq.toNNReal` with `0 < σSq`, then
`Real.log (X ^ 2)` has law `(logChiSquaredMeasure 1).map (fun u ↦ Real.log σSq + u)`. -/
theorem hasLaw_log_sq_of_hasLaw_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hX : HasLaw X (gaussianReal 0 σSq.toNNReal) P) :
    HasLaw (fun ω ↦ Real.log (X ω ^ 2))
      ((logChiSquaredMeasure 1).map (fun u ↦ Real.log σSq + u)) P := by
  have hmap : HasLaw (fun r : ℝ ↦ Real.log (r ^ 2))
      ((logChiSquaredMeasure 1).map (fun u ↦ Real.log σSq + u))
      (gaussianReal 0 σSq.toNNReal) :=
    ⟨(Real.measurable_log.comp (measurable_id.pow_const 2)).aemeasurable,
      gaussianReal_zero_map_log_sq_eq_map_add hσ⟩
  simpa [Function.comp_def] using hmap.comp hX

/-- **Pointwise Gaussian log-square Jacobian identity.** For `0 < σSq` and `r ≠ 0`,
`logChiSquaredPDFReal 1 (Real.log (r ^ 2) - Real.log σSq) = |r| * gaussianPDFReal 0 σSq.toNNReal r`.
-/
theorem logChiSquaredPDFReal_one_log_sq_sub {σSq r : ℝ} (hσ : 0 < σSq) (hr : r ≠ 0) :
    logChiSquaredPDFReal 1 (Real.log (r ^ 2) - Real.log σSq) =
      |r| * gaussianPDFReal 0 σSq.toNNReal r := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have habs : 0 < |r| := abs_pos.mpr hr
  have hsqrt : 0 < √σSq := Real.sqrt_pos.mpr hσ
  have hexp_diff : Real.exp (Real.log (r ^ 2) - Real.log σSq) = r ^ 2 / σSq := by
    rw [Real.exp_sub, Real.exp_log hr2, Real.exp_log hσ]
  have hhalf_log : (Real.log (r ^ 2) - Real.log σSq) / 2 = Real.log (|r| / √σSq) := by
    have hsq : (|r| / √σSq) ^ 2 = r ^ 2 / σSq := by
      rw [div_pow, sq_abs, Real.sq_sqrt hσ.le]
    rw [← Real.log_div hr2.ne' hσ.ne', ← hsq, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [logChiSquaredPDFReal_one, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal σSq hσ.le, sub_zero, hexp_diff, sub_div, hhalf_log, Real.exp_sub,
    Real.exp_log (div_pos habs hsqrt), Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
  have hdiv : -(r ^ 2) / (2 * σSq) = -(r ^ 2 / σSq / 2) := by ring
  rw [hdiv, Real.exp_neg]
  field_simp [hsqrt.ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
    (Real.exp_pos (r ^ 2 / σSq / 2)).ne']

/-! ### 4. Moment-generating function, cumulants, mean, variance, and witnesses -/

/-- For `0 < ν`, `t` belongs to `integrableExpSet id (logChiSquaredMeasure ν)` iff `-ν / 2 < t`. -/
theorem mem_integrableExpSet_id_logChiSquaredMeasure_iff {ν t : ℝ} (hν : 0 < ν) :
    t ∈ integrableExpSet id (logChiSquaredMeasure ν) ↔ -ν / 2 < t := by
  rw [integrableExpSet, mem_ofPred_eq, ← chiSquaredMeasure_map_log hν,
    integrable_map_measure (by fun_prop) Real.measurable_log.aemeasurable]
  simp only [id_eq, Function.comp_def]
  have hae : (fun u : ℝ ↦ Real.exp (t * Real.log u))
      =ᵐ[TauCeti.Probability.chiSquaredMeasure ν] fun u : ℝ ↦ u ^ t := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hν] with u hu
    rw [Real.rpow_def_of_pos hu, mul_comm]
  rw [integrable_congr hae, TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hν t,
    neg_div]

/-- For `0 < ν`, the exact exponential-integrability domain of `logChiSquaredMeasure ν` is
`Set.Ioi (-ν / 2)`. -/
@[simp]
theorem integrableExpSet_id_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    integrableExpSet id (logChiSquaredMeasure ν) = Ioi (-ν / 2) := by
  ext t
  exact mem_integrableExpSet_id_logChiSquaredMeasure_iff hν

private lemma zero_mem_interior_integrableExpSet_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    (0 : ℝ) ∈ interior (integrableExpSet id (logChiSquaredMeasure ν)) := by
  rw [integrableExpSet_id_logChiSquaredMeasure hν, interior_Ioi, mem_Ioi]
  linarith

/-- The identity belongs to `Lᵖ(logChiSquaredMeasure ν)` for every `ν : ℝ` and finite `p : ℝ≥0`. -/
theorem memLp_id_logChiSquaredMeasure (ν : ℝ) (p : ℝ≥0) :
    MemLp id p (logChiSquaredMeasure ν) := by
  rcases le_or_gt ν 0 with hν | hν
  · simp [logChiSquaredMeasure_of_nonpos hν]
  · exact memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_logChiSquaredMeasure hν) p

/-- **Moment-generating function of `logChiSquaredMeasure ν`.** For `0 < ν` and `-ν / 2 < t`,
`mgf id (logChiSquaredMeasure ν) t = 2 ^ t * Γ(ν / 2 + t) / Γ(ν / 2)`. -/
theorem mgf_id_logChiSquaredMeasure {ν t : ℝ} (hν : 0 < ν) (ht : -ν / 2 < t) :
    mgf id (logChiSquaredMeasure ν) t = 2 ^ t * Real.Gamma (ν / 2 + t) / Real.Gamma (ν / 2) := by
  rw [mgf, ← chiSquaredMeasure_map_log hν,
    integral_map Real.measurable_log.aemeasurable (by fun_prop)]
  simp only [id_eq]
  have hae : (fun u : ℝ ↦ Real.exp (t * Real.log u))
      =ᵐ[TauCeti.Probability.chiSquaredMeasure ν] fun u : ℝ ↦ u ^ t := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hν] with u hu
    rw [Real.rpow_def_of_pos hu, mul_comm]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hν (by linarith)]

/-- **Cumulant-generating function of `logChiSquaredMeasure ν`.** For `0 < ν` and `-ν / 2 < t`,
`cgf id (logChiSquaredMeasure ν) t = t * log 2 + log Γ(ν / 2 + t) - log Γ(ν / 2)`. -/
theorem cgf_id_logChiSquaredMeasure {ν t : ℝ} (hν : 0 < ν) (ht : -ν / 2 < t) :
    cgf id (logChiSquaredMeasure ν) t =
      t * Real.log 2 + Real.log (Real.Gamma (ν / 2 + t)) - Real.log (Real.Gamma (ν / 2)) := by
  have hΓt : 0 < Real.Gamma (ν / 2 + t) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ0 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  have h2t : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos two_pos t
  rw [cgf, mgf_id_logChiSquaredMeasure hν ht, Real.log_div (mul_pos h2t hΓt).ne' hΓ0.ne',
    Real.log_mul h2t.ne' hΓt.ne', Real.log_rpow two_pos]

private lemma hasDerivAt_cgf_logChiSquaredMeasure {ν t : ℝ} (hν : 0 < ν) (ht : -ν / 2 < t) :
    HasDerivAt (cgf id (logChiSquaredMeasure ν)) (Real.digamma (ν / 2 + t) + Real.log 2) t := by
  have hreg : ∀ m : ℕ, ν / 2 + t ≠ -(m : ℝ) := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlogΓ : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (ν / 2 + u)))
      (Real.digamma (ν / 2 + t)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma hreg).comp t ((hasDerivAt_id t).const_add (ν / 2))
  have hraw : HasDerivAt
      (fun u : ℝ ↦
        u * Real.log 2 + Real.log (Real.Gamma (ν / 2 + u)) - Real.log (Real.Gamma (ν / 2)))
      (Real.digamma (ν / 2 + t) + Real.log 2) t := by
    refine (((hasDerivAt_id t).mul_const (Real.log 2)).add hlogΓ |>.sub_const
      (Real.log (Real.Gamma (ν / 2)))).congr_deriv ?_
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact cgf_id_logChiSquaredMeasure hν hu

/-- **Mean of `logChiSquaredMeasure ν`.** For `0 < ν`,
`∫ x, x ∂logChiSquaredMeasure ν = digamma (ν / 2) + log 2`. -/
theorem integral_id_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    ∫ x, x ∂logChiSquaredMeasure ν = Real.digamma (ν / 2) + Real.log 2 := by
  let _ := isProbabilityMeasure_logChiSquaredMeasure hν
  have h0 := deriv_cgf_zero (zero_mem_interior_integrableExpSet_logChiSquaredMeasure hν)
  have hd := hasDerivAt_cgf_logChiSquaredMeasure hν (by linarith : -ν / 2 < (0 : ℝ))
  simpa only [hd.deriv, add_zero, id_eq, probReal_univ, div_one] using h0.symm

/-- At one degree of freedom (`ν = 1`), the mean of `logChiSquaredMeasure 1` equals
`-γ - log 2`, where `γ` is the Euler–Mascheroni constant. -/
theorem integral_id_logChiSquaredMeasure_one :
    ∫ x, x ∂logChiSquaredMeasure 1 = -Real.eulerMascheroniConstant - Real.log 2 := by
  rw [integral_id_logChiSquaredMeasure zero_lt_one, Real.digamma_one_half]
  ring

/-- At two degrees of freedom (`ν = 2`), the mean of `logChiSquaredMeasure 2` equals
`-γ + log 2`. -/
theorem integral_id_logChiSquaredMeasure_two :
    ∫ x, x ∂logChiSquaredMeasure 2 = -Real.eulerMascheroniConstant + Real.log 2 := by
  rw [integral_id_logChiSquaredMeasure two_pos, show (2 : ℝ) / 2 = 1 by norm_num, Real.digamma_one]

/-- **Variance of `logChiSquaredMeasure ν`.** For `0 < ν`,
`variance id (logChiSquaredMeasure ν) = polygamma 1 (ν / 2)`. -/
theorem variance_id_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    variance id (logChiSquaredMeasure ν) = Real.polygamma 1 (ν / 2) := by
  let _ := isProbabilityMeasure_logChiSquaredMeasure hν
  have hzero := zero_mem_interior_integrableExpSet_logChiSquaredMeasure hν
  have hfirst : deriv (cgf id (logChiSquaredMeasure ν)) =ᶠ[𝓝 0]
      fun t ↦ Real.digamma (ν / 2 + t) + Real.log 2 := by
    filter_upwards [Ioi_mem_nhds (by linarith : -ν / 2 < (0 : ℝ))] with t ht
    exact (hasDerivAt_cgf_logChiSquaredMeasure hν ht).deriv
  have hdiff : DifferentiableAt ℝ Real.digamma (ν / 2) := by
    rw [← funext Real.polygamma_zero]
    exact Real.differentiableAt_polygamma 0 fun k ↦ by
      linarith [half_pos hν, Nat.cast_nonneg (α := ℝ) k]
  have hdig : HasDerivAt Real.digamma (Real.polygamma 1 (ν / 2)) (ν / 2 + 0) := by
    rw [add_zero, Real.polygamma_one]
    exact hdiff.hasDerivAt
  have hsecond : HasDerivAt (fun t : ℝ ↦ Real.digamma (ν / 2 + t) + Real.log 2)
      (Real.polygamma 1 (ν / 2)) 0 := by
    have hcomp := (hdig.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (ν / 2))).add_const
      (Real.log 2)
    simpa only [Function.comp_def, mul_one] using hcomp
  calc
    variance id (logChiSquaredMeasure ν)
        = iteratedDeriv 2 (cgf id (logChiSquaredMeasure ν)) 0 := by
          rw [iteratedDeriv_two_cgf_eq_integral hzero, deriv_cgf_zero hzero,
            variance_eq_integral aemeasurable_id]
          simp
    _ = Real.polygamma 1 (ν / 2) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst.deriv_eq, hsecond.deriv]

/-- At one degree of freedom (`ν = 1`), the variance of `logChiSquaredMeasure 1` equals
`π ^ 2 / 2`. -/
theorem variance_id_logChiSquaredMeasure_one :
    variance id (logChiSquaredMeasure 1) = Real.pi ^ 2 / 2 := by
  rw [variance_id_logChiSquaredMeasure zero_lt_one, Real.polygamma_one_one_half]

/-- At two degrees of freedom (`ν = 2`), the variance of `logChiSquaredMeasure 2` equals
`π ^ 2 / 6`. -/
theorem variance_id_logChiSquaredMeasure_two :
    variance id (logChiSquaredMeasure 2) = Real.pi ^ 2 / 6 := by
  rw [variance_id_logChiSquaredMeasure two_pos, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.polygamma_one_one]

section MomentsHasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with law `logChiSquaredMeasure ν` (`0 < ν`) has mean
`digamma (ν / 2) + log 2`. -/
theorem integral_of_hasLaw_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν)
    (hX : HasLaw X (logChiSquaredMeasure ν) P) :
    ∫ ω, X ω ∂P = Real.digamma (ν / 2) + Real.log 2 := by
  rw [hX.integral_eq, integral_id_logChiSquaredMeasure hν]

/-- A random variable with law `logChiSquaredMeasure ν` (`0 < ν`) has variance
`polygamma 1 (ν / 2)`. -/
theorem variance_of_hasLaw_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν)
    (hX : HasLaw X (logChiSquaredMeasure ν) P) :
    variance X P = Real.polygamma 1 (ν / 2) := by
  rw [hX.variance_eq, variance_id_logChiSquaredMeasure hν]

end MomentsHasLaw

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: there exists `ν : ℝ` (namely `ν = 1`) for which
`logChiSquaredMeasure ν` is a probability measure with `0` in the interior of its
exponential-integrability domain. -/
theorem exists_isProbabilityMeasure_logChiSquaredMeasure :
    ∃ ν : ℝ, IsProbabilityMeasure (logChiSquaredMeasure ν) ∧
      (0 : ℝ) ∈ interior (integrableExpSet id (logChiSquaredMeasure ν)) :=
  ⟨1, isProbabilityMeasure_logChiSquaredMeasure zero_lt_one,
    zero_mem_interior_integrableExpSet_logChiSquaredMeasure zero_lt_one⟩

/-- Parameter-sharpness witness: `logChiSquaredMeasure 0` is not a probability measure. -/
theorem not_isProbabilityMeasure_logChiSquaredMeasure_zero :
    ¬ IsProbabilityMeasure (logChiSquaredMeasure 0) := by
  rw [isProbabilityMeasure_logChiSquaredMeasure_iff]
  exact lt_irrefl 0

/-- Pushforward-sharpness witness at `ν = 0`: `chiSquaredMeasure 0 = Measure.dirac 0` pushes forward
under `Real.log` to a probability measure, hence does not equal `logChiSquaredMeasure 0 = 0`. -/
theorem chiSquaredMeasure_zero_map_log_ne_logChiSquaredMeasure_zero :
    (TauCeti.Probability.chiSquaredMeasure 0).map Real.log ≠ logChiSquaredMeasure 0 := by
  intro h
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 0) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure le_rfl
  have hp : IsProbabilityMeasure (logChiSquaredMeasure 0) :=
    h ▸ (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr inferInstance
  exact not_isProbabilityMeasure_logChiSquaredMeasure_zero hp

/-- Boundary-sharpness witness for the exponential-integrability domain: for every `0 < ν`, the
left endpoint `t = -ν / 2` does not belong to `integrableExpSet id (logChiSquaredMeasure ν)`. -/
theorem neg_div_two_notMem_integrableExpSet_id_logChiSquaredMeasure {ν : ℝ} (hν : 0 < ν) :
    -ν / 2 ∉ integrableExpSet id (logChiSquaredMeasure ν) := by
  rw [mem_integrableExpSet_id_logChiSquaredMeasure_iff hν]
  exact lt_irrefl _

/-- Concrete boundary-sharpness witness at `ν = 1`: `t = -1 / 2` is not in
`integrableExpSet id (logChiSquaredMeasure 1)`. -/
theorem neg_one_half_notMem_integrableExpSet_id_logChiSquaredMeasure_one :
    -(1 / 2 : ℝ) ∉ integrableExpSet id (logChiSquaredMeasure 1) := by
  simpa only [neg_div] using
    neg_div_two_notMem_integrableExpSet_id_logChiSquaredMeasure zero_lt_one

end ProbabilityTheory
