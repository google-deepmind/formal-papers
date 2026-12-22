/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogitNormal.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.LogNormal.Scaling
import TauCeti.Probability.Distributions.LogitNormal.PDF

/-!
# The Four-Parameter Johnson $S_B$ Distribution and Its Lognormal Limits

This module develops the four-parameter Johnson $S_B$ family on $\mathbb{R}$ introduced by
N. L. Johnson (*Biometrika* 36, 1949), together with the three-parameter shifted lognormal
family, reciprocal-normal and lognormal-to-$S_B$ identities (Wicksell 1917; Johnson 1949),
long-tailedness of the lognormal distribution, and the classical embedded-model limit and
reparametrized log-likelihood derivative as the upper bound goes to $+\infty$ (R. Cheng,
*Non-Standard Parametric Statistical Inference*, 2017).

## Main declarations

* `ProbabilityTheory.johnsonSBPDFReal`, `ProbabilityTheory.johnsonSBPDF`,
  `ProbabilityTheory.johnsonSBMeasure`: the four-parameter Johnson $S_B$ Lebesgue density and
  Borel probability measure (defaulting to zero when $\delta \le 0$ or $\lambda \le 0$), with
  normalization, support, CDF, `HasLaw` characterization, and positive multiplicative scaling.
* `ProbabilityTheory.shiftedLogNormalPDFReal`, `ProbabilityTheory.shiftedLogNormalPDF`,
  `ProbabilityTheory.shiftedLogNormalMeasure`: the three-parameter shifted lognormal density and
  probability measure on $(\xi, \infty)$.
* `ProbabilityTheory.logNormalMeasure_map_inv`, `ProbabilityTheory.HasLaw.inv_logNormalMeasure`,
  `ProbabilityTheory.map_inv_add_logNormalMeasure`,
  `ProbabilityTheory.HasLaw.inv_add_logNormalMeasure`: reciprocal closure of the two-parameter
  lognormal family and the reciprocal-sum bridge to Johnson $S_B$.
* `ProbabilityTheory.isLongTailed_cdf_logNormalMeasure`: long-tailedness of every nondegenerate
  lognormal CDF via Mills' ratio.
* `ProbabilityTheory.tendsto_johnsonSBPDFReal_shiftedLogNormalPDFReal`,
  `ProbabilityTheory.tendsto_cdf_johnsonSBMeasure_shiftedLogNormalMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_johnsonSBMeasure_shiftedLogNormalMeasure`,
  `ProbabilityTheory.sbReparamLogLik`, `ProbabilityTheory.hasDerivAt_sbReparamLogLik_zero`,
  `ProbabilityTheory.tendsto_sbReparamLogLik_atZero`: pointwise density convergence, CDF and weak
  convergence of Johnson $S_B$ to the three-parameter lognormal law as $\alpha \to 0^+$, and
  regularity of Cheng's reparametrized log-likelihood at $\alpha = 0$.
* `ProbabilityTheory.exists_johnsonSBMeasure_isProbabilityMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_johnsonSBMeasure_nonpos_shape`,
  `ProbabilityTheory.not_isProbabilityMeasure_johnsonSBMeasure_nonpos_scale`: non-vacuity and
  parameter-sharpness witnesses.

## References

* Jan-Hendrik Lorenz, Florian Wörz, *Towards an Understanding of Long-Tailed Runtimes of SLS
  Algorithms*, arXiv:2210.13159 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Four-parameter Johnson $S_B$ density and measure -/

/-- The real-valued four-parameter Johnson $S_B$ density on `ℝ`. It vanishes unless `0 < δ`,
`0 < lam`, and `x ∈ Ioo ξ (ξ + lam)`. -/
def johnsonSBPDFReal (γ δ lam ξ x : ℝ) : ℝ :=
  if 0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam then
    (Real.sqrt (2 * Real.pi))⁻¹ * ((lam * δ) / ((x - ξ) * (ξ + lam - x))) *
      Real.exp (-(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2)
  else 0

/-- The extended-nonnegative four-parameter Johnson $S_B$ density. -/
def johnsonSBPDF (γ δ lam ξ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (johnsonSBPDFReal γ δ lam ξ x)

/-- The four-parameter Johnson $S_B$ law on `ℝ`, realized as the affine image `u ↦ ξ + lam * u`
of `TauCeti.Probability.logitNormalMeasure (-γ / δ) (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))` when
`0 < δ` and `0 < lam`, and the zero measure otherwise. -/
def johnsonSBMeasure (γ δ lam ξ : ℝ) : Measure ℝ :=
  if 0 < δ ∧ 0 < lam then
    (TauCeti.Probability.logitNormalMeasure (-γ / δ) (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))).map
      (fun u ↦ ξ + lam * u)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.johnsonSBPDFReal`. -/
theorem johnsonSBPDFReal_def (γ δ lam ξ x : ℝ) :
    johnsonSBPDFReal γ δ lam ξ x =
      if 0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam then
        (Real.sqrt (2 * Real.pi))⁻¹ * ((lam * δ) / ((x - ξ) * (ξ + lam - x))) *
          Real.exp (-(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2)
      else 0 := by rfl

/-- Definitional unfolding of `ProbabilityTheory.johnsonSBPDF`. -/
theorem johnsonSBPDF_def (γ δ lam ξ x : ℝ) :
    johnsonSBPDF γ δ lam ξ x = ENNReal.ofReal (johnsonSBPDFReal γ δ lam ξ x) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.johnsonSBMeasure`. -/
theorem johnsonSBMeasure_def (γ δ lam ξ : ℝ) :
    johnsonSBMeasure γ δ lam ξ =
      if 0 < δ ∧ 0 < lam then
        (TauCeti.Probability.logitNormalMeasure (-γ / δ)
          (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))).map (fun u ↦ ξ + lam * u)
      else 0 := by rfl

/-- Explicit formula for `johnsonSBPDFReal` on the open support interval `(ξ, ξ + lam)` when
`0 < δ` and `0 < lam`. -/
@[simp]
theorem johnsonSBPDFReal_of_mem {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hx : x ∈ Ioo ξ (ξ + lam)) :
    johnsonSBPDFReal γ δ lam ξ x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((lam * δ) / ((x - ξ) * (ξ + lam - x))) *
        Real.exp (-(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2) := by
  rw [johnsonSBPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hδ, hlam, hx.1, hx.2⟩).elim)]

/-- `johnsonSBPDFReal` vanishes outside the open interval `(ξ, ξ + lam)`. -/
@[simp]
theorem johnsonSBPDFReal_of_notMem {γ δ lam ξ x : ℝ} (hx : x ∉ Ioo ξ (ξ + lam)) :
    johnsonSBPDFReal γ δ lam ξ x = 0 := by
  rw [johnsonSBPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ (hx ⟨h.2.2.1, h.2.2.2⟩).elim)]

/-- `johnsonSBPDFReal` vanishes when the shape parameter `δ` is nonpositive. -/
@[simp]
theorem johnsonSBPDFReal_of_nonpos_shape {γ δ lam ξ x : ℝ} (hδ : δ ≤ 0) :
    johnsonSBPDFReal γ δ lam ξ x = 0 := by
  rw [johnsonSBPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr hδ) h.1).elim)]

/-- `johnsonSBPDFReal` vanishes when the scale parameter `lam` is nonpositive. -/
theorem johnsonSBPDFReal_of_nonpos_scale {γ δ lam ξ x : ℝ} (hlam : lam ≤ 0) :
    johnsonSBPDFReal γ δ lam ξ x = 0 := by
  rw [johnsonSBPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr hlam) h.2.1).elim)]

/-- `johnsonSBPDFReal` is nonnegative everywhere on `ℝ`. -/
theorem johnsonSBPDFReal_nonneg (γ δ lam ξ x : ℝ) : 0 ≤ johnsonSBPDFReal γ δ lam ξ x := by
  rw [johnsonSBPDFReal_def]
  split_ifs with h
  · obtain ⟨hδ, hlam, hx₁, hx₂⟩ := h
    have h1 : 0 < x - ξ := sub_pos.mpr hx₁
    have h2 : 0 < ξ + lam - x := sub_pos.mpr hx₂
    positivity
  · exact le_rfl

/-- `johnsonSBPDFReal` is strictly positive on `(ξ, ξ + lam)` whenever `0 < δ` and `0 < lam`. -/
theorem johnsonSBPDFReal_pos {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hx : x ∈ Ioo ξ (ξ + lam)) : 0 < johnsonSBPDFReal γ δ lam ξ x := by
  rw [johnsonSBPDFReal_of_mem hδ hlam hx]
  have h1 : 0 < x - ξ := sub_pos.mpr hx.1
  have h2 : 0 < ξ + lam - x := sub_pos.mpr hx.2
  positivity

/-- The real Johnson $S_B$ density is Borel measurable. -/
@[fun_prop]
theorem measurable_johnsonSBPDFReal (γ δ lam ξ : ℝ) :
    Measurable (johnsonSBPDFReal γ δ lam ξ) := by
  have h : johnsonSBPDFReal γ δ lam ξ = fun x ↦
      if 0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam then
        (Real.sqrt (2 * Real.pi))⁻¹ * ((lam * δ) / ((x - ξ) * (ξ + lam - x))) *
          Real.exp (-(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2)
      else 0 := by
    ext x
    exact johnsonSBPDFReal_def γ δ lam ξ x
  rw [h]
  by_cases hp : 0 < δ ∧ 0 < lam
  · simp_rw [show ∀ x : ℝ, (0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam) ↔ x ∈ Ioo ξ (ξ + lam) by
      intro x; exact ⟨fun h' ↦ ⟨h'.2.2.1, h'.2.2.2⟩, fun hx ↦ ⟨hp.1, hp.2, hx.1, hx.2⟩⟩]
    exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  · have hzero : (fun x : ℝ ↦
        if 0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam then
          (Real.sqrt (2 * Real.pi))⁻¹ * ((lam * δ) / ((x - ξ) * (ξ + lam - x))) *
            Real.exp (-(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2)
        else 0) = fun _ ↦ 0 := by
      ext x
      exact ite_eq_right_iff.mpr (fun h' ↦ (hp ⟨h'.1, h'.2.1⟩).elim)
    rw [hzero]
    exact measurable_const

/-- The `ℝ≥0∞`-valued Johnson $S_B$ density is Borel measurable. -/
@[fun_prop]
theorem measurable_johnsonSBPDF (γ δ lam ξ : ℝ) : Measurable (johnsonSBPDF γ δ lam ξ) := by
  have h : johnsonSBPDF γ δ lam ξ = fun x ↦ ENNReal.ofReal (johnsonSBPDFReal γ δ lam ξ x) := by
    ext x
    exact johnsonSBPDF_def γ δ lam ξ x
  rw [h]
  exact (measurable_johnsonSBPDFReal γ δ lam ξ).ennreal_ofReal

/-- Taking `ENNReal.toReal` of `johnsonSBPDF` recovers `johnsonSBPDFReal`. -/
@[simp]
theorem toReal_johnsonSBPDF (γ δ lam ξ x : ℝ) :
    (johnsonSBPDF γ δ lam ξ x).toReal = johnsonSBPDFReal γ δ lam ξ x := by
  rw [johnsonSBPDF_def, ENNReal.toReal_ofReal (johnsonSBPDFReal_nonneg γ δ lam ξ x)]

/-- Explicit pushforward presentation of `johnsonSBMeasure` when `0 < δ` and `0 < lam`. -/
theorem johnsonSBMeasure_of_pos {γ δ lam ξ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    johnsonSBMeasure γ δ lam ξ =
      (TauCeti.Probability.logitNormalMeasure (-γ / δ) (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))).map
        (fun u ↦ ξ + lam * u) := by
  rw [johnsonSBMeasure_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hδ, hlam⟩).elim)]

/-- `johnsonSBMeasure` equals the zero measure when `δ ≤ 0` or `lam ≤ 0`. -/
theorem johnsonSBMeasure_of_nonpos {γ δ lam ξ : ℝ} (h : δ ≤ 0 ∨ lam ≤ 0) :
    johnsonSBMeasure γ δ lam ξ = 0 := by
  rw [johnsonSBMeasure_def]
  refine ite_eq_right_iff.mpr (fun hp ↦ ?_)
  exfalso
  rcases h with hδ' | hlam'
  · exact (not_lt.mpr hδ') hp.1
  · exact (not_lt.mpr hlam') hp.2

/-- `johnsonSBMeasure` equals `0` when `δ ≤ 0`. -/
@[simp]
theorem johnsonSBMeasure_of_nonpos_shape {γ δ lam ξ : ℝ} (hδ : δ ≤ 0) :
    johnsonSBMeasure γ δ lam ξ = 0 :=
  johnsonSBMeasure_of_nonpos (Or.inl hδ)

/-- `johnsonSBMeasure` equals `0` when `lam ≤ 0`. -/
@[simp]
theorem johnsonSBMeasure_of_nonpos_scale {γ δ lam ξ : ℝ} (hlam : lam ≤ 0) :
    johnsonSBMeasure γ δ lam ξ = 0 :=
  johnsonSBMeasure_of_nonpos (Or.inr hlam)

/-- Whenever `0 < δ` and `0 < lam`, `johnsonSBMeasure γ δ lam ξ` is a probability measure. -/
theorem isProbabilityMeasure_johnsonSBMeasure {γ δ lam ξ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    IsProbabilityMeasure (johnsonSBMeasure γ δ lam ξ) := by
  rw [johnsonSBMeasure_of_pos hδ hlam]
  infer_instance

/-- `johnsonSBMeasure γ δ lam ξ` is a probability measure if and only if `0 < δ` and `0 < lam`. -/
theorem isProbabilityMeasure_johnsonSBMeasure_iff (γ δ lam ξ : ℝ) :
    IsProbabilityMeasure (johnsonSBMeasure γ δ lam ξ) ↔ 0 < δ ∧ 0 < lam := by
  constructor
  · intro hprob
    by_contra h
    have hnonpos : δ ≤ 0 ∨ lam ≤ 0 := by
      by_contra h'
      push Not at h'
      exact h h'
    rw [johnsonSBMeasure_of_nonpos hnonpos] at hprob
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hprob
    have hzero : (0 : ℝ≥0∞) = 1 := hone
    exact zero_ne_one hzero
  · rintro ⟨hδ, hlam⟩
    exact isProbabilityMeasure_johnsonSBMeasure hδ hlam

/-- Almost every sample under `johnsonSBMeasure γ δ lam ξ` lies in `(ξ, ξ + lam)`. -/
theorem ae_mem_Ioo_johnsonSBMeasure (γ δ lam ξ : ℝ) :
    ∀ᵐ x ∂johnsonSBMeasure γ δ lam ξ, x ∈ Ioo ξ (ξ + lam) := by
  by_cases hp : 0 < δ ∧ 0 < lam
  · rw [johnsonSBMeasure_of_pos hp.1 hp.2]
    refine (ae_map_iff ((measurable_const_add ξ).comp (measurable_const_mul lam)).aemeasurable
      measurableSet_Ioo).mpr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_logitNormalMeasure (-γ / δ)
      (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))] with u hu
    dsimp only [Function.comp_apply]
    exact ⟨by nlinarith [hp.2, hu.1], by nlinarith [hp.2, hu.2]⟩
  · have hnonpos : δ ≤ 0 ∨ lam ≤ 0 := by
      by_contra h'
      push Not at h'
      exact hp h'
    rw [johnsonSBMeasure_of_nonpos hnonpos]
    simp

private lemma affineDensity_logitNormalPDF_eq {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    TauCeti.Probability.affineDensity ξ lam
      (TauCeti.Probability.logitNormalPDF (-γ / δ) (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _))) x =
      johnsonSBPDF γ δ lam ξ x := by
  rw [TauCeti.Probability.affineDensity_apply, TauCeti.Probability.logitNormalPDF_eq_ofReal,
    johnsonSBPDF_def, abs_of_pos hlam, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
  congr 1
  by_cases hx : x ∈ Ioo ξ (ξ + lam)
  · have hu : (x - ξ) / lam ∈ Ioo 0 1 := by
      constructor
      · exact div_pos (sub_pos.mpr hx.1) hlam
      · rw [div_lt_one hlam]
        linarith [hx.2]
    have h1u : 1 - (x - ξ) / lam = (ξ + lam - x) / lam := by
      field_simp [hlam.ne']
      ring
    have hratio : ((x - ξ) / lam) / (1 - (x - ξ) / lam) = (x - ξ) / (ξ + lam - x) := by
      rw [h1u, div_div_div_cancel_right₀ hlam.ne']
    have hsqrt : √(2 * π * ((δ⁻¹) ^ 2 : ℝ)) = δ⁻¹ * √(2 * π) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hδ.le), mul_comm]
    have hexp_arg : -(Real.log ((x - ξ) / (ξ + lam - x)) - (-γ / δ)) ^ 2 / (2 * (δ⁻¹) ^ 2) =
        -(γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) ^ 2 / 2 := by
      field_simp [hδ.ne']
      ring
    rw [TauCeti.Probability.logitNormalPDFReal_of_mem hu, johnsonSBPDFReal_of_mem hδ hlam hx,
      gaussianPDFReal_def]
    simp only [NNReal.coe_mk]
    rw [hratio, h1u, hsqrt, hexp_arg]
    field_simp [hδ.ne', hlam.ne', (sub_pos.mpr hx.1).ne', (sub_pos.mpr hx.2).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']
  · have hu : (x - ξ) / lam ∉ Ioo 0 1 := by
      rintro ⟨h0, h1⟩
      rw [lt_div_iff₀ hlam, zero_mul] at h0
      rw [div_lt_one hlam] at h1
      exact hx ⟨by linarith, by linarith⟩
    rw [TauCeti.Probability.logitNormalPDFReal_of_notMem hu, johnsonSBPDFReal_of_notMem hx,
      mul_zero]

/-- The Johnson $S_B$ law has Lebesgue density `johnsonSBPDF γ δ lam ξ` everywhere on parameter
space (both sides equal `0` when `δ ≤ 0` or `lam ≤ 0`). -/
theorem johnsonSBMeasure_eq_withDensity (γ δ lam ξ : ℝ) :
    johnsonSBMeasure γ δ lam ξ = volume.withDensity (johnsonSBPDF γ δ lam ξ) := by
  by_cases hp : 0 < δ ∧ 0 < lam
  · have hv : NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _) ≠ 0 := by
      intro h
      have : (δ⁻¹) ^ 2 = 0 := congrArg NNReal.toReal h
      exact (pow_ne_zero 2 (inv_ne_zero hp.1.ne')) this
    rw [johnsonSBMeasure_of_pos hp.1 hp.2,
      TauCeti.Probability.logitNormalMeasure_eq_withDensity (-γ / δ) hv,
      TauCeti.Probability.map_affine_withDensity_volume _ hp.2.ne']
    congr 1
    ext x
    exact affineDensity_logitNormalPDF_eq hp.1 hp.2
  · have hnonpos : δ ≤ 0 ∨ lam ≤ 0 := by
      by_contra h'
      push Not at h'
      exact hp h'
    have hzero : johnsonSBPDF γ δ lam ξ = 0 := by
      ext x
      rw [johnsonSBPDF_def]
      rcases hnonpos with hδ | hlam
      · simp [johnsonSBPDFReal_of_nonpos_shape hδ]
      · simp [johnsonSBPDFReal_of_nonpos_scale hlam]
    rw [johnsonSBMeasure_of_nonpos hnonpos, hzero, withDensity_zero]

/-- Every `johnsonSBMeasure` has no atoms. -/
theorem nullSingletonClass_johnsonSBMeasure (γ δ lam ξ : ℝ) :
    NullSingletonClass (johnsonSBMeasure γ δ lam ξ) := by
  rw [johnsonSBMeasure_eq_withDensity]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- For `x ≤ ξ`, the Johnson $S_B$ CDF vanishes. -/
@[simp]
theorem cdf_johnsonSBMeasure_of_le {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hx : x ≤ ξ) :
    cdf (johnsonSBMeasure γ δ lam ξ) x = 0 := by
  rw [johnsonSBMeasure_of_pos hδ hlam,
    TauCeti.Probability.cdf_map_affine_of_pos hlam x,
    TauCeti.Probability.cdf_logitNormalMeasure_of_nonpos]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hlam.le

/-- For `ξ + lam ≤ x`, the Johnson $S_B$ CDF equals `1`. -/
@[simp]
theorem cdf_johnsonSBMeasure_of_ge {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hx : ξ + lam ≤ x) :
    cdf (johnsonSBMeasure γ δ lam ξ) x = 1 := by
  rw [johnsonSBMeasure_of_pos hδ hlam,
    TauCeti.Probability.cdf_map_affine_of_pos hlam x,
    TauCeti.Probability.cdf_logitNormalMeasure_of_one_le]
  rw [le_div_iff₀ hlam, one_mul]
  linarith

/-- Inside `(ξ, ξ + lam)`, the Johnson $S_B$ CDF equals the standard normal CDF evaluated at
`γ + δ * Real.log ((x - ξ) / (ξ + lam - x))`. -/
theorem cdf_johnsonSBMeasure_of_mem {γ δ lam ξ x : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hx : x ∈ Ioo ξ (ξ + lam)) :
    cdf (johnsonSBMeasure γ δ lam ξ) x =
      cdf (gaussianReal 0 1) (γ + δ * Real.log ((x - ξ) / (ξ + lam - x))) := by
  have hu : (x - ξ) / lam ∈ Ioo 0 1 := by
    refine ⟨div_pos (sub_pos.mpr hx.1) hlam, ?_⟩
    rw [div_lt_one hlam]
    linarith [hx.2]
  have h1u : 1 - (x - ξ) / lam = (ξ + lam - x) / lam := by
    field_simp [hlam.ne']
    ring
  have hratio : ((x - ξ) / lam) / (1 - (x - ξ) / lam) = (x - ξ) / (ξ + lam - x) := by
    rw [h1u, div_div_div_cancel_right₀ hlam.ne']
  have hv : NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h
    have : (δ⁻¹) ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (inv_ne_zero hδ.ne')) this
  have hstd : (Real.log ((x - ξ) / (ξ + lam - x)) - (-γ / δ)) / √(((δ⁻¹) ^ 2 : ℝ)) =
      γ + δ * Real.log ((x - ξ) / (ξ + lam - x)) := by
    rw [Real.sqrt_sq (inv_nonneg.mpr hδ.le)]
    field_simp [hδ.ne']
    ring
  rw [johnsonSBMeasure_of_pos hδ hlam,
    TauCeti.Probability.cdf_map_affine_of_pos hlam x,
    TauCeti.Probability.cdf_logitNormalMeasure hu, hratio,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-γ / δ) hv]
  simp only [NNReal.coe_mk]
  rw [hstd]

/-- Piecewise formula for the four-parameter Johnson $S_B$ CDF on `ℝ`. -/
theorem cdf_johnsonSBMeasure_eq {γ δ lam ξ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (x : ℝ) :
    cdf (johnsonSBMeasure γ δ lam ξ) x =
      if x ≤ ξ then 0
      else if x < ξ + lam then
        cdf (gaussianReal 0 1) (γ + δ * Real.log ((x - ξ) / (ξ + lam - x)))
      else 1 := by
  split_ifs with h1 h2
  · exact cdf_johnsonSBMeasure_of_le hδ hlam h1
  · exact cdf_johnsonSBMeasure_of_mem hδ hlam ⟨lt_of_not_ge h1, h2⟩
  · exact cdf_johnsonSBMeasure_of_ge hδ hlam (le_of_not_gt h2)

/-- A variable with law `johnsonSBMeasure γ δ lam ξ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_johnsonSBMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γ δ lam ξ : ℝ} (hX : HasLaw X (johnsonSBMeasure γ δ lam ξ) P) :
    HasPDF X P volume :=
  HasLaw.hasPDF
    (by rwa [← johnsonSBMeasure_eq_withDensity])
    (measurable_johnsonSBPDF γ δ lam ξ).aemeasurable

/-- The PDF of a `johnsonSBMeasure γ δ lam ξ` random variable is `johnsonSBPDF γ δ lam ξ` almost
everywhere. -/
theorem pdf_eq_johnsonSBPDF_of_hasLaw_johnsonSBMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {γ δ lam ξ : ℝ}
    (hX : HasLaw X (johnsonSBMeasure γ δ lam ξ) P) :
    pdf X P volume =ᵐ[volume] johnsonSBPDF γ δ lam ξ :=
  HasLaw.pdf_eq
    (by rwa [← johnsonSBMeasure_eq_withDensity])
    (measurable_johnsonSBPDF γ δ lam ξ).aemeasurable

/-- If `X` has law `johnsonSBMeasure γ δ lam ξ` (`0 < δ`, `0 < lam`), then
`γ + δ * Real.log ((X - ξ) / (ξ + lam - X))` has the standard Gaussian law. -/
theorem hasLaw_logit_of_hasLaw_johnsonSBMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γ δ lam ξ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hX : HasLaw X (johnsonSBMeasure γ δ lam ξ) P) :
    HasLaw (fun ω ↦ γ + δ * Real.log ((X ω - ξ) / (ξ + lam - X ω))) (gaussianReal 0 1) P := by
  let g : ℝ → ℝ := fun x ↦ γ + δ * Real.log ((x - ξ) / (ξ + lam - x))
  have hg_meas : Measurable g := by fun_prop
  have hcomp : HasLaw (g ∘ X) ((johnsonSBMeasure γ δ lam ξ).map g) P :=
    (hasLaw_map hg_meas.aemeasurable).comp hX
  refine ⟨hcomp.aemeasurable, ?_⟩
  change Measure.map (g ∘ X) P = gaussianReal 0 1
  have hm_aff : Measurable (fun u : ℝ ↦ ξ + lam * u) := by fun_prop
  rw [hcomp.map_eq, johnsonSBMeasure_of_pos hδ hlam, Measure.map_map hg_meas hm_aff]
  have hfn : (g ∘ fun u : ℝ ↦ ξ + lam * u) =
      (fun x : ℝ ↦ γ + x) ∘ (fun w : ℝ ↦ δ * w) ∘ (fun u : ℝ ↦ Real.log (u / (1 - u))) := by
    ext u
    dsimp only [g, Function.comp_apply]
    have h1 : (ξ + lam * u - ξ) / (ξ + lam - (ξ + lam * u)) = u / (1 - u) := by
      have : ξ + lam - (ξ + lam * u) = lam * (1 - u) := by ring
      rw [add_sub_cancel_left, this, mul_div_mul_left _ _ hlam.ne']
    rw [h1]
  have hm_add : Measurable (fun x : ℝ ↦ γ + x) := by fun_prop
  have hm_mul : Measurable (fun w : ℝ ↦ δ * w) := by fun_prop
  rw [hfn, ← Measure.map_map hm_add (by fun_prop), ← Measure.map_map hm_mul (by fun_prop),
    TauCeti.Probability.map_logit_logitNormalMeasure, gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · field_simp [hδ.ne']
    ring
  · ext : 1
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
    field_simp [hδ.ne']

/-- Johnson's defining characterization (1949): `X` has law `johnsonSBMeasure γ δ lam ξ`
(`0 < δ`, `0 < lam`) if and only if `X ∈ (ξ, ξ + lam)` almost surely and
`γ + δ * Real.log ((X - ξ) / (ξ + lam - X))` is standard normal. -/
theorem hasLaw_johnsonSBMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γ δ lam ξ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hXm : AEMeasurable X P) :
    HasLaw X (johnsonSBMeasure γ δ lam ξ) P ↔
      (∀ᵐ ω ∂P, X ω ∈ Ioo ξ (ξ + lam)) ∧
        HasLaw (fun ω ↦ γ + δ * Real.log ((X ω - ξ) / (ξ + lam - X ω))) (gaussianReal 0 1) P := by
  constructor
  · intro hX
    refine ⟨?_, hasLaw_logit_of_hasLaw_johnsonSBMeasure hδ hlam hX⟩
    have hae := ae_mem_Ioo_johnsonSBMeasure γ δ lam ξ
    rw [← hX.map_eq] at hae
    exact (ae_map_iff hXm measurableSet_Ioo).mp hae
  · rintro ⟨hae, hZ⟩
    let S : ℝ → ℝ := fun z ↦ ξ + lam * Real.sigmoid ((z - γ) / δ)
    have hS_meas : Measurable S := by fun_prop
    have h_ae_eq : X =ᵐ[P] fun ω ↦ S (γ + δ * Real.log ((X ω - ξ) / (ξ + lam - X ω))) := by
      filter_upwards [hae] with ω hω
      dsimp only [S]
      have hu : (X ω - ξ) / lam ∈ Ioo 0 1 := by
        refine ⟨div_pos (sub_pos.mpr hω.1) hlam, ?_⟩
        rw [div_lt_one hlam]
        linarith [hω.2]
      have harg : (γ + δ * Real.log ((X ω - ξ) / (ξ + lam - X ω)) - γ) / δ =
          Real.log (((X ω - ξ) / lam) / (1 - (X ω - ξ) / lam)) := by
        have h1 : 1 - (X ω - ξ) / lam = (ξ + lam - X ω) / lam := by
          field_simp [hlam.ne']
          ring
        rw [h1, div_div_div_cancel_right₀ hlam.ne']
        field_simp [hδ.ne']
        ring
      rw [harg, Real.sigmoid_log_div_one_sub hu.1 hu.2]
      field_simp [hlam.ne']
      ring
    have hSZ : HasLaw (fun ω ↦ S (γ + δ * Real.log ((X ω - ξ) / (ξ + lam - X ω))))
        ((gaussianReal 0 1).map S) P :=
      (hasLaw_map hS_meas.aemeasurable).comp hZ
    have hX_eq : HasLaw X ((gaussianReal 0 1).map S) P := hSZ.congr h_ae_eq
    refine ⟨hXm, ?_⟩
    have hm_aff : Measurable (fun u : ℝ ↦ ξ + lam * u) := by fun_prop
    have hm_sig : Measurable Real.sigmoid := by fun_prop
    rw [hX_eq.map_eq, johnsonSBMeasure_of_pos hδ hlam, TauCeti.Probability.logitNormalMeasure_def]
    have hm_add : Measurable (fun w : ℝ ↦ -γ / δ + w) := by fun_prop
    have hm_mul : Measurable (fun z : ℝ ↦ δ⁻¹ * z) := by fun_prop
    have hS_comp : S = (fun u ↦ ξ + lam * u) ∘ Real.sigmoid ∘ (fun w ↦ -γ / δ + w) ∘
        (fun z ↦ δ⁻¹ * z) := by
      ext z
      dsimp only [S, Function.comp_apply]
      congr 2
      field_simp [hδ.ne']
      rw [sub_eq_add_neg, add_comm z]
    rw [hS_comp, ← Measure.map_map hm_aff (by fun_prop),
      ← Measure.map_map hm_sig (by fun_prop), ← Measure.map_map hm_add hm_mul,
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 3
    · simp
    · simp

/-- Positive multiplicative scaling preserves the Johnson $S_B$ family, scaling `lam` and `ξ`
by `g` while leaving `γ` and `δ` unchanged. -/
theorem johnsonSBMeasure_map_const_mul {g : ℝ} (hg : 0 < g) (γ δ lam ξ : ℝ) :
    (johnsonSBMeasure γ δ lam ξ).map (fun x ↦ g * x) =
      johnsonSBMeasure γ δ (g * lam) (g * ξ) := by
  by_cases hp : 0 < δ ∧ 0 < lam
  · have hglam : 0 < g * lam := mul_pos hg hp.2
    have hm_mul : Measurable (fun x : ℝ ↦ g * x) := by fun_prop
    have hm_aff : Measurable (fun u : ℝ ↦ ξ + lam * u) := by fun_prop
    rw [johnsonSBMeasure_of_pos hp.1 hp.2, johnsonSBMeasure_of_pos hp.1 hglam,
      Measure.map_map hm_mul hm_aff]
    congr 1
    ext u
    dsimp only [Function.comp_apply]
    ring
  · have hnonpos : δ ≤ 0 ∨ lam ≤ 0 := by
      by_contra h'
      push Not at h'
      exact hp h'
    have hnonpos' : δ ≤ 0 ∨ g * lam ≤ 0 :=
      hnonpos.imp_right (fun h ↦ mul_nonpos_of_nonneg_of_nonpos hg.le h)
    rw [johnsonSBMeasure_of_nonpos hnonpos, johnsonSBMeasure_of_nonpos hnonpos', Measure.map_zero]

/-- Multiplicative scaling identity for the real Johnson $S_B$ density. -/
theorem johnsonSBPDFReal_const_mul {g : ℝ} (hg : 0 < g) (γ δ lam ξ x : ℝ) :
    johnsonSBPDFReal γ δ (g * lam) (g * ξ) (g * x) = g⁻¹ * johnsonSBPDFReal γ δ lam ξ x := by
  by_cases hp : 0 < δ ∧ 0 < lam ∧ ξ < x ∧ x < ξ + lam
  · obtain ⟨hδ, hlam, hx₁, hx₂⟩ := hp
    have hglam : 0 < g * lam := mul_pos hg hlam
    have hgx : g * x ∈ Ioo (g * ξ) (g * ξ + g * lam) := by
      refine ⟨mul_lt_mul_of_pos_left hx₁ hg, ?_⟩
      rw [← mul_add]
      exact mul_lt_mul_of_pos_left hx₂ hg
    rw [johnsonSBPDFReal_of_mem hδ hglam hgx, johnsonSBPDFReal_of_mem hδ hlam ⟨hx₁, hx₂⟩]
    have hratio : (g * x - g * ξ) / (g * ξ + g * lam - g * x) = (x - ξ) / (ξ + lam - x) := by
      have h1 : g * x - g * ξ = g * (x - ξ) := by ring
      have h2 : g * ξ + g * lam - g * x = g * (ξ + lam - x) := by ring
      rw [h1, h2, mul_div_mul_left _ _ hg.ne']
    rw [hratio]
    have hden1 : x - ξ ≠ 0 := (sub_pos.mpr hx₁).ne'
    have hden2 : ξ + lam - x ≠ 0 := (sub_pos.mpr hx₂).ne'
    field_simp [hg.ne', hden1, hden2]
  · have hp' : ¬ (0 < δ ∧ 0 < g * lam ∧ g * ξ < g * x ∧ g * x < g * ξ + g * lam) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hp
      refine ⟨h1, pos_of_mul_pos_right h2 hg.le, lt_of_mul_lt_mul_left h3 hg.le, ?_⟩
      rw [← mul_add] at h4
      exact lt_of_mul_lt_mul_left h4 hg.le
    rw [johnsonSBPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ (hp' h).elim),
      johnsonSBPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ (hp h).elim), mul_zero]

/-! ### 2. Three-parameter shifted lognormal distribution, reciprocity, and long-tailedness -/

/-- The real-valued three-parameter shifted lognormal density with log-mean `m`, log-variance
`v`, and threshold `ξ`. -/
def shiftedLogNormalPDFReal (m : ℝ) (v : ℝ≥0) (ξ x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal m v (x - ξ)

/-- The extended-nonnegative three-parameter shifted lognormal density. -/
def shiftedLogNormalPDF (m : ℝ) (v : ℝ≥0) (ξ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (shiftedLogNormalPDFReal m v ξ x)

/-- The three-parameter shifted lognormal measure on `ℝ`, realized as the translation of
`TauCeti.Probability.logNormalMeasure m v` by `ξ`. -/
def shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (ξ : ℝ) : Measure ℝ :=
  (TauCeti.Probability.logNormalMeasure m v).map (fun u ↦ ξ + u)

/-- Definitional unfolding of `ProbabilityTheory.shiftedLogNormalPDFReal`. -/
theorem shiftedLogNormalPDFReal_def (m : ℝ) (v : ℝ≥0) (ξ x : ℝ) :
    shiftedLogNormalPDFReal m v ξ x = TauCeti.Probability.logNormalPDFReal m v (x - ξ) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.shiftedLogNormalPDF`. -/
theorem shiftedLogNormalPDF_def (m : ℝ) (v : ℝ≥0) (ξ x : ℝ) :
    shiftedLogNormalPDF m v ξ x = ENNReal.ofReal (shiftedLogNormalPDFReal m v ξ x) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.shiftedLogNormalMeasure`. -/
theorem shiftedLogNormalMeasure_def (m : ℝ) (v : ℝ≥0) (ξ : ℝ) :
    shiftedLogNormalMeasure m v ξ =
      (TauCeti.Probability.logNormalMeasure m v).map (fun u ↦ ξ + u) := by rfl

/-- Explicit formula for `shiftedLogNormalPDFReal` strictly above the threshold `ξ`. -/
@[simp]
theorem shiftedLogNormalPDFReal_of_gt {m : ℝ} {v : ℝ≥0} {ξ x : ℝ} (hx : ξ < x) :
    shiftedLogNormalPDFReal m v ξ x =
      ((x - ξ) * √(2 * π * v))⁻¹ * Real.exp (-(Real.log (x - ξ) - m) ^ 2 / (2 * v)) := by
  rw [shiftedLogNormalPDFReal_def, TauCeti.Probability.logNormalPDFReal_of_pos (sub_pos.mpr hx)]

/-- `shiftedLogNormalPDFReal` vanishes at and below the threshold `ξ`. -/
@[simp]
theorem shiftedLogNormalPDFReal_of_le {m : ℝ} {v : ℝ≥0} {ξ x : ℝ} (hx : x ≤ ξ) :
    shiftedLogNormalPDFReal m v ξ x = 0 := by
  rw [shiftedLogNormalPDFReal_def,
    TauCeti.Probability.logNormalPDFReal_of_nonpos (sub_nonpos.mpr hx)]

/-- `shiftedLogNormalPDFReal` is nonnegative everywhere. -/
theorem shiftedLogNormalPDFReal_nonneg (m : ℝ) (v : ℝ≥0) (ξ x : ℝ) :
    0 ≤ shiftedLogNormalPDFReal m v ξ x := by
  rw [shiftedLogNormalPDFReal_def]
  exact TauCeti.Probability.logNormalPDFReal_nonneg m v (x - ξ)

/-- The real shifted lognormal density is Borel measurable. -/
@[fun_prop]
theorem measurable_shiftedLogNormalPDFReal (m : ℝ) (v : ℝ≥0) (ξ : ℝ) :
    Measurable (shiftedLogNormalPDFReal m v ξ) := by
  have h : shiftedLogNormalPDFReal m v ξ =
      fun x ↦ TauCeti.Probability.logNormalPDFReal m v (x - ξ) := by
    ext x
    exact shiftedLogNormalPDFReal_def m v ξ x
  rw [h]
  exact (TauCeti.Probability.measurable_logNormalPDFReal m v).comp (measurable_id.sub_const ξ)

/-- The `ℝ≥0∞`-valued shifted lognormal density is Borel measurable. -/
@[fun_prop]
theorem measurable_shiftedLogNormalPDF (m : ℝ) (v : ℝ≥0) (ξ : ℝ) :
    Measurable (shiftedLogNormalPDF m v ξ) := by
  have h : shiftedLogNormalPDF m v ξ =
      fun x ↦ ENNReal.ofReal (shiftedLogNormalPDFReal m v ξ x) := by
    ext x
    exact shiftedLogNormalPDF_def m v ξ x
  rw [h]
  exact (measurable_shiftedLogNormalPDFReal m v ξ).ennreal_ofReal

/-- Every shifted lognormal law is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (ξ : ℝ) :
    IsProbabilityMeasure (shiftedLogNormalMeasure m v ξ) := by
  rw [shiftedLogNormalMeasure_def]
  infer_instance

/-- Almost every sample under `shiftedLogNormalMeasure m v ξ` lies strictly above `ξ`. -/
theorem ae_gt_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (ξ : ℝ) :
    ∀ᵐ x ∂shiftedLogNormalMeasure m v ξ, ξ < x := by
  rw [shiftedLogNormalMeasure_def]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure m v] with u hu
  linarith

/-- At threshold `ξ = 0`, `shiftedLogNormalMeasure` reduces to `logNormalMeasure`. -/
@[simp]
theorem shiftedLogNormalMeasure_zero (m : ℝ) (v : ℝ≥0) :
    shiftedLogNormalMeasure m v 0 = TauCeti.Probability.logNormalMeasure m v := by
  rw [shiftedLogNormalMeasure_def]
  simp

/-- For nonzero log-variance, `shiftedLogNormalMeasure m v ξ` has Lebesgue density
`shiftedLogNormalPDF m v ξ`. -/
theorem shiftedLogNormalMeasure_eq_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ξ : ℝ) :
    shiftedLogNormalMeasure m v ξ = volume.withDensity (shiftedLogNormalPDF m v ξ) := by
  have h1 : (fun u : ℝ ↦ ξ + u) = fun u : ℝ ↦ ξ + 1 * u := by
    ext u
    simp
  rw [shiftedLogNormalMeasure_def, TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
    h1, TauCeti.Probability.map_affine_withDensity_volume _ one_ne_zero]
  congr 1
  ext x
  rw [TauCeti.Probability.affineDensity_apply, TauCeti.Probability.logNormalPDF_eq_ofReal,
    shiftedLogNormalPDF_def, shiftedLogNormalPDFReal_def]
  simp

/-- Every nondegenerate shifted lognormal law has no atoms. -/
theorem nullSingletonClass_shiftedLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ξ : ℝ) :
    NullSingletonClass (shiftedLogNormalMeasure m v ξ) := by
  rw [shiftedLogNormalMeasure_eq_withDensity m hv ξ]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Closed-form CDF of the nondegenerate shifted lognormal distribution. -/
theorem cdf_shiftedLogNormalMeasure_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ξ x : ℝ) :
    cdf (shiftedLogNormalMeasure m v ξ) x =
      if x ≤ ξ then 0
      else (1 + TauCeti.Real.erf ((Real.log (x - ξ) - m) / √(2 * (v : ℝ)))) / 2 := by
  have h1 : (fun u : ℝ ↦ ξ + u) = fun u : ℝ ↦ ξ + 1 * u := by
    ext u
    simp
  rw [shiftedLogNormalMeasure_def, h1, TauCeti.Probability.cdf_map_affine_of_pos one_pos x,
    div_one, TauCeti.Probability.cdf_logNormalMeasure_eq m hv (x - ξ)]
  simp only [sub_nonpos]

/-- Above `ξ`, the shifted lognormal CDF equals the standard normal CDF at
`(Real.log (x - ξ) - m) / √v`. -/
theorem cdf_shiftedLogNormalMeasure_of_gt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ξ x : ℝ} (hx : ξ < x) :
    cdf (shiftedLogNormalMeasure m v ξ) x =
      cdf (gaussianReal 0 1) ((Real.log (x - ξ) - m) / √(v : ℝ)) := by
  rw [cdf_shiftedLogNormalMeasure_eq m hv ξ x, ite_eq_right (not_le.mpr hx),
    ← TauCeti.Probability.cdf_gaussianReal_eq m hv,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv]

/-- If `X` has law `shiftedLogNormalMeasure m v ξ`, then `Real.log (X - ξ)` is Gaussian with
parameters `(m, v)`. -/
theorem hasLaw_log_sub_of_hasLaw_shiftedLogNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {ξ : ℝ}
    (hX : HasLaw X (shiftedLogNormalMeasure m v ξ) P) :
    HasLaw (fun ω ↦ Real.log (X ω - ξ)) (gaussianReal m v) P := by
  let g : ℝ → ℝ := fun x ↦ Real.log (x - ξ)
  have hg_meas : Measurable g := by fun_prop
  have hcomp : HasLaw (g ∘ X) ((shiftedLogNormalMeasure m v ξ).map g) P :=
    (hasLaw_map hg_meas.aemeasurable).comp hX
  refine ⟨hcomp.aemeasurable, ?_⟩
  change Measure.map (g ∘ X) P = gaussianReal m v
  rw [hcomp.map_eq, shiftedLogNormalMeasure_def, TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_map hg_meas (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [g, Function.comp_def, Real.log_exp]

/-- Reciprocal closure of the two-parameter lognormal family: inversion negates the log-mean
and preserves the log-variance. -/
theorem logNormalMeasure_map_inv (m : ℝ) (v : ℝ≥0) :
    (TauCeti.Probability.logNormalMeasure m v).map Inv.inv =
      TauCeti.Probability.logNormalMeasure (-m) v := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp, TauCeti.Probability.logNormalMeasure_map_exp,
    ← gaussianReal_map_neg, Measure.map_map measurable_inv Real.continuous_exp.measurable,
    Measure.map_map Real.continuous_exp.measurable measurable_neg]
  congr 1
  ext x
  simp [Real.exp_neg]

/-- Wicksell–Johnson reciprocal bridge: for `c > 0`, `σ > 0`, and `Y ~ LogNormal(μ, σ²)`, the
transformed variable `(c + Y)⁻¹` has law `johnsonSBMeasure ((μ - log c) / σ) σ⁻¹ c⁻¹ 0`. -/
theorem map_inv_add_logNormalMeasure {μ c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    (TauCeti.Probability.logNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun y ↦ (c + y)⁻¹) =
      johnsonSBMeasure ((μ - Real.log c) / σ) σ⁻¹ c⁻¹ 0 := by
  have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hm1 : Measurable (fun y : ℝ ↦ (c + y)⁻¹) := by fun_prop
  have hm2 : Measurable (fun u : ℝ ↦ (0 : ℝ) + c⁻¹ * u) := by fun_prop
  have hm_sig : Measurable Real.sigmoid := by fun_prop
  rw [johnsonSBMeasure_of_pos hσ_inv hc_inv, TauCeti.Probability.logitNormalMeasure_def,
    TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_map hm1 Real.continuous_exp.measurable,
    Measure.map_map hm2 hm_sig]
  have hgauss : gaussianReal (-((μ - Real.log c) / σ) / σ⁻¹)
        (NNReal.mk ((σ⁻¹⁻¹) ^ 2) (sq_nonneg _)) =
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun z ↦ Real.log c - z) := by
    have hmean : -((μ - Real.log c) / σ) / σ⁻¹ = Real.log c - μ := by
      field_simp [hσ.ne']
      ring
    have hvar : NNReal.mk ((σ⁻¹⁻¹) ^ 2) (sq_nonneg _) = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
      ext
      simp
    rw [hmean, hvar, gaussianReal_map_const_sub]
  rw [hgauss, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  dsimp only [Function.comp_apply]
  rw [zero_add, Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log hc]
  have hden : c + Real.exp z ≠ 0 := by positivity
  field_simp [hc.ne', hden]

private lemma one_sub_cdf_logNormalMeasure_eq_gaussianQ {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    1 - cdf (TauCeti.Probability.logNormalMeasure m v) x =
      gaussianQ ((Real.log x - m) / √(v : ℝ)) := by
  rw [TauCeti.Probability.cdf_logNormalMeasure_eq m hv x, ite_eq_right (not_le.mpr hx),
    ← TauCeti.Probability.cdf_gaussianReal_eq m hv,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv, gaussianQ_eq_one_sub_cdf]

/-- Every nondegenerate lognormal distribution is long-tailed (`IsLongTailed`). -/
theorem isLongTailed_cdf_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLongTailed (cdf (TauCeti.Probability.logNormalMeasure m v)) := by
  rw [isLongTailed_iff_pos_add]
  refine ⟨isCdf_cdf _, hasInfiniteRightEndpoint_cdf_logNormalMeasure m hv, fun y hy ↦ ?_⟩
  set σ : ℝ := √(v : ℝ)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv_pos
  let t : ℝ → ℝ := fun x ↦ (Real.log x - m) / σ
  let s : ℝ → ℝ := fun x ↦ (Real.log (x + y) - m) / σ
  have ht_top : Tendsto t atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m) tendsto_log_atTop).congr
      (fun x ↦ (sub_eq_add_neg (Real.log x) m).symm) |>.atTop_div_const hσ
  have hs_top : Tendsto s atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m)
      (tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop y tendsto_id))).congr
      (fun x ↦ (sub_eq_add_neg (Real.log (x + y)) m).symm) |>.atTop_div_const hσ
  have hdiff_bound : ∀ᶠ x in atTop, 0 ≤ s x - t x ∧ s x - t x ≤ y / (σ * x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxy : 0 < x + y := add_pos hx hy
    have hst : s x - t x = Real.log (1 + y / x) / σ := by
      dsimp only [s, t]
      rw [← sub_div, sub_sub_sub_cancel_right, ← Real.log_div hxy.ne' hx.ne', add_div,
        div_self hx.ne']
    rw [hst]
    have hlog_nn : 0 ≤ Real.log (1 + y / x) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_pos hy hx).le)
    have hlog_ub : Real.log (1 + y / x) ≤ y / x := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + y / x)
      linarith
    refine ⟨div_nonneg hlog_nn hσ.le, ?_⟩
    rw [div_le_div_iff₀ hσ (mul_pos hσ hx)]
    calc
      Real.log (1 + y / x) * (σ * x) ≤ (y / x) * (σ * x) :=
        mul_le_mul_of_nonneg_right hlog_ub (mul_pos hσ hx).le
      _ = y * σ := by field_simp [hx.ne']
  have hinv_top : Tendsto (fun x : ℝ ↦ y / (σ * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop hσ tendsto_id)
  have hdiff_zero : Tendsto (fun x ↦ s x - t x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_top
      (hdiff_bound.mono fun _ h ↦ h.1) (hdiff_bound.mono fun _ h ↦ h.2)
  have hlog_div : Tendsto (fun x : ℝ ↦ (Real.log x - m) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ m / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [sub_div] using h1.sub h2
  have hmul_zero : Tendsto (fun x ↦ t x * (s x - t x)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℝ ↦ (y / σ ^ 2) * ((Real.log x - m) / x)) atTop (𝓝 0) := by
      simpa [mul_zero] using hlog_div.const_mul (y / σ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [ht_top.eventually_ge_atTop 0, hdiff_bound] with x ht_nn hdiff
      exact mul_nonneg ht_nn hdiff.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ), ht_top.eventually_ge_atTop 0, hdiff_bound] with
        x hx ht_nn hdiff
      calc
        t x * (s x - t x) ≤ t x * (y / (σ * x)) := mul_le_mul_of_nonneg_left hdiff.2 ht_nn
        _ = (y / σ ^ 2) * ((Real.log x - m) / x) := by
          dsimp only [t]
          field_simp [hσ.ne', hx.ne']
  have hsq_zero : Tendsto (fun x ↦ -(s x ^ 2 - t x ^ 2) / 2) atTop (𝓝 0) := by
    have heq : (fun x ↦ -(s x ^ 2 - t x ^ 2) / 2) =
        fun x ↦ -(2 * (t x * (s x - t x)) + (s x - t x) ^ 2) / 2 := by
      ext x
      ring
    rw [heq]
    have hnum : Tendsto (fun x ↦ -(2 * (t x * (s x - t x)) + (s x - t x) ^ 2)) atTop (𝓝 0) := by
      simpa using ((hmul_zero.const_mul 2).add (hdiff_zero.pow 2)).neg
    simpa [zero_div] using hnum.div_const 2
  have hexp_one : Tendsto (fun x ↦ Real.exp (-(s x ^ 2 - t x ^ 2) / 2)) atTop (𝓝 1) := by
    simpa [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hsq_zero
  have htratio : Tendsto (fun x ↦ t x / s x) atTop (𝓝 1) := by
    have hdiv0 : Tendsto (fun x ↦ (s x - t x) / t x) atTop (𝓝 0) :=
      hdiff_zero.div_atTop ht_top
    have hsdiv : Tendsto (fun x ↦ s x / t x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x ↦ 1 + (s x - t x) / t x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hdiv0
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [ht_top.eventually_gt_atTop 0] with x ht_pos
      field_simp [ht_pos.ne']
      ring
    simpa [inv_one] using (hsdiv.inv₀ one_ne_zero).congr'
      (Eventually.of_forall fun x ↦ by rw [inv_div])
  have hmills : Tendsto (fun x ↦ (s x * millsRatio (s x)) / (t x * millsRatio (t x)))
      atTop (𝓝 1) := by
    have hs_m : Tendsto (fun x ↦ s x * millsRatio (s x)) atTop (𝓝 1) :=
      tendsto_mul_millsRatio_atTop.comp hs_top
    have ht_m : Tendsto (fun x ↦ t x * millsRatio (t x)) atTop (𝓝 1) :=
      tendsto_mul_millsRatio_atTop.comp ht_top
    convert hs_m.div ht_m one_ne_zero using 1
    simp
  have hprod : Tendsto (fun x ↦
      ((s x * millsRatio (s x)) / (t x * millsRatio (t x))) * (t x / s x) *
        Real.exp (-(s x ^ 2 - t x ^ 2) / 2)) atTop (𝓝 1) := by
    simpa [mul_one] using (hmills.mul htratio).mul hexp_one
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht_top.eventually_gt_atTop 0,
    hs_top.eventually_gt_atTop 0] with x hx ht_pos hs_pos
  have hxy : 0 < x + y := add_pos hx hy
  rw [one_sub_cdf_logNormalMeasure_eq_gaussianQ hv hx,
    one_sub_cdf_logNormalMeasure_eq_gaussianQ hv hxy]
  change ((s x * millsRatio (s x)) / (t x * millsRatio (t x))) * (t x / s x) *
      Real.exp (-(s x ^ 2 - t x ^ 2) / 2) = gaussianQ (s x) / gaussianQ (t x)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal (s x),
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal (t x),
    TauCeti.Probability.gaussianPDFReal_zero_one (s x),
    TauCeti.Probability.gaussianPDFReal_zero_one (t x)]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm_ne : millsRatio (t x) ≠ 0 := millsRatio_ne_zero (t x)
  have hexp_eq : Real.exp (-(s x ^ 2 - t x ^ 2) / 2) =
      Real.exp (-(s x ^ 2 / 2)) / Real.exp (-(t x ^ 2 / 2)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_eq]
  field_simp [hs_pos.ne', ht_pos.ne', hsqrt, hm_ne]

/-! ### 3. Lognormal as an embedded limit of Johnson $S_B$ and reparametrized log-likelihood -/

private lemma eventually_inv_sub_gt_zero {a : ℝ} :
    ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α⁻¹ - a := by
  have h := tendsto_inv_nhdsGT_zero.eventually_gt_atTop a
  exact h.mono fun α hα ↦ sub_pos.mpr hα

private lemma eventually_lt_inv {x : ℝ} :
    ∀ᶠ α : ℝ in 𝓝[>] 0, x < α⁻¹ :=
  tendsto_inv_nhdsGT_zero.eventually_gt_atTop x

private lemma johnsonSB_reparam_ratio {a x α : ℝ} (hα : α ≠ 0) :
    (α⁻¹ - a) / (a + (α⁻¹ - a) - x) = (1 - a * α) / (1 - x * α) := by
  have h1 : a + (α⁻¹ - a) - x = α⁻¹ - x := by ring
  rw [h1]
  field_simp [hα]

private lemma johnsonSB_reparam_prefactor {a δ x α : ℝ} (hα : α ≠ 0) :
    ((α⁻¹ - a) * δ) / ((x - a) * (a + (α⁻¹ - a) - x)) =
      (δ / (x - a)) * ((1 - a * α) / (1 - x * α)) := by
  have h := johnsonSB_reparam_ratio (a := a) (x := x) hα
  rw [← h]
  field_simp [hα]

private lemma johnsonSB_reparam_exponent_arg {a δ μ x α : ℝ} (hα : 0 < α) (ha : 0 < α⁻¹ - a)
    (hx : a < x) (hax : x < a + (α⁻¹ - a)) :
    δ * (Real.log (α⁻¹ - a) - μ) + δ * Real.log ((x - a) / (a + (α⁻¹ - a) - x)) =
      δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))) := by
  have hxa : 0 < x - a := sub_pos.mpr hx
  have haxx : 0 < a + (α⁻¹ - a) - x := sub_pos.mpr hax
  have h1 : δ * (Real.log (α⁻¹ - a) - μ) + δ * Real.log ((x - a) / (a + (α⁻¹ - a) - x)) =
      δ * (Real.log (x - a) - μ + (Real.log (α⁻¹ - a) - Real.log (a + (α⁻¹ - a) - x))) := by
    rw [Real.log_div hxa.ne' haxx.ne']
    ring
  rw [h1, ← Real.log_div ha.ne' haxx.ne', johnsonSB_reparam_ratio hα.ne']

/-- Pointwise convergence of the Johnson $S_B$ density to the shifted lognormal density as the
upper-bound inverse `α = (a + lam)⁻¹ → 0⁺`. -/
theorem tendsto_johnsonSBPDFReal_shiftedLogNormalPDFReal (a μ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {x : ℝ} (hx : a < x) :
    Tendsto
      (fun α : ℝ ↦ johnsonSBPDFReal (δ * (Real.log (α⁻¹ - a) - μ)) δ (α⁻¹ - a) a x)
      (𝓝[>] 0) (𝓝 (shiftedLogNormalPDFReal μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a x)) := by
  have hratio_one : Tendsto (fun α : ℝ ↦ (1 - a * α) / (1 - x * α)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : ContinuousAt (fun α : ℝ ↦ (1 - a * α) / (1 - x * α)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto
  have hlog_zero :
      Tendsto (fun α : ℝ ↦ Real.log ((1 - a * α) / (1 - x * α))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
  have hexp_lim : Tendsto (fun α : ℝ ↦
      Real.exp (-(δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (Real.exp (-(δ * (Real.log (x - a) - μ)) ^ 2 / 2))) := by
    have hinner : Tendsto (fun α : ℝ ↦
        -(δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))) ^ 2 / 2)
        (𝓝[>] 0) (𝓝 (-(δ * (Real.log (x - a) - μ)) ^ 2 / 2)) := by
      have h1 := ((tendsto_const_nhds (x := Real.log (x - a) - μ)).add hlog_zero).const_mul δ
      simpa [add_zero] using ((h1.pow 2).neg).div_const 2
    exact Real.continuous_exp.continuousAt.tendsto.comp hinner
  have hprod_lim : Tendsto (fun α : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * ((δ / (x - a)) * ((1 - a * α) / (1 - x * α))) *
        Real.exp (-(δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))) ^ 2 / 2))
      (𝓝[>] 0)
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * ((δ / (x - a)) * 1) *
        Real.exp (-(δ * (Real.log (x - a) - μ)) ^ 2 / 2))) :=
    (((hratio_one.const_mul (δ / (x - a))).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul hexp_lim)
  have htarget : (Real.sqrt (2 * Real.pi))⁻¹ * ((δ / (x - a)) * 1) *
      Real.exp (-(δ * (Real.log (x - a) - μ)) ^ 2 / 2) =
      shiftedLogNormalPDFReal μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a x := by
    rw [shiftedLogNormalPDFReal_of_gt hx]
    simp only [NNReal.coe_mk]
    have hsqrt : √(2 * π * (δ⁻¹) ^ 2) = δ⁻¹ * √(2 * π) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hδ.le), mul_comm]
    have hxa : x - a ≠ 0 := (sub_pos.mpr hx).ne'
    have hsqrt_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsqrt]
    have hexp_eq : -(δ * (Real.log (x - a) - μ)) ^ 2 / 2 =
        -(Real.log (x - a) - μ) ^ 2 / (2 * (δ⁻¹) ^ 2) := by
      field_simp [hδ.ne']
    rw [hexp_eq]
    field_simp [hδ.ne', hxa, hsqrt_ne]
  rw [htarget] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_inv_sub_gt_zero (a := a),
    eventually_lt_inv (x := x)] with α hα ha hax'
  have hα_pos : 0 < α := hα
  have hax : x < a + (α⁻¹ - a) := by linarith
  rw [johnsonSBPDFReal_of_mem hδ ha ⟨hx, hax⟩,
    johnsonSB_reparam_prefactor hα_pos.ne',
    johnsonSB_reparam_exponent_arg hα_pos ha hx hax]

/-- Pointwise convergence of the Johnson $S_B$ cumulative distribution function to the shifted
lognormal CDF everywhere on `ℝ` as `α = (a + lam)⁻¹ → 0⁺`. -/
theorem tendsto_cdf_johnsonSBMeasure_shiftedLogNormalMeasure (a μ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : ℝ) :
    Tendsto
      (fun α : ℝ ↦ cdf (johnsonSBMeasure (δ * (Real.log (α⁻¹ - a) - μ)) δ (α⁻¹ - a) a) x)
      (𝓝[>] 0)
      (𝓝 (cdf (shiftedLogNormalMeasure μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a) x)) := by
  have hv : NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h
    have : (δ⁻¹) ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (inv_ne_zero hδ.ne')) this
  rcases le_or_gt x a with hx | hx
  · rw [cdf_shiftedLogNormalMeasure_eq μ hv a x, ite_eq_left hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_inv_sub_gt_zero (a := a)] with α ha
    exact (cdf_johnsonSBMeasure_of_le hδ ha hx).symm
  · have hratio_one : Tendsto (fun α : ℝ ↦ (1 - a * α) / (1 - x * α)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hcont : ContinuousAt (fun α : ℝ ↦ (1 - a * α) / (1 - x * α)) 0 := by
        fun_prop (disch := norm_num)
      simpa using hcont.tendsto
    have hlog_zero :
        Tendsto (fun α : ℝ ↦ Real.log ((1 - a * α) / (1 - x * α))) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
    have harg_tend : Tendsto (fun α : ℝ ↦
        δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))))
        (𝓝[>] 0) (𝓝 (δ * (Real.log (x - a) - μ))) := by
      have h1 := ((tendsto_const_nhds (x := Real.log (x - a) - μ)).add hlog_zero).const_mul δ
      simpa [add_zero] using h1
    let _ : NullSingletonClass (gaussianReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact ⟨fun z ↦ withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    have hcdf_tend : Tendsto (fun α : ℝ ↦
        cdf (gaussianReal 0 1)
          (δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))))
        (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (δ * (Real.log (x - a) - μ)))) :=
      hcdf_cont.continuousAt.tendsto.comp harg_tend
    have htarget : cdf (gaussianReal 0 1) (δ * (Real.log (x - a) - μ)) =
        cdf (shiftedLogNormalMeasure μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a) x := by
      rw [cdf_shiftedLogNormalMeasure_of_gt μ hv hx]
      simp only [NNReal.coe_mk]
      rw [Real.sqrt_sq (inv_nonneg.mpr hδ.le)]
      congr 1
      field_simp [hδ.ne']
    rw [htarget] at hcdf_tend
    refine hcdf_tend.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, eventually_inv_sub_gt_zero (a := a),
      eventually_lt_inv (x := x)] with α hα ha hax'
    have hα_pos : 0 < α := hα
    have hax : x < a + (α⁻¹ - a) := by linarith
    rw [cdf_johnsonSBMeasure_of_mem hδ ha ⟨hx, hax⟩,
      johnsonSB_reparam_exponent_arg hα_pos ha hx hax]

/-- Weak convergence in `ProbabilityMeasure ℝ` of Johnson $S_B$ to the shifted lognormal
distribution along `α = (a + lam)⁻¹ → 0⁺`. -/
theorem tendsto_probabilityMeasure_johnsonSBMeasure_shiftedLogNormalMeasure (a μ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun t : {α : ℝ // 0 < α ∧ a * α < 1} ↦
        @Measure.toProbabilityMeasure ℝ _
          (johnsonSBMeasure (δ * (Real.log ((t : ℝ)⁻¹ - a) - μ)) δ ((t : ℝ)⁻¹ - a) a)
          (isProbabilityMeasure_johnsonSBMeasure hδ (by
            have h1 : 0 < 1 - a * (t : ℝ) := sub_pos.mpr t.property.2
            have h2 : (t : ℝ)⁻¹ - a = (1 - a * (t : ℝ)) / (t : ℝ) := by
              field_simp [t.property.1.ne']
            rw [h2]
            exact div_pos h1 t.property.1)))
      (comap Subtype.val (𝓝[>] 0))
      (𝓝 ((shiftedLogNormalMeasure μ
        (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a).toProbabilityMeasure)) := by
  have hv : NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h
    have : (δ⁻¹) ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (inv_ne_zero hδ.ne')) this
  let μ₀ : ProbabilityMeasure ℝ :=
    (shiftedLogNormalMeasure μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a).toProbabilityMeasure
  let _ : NullSingletonClass (μ₀ : Measure ℝ) :=
    nullSingletonClass_shiftedLogNormalMeasure μ hv a
  change Tendsto _ (comap Subtype.val (𝓝[>] 0)) (𝓝 μ₀)
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro x
  exact (tendsto_cdf_johnsonSBMeasure_shiftedLogNormalMeasure a μ hδ x).comp tendsto_comap

/-- Cheng's (2017) smooth reparametrized log-likelihood `α ↦ log f_{S_B}(x)` at a single
observation `x > a`, extending smoothly across the boundary `α = 0` via the ratio
`(1 - a * α) / (1 - x * α)`. -/
def sbReparamLogLik (a δ μ x α : ℝ) : ℝ :=
  -(Real.log (2 * Real.pi) / 2) + Real.log δ - Real.log (x - a) +
    Real.log ((1 - a * α) / (1 - x * α)) -
    (δ ^ 2 / 2) * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.sbReparamLogLik`. -/
theorem sbReparamLogLik_def (a δ μ x α : ℝ) :
    sbReparamLogLik a δ μ x α =
      -(Real.log (2 * Real.pi) / 2) + Real.log δ - Real.log (x - a) +
        Real.log ((1 - a * α) / (1 - x * α)) -
        (δ ^ 2 / 2) * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))) ^ 2 := by
  rfl

/-- At `α = 0`, `sbReparamLogLik` equals the logarithm of the shifted lognormal density whenever
`0 < δ` and `a < x`. -/
theorem sbReparamLogLik_zero_eq_log_shiftedLogNormalPDFReal {a δ μ x : ℝ} (hδ : 0 < δ)
    (hx : a < x) :
    sbReparamLogLik a δ μ x 0 =
      Real.log (shiftedLogNormalPDFReal μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a x) := by
  have hxa : 0 < x - a := sub_pos.mpr hx
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt : √(2 * π * (δ⁻¹) ^ 2) = δ⁻¹ * √(2 * π) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hδ.le), mul_comm]
  have hpref_pos : 0 < ((x - a) * √(2 * π * (δ⁻¹) ^ 2))⁻¹ := by
    rw [hsqrt]
    positivity
  have hexp_pos : 0 < Real.exp (-(Real.log (x - a) - μ) ^ 2 / (2 * (δ⁻¹) ^ 2)) :=
    Real.exp_pos _
  rw [shiftedLogNormalPDFReal_of_gt hx]
  simp only [NNReal.coe_mk]
  rw [Real.log_mul hpref_pos.ne' hexp_pos.ne', Real.log_exp, Real.log_inv, hsqrt,
    Real.log_mul hxa.ne' (mul_pos (inv_pos.mpr hδ) (Real.sqrt_pos.mpr h2pi)).ne',
    Real.log_mul (inv_pos.mpr hδ).ne' (Real.sqrt_pos.mpr h2pi).ne', Real.log_inv,
    Real.log_sqrt h2pi.le, sbReparamLogLik_def]
  simp only [mul_zero, sub_zero, div_one, Real.log_one, add_zero]
  field_simp [hδ.ne']
  ring

/-- For small `α > 0` satisfying `x * α < 1` (with `0 < δ` and `a < x`), `sbReparamLogLik`
agrees identically with `Real.log (johnsonSBPDFReal ...)`. -/
theorem sbReparamLogLik_eq_log_johnsonSBPDFReal {a δ μ x α : ℝ} (hδ : 0 < δ) (hx : a < x)
    (hα : 0 < α) (hxα : x * α < 1) :
    sbReparamLogLik a δ μ x α =
      Real.log (johnsonSBPDFReal (δ * (Real.log (α⁻¹ - a) - μ)) δ (α⁻¹ - a) a x) := by
  have haα : a * α < 1 := lt_trans (mul_lt_mul_of_pos_right hx hα) hxα
  have h1a : 0 < 1 - a * α := sub_pos.mpr haα
  have h1x : 0 < 1 - x * α := sub_pos.mpr hxα
  have ha : 0 < α⁻¹ - a := by
    have : α⁻¹ - a = (1 - a * α) / α := by field_simp [hα.ne']
    rw [this]
    exact div_pos h1a hα
  have hax : x < a + (α⁻¹ - a) := by
    have hx_inv : x < α⁻¹ := by
      calc
        x = (x * α) * α⁻¹ := by field_simp [hα.ne']
        _ < 1 * α⁻¹ := mul_lt_mul_of_pos_right hxα (inv_pos.mpr hα)
        _ = α⁻¹ := one_mul _
    linarith
  have hxa : 0 < x - a := sub_pos.mpr hx
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpref_pos :
      0 < (Real.sqrt (2 * Real.pi))⁻¹ * ((δ / (x - a)) * ((1 - a * α) / (1 - x * α))) := by
    positivity
  have hexp_pos : 0 < Real.exp
      (-(δ * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))) ^ 2 / 2) :=
    Real.exp_pos _
  rw [johnsonSBPDFReal_of_mem hδ ha ⟨hx, hax⟩,
    johnsonSB_reparam_prefactor hα.ne',
    johnsonSB_reparam_exponent_arg hα ha hx hax,
    Real.log_mul hpref_pos.ne' hexp_pos.ne', Real.log_exp,
    Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr h2pi)).ne'
      (mul_pos (div_pos hδ hxa) (div_pos h1a h1x)).ne',
    Real.log_mul (div_pos hδ hxa).ne' (div_pos h1a h1x).ne',
    Real.log_div hδ.ne' hxa.ne', Real.log_inv, Real.log_sqrt h2pi.le,
    sbReparamLogLik_def]
  ring

/-- Derivative of the reparametrized Johnson $S_B$ log-likelihood at the lognormal boundary
`α = 0`. -/
theorem hasDerivAt_sbReparamLogLik_zero (a δ μ x : ℝ) :
    HasDerivAt (sbReparamLogLik a δ μ x) ((x - a) * (1 - δ ^ 2 * (Real.log (x - a) - μ))) 0 := by
  have hnum : HasDerivAt (fun α : ℝ ↦ 1 - a * α) (-a) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) 1).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have hden : HasDerivAt (fun α : ℝ ↦ 1 - x * α) (-x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) 1).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul x)
  have hratio : HasDerivAt (fun α : ℝ ↦ (1 - a * α) / (1 - x * α)) (x - a) 0 := by
    exact (hnum.fun_div hden (by norm_num)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun α : ℝ ↦ Real.log ((1 - a * α) / (1 - x * α))) (x - a) 0 := by
    simpa using hratio.log (by norm_num)
  have hlin : HasDerivAt
      (fun α : ℝ ↦ -(Real.log (2 * Real.pi) / 2) + Real.log δ - Real.log (x - a) +
        Real.log ((1 - a * α) / (1 - x * α)))
      (x - a) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ)
      (-(Real.log (2 * Real.pi) / 2) + Real.log δ - Real.log (x - a))).fun_add hlog
  have hinner : HasDerivAt
      (fun α : ℝ ↦ Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α)))
      (x - a) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (Real.log (x - a) - μ)).fun_add hlog
  have hsq : HasDerivAt
      (fun α : ℝ ↦
        (δ ^ 2 / 2) * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))) ^ 2)
      ((δ ^ 2 / 2) * (2 * (Real.log (x - a) - μ) * (x - a))) 0 := by
    have h2 := hinner.fun_pow 2
    have h0 : Real.log (x - a) - μ + Real.log ((1 - a * (0 : ℝ)) / (1 - x * (0 : ℝ))) =
        Real.log (x - a) - μ := by
      simp
    rw [h0] at h2
    simpa [mul_assoc] using h2.const_mul (δ ^ 2 / 2)
  have hfull : HasDerivAt (sbReparamLogLik a δ μ x)
      ((x - a) - (δ ^ 2 / 2) * (2 * (Real.log (x - a) - μ) * (x - a))) 0 := by
    have heq : sbReparamLogLik a δ μ x = fun α ↦
        (-(Real.log (2 * Real.pi) / 2) + Real.log δ - Real.log (x - a) +
          Real.log ((1 - a * α) / (1 - x * α))) -
        (δ ^ 2 / 2) * (Real.log (x - a) - μ + Real.log ((1 - a * α) / (1 - x * α))) ^ 2 := by
      ext α
      exact sbReparamLogLik_def a δ μ x α
    rw [heq]
    exact hlin.fun_sub hsq
  refine hfull.congr_deriv ?_
  ring

/-- Limit of Cheng's reparametrized Johnson $S_B$ log-likelihood as `α → 0`: it converges
continuously to the shifted lognormal log-density. -/
theorem tendsto_sbReparamLogLik_atZero {a δ μ x : ℝ} (hδ : 0 < δ) (hx : a < x) :
    Tendsto (sbReparamLogLik a δ μ x) (𝓝 0)
      (𝓝 (Real.log (shiftedLogNormalPDFReal μ (NNReal.mk ((δ⁻¹) ^ 2) (sq_nonneg _)) a x))) := by
  rw [← sbReparamLogLik_zero_eq_log_shiftedLogNormalPDFReal hδ hx]
  exact (hasDerivAt_sbReparamLogLik_zero a δ μ x).continuousAt.tendsto

/-! ### 4. Non-vacuity and parameter-sharpness witnesses -/

/-- Non-vacuity witness: `johnsonSBMeasure 0 1 1 0` (the standard logit-normal law on `(0, 1)`)
is a Borel probability measure on `ℝ`. -/
theorem exists_johnsonSBMeasure_isProbabilityMeasure :
    ∃ γ δ lam ξ : ℝ, IsProbabilityMeasure (johnsonSBMeasure γ δ lam ξ) ∧
      johnsonSBMeasure γ δ lam ξ (Ioo ξ (ξ + lam)) = 1 := by
  refine ⟨0, 1, 1, 0, isProbabilityMeasure_johnsonSBMeasure one_pos one_pos, ?_⟩
  have h_ae := ae_mem_Ioo_johnsonSBMeasure 0 1 1 0
  let _ : IsProbabilityMeasure (johnsonSBMeasure 0 1 1 0) :=
    isProbabilityMeasure_johnsonSBMeasure one_pos one_pos
  exact (prob_compl_eq_zero_iff measurableSet_Ioo).mp (ae_iff.mp h_ae)

/-- Sharpness witness for the shape parameter: `johnsonSBMeasure 0 0 1 0` is the zero measure, not
a probability measure. -/
theorem not_isProbabilityMeasure_johnsonSBMeasure_nonpos_shape :
    ¬ IsProbabilityMeasure (johnsonSBMeasure 0 0 1 0) := by
  rw [isProbabilityMeasure_johnsonSBMeasure_iff]
  norm_num

/-- Sharpness witness for the scale parameter: `johnsonSBMeasure 0 1 0 0` is the zero measure, not
a probability measure. -/
theorem not_isProbabilityMeasure_johnsonSBMeasure_nonpos_scale :
    ¬ IsProbabilityMeasure (johnsonSBMeasure 0 1 0 0) := by
  rw [isProbabilityMeasure_johnsonSBMeasure_iff]
  norm_num

end ProbabilityTheory

namespace ProbabilityTheory.HasLaw

/-- Scaling a Johnson $S_B$ random variable by `g > 0` scales `lam` and `ξ` by `g` while
preserving `γ` and `δ`. -/
theorem const_mul_johnsonSBMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γ δ lam ξ g : ℝ} (hX : HasLaw X (johnsonSBMeasure γ δ lam ξ) P) (hg : 0 < g) :
    HasLaw (fun ω ↦ g * X ω) (johnsonSBMeasure γ δ (g * lam) (g * ξ)) P := by
  rw [← johnsonSBMeasure_map_const_mul hg]
  exact (hasLaw_map (measurable_const_mul g).aemeasurable).comp hX

/-- The reciprocal of a `LogNormal(m, v)` variable has law `LogNormal(-m, v)`. -/
theorem inv_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (TauCeti.Probability.logNormalMeasure m v) P) :
    HasLaw (fun ω ↦ (X ω)⁻¹) (TauCeti.Probability.logNormalMeasure (-m) v) P := by
  rw [← logNormalMeasure_map_inv]
  exact (hasLaw_map (measurable_inv.aemeasurable)).comp hX

/-- Wicksell–Johnson reciprocal bridge for random variables: if `Y ~ LogNormal(μ, σ²)`, then
`(c + Y)⁻¹` follows `johnsonSBMeasure ((μ - log c) / σ) σ⁻¹ c⁻¹ 0`. -/
theorem inv_add_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ c σ : ℝ}
    (hY : HasLaw Y (TauCeti.Probability.logNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    (hc : 0 < c) (hσ : 0 < σ) :
    HasLaw (fun ω ↦ (c + Y ω)⁻¹)
      (johnsonSBMeasure ((μ - Real.log c) / σ) σ⁻¹ c⁻¹ 0) P := by
  rw [← map_inv_add_logNormalMeasure hc hσ]
  exact (hasLaw_map ((measurable_const_add c).inv.aemeasurable)).comp hY

end ProbabilityTheory.HasLaw
