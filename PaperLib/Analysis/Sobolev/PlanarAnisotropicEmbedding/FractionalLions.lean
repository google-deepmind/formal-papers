/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fractional Lions Vanishing Lemma on Finite-Dimensional Inner Product Spaces

Pure-proof under standard Lean axioms of the fractional Lions concentration--compactness vanishing
lemma on any finite-dimensional real inner product space `E` (in particular `ℝ^d`), for arbitrary
Bessel regularity `s > 0`, upper integrability exponent `p > 2`, and separate `L²`, `L^p`, and
`H^s` norm bounds `M₂`, `Mₚ`, `Mₛ`: if a sequence `(u n)` bounded in `H^s(E) ∩ L^p(E)` vanishes
uniformly in local `L²` mass on balls of radius `r > 0`, then `u n → 0` strongly in `L^q(E)` for
every `2 < q < p`. Also includes the equivalent `⨆ z` vanishing formulation and a sharpness
theorem showing that the uniform local `L²`-vanishing hypothesis cannot be omitted.

## Main declarations

* `PaperLib.Analysis.Sobolev.tendsto_eLpNorm_zero_of_bessel_vanishing`,
  `PaperLib.Analysis.Sobolev.tendsto_iSup_setIntegral_sq_ball_zero_iff`,
  `PaperLib.Analysis.Sobolev.tendsto_eLpNorm_zero_of_bessel_vanishing_iSup`: general fractional
  Lions vanishing lemma in both `∀ ε > 0` and `⨆ z` formulations.
* `PaperLib.Analysis.Sobolev.exists_bounded_translate_not_tendsto_eLpNorm`: sharpness theorem
  showing via translating a smooth bump function that boundedness in `H^s(E) ∩ L^p(E)` without
  uniform local `L²` vanishing does not imply `L^q(E)` convergence to `0`.

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter FourierTransform MeasureTheory Metric Set TauCeti Topology
open scoped BesselPotentialSpace ContDiff Convolution ENNReal InnerProductSpace NNReal Real
  SchwartzMap

section LionsVanishing

private def lionsBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def lionsKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (δ : ℝ) (x : E) : ℝ :=
  δ⁻¹ ^ Module.finrank ℝ E * (lionsBump E).normed (volume : Measure E) (δ⁻¹ • x)

private lemma lionsKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) (x : E) : 0 ≤ lionsKernel E δ x :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) ((lionsBump E).nonneg_normed _)

private lemma lionsKernel_support_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) :
    Function.support (lionsKernel E δ) ⊆ ball (0 : E) δ := by
  intro x hx
  have hmem : δ⁻¹ • x ∈ Function.support ((lionsBump E).normed (volume : Measure E)) := by
    intro h0; apply hx; simp [lionsKernel, h0]
  rw [(lionsBump E).support_normed_eq, mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hmem
  rw [mem_ball_zero_iff]
  calc ‖x‖ = δ * (δ⁻¹ * ‖x‖) := by field_simp [hδ.ne']
    _ < δ * (lionsBump E).rOut := mul_lt_mul_of_pos_left hmem hδ
    _ = δ := mul_one _

private lemma lionsKernel_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (lionsKernel E δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) δ)
    ((lionsKernel_support_subset hδ).trans ball_subset_closedBall)

private lemma lionsKernel_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (δ : ℝ) :
    ContDiff ℝ ∞ (lionsKernel E δ) :=
  contDiff_const.mul ((lionsBump E).contDiff_normed.comp (contDiff_id.const_smul δ⁻¹))

private lemma lionsKernel_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (lionsKernel E δ) volume :=
  (lionsKernel_contDiff δ).continuous.integrable_of_hasCompactSupport
    (lionsKernel_hasCompactSupport hδ)

private lemma lionsKernel_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : E, lionsKernel E δ x = 1 := by
  simp only [lionsKernel, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume)
    ((lionsBump E).normed (volume : Measure E)) δ⁻¹]
  · rw [(lionsBump E).integral_normed, smul_eq_mul, mul_one, mul_inv_cancel₀]
    exact pow_ne_zero _ (inv_ne_zero hδ.ne')
  · positivity

private lemma lionsKernel_eLpNorm_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (lionsKernel E δ) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (lionsKernel_integrable hδ).aestronglyMeasurable]
  have heq : ∫⁻ x : E, ‖lionsKernel E δ x‖ₑ =
      ∫⁻ x : E, ENNReal.ofReal (lionsKernel E δ x) :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lionsKernel_nonneg hδ x)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (lionsKernel_integrable hδ)
    (.of_forall fun x ↦ lionsKernel_nonneg hδ x), lionsKernel_integral hδ, ENNReal.ofReal_one]

private def lionsKernelSchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) : 𝓢(E, ℂ) :=
  ((lionsKernel_hasCompactSupport hδ).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (lionsKernel_contDiff δ))

private lemma lionsKernelSchwartz_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    lionsKernelSchwartz E hδ x = (lionsKernel E δ x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

private lemma fourier_lionsKernelSchwartz_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) (ξ : E) :
    𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ =
      𝓕 (lionsKernelSchwartz E zero_lt_one : E → ℂ) (δ • ξ) := by
  have hfn : (lionsKernelSchwartz E hδ : E → ℂ) =
      (δ⁻¹ ^ Module.finrank ℝ E : ℂ) •
        fun x ↦ lionsKernelSchwartz E zero_lt_one (δ⁻¹ • x) := by
    ext x
    simp only [lionsKernelSchwartz_apply, lionsKernel, inv_one, one_pow, one_mul, one_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hfn, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul]
  have habs : |(δ⁻¹) ^ Module.finrank ℝ E|⁻¹ = δ ^ Module.finrank ℝ E := by
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _), inv_pow, inv_inv]
  rw [habs, inv_inv, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  norm_cast
  have h1 : δ⁻¹ ^ Module.finrank ℝ E * δ ^ Module.finrank ℝ E = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow]
  rw [h1, Complex.ofReal_one, one_mul]

private lemma fourier_lionsKernelSchwartz_one_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    𝓕 (lionsKernelSchwartz E zero_lt_one : E → ℂ) 0 = 1 := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    lionsKernelSchwartz_apply]
  have hint := Complex.ofRealCLM.integral_comp_comm (lionsKernel_integrable (E := E) zero_lt_one)
  simpa [Complex.ofRealCLM_apply, lionsKernel_integral (E := E) zero_lt_one] using hint

private lemma exists_norm_one_sub_fourier_lionsKernel_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (ξ : E),
      ‖1 - 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ‖ ^ 2 *
          (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ C₀ * δ ^ (2 * min s 1) := by
  let F₁ : 𝓢(E, ℂ) := 𝓕 (lionsKernelSchwartz E zero_lt_one)
  let C₁ : ℝ := SchwartzMap.seminorm ℝ 0 1 F₁
  let C₂ : ℝ := SchwartzMap.seminorm ℝ 0 0 F₁
  have hC₁ : 0 ≤ C₁ := apply_nonneg _ _
  have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  let t : ℝ := min s 1
  have ht_pos : 0 < t := lt_min hs zero_lt_one
  have hts : t ≤ s := min_le_left s 1
  have ht1 : t ≤ 1 := min_le_right s 1
  refine ⟨max (C₁ ^ 2) ((1 + C₂) ^ 2), by positivity, fun {δ} hδ ξ ↦ ?_⟩
  have h0 : F₁ 0 = 1 := by
    simpa [F₁, SchwartzMap.fourier_coe] using fourier_lionsKernelSchwartz_one_zero (E := E)
  have hdiff : ∀ η : E, ‖1 - F₁ η‖ ≤ C₁ * ‖η‖ := fun η ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := F₁)
      (fun _ _ ↦ F₁.differentiableAt)
      (fun z _ ↦ by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := F₁) (x := z)]
        exact F₁.norm_iteratedFDeriv_le_seminorm ℝ 1 z)
      (mem_univ 0) (mem_univ η)
    rw [norm_sub_rev] at hmv
    simpa only [h0, sub_zero] using hmv
  have hsup : ∀ η : E, ‖1 - F₁ η‖ ≤ 1 + C₂ := fun η ↦
    (norm_sub_le 1 (F₁ η)).trans
      (by simpa using add_le_add_left (F₁.norm_le_seminorm ℝ η) 1)
  have hF : ‖1 - 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ‖ = ‖1 - F₁ (δ • ξ)‖ := by
    rw [fourier_lionsKernelSchwartz_eq hδ ξ]
    rfl
  rw [hF]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1le : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  by_cases hδξ : δ * ‖ξ‖ ≤ 1
  · by_cases hξ0 : ξ = 0
    · subst hξ0
      simp only [smul_zero, h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hδξ_pos : 0 < δ * ‖ξ‖ := mul_pos hδ hξ_pos
      have hpow_le : (δ * ‖ξ‖) ^ 2 ≤ (δ * ‖ξ‖) ^ (2 * t) := by
        rw [← Real.rpow_natCast (δ * ‖ξ‖) 2]
        exact Real.rpow_le_rpow_of_exponent_ge hδξ_pos hδξ (by norm_num; linarith)
      have hξ_pow : ‖ξ‖ ^ (2 * t) * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ 1 := by
        have h1 : ‖ξ‖ ^ (2 * t) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
          calc ‖ξ‖ ^ (2 * t)
              = (‖ξ‖ ^ (2 : ℕ)) ^ t := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]; norm_cast
            _ ≤ (1 + ‖ξ‖ ^ 2) ^ t := Real.rpow_le_rpow (sq_nonneg _)
                (by linarith [sq_nonneg ‖ξ‖]) ht_pos.le
            _ ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_le_rpow_of_exponent_le h1le hts
        calc ‖ξ‖ ^ (2 * t) * (1 + ‖ξ‖ ^ 2) ^ (-s)
            ≤ (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
      have hsq1 : ‖1 - F₁ (δ • ξ)‖ ^ 2 ≤ C₁ ^ 2 * (δ ^ (2 * t) * ‖ξ‖ ^ (2 * t)) := by
        calc ‖1 - F₁ (δ • ξ)‖ ^ 2
            ≤ (C₁ * ‖δ • ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdiff _) 2
          _ = C₁ ^ 2 * (δ * ‖ξ‖) ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
          _ ≤ C₁ ^ 2 * (δ * ‖ξ‖) ^ (2 * t) := by gcongr
          _ = C₁ ^ 2 * (δ ^ (2 * t) * ‖ξ‖ ^ (2 * t)) := by
              rw [Real.mul_rpow hδ.le (norm_nonneg ξ)]
      calc ‖1 - F₁ (δ • ξ)‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s)
          ≤ (C₁ ^ 2 * (δ ^ (2 * t) * ‖ξ‖ ^ (2 * t))) * (1 + ‖ξ‖ ^ 2) ^ (-s) := by gcongr
        _ = C₁ ^ 2 * δ ^ (2 * t) * (‖ξ‖ ^ (2 * t) * (1 + ‖ξ‖ ^ 2) ^ (-s)) := by ring
        _ ≤ C₁ ^ 2 * δ ^ (2 * t) * 1 := by gcongr
        _ = C₁ ^ 2 * δ ^ (2 * t) := mul_one _
        _ ≤ max (C₁ ^ 2) ((1 + C₂) ^ 2) * δ ^ (2 * t) := by
            gcongr; exact le_max_left _ _
  · push Not at hδξ
    have hξ_pos : 0 < ‖ξ‖ := by
      by_contra hle
      have h0' : ‖ξ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg ξ)
      rw [h0', mul_zero] at hδξ
      linarith
    have hinv_le : ‖ξ‖⁻¹ ≤ δ := by
      rw [inv_le_iff_one_le_mul₀ hξ_pos]
      linarith [mul_comm δ ‖ξ‖]
    have htail : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ δ ^ (2 * t) := by
      calc (1 + ‖ξ‖ ^ 2) ^ (-s)
          ≤ (1 + ‖ξ‖ ^ 2) ^ (-t) := Real.rpow_le_rpow_of_exponent_le h1le (neg_le_neg hts)
        _ ≤ (‖ξ‖ ^ 2) ^ (-t) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hξ_pos)
            (by linarith) (neg_nonpos.mpr ht_pos.le)
        _ = (‖ξ‖⁻¹) ^ (2 * t) := by
            rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
              Real.inv_rpow (norm_nonneg ξ), ← Real.rpow_neg (norm_nonneg ξ)]
            congr 1; ring
        _ ≤ δ ^ (2 * t) := Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
    have hsq2 : ‖1 - F₁ (δ • ξ)‖ ^ 2 ≤ (1 + C₂) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hsup _) 2
    calc ‖1 - F₁ (δ • ξ)‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s)
        ≤ (1 + C₂) ^ 2 * δ ^ (2 * t) := by gcongr
      _ ≤ max (C₁ ^ 2) ((1 + C₂) ^ 2) * δ ^ (2 * t) := by
          gcongr; exact le_max_right _ _

private lemma fourier_convolutionLp_lionsKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (hδ : 0 < δ) (U : Lp ℂ 2 (volume : Measure E)) :
    ((𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume U) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ *
        ((𝓕 U : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hschwartz (φ : 𝓢(E, ℂ)) :
      ((𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume (φ.toLp 2 volume)) :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ *
          ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
    let ψ : 𝓢(E, ℂ) :=
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (lionsKernelSchwartz E hδ) φ
    have htoLp : φ.toLp 2 volume = (φ.memLp 2 two_ne_zero volume).toLp φ :=
      Lp.ext ((φ.coeFn_toLp (p := 2) two_ne_zero volume).trans
        (φ.memLp 2 two_ne_zero volume).coeFn_toLp.symm)
    have hconv_eq :
        convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume (φ.toLp 2 volume) =
          ψ.toLp 2 volume := by
      refine Lp.ext ?_
      rw [htoLp]
      have h1 := convolutionLp_ae_eq_convolution (F := ℂ) ENNReal.ofNat_ne_top
        (lionsKernel_integrable hδ) (φ.memLp 2 two_ne_zero volume)
      filter_upwards [h1, ψ.coeFn_toLp (p := 2) two_ne_zero volume] with x hx1 hx2
      rw [hx1, hx2, SchwartzMap.convolution_apply]
      simp only [MeasureTheory.convolution_def, lionsKernelSchwartz_apply,
        ContinuousLinearMap.lsmul_apply, Complex.real_smul, smul_eq_mul]
    rw [hconv_eq, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 ψ).coeFn_toLp (p := 2) two_ne_zero volume,
      (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume] with ξ hξ1 hξ2
    rw [hξ1, hξ2, SchwartzMap.fourier_coe]
    change 𝓕 ψ ξ = 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ * 𝓕 φ ξ
    rw [SchwartzMap.fourier_convolution_apply,
      Real.fourier_smul_convolution_eq (lionsKernelSchwartz E hδ).integrable φ.integrable,
      SchwartzMap.fourier_coe]
    simp [smul_eq_mul]
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  choose φ hφ_dist using fun n : ℕ ↦
    Metric.denseRange_iff.mp hdense U (1 / ((n : ℝ) + 1)) (by positivity)
  have hφ_tend : Tendsto (fun n ↦ (φ n).toLp 2 volume) atTop (𝓝 U) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ)]
    calc dist U (SchwartzMap.toLpCLM ℝ ℂ 2 volume (φ n)) < 1 / ((n : ℝ) + 1) := hφ_dist n
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hF_tend : Tendsto (fun n ↦ 𝓕 ((φ n).toLp 2 volume)) atTop (𝓝 (𝓕 U)) :=
    (ContinuousLinearEquiv.continuous _).tendsto U |>.comp hφ_tend
  have hCF_tend : Tendsto
      (fun n ↦ 𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume
        ((φ n).toLp 2 volume))) atTop
      (𝓝 (𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume U))) :=
    ((ContinuousLinearEquiv.continuous _).comp
      (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume).continuous).tendsto U
        |>.comp hφ_tend
  have hm1 : TendstoInMeasure volume
      (fun n ξ ↦ ((𝓕 ((φ n).toLp 2 volume) : Lp ℂ 2 volume) : E → ℂ) ξ) atTop
      ((𝓕 U : Lp ℂ 2 volume) : E → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hF_tend)
  obtain ⟨ψ₁, hψ₁_tend, hae₁⟩ := hm1.exists_seq_tendsto_ae
  have hm2 : TendstoInMeasure volume
      (fun k ξ ↦ ((𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume
        ((φ (ψ₁ k)).toLp 2 volume)) : Lp ℂ 2 volume) : E → ℂ) ξ) atTop
      ((𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume U) : Lp ℂ 2 volume) :
        E → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hCF_tend.comp hψ₁_tend.tendsto_atTop))
  obtain ⟨ψ₂, hψ₂_tend, hae₂⟩ := hm2.exists_seq_tendsto_ae
  have hae_all : ∀ᵐ ξ ∂volume, ∀ k,
      ((𝓕 (convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume
        ((φ (ψ₁ (ψ₂ k))).toLp 2 volume)) : Lp ℂ 2 volume) : E → ℂ) ξ =
      𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ *
        ((𝓕 ((φ (ψ₁ (ψ₂ k))).toLp 2 volume) : Lp ℂ 2 volume) : E → ℂ) ξ :=
    ae_all_iff.mpr fun k ↦ hschwartz (φ (ψ₁ (ψ₂ k)))
  filter_upwards [hae₁, hae₂, hae_all] with ξ hξ1 hξ2 hξ_eq
  have hlim_rhs : Tendsto (fun k ↦ 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ *
      ((𝓕 ((φ (ψ₁ (ψ₂ k))).toLp 2 volume) : Lp ℂ 2 volume) : E → ℂ) ξ)
      atTop (𝓝 (𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ *
        ((𝓕 U : Lp ℂ 2 volume) : E → ℂ) ξ)) :=
    tendsto_const_nhds.mul (hξ1.comp hψ₂_tend.tendsto_atTop)
  exact tendsto_nhds_unique hξ2 (hlim_rhs.congr fun k ↦ (hξ_eq k).symm)

private lemma exists_bessel_fourier_rep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} (hu2 : MemLp u 2 volume) {s Mₛ : ℝ} (hs : 0 < s) (hMₛ : 0 ≤ Mₛ)
    (hb : TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (u x : ℂ)) ≤
      ENNReal.ofReal Mₛ) :
    ∃ W : H^{s}(E), ‖W.toLp‖ ≤ Mₛ ∧
      ((𝓕 (Complex.ofRealCLM.compLp (hu2.toLp u)) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          ((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by
  let U : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (hu2.toLp u)
  have hU_ae : (U : E → ℂ) =ᵐ[volume] fun x : E ↦ (u x : ℂ) :=
    EventuallyEq.trans (Complex.ofRealCLM.coeFn_compLp (hu2.toLp u))
      (hu2.coeFn_toLp.mono fun x hx ↦ by simp [hx])
  have hU_bessel : TemperedDistribution.besselPotentialNorm 2 s (U : E → ℂ) ≤
      ENNReal.ofReal Mₛ := by
    rwa [TemperedDistribution.besselPotentialNorm_congr_ae hU_ae]
  obtain ⟨_, d, g, -, hd, hg⟩ :=
    TemperedDistribution.besselPotentialNorm_lt_top_iff.mp
      (hU_bessel.trans_lt ENNReal.ofReal_lt_top)
  have hd_eq : d = (U : 𝓢'(E, ℂ)) := by
    ext φ; rw [(hd φ).2, Lp.toTemperedDistribution_apply]
  have hmem : TemperedDistribution.MemSobolev s 2 (U : 𝓢'(E, ℂ)) :=
    ⟨g, by rw [← hd_eq]; exact hg⟩
  let W : H^{s}(E) := hmem.toBesselPotentialSpace
  have hg_norm : ‖W.toLp‖ ≤ Mₛ := by
    have h1 := TemperedDistribution.besselPotentialNorm_lp_eq_enorm U hmem
    rw [h1] at hU_bessel
    have hnormW : ‖W‖ ≤ Mₛ :=
      (ENNReal.ofReal_le_ofReal_iff hMₛ).mp (by simpa [ofReal_norm] using hU_bessel)
    simpa [BesselPotentialSpace.norm_toLp_eq] using hnormW
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hW_eq : TemperedDistribution.smulLeftCLM ℂ w
        ((𝓕 W.toLp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      ((𝓕 U : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq W.toLp, ← W.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (g₁ := fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (by fun_prop) hw]
    have hprod :
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w =
          fun _ : E ↦ (1 : ℂ) := by
      ext ξ
      simp only [w, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      rw [show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
      simp
    rw [hprod, TemperedDistribution.smulLeftCLM_const, one_smul,
      Lp.fourier_toTemperedDistribution_eq U]
  have hw_loc : LocallyIntegrable
      (fun ξ ↦ w ξ * ((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ) volume := by
    refine ((Lp.memLp (𝓕 W.toLp)).norm.mono'
      (hw.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (.of_forall fun ξ ↦ ?_)).locallyIntegrable one_le_two
    have hw_le : ‖w ξ‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
    calc ‖w ξ * ((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖
        = ‖w ξ‖ * ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ := norm_mul _ _
      _ ≤ 1 * ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ := by gcongr
      _ = ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ := one_mul _
  refine ⟨W, hg_norm, Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 U) hw_loc fun φ ↦ ?_⟩
  have := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hW_eq.symm
  simpa only [Lp.smulLeftCLM_toTemperedDistribution_apply hw, smul_eq_mul] using this

private lemma convolution_fourier_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s C₀ : ℝ} (hs : 0 < s) (hC₀_nonneg : 0 ≤ C₀)
    (hC₀ : ∀ {δ : ℝ} (hδ : 0 < δ) (ξ : E),
      ‖1 - 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ‖ ^ 2 *
          (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ C₀ * δ ^ (2 * min s 1))
    {δ : ℝ} (hδ : 0 < δ) {u : E → ℝ} (hu2 : MemLp u 2 volume) {Mₛ : ℝ} (hMₛ : 0 ≤ Mₛ)
    (hb : TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (u x : ℂ)) ≤
      ENNReal.ofReal Mₛ) :
    ‖Complex.ofRealCLM.compLp (hu2.toLp u) -
      convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume
        (Complex.ofRealCLM.compLp (hu2.toLp u))‖ ^ 2 ≤
      (Real.sqrt (C₀ * δ ^ (2 * min s 1)) * Mₛ) ^ 2 := by
  let U : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (hu2.toLp u)
  let C_U := convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume U
  change ‖U - C_U‖ ^ 2 ≤ (Real.sqrt (C₀ * δ ^ (2 * min s 1)) * Mₛ) ^ 2
  obtain ⟨W, hg_norm, hFU_ae⟩ := exists_bessel_fourier_rep hu2 hs hMₛ hb
  have hF_diff : ((𝓕 (U - C_U) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (1 - 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ) *
        (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        ((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by
    have hmap : 𝓕 (U - C_U) = 𝓕 U - 𝓕 C_U := map_sub _ U C_U
    filter_upwards [Lp.coeFn_sub (𝓕 U) (𝓕 C_U), hFU_ae,
      fourier_convolutionLp_lionsKernel hδ U] with ξ hξ1 hξ2 hξ3
    rw [hmap, hξ1]; simp only [Pi.sub_apply]; rw [hξ3, hξ2]; ring
  have hpoint_sq : ∀ᵐ ξ ∂volume,
      ‖((𝓕 (U - C_U) : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 ≤
        (C₀ * δ ^ (2 * min s 1)) * ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 := by
    filter_upwards [hF_diff] with ξ hξ
    rw [hξ, norm_mul, norm_mul, mul_pow, mul_pow]
    have hw_sq : ‖((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))‖ ^ 2 =
        (1 + ‖ξ‖ ^ 2) ^ (-s) := by
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hpos.le]
      congr 1; ring
    rw [hw_sq]
    exact mul_le_mul_of_nonneg_right (hC₀ hδ ξ) (sq_nonneg _)
  have hlp_sq (f : Lp ℂ 2 (volume : Measure E)) :
      ‖f‖ ^ 2 = ∫ ξ : E, ‖(f : E → ℂ) ξ‖ ^ 2 := by
    have hmem : MemLp (f : E → ℂ) 2 volume := Lp.memLp f
    have hto : hmem.toLp (f : E → ℂ) = f := Lp.toLp_coeFn f hmem
    simpa [hto] using hmem.norm_toLp_sq
  have h1 : ‖U - C_U‖ ^ 2 =
      ∫ ξ : E, ‖((𝓕 (U - C_U) : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq (U - C_U), hlp_sq]
  have h2 : ∫ ξ : E, ‖((𝓕 (U - C_U) : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 ≤
      (C₀ * δ ^ (2 * min s 1)) * ∫ ξ : E, ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      ((Lp.memLp _).norm.integrable_sq.const_mul _) hpoint_sq
  have h3 : (C₀ * δ ^ (2 * min s 1)) * ∫ ξ : E, ‖((𝓕 W.toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 ≤
      (Real.sqrt (C₀ * δ ^ (2 * min s 1)) * Mₛ) ^ 2 := by
    rw [← hlp_sq (𝓕 W.toLp), Lp.norm_fourier_eq, mul_pow,
      Real.sq_sqrt (mul_nonneg hC₀_nonneg (by positivity))]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg W.toLp]) hg_norm)
      (mul_nonneg hC₀_nonneg (by positivity))
  exact h1.trans_le (h2.trans h3)

private lemma eLpNorm_sub_convolution_lionsKernel_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s C₀ : ℝ} (hs : 0 < s) (hC₀_nonneg : 0 ≤ C₀)
    (hC₀ : ∀ {δ : ℝ} (hδ : 0 < δ) (ξ : E),
      ‖1 - 𝓕 (lionsKernelSchwartz E hδ : E → ℂ) ξ‖ ^ 2 *
          (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ C₀ * δ ^ (2 * min s 1))
    {δ : ℝ} (hδ : 0 < δ) {u : E → ℝ} (hu2 : MemLp u 2 volume) {Mₛ : ℝ} (hMₛ : 0 ≤ Mₛ)
    (hb : TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (u x : ℂ)) ≤
      ENNReal.ofReal Mₛ) :
    eLpNorm (u - lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (C₀ * δ ^ (2 * min s 1)) * Mₛ) := by
  let U : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp (hu2.toLp u)
  let C_U := convolutionLp ENNReal.ofNat_ne_top (lionsKernel E δ) volume U
  have hU_ae : (U : E → ℂ) =ᵐ[volume] fun x : E ↦ (u x : ℂ) :=
    EventuallyEq.trans (Complex.ofRealCLM.coeFn_compLp (hu2.toLp u))
      (hu2.coeFn_toLp.mono fun x hx ↦ by simp [hx])
  have hdiff_ae : ((U - C_U : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume] fun x : E ↦
      ((u - lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x : ℂ) := by
    have hC_ae := convolutionLp_ae_eq_convolution (F := ℂ) ENNReal.ofNat_ne_top
      (lionsKernel_integrable hδ) (Lp.memLp U)
    rw [Lp.toLp_coeFn] at hC_ae
    have hconv_U :
        (lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (U : E → ℂ)) =ᵐ[
          volume]
          fun x : E ↦
            ((lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x : ℂ) := by
      filter_upwards [] with x
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
        Complex.real_smul, smul_eq_mul]
      have hAE : (fun t ↦ (lionsKernel E δ t : ℂ) * (U : E → ℂ) (x - t)) =ᵐ[volume]
          fun t ↦ (lionsKernel E δ t : ℂ) * (u (x - t) : ℂ) :=
        ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hU_ae).mono
          fun t ht ↦ by simp [ht]
      rw [integral_congr_ae hAE]
      simp_rw [← Complex.ofReal_mul, ← Complex.ofRealCLM_apply]
      have hk2 : MemLp (lionsKernel E δ) 2 volume :=
        (lionsKernel_contDiff δ).continuous.memLp_of_hasCompactSupport
          (lionsKernel_hasCompactSupport hδ)
      have hu_trans : MemLp (fun t ↦ u (x - t)) 2 volume :=
        hu2.comp_measurePreserving (volume.measurePreserving_sub_left x)
      simpa only [Pi.mul_apply] using
        Complex.ofRealCLM.integral_comp_comm (hk2.integrable_mul hu_trans)
    filter_upwards [Lp.coeFn_sub U C_U, hU_ae, hC_ae, hconv_U] with x hx1 hx2 hx3 hx4
    simp only [C_U] at hx1 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]; simp [Pi.sub_apply]
  have hconv_meas : AEStronglyMeasurable
      (u - lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) volume :=
    hu2.aestronglyMeasurable.sub
      ((lionsKernel_hasCompactSupport hδ).continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (lionsKernel_contDiff δ).continuous
        (hu2.locallyIntegrable one_le_two)).aestronglyMeasurable
  have heLp_eq : eLpNorm (u - lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) 2
      volume = eLpNorm ((U - C_U : Lp ℂ 2 volume) : E → ℂ) 2 volume := by
    refine eLpNorm_congr_norm_ae hconv_meas (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hdiff_ae] with x hx
    have hx' : (((u - lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x : ℝ) : ℂ) =
        ((U - C_U : Lp ℂ 2 volume) : E → ℂ) x := hx.symm
    have hnorm := congrArg norm hx'
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    simpa [Pi.sub_apply] using hnorm
  have hnorm_sq : ‖U - C_U‖ ^ 2 ≤ (Real.sqrt (C₀ * δ ^ (2 * min s 1)) * Mₛ) ^ 2 :=
    convolution_fourier_norm_sq_le hs hC₀_nonneg hC₀ hδ hu2 hMₛ hb
  rw [heLp_eq, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq hnorm_sq (by positivity))

private lemma eLpNorm_convolution_lionsKernel_top_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ r ε : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) {u : E → ℝ} (hu2 : MemLp u 2 volume)
    (hball : ∀ z : E, ∫ x in ball z r, (u x) ^ 2 ≤ ε) :
    eLpNorm (lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ⊤ volume ≤
      ENNReal.ofReal (Real.sqrt (∫ t : E, (lionsKernel E δ t) ^ 2) * Real.sqrt ε) := by
  have hk2 : MemLp (lionsKernel E δ) 2 volume :=
    (lionsKernel_contDiff δ).continuous.memLp_of_hasCompactSupport
      (lionsKernel_hasCompactSupport hδ)
  have hu2_int : Integrable (fun t : E ↦ (u t) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu2.norm.integrable_sq
  refine (eLpNorm_le_of_ae_bound
    ((lionsKernel_hasCompactSupport hδ).continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (lionsKernel_contDiff δ).continuous
      (hu2.locallyIntegrable one_le_two)).aestronglyMeasurable
    (C := Real.sqrt (∫ t : E, (lionsKernel E δ t) ^ 2) * Real.sqrt ε)
    (.of_forall fun z ↦ ?_)).trans_eq (by
      simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul])
  have hsupp : (lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z =
      ∫ t in ball z δ, lionsKernel E δ (z - t) * u t := by
    rw [show (lionsKernel E δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z =
        ∫ t : E, lionsKernel E δ (z - t) * u t by simp [MeasureTheory.convolution_eq_swap]]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : z - t ∉ Function.support (lionsKernel E δ) := fun hmem ↦ by
      have hb := lionsKernel_support_subset hδ hmem
      rw [mem_ball_zero_iff, norm_sub_rev] at hb
      exact ht (by simpa [mem_ball, dist_eq_norm] using hb)
    rw [Function.notMem_support.mp hnot, zero_mul]
  let μz := (volume : Measure E).restrict (ball z δ)
  have hk_loc : MemLp (fun t ↦ lionsKernel E δ (z - t)) 2 μz :=
    (hk2.comp_measurePreserving (volume.measurePreserving_sub_left z)).restrict _
  have hu_loc : MemLp u 2 μz := hu2.restrict _
  let fLp : Lp ℝ 2 μz := hk_loc.toLp _
  let gLp : Lp ℝ 2 μz := hu_loc.toLp u
  have hcs : |∫ t in ball z δ, lionsKernel E δ (z - t) * u t| ≤ ‖fLp‖ * ‖gLp‖ := by
    have hin : ∫ t in ball z δ, lionsKernel E δ (z - t) * u t = ⟪fLp, gLp⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_loc.coeFn_toLp, hu_loc.coeFn_toLp] with t ht1 ht2
      simp only [RCLike.inner_apply, conj_trivial, ht1, ht2, fLp, gLp, mul_comm]
    rw [hin]; exact abs_real_inner_le_norm fLp gLp
  have hfLp_le : ‖fLp‖ ≤ Real.sqrt (∫ t : E, (lionsKernel E δ t) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hf_sq : ‖fLp‖ ^ 2 = ∫ t in ball z δ, (lionsKernel E δ (z - t)) ^ 2 := by
      rw [hk_loc.norm_toLp_sq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rfl
    have hk_sub : Integrable (fun t : E ↦ (lionsKernel E δ (z - t)) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs, Function.comp_def] using
        (hk2.comp_measurePreserving (volume.measurePreserving_sub_left z)).norm.integrable_sq
    rw [hf_sq]
    calc ∫ t in ball z δ, (lionsKernel E δ (z - t)) ^ 2
        ≤ ∫ t : E, (lionsKernel E δ (z - t)) ^ 2 :=
          setIntegral_le_integral hk_sub (.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ t : E, (lionsKernel E δ t) ^ 2 :=
          integral_sub_left_eq_self (fun t ↦ (lionsKernel E δ t) ^ 2) volume z
  have hgLp_le : ‖gLp‖ ≤ Real.sqrt ε := by
    refine Real.le_sqrt_of_sq_le ?_
    have hg_sq : ‖gLp‖ ^ 2 = ∫ t in ball z δ, (u t) ^ 2 := by
      rw [hu_loc.norm_toLp_sq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hg_sq]
    calc ∫ t in ball z δ, (u t) ^ 2
        ≤ ∫ t in ball z r, (u t) ^ 2 :=
          setIntegral_mono_set hu2_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (ball_subset_ball hδr))
      _ ≤ ε := hball z
  rw [hsupp, Real.norm_eq_abs]
  exact hcs.trans (mul_le_mul hfLp_le hgLp_le (norm_nonneg _) (Real.sqrt_nonneg _))

/-! ### 2. General Fractional Lions Vanishing Lemma -/

/-- **General Fractional Lions Vanishing Lemma**: on any finite-dimensional real inner product
space `E`, if `(u n)` is uniformly bounded in `L²(E)`, `L^p(E)` (`2 < p`), and `H^s(E)`
(`0 < s`) and vanishes uniformly in local `L²` mass on balls of radius `r > 0`, then
`u n → 0` strongly in `L^q(E)` for every `2 < q < p`. -/
public theorem tendsto_eLpNorm_zero_of_bessel_vanishing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : ℕ → E → ℝ} {s p M₂ Mₚ Mₛ : ℝ} (hs : 0 < s) (hp : 2 < p)
    (hu2 : ∀ n, MemLp (u n) 2 (volume : Measure E))
    (hM2 : ∀ n, eLpNorm (u n) 2 (volume : Measure E) ≤ ENNReal.ofReal M₂)
    (hMp : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume : Measure E) ≤ ENNReal.ofReal Mₚ)
    (hMs : ∀ n, TemperedDistribution.besselPotentialNorm 2 s
        (fun z : E ↦ (u n z : ℂ)) ≤ ENNReal.ofReal Mₛ)
    {r : ℝ} (hr : 0 < r)
    (hvan : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : E,
      ∫ x in ball z r, (u n x) ^ 2 ≤ ε)
    {q : ℝ} (hq2 : 2 < q) (hqp : q < p) :
    Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal q) (volume : Measure E))
      atTop (𝓝 0) := by
  let M₂' : ℝ := max M₂ 1
  let Mₚ' : ℝ := max Mₚ 1
  let Mₛ' : ℝ := max Mₛ 1
  have hM₂'_pos : 0 < M₂' := lt_of_lt_of_le zero_lt_one (le_max_right M₂ 1)
  have hMₚ'_pos : 0 < Mₚ' := lt_of_lt_of_le zero_lt_one (le_max_right Mₚ 1)
  have hMₛ'_pos : 0 < Mₛ' := lt_of_lt_of_le zero_lt_one (le_max_right Mₛ 1)
  have hM'2 (n : ℕ) : eLpNorm (u n) 2 volume ≤ ENNReal.ofReal M₂' :=
    (hM2 n).trans (ENNReal.ofReal_le_ofReal (le_max_left M₂ 1))
  have hM'p (n : ℕ) : eLpNorm (u n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Mₚ' :=
    (hMp n).trans (ENNReal.ofReal_le_ofReal (le_max_left Mₚ 1))
  have hH' (n : ℕ) : TemperedDistribution.besselPotentialNorm 2 s
      (fun z : E ↦ (u n z : ℂ)) ≤ ENNReal.ofReal Mₛ' :=
    (hMs n).trans (ENNReal.ofReal_le_ofReal (le_max_left Mₛ 1))
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_norm_one_sub_fourier_lionsKernel_sq_le (E := E) hs
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have h1q_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1p_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let t : ℝ := min s 1
  have ht_pos : 0 < t := lt_min hs zero_lt_one
  let θ₁ : ℝ := (1 / 2 - 1 / q) / (1 / 2 - 1 / p)
  have hhalf_p : 0 < 1 / 2 - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp
    linarith
  have hhalf_q : 0 < 1 / 2 - 1 / q := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt two_pos hq2
    linarith
  have hqp_inv : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq_pos hqp
  have hθ₁_pos : 0 < θ₁ := div_pos hhalf_q hhalf_p
  have hθ₁_lt : θ₁ < 1 := (div_lt_one hhalf_p).mpr (by linarith)
  have h1θ₁_pos : 0 < 1 - θ₁ := sub_pos.mpr hθ₁_lt
  have hexp_2p : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - θ₁) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ₁ * (ENNReal.ofReal p)⁻¹ := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2eq, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_mul h1θ₁_pos.le,
      ← ENNReal.ofReal_mul hθ₁_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [θ₁]
    field_simp [hq_pos.ne', hp_pos.ne', hhalf_p.ne']
    ring
  let θ₂ : ℝ := 1 - 2 / q
  have h2q_lt : 2 / q < 1 := (div_lt_one hq_pos).mpr hq2
  have hθ₂_pos : 0 < θ₂ := sub_pos.mpr h2q_lt
  have h1θ₂_eq : 1 - θ₂ = 2 / q := by dsimp only [θ₂]; ring
  have hexp_2top : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - θ₂) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ₂ * (⊤ : ℝ≥0∞)⁻¹ := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [ENNReal.inv_top, mul_zero, add_zero, h2eq, h1θ₂_eq,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hq_pos.ne']
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  obtain ⟨ε₀, _, hε₀_pos, hε₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  set η₁ : ℝ := ε₀ / 2
  have hη₁_pos : 0 < η₁ := half_pos (ENNReal.ofReal_pos.mp hε₀_pos)
  set K₁ : ℝ := (Real.sqrt C₀ * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁ + 1
  have hK₁_pos : 0 < K₁ := by positivity
  set δ : ℝ := min r ((η₁ / K₁) ^ (1 / (t * (1 - θ₁))))
  have hδ_pos : 0 < δ := lt_min hr (by positivity)
  have htail_bound :
      (Real.sqrt (C₀ * δ ^ (2 * t)) * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁ ≤ η₁ := by
    have hδ_le : δ ≤ (η₁ / K₁) ^ (1 / (t * (1 - θ₁))) := min_le_right _ _
    have hrt : Real.sqrt (C₀ * δ ^ (2 * t)) = Real.sqrt C₀ * δ ^ t := by
      rw [Real.sqrt_mul hC₀_nonneg, show (2 : ℝ) * t = t * ((2 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_mul hδ_pos.le, Real.rpow_natCast, Real.sqrt_sq (by positivity)]
    have hpow : (δ ^ t) ^ (1 - θ₁) ≤ η₁ / K₁ := by
      rw [← Real.rpow_mul hδ_pos.le]
      calc δ ^ (t * (1 - θ₁))
          ≤ ((η₁ / K₁) ^ (1 / (t * (1 - θ₁)))) ^ (t * (1 - θ₁)) :=
            Real.rpow_le_rpow (by positivity) hδ_le (by positivity)
        _ = η₁ / K₁ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
              Real.rpow_one]
    have hK₁_ge : (Real.sqrt C₀ * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁ ≤ K₁ := by
      dsimp only [K₁]; linarith
    calc (Real.sqrt (C₀ * δ ^ (2 * t)) * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁
        = (Real.sqrt C₀ * Mₛ' * δ ^ t) ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁ := by
          rw [hrt]; ring_nf
      _ = ((Real.sqrt C₀ * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁) * (δ ^ t) ^ (1 - θ₁) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ K₁ * (η₁ / K₁) := mul_le_mul hK₁_ge hpow (by positivity) hK₁_pos.le
      _ = η₁ := mul_div_cancel₀ η₁ hK₁_pos.ne'
  set Cδ : ℝ := Real.sqrt (∫ x : E, (lionsKernel E δ x) ^ 2)
  have hCδ_nonneg : 0 ≤ Cδ := Real.sqrt_nonneg _
  set K₂ : ℝ := M₂' ^ (2 / q) * (Cδ + 1) ^ θ₂
  have hK₂_pos : 0 < K₂ := by positivity
  set ε₁ : ℝ := ((η₁ / K₂) ^ (1 / θ₂)) ^ 2
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨N, hN⟩ := hvan ε₁ hε₁_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  let ρδ : E → ℝ := lionsKernel E δ
  let v_n : E → ℝ := ρδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u n
  have hv_bd {r' : ℝ≥0∞} {M : ℝ} (hr' : 1 ≤ r')
      (hur' : eLpNorm (u n) r' volume ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
      eLpNorm v_n r' volume ≤ ENNReal.ofReal M := by
    have hsum : (1 : ℝ≥0∞)⁻¹ + r'⁻¹ = 1 + r'⁻¹ := by simp
    calc eLpNorm v_n r' volume
        ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm ρδ 1 volume *
            eLpNorm (u n) r' volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) le_rfl
            hr' hsum (lionsKernel_integrable hδ_pos).aestronglyMeasurable
            (hu2 n).aestronglyMeasurable
      _ = ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm (u n) r' volume := by
          rw [lionsKernel_eLpNorm_one hδ_pos, mul_one]
      _ ≤ 1 * ENNReal.ofReal M := by gcongr; simp
      _ = ENNReal.ofReal M := one_mul _
  have hvp : eLpNorm v_n (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Mₚ' :=
    hv_bd h1p_le (hM'p n) hMₚ'_pos.le
  have hv_top : eLpNorm v_n ⊤ volume ≤ ENNReal.ofReal (Cδ * Real.sqrt ε₁) :=
    eLpNorm_convolution_lionsKernel_top_le hδ_pos (min_le_left _ _) (hu2 n) (hN n hn)
  have hdiff2 : eLpNorm (u n - v_n) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (C₀ * δ ^ (2 * t)) * Mₛ') :=
    eLpNorm_sub_convolution_lionsKernel_two_le hs hC₀_nonneg hC₀ hδ_pos (hu2 n) hMₛ'_pos.le
      (hH' n)
  have hdiffp : eLpNorm (u n - v_n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (2 * Mₚ') := by
    calc eLpNorm (u n - v_n) (ENNReal.ofReal p) volume
        ≤ eLpNorm (u n) (ENNReal.ofReal p) volume + eLpNorm v_n (ENNReal.ofReal p) volume :=
          eLpNorm_sub_le h1p_le
      _ ≤ ENNReal.ofReal Mₚ' + ENNReal.ofReal Mₚ' := add_le_add (hM'p n) hvp
      _ = ENNReal.ofReal (2 * Mₚ') := by
          rw [← ENNReal.ofReal_add hMₚ'_pos.le hMₚ'_pos.le]; ring_nf
  have hdiffq : eLpNorm (u n - v_n) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η₁ := by
    calc eLpNorm (u n - v_n) (ENNReal.ofReal q) volume
        ≤ eLpNorm (u n - v_n) 2 volume ^ (1 - θ₁) *
            eLpNorm (u n - v_n) (ENNReal.ofReal p) volume ^ θ₁ :=
          eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ₁_pos.le, hθ₁_lt.le⟩ hexp_2p
      _ ≤ ENNReal.ofReal (Real.sqrt (C₀ * δ ^ (2 * t)) * Mₛ') ^ (1 - θ₁) *
            ENNReal.ofReal (2 * Mₚ') ^ θ₁ := by gcongr
      _ = ENNReal.ofReal
            ((Real.sqrt (C₀ * δ ^ (2 * t)) * Mₛ') ^ (1 - θ₁) * (2 * Mₚ') ^ θ₁) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h1θ₁_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ₁_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal η₁ := ENNReal.ofReal_le_ofReal htail_bound
  have hvq_bound : M₂' ^ (2 / q) * (Cδ * Real.sqrt ε₁) ^ θ₂ ≤ η₁ := by
    have hsqrt_ε₁ : Real.sqrt ε₁ = (η₁ / K₂) ^ (1 / θ₂) := by
      dsimp only [ε₁]
      exact Real.sqrt_sq (by positivity)
    have hpow : (Real.sqrt ε₁) ^ θ₂ = η₁ / K₂ := by
      rw [hsqrt_ε₁, ← Real.rpow_mul (by positivity), one_div_mul_cancel hθ₂_pos.ne',
        Real.rpow_one]
    calc M₂' ^ (2 / q) * (Cδ * Real.sqrt ε₁) ^ θ₂
        ≤ M₂' ^ (2 / q) * ((Cδ + 1) * Real.sqrt ε₁) ^ θ₂ := by
          gcongr; linarith
      _ = K₂ * (Real.sqrt ε₁) ^ θ₂ := by
          rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
          dsimp only [K₂]; ring
      _ = K₂ * (η₁ / K₂) := by rw [hpow]
      _ = η₁ := mul_div_cancel₀ η₁ hK₂_pos.ne'
  have hθ₂_le_one : θ₂ ≤ 1 := sub_le_self 1 (by positivity)
  have hvq : eLpNorm v_n (ENNReal.ofReal q) volume ≤ ENNReal.ofReal η₁ := by
    calc eLpNorm v_n (ENNReal.ofReal q) volume
        ≤ eLpNorm v_n 2 volume ^ (1 - θ₂) * eLpNorm v_n ⊤ volume ^ θ₂ :=
          eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ₂_pos.le, hθ₂_le_one⟩ hexp_2top
      _ ≤ ENNReal.ofReal M₂' ^ (2 / q) * ENNReal.ofReal (Cδ * Real.sqrt ε₁) ^ θ₂ := by
          rw [h1θ₂_eq]; gcongr; exact hv_bd (r' := 2) (by norm_num) (hM'2 n) hM₂'_pos.le
      _ = ENNReal.ofReal (M₂' ^ (2 / q) * (Cδ * Real.sqrt ε₁) ^ θ₂) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hM₂'_pos.le (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ₂_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal η₁ := ENNReal.ofReal_le_ofReal hvq_bound
  have hu_split : u n = (u n - v_n) + v_n := by ext x; simp
  have hle_eps : eLpNorm (u n) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ε₀ := by
    calc eLpNorm (u n) (ENNReal.ofReal q) volume
        = eLpNorm ((u n - v_n) + v_n) (ENNReal.ofReal q) volume := by rw [← hu_split]
      _ ≤ eLpNorm (u n - v_n) (ENNReal.ofReal q) volume +
            eLpNorm v_n (ENNReal.ofReal q) volume :=
          eLpNorm_add_le h1q_le
      _ ≤ ENNReal.ofReal η₁ + ENNReal.ofReal η₁ := add_le_add hdiffq hvq
      _ = ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_add hη₁_pos.le hη₁_pos.le]; simp [η₁]
  exact (lt_of_le_of_lt hle_eps hε₀_lt).le

/-- Equivalence between uniform ball vanishing and
`⨆ z, ∫ x in ball z r, (u n x) ^ 2 → 0`. -/
public theorem tendsto_iSup_setIntegral_sq_ball_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : ℕ → E → ℝ} (hu2 : ∀ n, MemLp (u n) 2 (volume : Measure E)) (r : ℝ) :
    Tendsto (fun n ↦ ⨆ z : E, ∫ x in ball z r, (u n x) ^ 2) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : E,
        ∫ x in ball z r, (u n x) ^ 2 ≤ ε := by
  have hbdd (n : ℕ) : BddAbove (range fun z : E ↦ ∫ x in ball z r, (u n x) ^ 2) :=
    ⟨∫ x : E, (u n x) ^ 2, by
      rintro _ ⟨z, rfl⟩
      have hint : Integrable (fun x : E ↦ (u n x) ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hu2 n).norm.integrable_sq
      exact setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)⟩
  have hnonneg (n : ℕ) : 0 ≤ ⨆ z : E, ∫ x in ball z r, (u n x) ^ 2 :=
    Real.iSup_nonneg fun z ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]
  constructor
  · intro htend ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun n hn z ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)] at hlt
    exact (le_ciSup (hbdd n) z).trans hlt.le
  · intro hvan ε hε
    obtain ⟨N, hN⟩ := hvan (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
    exact (ciSup_le fun z ↦ hN n hn z).trans_lt (half_lt_self hε)

/-- `iSup`-phrased form of the general fractional Lions vanishing lemma. -/
public theorem tendsto_eLpNorm_zero_of_bessel_vanishing_iSup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : ℕ → E → ℝ} {s p M₂ Mₚ Mₛ : ℝ} (hs : 0 < s) (hp : 2 < p)
    (hu2 : ∀ n, MemLp (u n) 2 (volume : Measure E))
    (hM2 : ∀ n, eLpNorm (u n) 2 (volume : Measure E) ≤ ENNReal.ofReal M₂)
    (hMp : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume : Measure E) ≤ ENNReal.ofReal Mₚ)
    (hMs : ∀ n, TemperedDistribution.besselPotentialNorm 2 s
        (fun z : E ↦ (u n z : ℂ)) ≤ ENNReal.ofReal Mₛ)
    {r : ℝ} (hr : 0 < r)
    (hvan : Tendsto (fun n ↦ ⨆ z : E, ∫ x in ball z r, (u n x) ^ 2) atTop (𝓝 0))
    {q : ℝ} (hq2 : 2 < q) (hqp : q < p) :
    Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal q) (volume : Measure E))
      atTop (𝓝 0) :=
  tendsto_eLpNorm_zero_of_bessel_vanishing hs hp hu2 hM2 hMp hMs hr
    ((tendsto_iSup_setIntegral_sq_ball_zero_iff hu2 r).mp hvan) hq2 hqp

end LionsVanishing

/-! ### 3. Sharpness and Non-Vacuity -/

/-- **Sharpness of the vanishing hypothesis**: on any nontrivial finite-dimensional real inner
product space `E`, for any `s : ℝ` and `2 < q < p`, translating a nonzero smooth compactly
supported bump function yields a sequence uniformly bounded in `L²(E)`, `L^p(E)`, and `H^s(E)`
whose `L^q(E)` norm fails to converge to `0`. -/
public theorem exists_bounded_translate_not_tendsto_eLpNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s p q : ℝ} (hq2 : 2 < q) (_hqp : q < p) :
    ∃ (u : ℕ → E → ℝ) (M₂ Mₚ Mₛ : ℝ),
      (∀ n, MemLp (u n) 2 (volume : Measure E)) ∧
      (∀ n, eLpNorm (u n) 2 (volume : Measure E) ≤ ENNReal.ofReal M₂) ∧
      (∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume : Measure E) ≤ ENNReal.ofReal Mₚ) ∧
      (∀ n, TemperedDistribution.besselPotentialNorm 2 s
          (fun z : E ↦ (u n z : ℂ)) ≤ ENNReal.ofReal Mₛ) ∧
      ¬ Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal q) (volume : Measure E))
          atTop (𝓝 0) := by
  obtain ⟨e₀, _he₀⟩ := exists_ne (0 : E)
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : ℕ → E → ℝ := fun n x ↦ b (x - (n : ℝ) • e₀)
  let bC : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hbC_apply (x : E) : bC x = (b x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hb_mem (r : ℝ≥0∞) : MemLp (b : E → ℝ) r (volume : Measure E) :=
    b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have hu_mem (r : ℝ≥0∞) (n : ℕ) : MemLp (u n) r (volume : Measure E) :=
    (hb_mem r).comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) • e₀))
  have hu_eLp (r : ℝ≥0∞) (n : ℕ) :
      eLpNorm (u n) r (volume : Measure E) = eLpNorm (b : E → ℝ) r (volume : Measure E) :=
    eLpNorm_comp_measurePreserving b.continuous.aestronglyMeasurable
      (measurePreserving_sub_right volume ((n : ℝ) • e₀))
  have hb_int : Integrable (fun x : E ↦ (b x : ℂ)) volume :=
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).ofReal
  have hu_int (n : ℕ) : Integrable (fun x : E ↦ (u n x : ℂ)) volume :=
    hb_int.comp_sub_right ((n : ℝ) • e₀)
  have hb_bessel_lt : TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (b x : ℂ)) < ⊤ := by
    have hfun : (fun x : E ↦ (b x : ℂ)) = (bC : E → ℂ) := by ext x; exact (hbC_apply x).symm
    rw [hfun, TemperedDistribution.besselPotentialNorm_schwartzMap_eq]
    exact eNorm_lt_top
  have hu_bessel_eq (n : ℕ) :
      TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (u n x : ℂ)) =
        TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (b x : ℂ)) := by
    let uC : 𝓢(E, ℂ) :=
      ((b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight ((n : ℝ) • e₀))).comp_left
        Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_id.sub contDiff_const)))
    have huC_eq : (fun x : E ↦ (u n x : ℂ)) = (uC : E → ℂ) := by
      ext x; rfl
    have hbC_eq : (fun x : E ↦ (b x : ℂ)) = (bC : E → ℂ) := by
      ext x; exact (hbC_apply x).symm
    have hwt_cont : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0)
    rw [TemperedDistribution.besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable s (hu_int n),
      TemperedDistribution.besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable s hb_int]
    refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun ξ ↦ ?_)
    · rw [huC_eq]
      have hfc : Continuous (𝓕 (uC : E → ℂ)) := by
        simpa [SchwartzMap.fourier_coe] using (𝓕 uC).continuous
      exact (hwt_cont.smul hfc).aestronglyMeasurable
    · rw [hbC_eq]
      have hfc : Continuous (𝓕 (bC : E → ℂ)) := by
        simpa [SchwartzMap.fourier_coe] using (𝓕 bC).continuous
      exact (hwt_cont.smul hfc).aestronglyMeasurable
    · simp only [norm_smul, Real.norm_eq_abs]
      congr 1
      have hfour : 𝓕 (fun x : E ↦ (u n x : ℂ)) ξ =
          (Real.fourierChar (-⟪(n : ℝ) • e₀, ξ⟫_ℝ) : ℂ) * 𝓕 (fun x : E ↦ (b x : ℂ)) ξ := by
        rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
          ← integral_add_right_eq_self
            (fun y : E ↦ Real.fourierChar (-⟪y, ξ⟫_ℝ) • (u n y : ℂ)) ((n : ℝ) • e₀)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [u, inner_add_left, neg_add, sub_eq_add_neg, add_neg_cancel_right,
          AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul]
        ring
      rw [hfour, norm_mul, Circle.norm_coe, one_mul]
  have hb_q_pos : 0 < eLpNorm (b : E → ℝ) (ENNReal.ofReal q) (volume : Measure E) := by
    by_contra hle
    have h0 : eLpNorm (b : E → ℝ) (ENNReal.ofReal q) volume = 0 :=
      le_antisymm (not_lt.mp hle) zero_le
    have hq_ne : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have hbae : (b : E → ℝ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq_ne).mp h0
    have hball_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume 0 one_pos
    have hsub : ball (0 : E) 1 ⊆ {x : E | b x ≠ 0} := fun x hx ↦ by
      have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
      change b x ≠ 0
      rw [b.one_of_mem_closedBall hx']
      exact one_ne_zero
    exact hball_pos.ne' (measure_mono_null hsub (ae_iff.mp hbae))
  refine ⟨u, (eLpNorm (b : E → ℝ) 2 volume).toReal,
    (eLpNorm (b : E → ℝ) (ENNReal.ofReal p) volume).toReal,
    (TemperedDistribution.besselPotentialNorm 2 s (fun x : E ↦ (b x : ℂ))).toReal,
    fun n ↦ hu_mem 2 n, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun htend ↦ ?_⟩
  · rw [hu_eLp 2 n, ENNReal.ofReal_toReal (hb_mem 2).eLpNorm_lt_top.ne]
  · rw [hu_eLp (ENNReal.ofReal p) n,
      ENNReal.ofReal_toReal (hb_mem (ENNReal.ofReal p)).eLpNorm_lt_top.ne]
  · rw [hu_bessel_eq n, ENNReal.ofReal_toReal hb_bessel_lt.ne]
  · simp only [hu_eLp (ENNReal.ofReal q)] at htend
    exact hb_q_pos.ne' (tendsto_nhds_unique tendsto_const_nhds htend)

private example {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hu2 : ∀ n, MemLp (u n) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM2 : ∀ n, eLpNorm (u n) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal M)
    (hM6 : ∀ n, eLpNorm (u n) 6 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal M)
    (hH : ∀ n, TemperedDistribution.besselPotentialNorm 2 (1 / 2)
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (u n z : ℂ)) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r)
    (hvan : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x in ball z r, (u n x) ^ 2 ≤ ε)
    {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    Tendsto (fun n ↦ eLpNorm (u n) (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 0) :=
  tendsto_eLpNorm_zero_of_bessel_vanishing (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (2 : ℝ) < 6) hu2 hM2 (by simpa [ENNReal.ofReal_ofNat] using hM6) hH hr hvan
    hq2 hq6

end PaperLib.Analysis.Sobolev
