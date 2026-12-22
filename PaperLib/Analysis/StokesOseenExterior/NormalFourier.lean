/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TangentialFourier
public import TauCeti.Analysis.Fourier.ExpNegAbs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Normal-variable 1D exponential Fourier transforms, tensor Schwartz maps, and 1D ODE helpers

This module supplies:
1. Exact 1D Fourier transforms of $e^{-a|t|}$, $\mathrm{sgn}(t) e^{-a|t|}$, $|t| e^{-a|t|}$, and
   $t e^{-a|t|}$ (`fourier_exp_neg_abs`, `fourier_odd_exp_neg_abs`, `fourier_abs_mul_exp_neg_abs`,
   `fourier_mul_exp_neg_abs`), together with the converse 3D-to-2D Fourier bridge
   `tangentialFourierL2_ae_eq_of_fourier_eq_sliceNormalFourier` and the $L^2$-to-amplitude
   integrability bound `integrable_norm_sq_div_of_exponential`.
2. Tensor Schwartz functions `tensorSchwartz ψ η` on `Half3`, with their normal/tangential
   derivatives, Laplacian decomposition, and `toLp` identification.
3. Elementary 1D double-antiderivative and exponential ODE helpers on $(0, \infty)$ used in
   `HalfSpaceHarmonic`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace FourierTransform SchwartzMap LineDeriv
  Laplacian Distributions Pointwise Topology

namespace TauCeti.PDE

open PaperLib.Analysis (coeFn_tensorLp2 tensorLp2)

/-! ## Section 1: Measure-Preserving Bridges and Four 1D Exponential Fourier Transforms -/

section NormalFourier1D

/-- Volume preservation of `WithLp.ofLp : Half3 → ℝ × Euclid2`. -/
theorem volume_preserving_half3_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (ℝ × Euclid2)) volume (volume.prod volume) :=
  WithLp.volume_preserving_ofLp ℝ Euclid2

/-- Volume preservation of `WithLp.toLp 2 : ℝ × Euclid2 → Half3`. -/
theorem volume_preserving_half3_toLp :
    MeasurePreserving (@WithLp.toLp 2 (ℝ × Euclid2)) (volume.prod volume) volume :=
  WithLp.volume_preserving_toLp ℝ Euclid2

/-- Measurable embedding of `WithLp.ofLp : Half3 → ℝ × Euclid2`. -/
theorem measurableEmbedding_half3_ofLp :
    MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × Euclid2)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).toHomeomorph.measurableEmbedding

/-- Measurable embedding of `WithLp.toLp 2 : ℝ × Euclid2 → Half3`. -/
theorem measurableEmbedding_half3_toLp :
    MeasurableEmbedding (@WithLp.toLp 2 (ℝ × Euclid2)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).symm.toHomeomorph.measurableEmbedding

/-- On $(0, \infty)$, $t \mapsto t e^{-z t}$ is integrable whenever $\mathrm{Re}(z) > 0$. -/
theorem integrableOn_Ioi_mul_exp_neg_mul_complex {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-(z * (t : ℂ)))) (Ioi 0) volume := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (-(z.re * t))) (Ioi 0) volume :=
    TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hz
  refine hreal.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (t : ℂ) * Complex.exp (-(z * (t : ℂ)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
    rw [hre, pow_one]

/-- On $(0, \infty)$, $\int_0^\infty t e^{-z t}\, dt = z^{-2}$ for $\mathrm{Re}(z) > 0$. -/
theorem integral_Ioi_mul_exp_neg_mul_complex {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(z * (t : ℂ))) = (z ^ 2)⁻¹ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  let F : ℝ → ℂ := fun t ↦ -((z⁻¹ * (t : ℂ) + (z ^ 2)⁻¹) * Complex.exp (-(z * (t : ℂ))))
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F ((t : ℂ) * Complex.exp (-(z * (t : ℂ)))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ z⁻¹ * (s : ℂ) + (z ^ 2)⁻¹) z⁻¹ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z⁻¹ |>.add_const (z ^ 2)⁻¹
    have h2 : HasDerivAt (fun s : ℝ ↦ -(z * (s : ℂ))) (-z) t := by
      have h' := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).neg
      simpa only [Pi.neg_def, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h'
    have hprod := (h1.mul h2.cexp).neg
    convert hprod using 1
    field_simp [hz0]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ ↦ ‖z⁻¹‖ * (t * Real.exp (-(z.re * t)))) atTop (𝓝 0) := by
      have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := ht.comp (tendsto_id.const_mul_atTop hz)
      have hscale : Tendsto (fun t : ℝ ↦ (‖z⁻¹‖ / z.re) *
          ((z.re * t) ^ 1 * Real.exp (-(z.re * t)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero] using hcomp.const_mul (‖z⁻¹‖ / z.re)
      refine hscale.congr fun t ↦ ?_
      field_simp [hz.ne']
    have h2 : Tendsto (fun t : ℝ ↦ ‖(z ^ 2)⁻¹‖ * Real.exp (-(z.re * t))) atTop (𝓝 0) := by
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
      simpa only [Function.comp_def, id_eq, mul_zero] using ht.const_mul ‖(z ^ 2)⁻¹‖
    have hsum : Tendsto (fun t : ℝ ↦
        ‖z⁻¹‖ * (t * Real.exp (-(z.re * t))) + ‖(z ^ 2)⁻¹‖ * Real.exp (-(z.re * t)))
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [F, norm_neg, norm_mul, Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
    rw [hre]
    have htri : ‖z⁻¹ * (t : ℂ) + (z ^ 2)⁻¹‖ ≤ ‖z⁻¹‖ * t + ‖(z ^ 2)⁻¹‖ := by
      calc ‖z⁻¹ * (t : ℂ) + (z ^ 2)⁻¹‖
          ≤ ‖z⁻¹ * (t : ℂ)‖ + ‖(z ^ 2)⁻¹‖ := norm_add_le _ _
        _ = ‖z⁻¹‖ * t + ‖(z ^ 2)⁻¹‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    calc ‖z⁻¹ * (t : ℂ) + (z ^ 2)⁻¹‖ * Real.exp (-(z.re * t))
        ≤ (‖z⁻¹‖ * t + ‖(z ^ 2)⁻¹‖) * Real.exp (-(z.re * t)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = ‖z⁻¹‖ * (t * Real.exp (-(z.re * t))) + ‖(z ^ 2)⁻¹‖ * Real.exp (-(z.re * t)) := by ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_mul_exp_neg_mul_complex hz) htend
  simp only [F, Complex.ofReal_zero, mul_zero, zero_add, neg_zero, Complex.exp_zero,
    mul_one, zero_sub, neg_neg] at hval
  exact hval

/-- On $(-\infty, 0]$, $t \mapsto t e^{z t}$ is integrable whenever $\mathrm{Re}(z) > 0$. -/
theorem integrableOn_Iic_mul_exp_mul_complex {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (z * (t : ℂ))) (Iic 0) volume := by
  have h := (integrableOn_Ioi_mul_exp_neg_mul_complex hz).comp_neg
  have hIio : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by simp
  rw [hIio] at h
  have heq : (fun t : ℝ ↦ (t : ℂ) * Complex.exp (z * (t : ℂ))) =
      fun t ↦ -(((-t : ℝ) : ℂ) * Complex.exp (-(z * ((-t : ℝ) : ℂ)))) := by
    ext t
    simp only [Complex.ofReal_neg, mul_neg, neg_neg, neg_mul]
  rw [heq]
  exact h.neg.congr_set_ae Iio_ae_eq_Iic.symm

/-- On $(-\infty, 0]$, $\int_{-\infty}^0 t e^{z t}\, dt = -z^{-2}$ for $\mathrm{Re}(z) > 0$. -/
theorem integral_Iic_mul_exp_mul_complex {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Iic (0 : ℝ), (t : ℂ) * Complex.exp (z * (t : ℂ)) = -(z ^ 2)⁻¹ := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio, ← integral_neg_eq_self,
    ← integral_Ioi_mul_exp_neg_mul_complex hz, ← integral_indicator measurableSet_Ioi,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · have hnt : -t ∈ Iio (0 : ℝ) := neg_lt_zero.2 ht
    simp only [Set.indicator_of_mem hnt, Set.indicator_of_mem (mem_Ioi.2 ht),
      Complex.ofReal_neg, mul_neg, neg_mul]
  · have hnt : -t ∉ Iio (0 : ℝ) := by simpa [mem_Iio] using not_lt.1 ht
    simp [Set.indicator_of_notMem hnt, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

/-- The odd two-sided exponential is integrable for $a > 0$. -/
theorem integrable_odd_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦
      (if 0 < t then (Real.exp (-(a * t)) : ℂ) else 0) -
        (if 0 < -t then (Real.exp (-(a * (-t))) : ℂ) else 0)) volume := by
  refine (TauCeti.integrable_exp_neg_mul_abs ha).mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦
        if 0 < t then (Real.exp (-(a * t)) : ℂ) else 0) volume := by
      have hc1 : Continuous fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ) := by fun_prop
      refine (hc1.aestronglyMeasurable.indicator (measurableSet_Ioi (a := (0 : ℝ)))).congr
        (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : 0 < t <;> simp [ht]
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦
        if 0 < -t then (Real.exp (-(a * (-t))) : ℂ) else 0) volume := by
      have hc2 : Continuous fun t : ℝ ↦ (Real.exp (-(a * (-t))) : ℂ) := by fun_prop
      refine (hc2.aestronglyMeasurable.indicator (measurableSet_Iio (a := (0 : ℝ)))).congr
        (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : 0 < -t
      · simp [ht, neg_pos.1 ht]
      · simp [ht, show ¬t < 0 from fun h ↦ ht (neg_pos.2 h)]
    exact hm1.sub hm2
  · refine Eventually.of_forall fun t ↦ ?_
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have ht' : 0 < -t := neg_pos.2 ht
      have hnt : ¬0 < t := not_lt.2 ht.le
      simp only [hnt, ite_false, ht', ite_true, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_neg ht, le_refl]
    · simp
    · have ht' : ¬0 < -t := by linarith
      simp only [ht, ite_true, ht', ite_false, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos ht, le_refl]

/-- $t \mapsto |t| e^{-a|t|}$ is integrable on $\mathbb{R}$ for $a > 0$. -/
theorem integrable_abs_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ)) volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ))
      (Ioi 0) volume :=
    (integrableOn_Ioi_mul_exp_neg_mul_complex (z := (a : ℂ)) (by simpa)).congr_fun
      (fun t (ht : 0 < t) ↦ by
        simp only [abs_of_pos ht, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg])
      measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ))
      (Iic 0) volume :=
    (integrableOn_Iic_mul_exp_mul_complex (z := (a : ℂ)) (by simpa)).neg.congr_fun
      (fun t (ht : t ≤ 0) ↦ by
        simp only [Pi.neg_apply, abs_of_nonpos ht, neg_mul, mul_neg, neg_neg,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp])
      measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- $t \mapsto t e^{-a|t|}$ is integrable on $\mathbb{R}$ for $a > 0$. -/
theorem integrable_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ ((t * Real.exp (-(a * |t|)) : ℝ) : ℂ)) volume := by
  refine (integrable_abs_mul_exp_neg_mul_abs ha).norm.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      ((t * Real.exp (-(a * |t|)) : ℝ) : ℂ)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_pos (Real.exp_pos _), le_refl]

private lemma fourier_split_Iic_Ioi {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    𝓕 f ξ =
      (∫ t in Iic (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) * f t) +
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) * f t) := by
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) * f t) volume := by
    refine hf.norm.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ)))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
    · refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
  rw [Real.fourier_eq']
  have hcongr : ∫ t : ℝ, Complex.exp (↑(-2 * π * (inner ℝ t ξ : ℝ)) * Complex.I) • f t =
      ∫ t : ℝ, Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) * f t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [hcongr, ← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]

/-- **Transform 1**: $\mathcal{F}(e^{-a|\cdot|})(\xi) = \frac{2a}{a^2 + (2\pi\xi)^2}$. -/
theorem fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (Real.exp (-(a * |t|)) : ℂ)) ξ =
      (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2) := by
  rw [TauCeti.fourier_exp_neg_mul_abs ha ξ]
  push_cast
  rfl

/-- **Transform 2**: $\mathcal{F}(\mathrm{sgn}(t) e^{-a|t|})(\xi) =
\frac{-4\pi i \xi}{a^2 + (2\pi\xi)^2}$. -/
theorem fourier_odd_exp_neg_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦
        (if 0 < t then (Real.exp (-(a * t)) : ℂ) else 0) -
          (if 0 < -t then (Real.exp (-(a * (-t))) : ℂ) else 0)) ξ =
      (-4 * π * Complex.I * (ξ : ℂ)) / ((a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2) := by
  rw [fourier_split_Iic_Ioi (integrable_odd_exp_neg_mul_abs ha) ξ]
  let z₁ : ℂ := (a : ℂ) - 2 * π * Complex.I * (ξ : ℂ)
  let z₂ : ℂ := (a : ℂ) + 2 * π * Complex.I * (ξ : ℂ)
  have hre₁ : z₁.re = a := by simp [z₁]
  have hre₂ : (-z₂).re = -a := by simp [z₂]
  have hIic : ∫ t in Iic (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((if 0 < t then (Real.exp (-(a * t)) : ℂ) else 0) -
        (if 0 < -t then (Real.exp (-(a * (-t))) : ℂ) else 0)) =
      -(∫ t in Iic (0 : ℝ), Complex.exp (z₁ * (t : ℂ))) := by
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ ?_
    have ht' : 0 < -t := neg_pos.2 ht
    have hnt : ¬0 < t := not_lt.2 ht.le
    simp only [hnt, ite_false, ht', ite_true, zero_sub, mul_neg, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 2
    push_cast [z₁]
    ring
  have hIoi : ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((if 0 < t then (Real.exp (-(a * t)) : ℂ) else 0) -
        (if 0 < -t then (Real.exp (-(a * (-t))) : ℂ) else 0)) =
      ∫ t in Ioi (0 : ℝ), Complex.exp ((-z₂) * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have ht' : ¬0 < -t := by linarith
    simp only [ht, ite_true, ht', ite_false, sub_zero, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast [z₂]
    ring
  rw [hIic, hIoi, integral_exp_mul_complex_Iic (by rw [hre₁]; exact ha),
    integral_exp_mul_complex_Ioi (by rw [hre₂]; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hz₁ : z₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₁] at this; linarith
  have hz₂ : z₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₂] at this; linarith
  have halg : -(1 / z₁) + -1 / -z₂ = (z₁ - z₂) / (z₁ * z₂) := by
    field_simp [hz₁, hz₂]; ring
  have hprod : z₁ * z₂ = (a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2 := by
    simp only [z₁, z₂]
    linear_combination -((2 * π * (ξ : ℂ)) ^ 2) * Complex.I_sq
  have hsub : z₁ - z₂ = -4 * π * Complex.I * (ξ : ℂ) := by simp only [z₁, z₂]; ring
  rw [halg, hprod, hsub]

/-- **Transform 3**: $\mathcal{F}(|t| e^{-a|t|})(\xi) =
\frac{2(a^2 - (2\pi\xi)^2)}{(a^2 + (2\pi\xi)^2)^2}$. -/
theorem fourier_abs_mul_exp_neg_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ)) ξ =
      2 * ((a : ℂ) ^ 2 - (2 * π * (ξ : ℂ)) ^ 2) /
        ((a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2) ^ 2 := by
  rw [fourier_split_Iic_Ioi (integrable_abs_mul_exp_neg_mul_abs ha) ξ]
  let z₁ : ℂ := (a : ℂ) - 2 * π * Complex.I * (ξ : ℂ)
  let z₂ : ℂ := (a : ℂ) + 2 * π * Complex.I * (ξ : ℂ)
  have hre₁ : 0 < z₁.re := by simp [z₁, ha]
  have hre₂ : 0 < z₂.re := by simp [z₂, ha]
  have hIic : ∫ t in Iic (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ) =
      -(∫ t in Iic (0 : ℝ), (t : ℂ) * Complex.exp (z₁ * (t : ℂ))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ 0) ↦ ?_
    rw [abs_of_nonpos ht, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp]
    have hexp : Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (↑(-(a * -t))) = Complex.exp (z₁ * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast [z₁]; ring
    calc Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          (-(t : ℂ) * Complex.exp (↑(-(a * -t))))
        = -(t : ℂ) * (Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          Complex.exp (↑(-(a * -t)))) := by ring
      _ = -((t : ℂ) * Complex.exp (z₁ * (t : ℂ))) := by rw [hexp]; ring
  have hIoi : ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((|t| * Real.exp (-(a * |t|)) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(z₂ * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [abs_of_pos ht, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (↑(-(a * t))) = Complex.exp (-(z₂ * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast [z₂]; ring
    calc Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          ((t : ℂ) * Complex.exp (↑(-(a * t))))
        = (t : ℂ) * (Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          Complex.exp (↑(-(a * t)))) := by ring
      _ = (t : ℂ) * Complex.exp (-(z₂ * (t : ℂ))) := by rw [hexp]
  rw [hIic, hIoi, integral_Iic_mul_exp_mul_complex hre₁,
    integral_Ioi_mul_exp_neg_mul_complex hre₂, neg_neg]
  have hz₁ : z₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₁] at this; linarith
  have hz₂ : z₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₂] at this; linarith
  have halg : (z₁ ^ 2)⁻¹ + (z₂ ^ 2)⁻¹ = (z₁ ^ 2 + z₂ ^ 2) / (z₁ * z₂) ^ 2 := by
    field_simp [hz₁, hz₂]; ring
  have hprod : z₁ * z₂ = (a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2 := by
    simp only [z₁, z₂]
    linear_combination -((2 * π * (ξ : ℂ)) ^ 2) * Complex.I_sq
  have hsum : z₁ ^ 2 + z₂ ^ 2 = 2 * ((a : ℂ) ^ 2 - (2 * π * (ξ : ℂ)) ^ 2) := by
    simp only [z₁, z₂]
    linear_combination (2 * (2 * π * (ξ : ℂ)) ^ 2) * Complex.I_sq
  rw [halg, hprod, hsum]

/-- **Transform 4**: $\mathcal{F}(t e^{-a|t|})(\xi) =
\frac{-8\pi i a \xi}{(a^2 + (2\pi\xi)^2)^2}$. -/
theorem fourier_mul_exp_neg_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ ((t * Real.exp (-(a * |t|)) : ℝ) : ℂ)) ξ =
      (-8 * π * Complex.I * (a : ℂ) * (ξ : ℂ)) /
        ((a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2) ^ 2 := by
  rw [fourier_split_Iic_Ioi (integrable_mul_exp_neg_mul_abs ha) ξ]
  let z₁ : ℂ := (a : ℂ) - 2 * π * Complex.I * (ξ : ℂ)
  let z₂ : ℂ := (a : ℂ) + 2 * π * Complex.I * (ξ : ℂ)
  have hre₁ : 0 < z₁.re := by simp [z₁, ha]
  have hre₂ : 0 < z₂.re := by simp [z₂, ha]
  have hIic : ∫ t in Iic (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((t * Real.exp (-(a * |t|)) : ℝ) : ℂ) =
      ∫ t in Iic (0 : ℝ), (t : ℂ) * Complex.exp (z₁ * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ 0) ↦ ?_
    rw [abs_of_nonpos ht, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (↑(-(a * -t))) = Complex.exp (z₁ * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast [z₁]; ring
    calc Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          ((t : ℂ) * Complex.exp (↑(-(a * -t))))
        = (t : ℂ) * (Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          Complex.exp (↑(-(a * -t)))) := by ring
      _ = (t : ℂ) * Complex.exp (z₁ * (t : ℂ)) := by rw [hexp]
  have hIoi : ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
      ((t * Real.exp (-(a * |t|)) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(z₂ * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [abs_of_pos ht, Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (↑(-(a * t))) = Complex.exp (-(z₂ * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast [z₂]; ring
    calc Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          ((t : ℂ) * Complex.exp (↑(-(a * t))))
        = (t : ℂ) * (Complex.exp (-(2 * π * Complex.I * (ξ : ℂ) * (t : ℂ))) *
          Complex.exp (↑(-(a * t)))) := by ring
      _ = (t : ℂ) * Complex.exp (-(z₂ * (t : ℂ))) := by rw [hexp]
  rw [hIic, hIoi, integral_Iic_mul_exp_mul_complex hre₁,
    integral_Ioi_mul_exp_neg_mul_complex hre₂]
  have hz₁ : z₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₁] at this; linarith
  have hz₂ : z₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z₂] at this; linarith
  have halg : -(z₁ ^ 2)⁻¹ + (z₂ ^ 2)⁻¹ = (z₁ ^ 2 - z₂ ^ 2) / (z₁ * z₂) ^ 2 := by
    field_simp [hz₁, hz₂]; ring
  have hprod : z₁ * z₂ = (a : ℂ) ^ 2 + (2 * π * (ξ : ℂ)) ^ 2 := by
    simp only [z₁, z₂]
    linear_combination -((2 * π * (ξ : ℂ)) ^ 2) * Complex.I_sq
  have hdiff : z₁ ^ 2 - z₂ ^ 2 = -8 * π * Complex.I * (a : ℂ) * (ξ : ℂ) := by
    simp only [z₁, z₂]; ring
  rw [halg, hprod, hdiff]

/-- **Converse 3D-to-2D Fourier bridge**: if the full 3D Fourier transform of
$h \in L^2(\mathrm{Half3})$ agrees a.e. with the slicewise 1D normal Fourier transform of
$U \in L^2(\mathrm{Half3})$, then the tangential 2D Fourier transform of $h$ equals $U$ a.e. -/
theorem tangentialFourierL2_ae_eq_of_fourier_eq_sliceNormalFourier
    (h : Lp ℂ 2 (volume : Measure Half3)) {U : Half3 → ℂ}
    (hU2 : MemLp U 2 volume)
    (hU_int : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      Integrable (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ'))) volume)
    (hF : (Lp.fourierTransformₗᵢ Half3 ℂ h : Half3 → ℂ) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst) :
    (tangentialFourierL2 h : Half3 → ℂ) =ᵐ[volume] U := by
  let h₀ : Lp ℂ 2 (volume : Measure Half3) := tangentialFourierL2.symm (hU2.toLp U)
  have hU₀ : (tangentialFourierL2 h₀ : Half3 → ℂ) =ᵐ[volume] U := by
    simp only [h₀, LinearIsometryEquiv.apply_symm_apply]
    exact hU2.coeFn_toLp
  have hH2 : MemLp (fun ξ : Half3 ↦
      𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst) 2 volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ Half3 ℂ h)).ae_eq hF
  have hF₀ := fourier_eq_sliceNormalFourier_tangentialFourierL2 h₀ hU₀ hU_int hH2
  have hEqF : Lp.fourierTransformₗᵢ Half3 ℂ h = Lp.fourierTransformₗᵢ Half3 ℂ h₀ :=
    Lp.ext (hF.trans hF₀.symm)
  have hEq : h = h₀ := (Lp.fourierTransformₗᵢ Half3 ℂ).injective hEqF
  rw [hEq]
  exact hU₀

/-- If an $L^2(\mathrm{Half3})$ function has the exponential form
$\mathbf{1}_{t > 0} c(\xi') e^{-2\pi \|\xi'\| t}$, then
$\xi' \mapsto \|c(\xi')\|^2 / (4\pi \|\xi'\|)$ is integrable on `Euclid2`. -/
theorem integrable_norm_sq_div_of_exponential {U : Half3 → ℂ} {c : Euclid2 → ℂ}
    (hU2 : MemLp U 2 volume)
    (hU : U =ᵐ[volume] fun y ↦ if 0 < y.fst then
      c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) :
    Integrable (fun ξ' : Euclid2 ↦ ‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) volume := by
  have hprod : MemLp (fun z : ℝ × Euclid2 ↦
      if 0 < z.1 then c z.2 * (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ) else 0)
      2 (volume.prod volume) :=
    (hU2.ae_eq hU).comp_measurePreserving volume_preserving_half3_toLp
  have hsq : Integrable (fun z : ℝ × Euclid2 ↦
      ‖if 0 < z.1 then c z.2 * (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ) else 0‖ ^ 2)
      (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hprod.aestronglyMeasurable).1 hprod
  have hint := hsq.integral_prod_right
  refine hint.congr ?_
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ξ' ≠ 0 := ae_iff.2 (by simp)
  filter_upwards [hne0] with ξ' hξ'
  have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
  have h1 : ∫ t : ℝ, ‖if 0 < t then
      c ξ' * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) else 0‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖c ξ'‖ ^ 2 * Real.exp (-(4 * π * ‖ξ'‖) * t) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp only [ht, ite_true, Set.indicator_of_mem (mem_Ioi.2 ht), norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    · simp [ht]
  rw [h1, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(4 * π * ‖ξ'‖) < 0) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]
  ring

end NormalFourier1D

/-! ## Section 2: Tensor Schwartz Functions on `Half3` -/

section HalfSpaceTensorSchwartz

/-- Tensor product of a real Schwartz function $\psi$ on $\mathbb{R}$ and a complex Schwartz
function $\eta$ on `Euclid2`, viewed as a Schwartz function on `Half3`. -/
def tensorSchwartz (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) : 𝓢(Half3, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) (SchwartzMap.prodSMul ψ η)

@[simp]
theorem tensorSchwartz_apply (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) (y : Half3) :
    tensorSchwartz ψ η y = ψ y.fst • η y.snd := by
  simp [tensorSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.prodSMul_apply]

@[simp]
theorem tensorSchwartz_zero_left (η : 𝓢(Euclid2, ℂ)) :
    tensorSchwartz (0 : 𝓢(ℝ, ℝ)) η = 0 := by
  ext y; simp

@[simp]
theorem tensorSchwartz_zero_right (ψ : 𝓢(ℝ, ℝ)) :
    tensorSchwartz ψ (0 : 𝓢(Euclid2, ℂ)) = 0 := by
  ext y; simp

/-- If `tsupport ψ ⊆ Ioi 0`, then `tensorSchwartz ψ η` has topological support inside
`halfSpaceSet`. -/
theorem tsupport_tensorSchwartz_subset_halfSpaceSet {ψ : 𝓢(ℝ, ℝ)}
    (hψ : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0) (η : 𝓢(Euclid2, ℂ)) :
    tsupport (tensorSchwartz ψ η : Half3 → ℂ) ⊆ halfSpaceSet := by
  have hcl : IsClosed {y : Half3 | y.fst ∈ tsupport (ψ : ℝ → ℝ)} :=
    (isClosed_tsupport _).preimage
      (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).continuous)
  have hsub : Function.support (tensorSchwartz ψ η : Half3 → ℂ) ⊆
      {y : Half3 | y.fst ∈ tsupport (ψ : ℝ → ℝ)} := by
    intro y hy
    simp only [Function.mem_support, tensorSchwartz_apply, ne_eq] at hy
    refine subset_tsupport _ ?_
    intro h0
    exact hy (by simp [h0])
  exact (closure_minimal hsub hcl).trans fun y hy ↦ by
    simpa [mem_halfSpaceSet] using hψ hy

/-- Normal directional derivative of `tensorSchwartz ψ η`. -/
theorem lineDerivOp_tensorSchwartz_zero (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) :
    ∂_{half3Basis 0} (tensorSchwartz ψ η) = tensorSchwartz (∂_{(1 : ℝ)} ψ) η := by
  ext y
  have hE : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) (half3Basis 0) = ((1 : ℝ), 0) := by
    rw [half3Basis_zero]; rfl
  have hderiv : HasFDerivAt (fun z : Half3 ↦ (SchwartzMap.prodSMul ψ η)
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 z))
      ((fderiv ℝ (SchwartzMap.prodSMul ψ η)
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 y)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).toContinuousLinearMap) y :=
    (SchwartzMap.prodSMul ψ η).differentiableAt.hasFDerivAt.comp y
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).hasFDerivAt
  change LineDeriv.lineDerivOp (half3Basis 0) (tensorSchwartz ψ η) y = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun z : Half3 ↦ (SchwartzMap.prodSMul ψ η)
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 z)) y (half3Basis 0) = _
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hE]
  have hy : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) y = (y.fst, y.snd) := rfl
  rw [hy]
  have hl := congrArg (fun f : 𝓢(ℝ × Euclid2, ℂ) ↦ f (y.fst, y.snd))
    (SchwartzMap.lineDerivOp_prodSMul ψ η (1 : ℝ) (0 : Euclid2))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hl
  simpa [tensorSchwartz_apply, LineDeriv.lineDerivOp_zero] using hl

/-- Tangential directional derivative of `tensorSchwartz ψ η`. -/
theorem lineDerivOp_tensorSchwartz_succ (m : Fin 2) (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) :
    ∂_{half3Basis m.succ} (tensorSchwartz ψ η) = tensorSchwartz ψ (∂_{euclid2Basis m} η) := by
  ext y
  have hE : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) (half3Basis m.succ) =
      ((0 : ℝ), euclid2Basis m) := by
    fin_cases m
    · change (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) (half3Basis 1) = (0, euclid2Basis 0)
      rw [half3Basis_one]; rfl
    · change (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) (half3Basis 2) = (0, euclid2Basis 1)
      rw [half3Basis_two]; rfl
  have hderiv : HasFDerivAt (fun z : Half3 ↦ (SchwartzMap.prodSMul ψ η)
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 z))
      ((fderiv ℝ (SchwartzMap.prodSMul ψ η)
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 y)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).toContinuousLinearMap) y :=
    (SchwartzMap.prodSMul ψ η).differentiableAt.hasFDerivAt.comp y
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).hasFDerivAt
  change LineDeriv.lineDerivOp (half3Basis m.succ) (tensorSchwartz ψ η) y = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun z : Half3 ↦ (SchwartzMap.prodSMul ψ η)
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2 z)) y (half3Basis m.succ) = _
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hE]
  have hy : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2) y = (y.fst, y.snd) := rfl
  rw [hy]
  have hl := congrArg (fun f : 𝓢(ℝ × Euclid2, ℂ) ↦ f (y.fst, y.snd))
    (SchwartzMap.lineDerivOp_prodSMul ψ η (0 : ℝ) (euclid2Basis m))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hl
  simpa [tensorSchwartz_apply, LineDeriv.lineDerivOp_zero] using hl

/-- The Laplacian on `Half3` splits on `tensorSchwartz ψ η` as
$\psi'' \otimes \eta + \psi \otimes \Delta_{\xi'} \eta$. -/
theorem laplacian_tensorSchwartz (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) :
    Δ (tensorSchwartz ψ η) =
      tensorSchwartz (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) η + tensorSchwartz ψ (Δ η) := by
  rw [SchwartzMap.laplacian_eq_sum half3Basis, SchwartzMap.laplacian_eq_sum euclid2Basis,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [h1, h2, lineDerivOp_tensorSchwartz_zero, lineDerivOp_tensorSchwartz_zero,
    lineDerivOp_tensorSchwartz_succ 0, lineDerivOp_tensorSchwartz_succ 0,
    lineDerivOp_tensorSchwartz_succ 1, lineDerivOp_tensorSchwartz_succ 1]
  ext y
  simp [tensorSchwartz_apply, smul_add, add_assoc]

/-- The $L^2(\mathrm{Half3})$ class of `tensorSchwartz ψ η` is the $L^2$ tensor product of
`(Complex.ofRealCLM ∘ ψ)` and `η`. -/
theorem toLp_tensorSchwartz (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(Euclid2, ℂ)) :
    (tensorSchwartz ψ η).toLp 2 volume =
      tensorLp2 ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume)
        (η.toLp 2 volume) := by
  apply Lp.ext
  have hqmp₁ : QuasiMeasurePreserving (fun y : Half3 ↦ y.fst) volume volume :=
    Measure.quasiMeasurePreserving_fst.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  have hqmp₂ : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  filter_upwards [(tensorSchwartz ψ η).coeFn_toLp (p := 2) (by norm_num) volume,
    coeFn_tensorLp2 ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume)
      (η.toLp 2 volume),
    hqmp₁.ae_eq_comp
      ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).coeFn_toLp (p := 2) (by norm_num) volume),
    hqmp₂.ae_eq_comp (η.coeFn_toLp (p := 2) (by norm_num) volume)] with y h1 h2 h3 h4
  rw [h1, h2]
  simp only [Function.comp_apply] at h3 h4
  rw [h3, h4, tensorSchwartz_apply]
  change (ψ y.fst : ℂ) * η y.snd = _
  simp [SchwartzMap.postcompCLM_apply]

end HalfSpaceTensorSchwartz

/-! ## Section 3: Elementary 1D Double-Antiderivative and ODE Helpers -/

section HalfSpaceNormalODE

/-- A real test function $h \in \mathcal{D}((0, \infty), \mathbb{R})$ with zero $0$-th and $1$-st
moments has a double antiderivative $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ supported in
$(0, \infty)$ with $\psi'' = h$. -/
theorem exists_doubleAntideriv_testFunction {h : 𝓓(Opens.mk (Ioi (0 : ℝ)) isOpen_Ioi, ℝ)}
    (h0 : ∫ t : ℝ, h t = 0) (h1 : ∫ t : ℝ, t * h t = 0) :
    ∃ ψ : 𝓢(ℝ, ℝ), tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0 ∧ HasCompactSupport (ψ : ℝ → ℝ) ∧
      ∀ t : ℝ, (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t = h t := by
  have hK : IsCompact (tsupport (h : ℝ → ℝ)) := h.hasCompactSupport
  have hKsub : tsupport (h : ℝ → ℝ) ⊆ Ioi (0 : ℝ) := h.tsupport_subset
  obtain ⟨a, b, ha0, hab, hKab⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧
      tsupport (h : ℝ → ℝ) ⊆ Ioo a b := by
    by_cases hne : (tsupport (h : ℝ → ℝ)).Nonempty
    · obtain ⟨t_min, ht_min, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨t_max, ht_max, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
      have ht_min_pos : 0 < t_min := hKsub ht_min
      have hmin_le : ∀ t ∈ tsupport (h : ℝ → ℝ), t_min ≤ t := fun t ht ↦ hmin ht
      have hmax_ge : ∀ t ∈ tsupport (h : ℝ → ℝ), t ≤ t_max := fun t ht ↦ hmax ht
      refine ⟨t_min / 2, t_max + 1, half_pos ht_min_pos,
        by linarith [hmin_le t_max ht_max],
        fun t ht ↦ ⟨by linarith [hmin_le t ht], by linarith [hmax_ge t ht]⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, 2, by norm_num, by norm_num, by simp [hne]⟩
  have hzero_out : ∀ t, t ∉ Ioo a b → h t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hKab hmem)
  let H₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h s
  let ψf : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, H₁ s
  have hH₁_deriv : ∀ t : ℝ, HasDerivAt H₁ (h t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (h.contDiff.continuous.intervalIntegrable 0 t)
      (h.contDiff.continuous.stronglyMeasurableAtFilter _ _)
      h.contDiff.continuous.continuousAt
  have hH₁_smooth : ContDiff ℝ (⊤ : ℕ∞) H₁ :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hH₁_deriv t).differentiableAt,
      (funext fun t ↦ (hH₁_deriv t).deriv : deriv H₁ = h) ▸ h.contDiff⟩
  have hH₁_le_a : ∀ t ≤ a, H₁ t = 0 := fun t ht ↦ by
    change ∫ s in (0 : ℝ)..t, h s = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hzero_out s fun hmem ↦ by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2, hmem.1]
      · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2, hmem.1, ha0]]
    exact intervalIntegral.integral_zero
  have hH₁_ge_b : ∀ t ≥ b, H₁ t = 0 := by
    intro t ht
    have h1' : H₁ t = ∫ s in Ioc 0 t, h s := intervalIntegral.integral_of_le (by linarith)
    have h2' : ∫ s in Ioc 0 t, h s = ∫ s : ℝ, h s :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hzero_out s fun hmem ↦ hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [h1', h2', h0]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψf (H₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hH₁_smooth.continuous.intervalIntegrable 0 t)
      (hH₁_smooth.continuous.stronglyMeasurableAtFilter _ _)
      hH₁_smooth.continuous.continuousAt
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψf :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hψ_deriv t).differentiableAt,
      (funext fun t ↦ (hψ_deriv t).deriv : deriv ψf = H₁) ▸ hH₁_smooth⟩
  have hψ_le_a : ∀ t ≤ a, ψf t = 0 := fun t ht ↦ by
    change ∫ s in (0 : ℝ)..t, H₁ s = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hH₁_le_a s <| by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
      · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2, ha0]]
    exact intervalIntegral.integral_zero
  have hψ_ge_b : ∀ t ≥ b, ψf t = 0 := by
    intro t ht
    have hsplit : ψf t = ψf a + (∫ s in a..b, H₁ s) + (∫ s in b..t, H₁ s) := by
      change ∫ s in (0 : ℝ)..t, H₁ s =
        (∫ s in (0 : ℝ)..a, H₁ s) + (∫ s in a..b, H₁ s) + (∫ s in b..t, H₁ s)
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hH₁_smooth.continuous.intervalIntegrable 0 a)
        (hH₁_smooth.continuous.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals
        (hH₁_smooth.continuous.intervalIntegrable 0 b)
        (hH₁_smooth.continuous.intervalIntegrable b t)]
    have hlast : ∫ s in b..t, H₁ s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs; exact hH₁_ge_b s hs.1]
      exact intervalIntegral.integral_zero
    have hmid : ∫ s in a..b, H₁ s = 0 := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun s : ℝ ↦ s) (u' := fun _ ↦ (1 : ℝ)) (v := H₁) (v' := h)
        (a := a) (b := b)
        (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ hH₁_deriv s)
        (continuous_const.intervalIntegrable a b)
        (h.contDiff.continuous.intervalIntegrable a b)
      have hmid1 : ∫ s in a..b, 1 * H₁ s = b * H₁ b - a * H₁ a - ∫ s in a..b, s * h s := by
        linarith
      simp only [one_mul, hH₁_ge_b b le_rfl, hH₁_le_a a le_rfl, mul_zero, sub_zero, zero_sub]
        at hmid1
      rw [hmid1, neg_eq_zero, intervalIntegral.integral_of_le hab.le]
      have hfull : ∫ s in Ioc a b, s * h s = ∫ s : ℝ, s * h s :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          simp [hzero_out s fun hmem ↦ hs ⟨hmem.1, hmem.2.le⟩]
      rw [hfull, h1]
    rw [hsplit, hψ_le_a a le_rfl, hmid, hlast, add_zero, add_zero]
  have hsupp_Icc : ∀ {f : ℝ → ℝ}, (∀ t ≤ a, f t = 0) → (∀ t ≥ b, f t = 0) →
      tsupport f ⊆ Icc a b := fun {f} hle hge ↦
    closure_minimal (fun t ht ↦ by
      by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact ht (hle t hlt.le)
      · exact ht (hge t hgt.le)) isClosed_Icc
  have hψ_supp : tsupport ψf ⊆ Icc a b := hsupp_Icc hψ_le_a hψ_ge_b
  have hH₁_supp : tsupport H₁ ⊆ Icc a b := hsupp_Icc hH₁_le_a hH₁_ge_b
  have hψ_cs : HasCompactSupport ψf :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hψ_supp
  have hH₁_cs : HasCompactSupport H₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hH₁_supp
  let ψ : 𝓢(ℝ, ℝ) := hψ_cs.toSchwartzMap hψ_smooth
  refine ⟨ψ, hψ_supp.trans fun t ht ↦ lt_of_lt_of_le ha0 ht.1, hψ_cs, fun t ↦ ?_⟩
  have hd1 : (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) = hH₁_cs.toSchwartzMap hH₁_smooth := by
    ext s
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ ψf s 1 = H₁ s
    rw [(hψ_deriv s).hasFDerivAt.fderiv]; simp
  rw [hd1, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ H₁ t 1 = h t
  rw [(hH₁_deriv t).hasFDerivAt.fderiv]; simp

/-- Integration by parts twice against the double antiderivative
$I_2(t) = \int_1^t \int_1^s u(r)\, dr\, ds$ of a locally integrable function on $(0, \infty)$. -/
theorem integral_secondDeriv_mul_doubleAntideriv {u : ℝ → ℂ}
    (hu : LocallyIntegrableOn u (Ioi 0) volume)
    (ψ : 𝓢(ℝ, ℝ)) (hψ : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0)
    (hψ_cs : HasCompactSupport (ψ : ℝ → ℝ)) :
    ∫ t : ℝ, (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ)) *
        (∫ s in (1 : ℝ)..t, ∫ r in (1 : ℝ)..s, u r) =
      ∫ t : ℝ, ((ψ t : ℂ)) * u t := by
  have hK : IsCompact (tsupport (ψ : ℝ → ℝ)) := hψ_cs
  obtain ⟨a, b, ha0, ha1, h1b, hKab⟩ : ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      tsupport (ψ : ℝ → ℝ) ⊆ Ioo a b := by
    by_cases hne : (tsupport (ψ : ℝ → ℝ)).Nonempty
    · obtain ⟨t_min, ht_min, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨t_max, ht_max, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
      have ht_min_pos : 0 < t_min := hψ ht_min
      have hmin_le : ∀ t ∈ tsupport (ψ : ℝ → ℝ), t_min ≤ t := fun t ht ↦ hmin ht
      have hmax_ge : ∀ t ∈ tsupport (ψ : ℝ → ℝ), t ≤ t_max := fun t ht ↦ hmax ht
      refine ⟨min (t_min / 2) (1 / 2), max (t_max + 1) 2,
        lt_min (half_pos ht_min_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num),
        lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        fun t ht ↦ ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [hmin_le t ht]),
          lt_of_lt_of_le (by linarith [hmax_ge t ht]) (le_max_left _ _)⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, by simp [hne]⟩
  have hab : a ≤ b := le_trans ha1.le h1b.le
  have hu_int : IntegrableOn u (Icc a b) volume :=
    (hu.mono_set (fun t (ht : t ∈ Icc a b) ↦ lt_of_lt_of_le ha0 ht.1)).integrableOn_isCompact
      isCompact_Icc
  have hu_ii : ∀ s ∈ Icc a b, IntervalIntegrable u volume 1 s := fun s hs ↦
    (hu_int.mono_set (Set.uIcc_subset_Icc ⟨ha1.le, h1b.le⟩ hs)).intervalIntegrable
  let I₁ : ℝ → ℂ := fun t ↦ ∫ r in (1 : ℝ)..t, u r
  let I₂ : ℝ → ℂ := fun t ↦ ∫ s in (1 : ℝ)..t, I₁ s
  have hI₁_cont_big : ContinuousOn I₁ (Icc (a / 2) (b + 1)) := by
    have hbig_le : a / 2 ≤ b + 1 := by linarith
    have hu_big : IntegrableOn u (Icc (a / 2) (b + 1)) volume :=
      (hu.mono_set (fun s (hs : s ∈ Icc (a / 2) (b + 1)) ↦
        mem_Ioi.2 (by linarith [hs.1, ha0]))).integrableOn_isCompact isCompact_Icc
    have hint_big : IntervalIntegrable u volume (a / 2) (b + 1) :=
      (hu_big.mono_set (by rw [Set.uIcc_of_le hbig_le])).intervalIntegrable
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_big
      (a := (1 : ℝ)) (by rw [Set.uIcc_of_le hbig_le]; exact ⟨by linarith, by linarith⟩)
    simpa only [Set.uIcc_of_le hbig_le] using hcont
  have hI₁_cont : ContinuousOn I₁ (Icc a b) :=
    hI₁_cont_big.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hI₂_deriv : ∀ t ∈ Icc a b, HasDerivAt I₂ (I₁ t) t := fun t ht ↦ by
    have ht_mem : Icc (a / 2) (b + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact intervalIntegral.integral_hasDerivAt_right
      ((hI₁_cont.mono (Set.uIcc_subset_Icc ⟨ha1.le, h1b.le⟩ ht)).intervalIntegrable)
      ((hI₁_cont_big.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hI₁_cont_big.continuousAt ht_mem)
  have hd1_eq : ∀ t : ℝ, (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t = deriv (ψ : ℝ → ℝ) t := fun t ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ψ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
    simp
  have hd2_eq : ∀ t : ℝ, (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t =
      deriv (deriv (ψ : ℝ → ℝ)) t := fun t ↦ by
    have h1 : (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t =
        deriv ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) t := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
        ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)).differentiableAt).hasDerivAt.hasFDerivAt.fderiv]
      simp
    rw [h1]
    exact congrArg (fun g ↦ deriv g t) (funext hd1_eq)
  have hψ_zero : ∀ t, t ∉ Ioo a b → ψ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hKab hm)
  have hψ'_zero : ∀ t, t ∉ Ioo a b → deriv (ψ : ℝ → ℝ) t = 0 := fun t ht ↦ by
    rw [← hd1_eq t]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      ht (hKab (SchwartzMap.tsupport_lineDerivOp_subset _ _ hm))
  have hψ''_zero : ∀ t, t ∉ Ioo a b → deriv (deriv (ψ : ℝ → ℝ)) t = 0 := fun t ht ↦ by
    rw [← hd2_eq t]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      ht (hKab ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans
        (SchwartzMap.tsupport_lineDerivOp_subset _ _) hm))
  have hψ'_cont : Continuous (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)) := by
    have : (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)) =
        fun t ↦ ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ) := funext fun s ↦ by rw [hd1_eq s]
    rw [this]; exact Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} ψ).continuous
  have hψ''_cont : Continuous (fun t : ℝ ↦ ((deriv (deriv (ψ : ℝ → ℝ)) t : ℝ) : ℂ)) := by
    have : (fun t : ℝ ↦ ((deriv (deriv (ψ : ℝ → ℝ)) t : ℝ) : ℂ)) =
        fun t ↦ ((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) :=
      funext fun s ↦ by rw [hd2_eq s]
    rw [this]; exact Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)).continuous
  have hL_trunc : ∫ t : ℝ, (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ)) * I₂ t =
      ∫ t in a..b, ((deriv (deriv (ψ : ℝ → ℝ)) t : ℝ) : ℂ) * I₂ t := by
    rw [intervalIntegral.integral_of_le hab,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun t ht ↦ ?_]
    · exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [hd2_eq t]
    · rw [hd2_eq t, hψ''_zero t fun hmem ↦ ht ⟨hmem.1, hmem.2.le⟩]; simp
  have hR_trunc : ∫ t : ℝ, ((ψ t : ℂ)) * u t = ∫ t in Ioc a b, ((ψ t : ℂ)) * u t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [hψ_zero t fun hmem ↦ ht ⟨hmem.1, hmem.2.le⟩]; simp]
  rw [hL_trunc, hR_trunc]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ))
    (u' := fun t : ℝ ↦ ((deriv (deriv (ψ : ℝ → ℝ)) t : ℝ) : ℂ))
    (v := I₂) (v' := I₁) (a := a) (b := b)
    (fun t _ ↦ by
      have hdψ' : HasDerivAt (deriv (ψ : ℝ → ℝ)) (deriv (deriv (ψ : ℝ → ℝ)) t) t :=
        (show DifferentiableAt ℝ (deriv (ψ : ℝ → ℝ)) t by
          rw [(funext fun s ↦ (hd1_eq s).symm : deriv (ψ : ℝ → ℝ) = (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)))]
          exact (∂_{(1 : ℝ)} ψ).differentiableAt).hasDerivAt
      simpa [Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.hasDerivAt (x := deriv (ψ : ℝ → ℝ) t)).scomp t hdψ')
    (fun t ht ↦ hI₂_deriv t (by rwa [Set.uIcc_of_le hab] at ht))
    (hψ''_cont.intervalIntegrable a b)
    ((hI₁_cont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
  have hstep1 : ∫ t in a..b, ((deriv (deriv (ψ : ℝ → ℝ)) t : ℝ) : ℂ) * I₂ t =
      -(∫ t in a..b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ t) := by
    have hba : ((deriv (ψ : ℝ → ℝ) b : ℝ) : ℂ) * I₂ b -
        ((deriv (ψ : ℝ → ℝ) a : ℝ) : ℂ) * I₂ a = 0 := by
      rw [hψ'_zero b (by simp), hψ'_zero a (by simp)]; simp
    linear_combination hibp1 + hba
  rw [hstep1, intervalIntegral.integral_of_le hab]
  have hI₁_split : ∀ t ∈ Ioc a b, I₁ t = I₁ a + ∫ r in Ioc a b, (if r ≤ t then u r else 0) := by
    intro t ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hu_ii a ⟨le_rfl, hab⟩)
      ((hu_int.mono_set (by rw [Set.uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2))
        |>.intervalIntegrable)
    simp only [I₁]
    rw [← hadj, intervalIntegral.integral_of_le ht.1.le]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Ioc a b
    · by_cases hrt : r ≤ t <;> simp [hr, hrt, hr.1]
    · have : r ∉ Ioc a t := fun h ↦ hr ⟨h.1, h.2.trans ht.2⟩
      simp [hr, this]
  have hftc_ψ : ∀ r : ℝ, ∫ t in r..b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) = -(ψ r : ℂ) := fun r ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (ψ t : ℂ))
      (fun t _ ↦ by
        simpa [Function.comp_def, Complex.real_smul] using
          (Complex.ofRealCLM.hasDerivAt (x := ψ t)).scomp t ψ.differentiableAt.hasDerivAt)
      (hψ'_cont.intervalIntegrable r b)
    rw [h, hψ_zero b (by simp)]; simp
  have hconst_zero : ∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ a = 0 := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const,
      hftc_ψ a, hψ_zero a (by simp)]; simp
  have hcongr2 : ∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ t =
      (∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ a) +
      (∫ t in Ioc a b, ∫ r in Ioc a b,
        ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * (if r ≤ t then u r else 0)) := by
    have hint_c : IntegrableOn (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ a)
        (Ioc a b) volume :=
      (hψ'_cont.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_d : IntegrableOn (fun t : ℝ ↦ ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * (I₁ t - I₁ a))
        (Ioc a b) volume :=
      (hψ'_cont.continuousOn.mul (hI₁_cont.sub continuousOn_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hsum : ∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ t =
        (∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * I₁ a) +
        (∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * (I₁ t - I₁ a)) := by
      rw [← integral_add hint_c hint_d]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    rw [hsum]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hI₁_split t ht, add_sub_cancel_left, integral_const_mul]
  rw [hcongr2, hconst_zero, zero_add]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      ((deriv (ψ : ℝ → ℝ) p.1 : ℝ) : ℂ) * (if p.2 ≤ p.1 then u p.2 else 0))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        ‖((deriv (ψ : ℝ → ℝ) p.1 : ℝ) : ℂ)‖ * ‖u p.2‖)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      (hψ'_cont.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_prod
        (hu_int.mono_set Ioc_subset_Icc_self).norm
    refine hprod_int.mono' ?_ (Eventually.of_forall fun p ↦ by
      by_cases hp : p.2 ≤ p.1
      · simp [hp]
      · simp only [hp, ite_false, mul_zero, norm_zero]; positivity)
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((deriv (ψ : ℝ → ℝ) p.1 : ℝ) : ℂ))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      (hψ'_cont.comp continuous_fst).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.2)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      (hu_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact (hm1.mul hm2).indicator (measurableSet_le measurable_snd measurable_fst) |>.congr
      (Eventually.of_forall fun p ↦ by
        by_cases hp : p.2 ≤ p.1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp])
  rw [MeasureTheory.integral_integral_swap hint_prod, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hinner : ∫ t in Ioc a b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ) * (if r ≤ t then u r else 0) =
      (∫ t in r..b, ((deriv (ψ : ℝ → ℝ) t : ℝ) : ℂ)) * u r := by
    rw [intervalIntegral.integral_of_le hr.2, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hner : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ r := ae_iff.2 (by simp)
    filter_upwards [hner] with t ht
    by_cases h1 : t ∈ Ioc a b
    · by_cases h2 : r ≤ t
      · simp [h1, h2, lt_of_le_of_ne h2 (Ne.symm ht), h1.2]
      · simp [h1, h2, show t ∉ Ioc r b from fun h ↦ h2 h.1.le]
    · simp [h1, show t ∉ Ioc r b from fun h ↦ h1 ⟨hr.1.trans h.1, h.2⟩]
  rw [hinner, hftc_ψ r]
  ring

/-- 1D ODE characterization: if $u \in L^2(0, \infty)$ satisfies
$u(t) = k^2 \int_1^t \int_1^s u(r)\, dr\, ds + A t + B$ a.e. on $(0, \infty)$ for $k > 0$,
then $u(t) = c e^{-k t}$ a.e. on $(0, \infty)$ for some $c \in \mathbb{C}$. -/
theorem ae_eq_exponential_of_doubleAntideriv {u : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (A B : ℂ)
    (hu2 : MemLp u 2 (volume.restrict (Ioi 0)))
    (heq : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      u t = ((k : ℂ) ^ 2) * (∫ s in (1 : ℝ)..t, ∫ r in (1 : ℝ)..s, u r) + A * (t : ℂ) + B) :
    ∃ c : ℂ, ∀ᵐ t ∂(volume.restrict (Ioi 0)), u t = c * (Real.exp (-(k * t)) : ℂ) := by
  have hu_loc : LocallyIntegrableOn u (Ioi 0) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu2.locallyIntegrable one_le_two)
  have huIcc_Ioi : ∀ {t : ℝ}, t ∈ Ioi (0 : ℝ) → Set.uIcc (1 : ℝ) t ⊆ Ioi (0 : ℝ) := fun {t} ht ↦
    fun s hs ↦ by
      rcases le_total 1 t with h1t | ht1
      · rw [Set.uIcc_of_le h1t] at hs; exact mem_Ioi.2 (by linarith [hs.1])
      · rw [Set.uIcc_of_ge ht1] at hs; exact mem_Ioi.2 (by linarith [hs.1, ht.out])
  let I₁ : ℝ → ℂ := fun t ↦ ∫ r in (1 : ℝ)..t, u r
  let I₂ : ℝ → ℂ := fun t ↦ ∫ s in (1 : ℝ)..t, I₁ s
  have hI₁_cont : ContinuousOn I₁ (Ioi 0) := by
    intro t ht
    let a := min (t / 2) (1 / 2)
    let b := max (t + 1) 2
    have ha0 : 0 < a := lt_min (half_pos ht) (by norm_num)
    have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h1b : 1 ≤ b := le_trans (by norm_num) (le_max_right _ _)
    have hab : a ≤ b := le_trans ha1 h1b
    have hu_ab : IntegrableOn u (Icc a b) volume :=
      (hu_loc.mono_set (fun s (hs : s ∈ Icc a b) ↦ lt_of_lt_of_le ha0 hs.1)).integrableOn_isCompact
        isCompact_Icc
    have hint_ab : IntervalIntegrable u volume a b :=
      (hu_ab.mono_set (by rw [Set.uIcc_of_le hab])).intervalIntegrable
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_ab
      (a := (1 : ℝ)) (by rw [Set.uIcc_of_le hab]; exact ⟨ha1, h1b⟩)
    rw [Set.uIcc_of_le hab] at hcont
    exact (hcont.continuousAt (Icc_mem_nhds
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.out]))
      (lt_of_lt_of_le (by linarith) (le_max_left _ _)))).continuousWithinAt
  have hI₂_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt I₂ (I₁ t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hI₁_cont.mono (huIcc_Ioi ht)).intervalIntegrable)
      (hI₁_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hI₁_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hI₂_cont : ContinuousOn I₂ (Ioi 0) := fun t ht ↦
    (hI₂_deriv t ht).continuousAt.continuousWithinAt
  let rhs : ℝ → ℂ := fun t ↦ ((k : ℂ) ^ 2) * I₂ t + A * (t : ℂ) + B
  have hrhs_cont : ContinuousOn rhs (Ioi 0) :=
    ((continuousOn_const.mul hI₂_cont).add (continuousOn_const.mul
      Complex.continuous_ofReal.continuousOn)).add continuousOn_const
  have hI₁_eq : ∀ t ∈ Ioi (0 : ℝ), I₁ t = ∫ r in (1 : ℝ)..t, rhs r := fun t ht ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : Set.uIoc (1 : ℝ) t ⊆ Ioi 0 := Set.uIoc_subset_uIcc.trans (huIcc_Ioi ht)
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 heq] with r hr hru
    exact hr (hsub hru)
  have hI₁_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt I₁ (rhs t) t := fun t ht ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hrhs_cont.mono (huIcc_Ioi ht)).intervalIntegrable)
      (hrhs_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hrhs_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hI₁_eq)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  let y : ℝ → ℂ := fun t ↦ I₂ t + (A / (k : ℂ) ^ 2) * (t : ℂ) + B / (k : ℂ) ^ 2
  let y' : ℝ → ℂ := fun t ↦ I₁ t + A / (k : ℂ) ^ 2
  have hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (y' t) t := fun t ht ↦ by
    have hd2 : HasDerivAt (fun s : ℝ ↦ (A / (k : ℂ) ^ 2) * (s : ℂ)) (A / (k : ℂ) ^ 2) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (A / (k : ℂ) ^ 2)
    simpa [y, y'] using ((hI₂_deriv t ht).add hd2).add_const (B / (k : ℂ) ^ 2)
  have hy'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y' (((k : ℂ) ^ 2) * y t) t := fun t ht ↦ by
    convert (hI₁_deriv t ht).add_const (A / (k : ℂ) ^ 2) using 1
    simp only [rhs, y]; field_simp [hkC]
  let p : ℝ → ℂ := fun t ↦ Complex.exp (-((k : ℂ) * (t : ℂ))) * (y' t + (k : ℂ) * y t)
  let q : ℝ → ℂ := fun t ↦ Complex.exp ((k : ℂ) * (t : ℂ)) * (y' t - (k : ℂ) * y t)
  have hp_const : ∀ t ∈ Ioi (0 : ℝ), p t = p 1 := by
    have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt p 0 s := fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Complex.exp (-((k : ℂ) * (r : ℂ))))
          (Complex.exp (-((k : ℂ) * (s : ℂ))) * (-(k : ℂ))) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (k : ℂ)).neg.cexp
      convert he.mul ((hy'_deriv s hs).add ((hy_deriv s hs).const_mul (k : ℂ))) using 1
      simp only [Pi.add_apply]; ring
    exact fun t ht ↦ (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hd s hs).hasFDerivAt.fderiv]; ext; simp)
      ht (by norm_num)
  have hq_const : ∀ t ∈ Ioi (0 : ℝ), q t = q 1 := by
    have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q 0 s := fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Complex.exp ((k : ℂ) * (r : ℂ)))
          (Complex.exp ((k : ℂ) * (s : ℂ)) * (k : ℂ)) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (k : ℂ)).cexp
      convert he.mul ((hy'_deriv s hs).sub ((hy_deriv s hs).const_mul (k : ℂ))) using 1
      simp only [Pi.sub_apply]; ring
    exact fun t ht ↦ (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hd s hs).hasFDerivAt.fderiv]; ext; simp)
      ht (by norm_num)
  let cPos : ℂ := ((k : ℂ) / 2) * p 1
  let cNeg : ℂ := -((k : ℂ) / 2) * q 1
  have hrhs_exp : ∀ t ∈ Ioi (0 : ℝ),
      rhs t = cPos * (Real.exp (k * t) : ℂ) + cNeg * (Real.exp (-(k * t)) : ℂ) := fun t ht ↦ by
    have h1 : y' t + (k : ℂ) * y t = p 1 * Complex.exp ((k : ℂ) * (t : ℂ)) := by
      calc y' t + (k : ℂ) * y t
          = Complex.exp ((k : ℂ) * (t : ℂ)) * p t := by
            simp only [p, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = p 1 * Complex.exp ((k : ℂ) * (t : ℂ)) := by rw [hp_const t ht, mul_comm]
    have h2 : y' t - (k : ℂ) * y t = q 1 * Complex.exp (-((k : ℂ) * (t : ℂ))) := by
      calc y' t - (k : ℂ) * y t
          = Complex.exp (-((k : ℂ) * (t : ℂ))) * q t := by
            simp only [q, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        _ = q 1 * Complex.exp (-((k : ℂ) * (t : ℂ))) := by rw [hq_const t ht, mul_comm]
    have h2ky : 2 * (k : ℂ) * y t =
        p 1 * Complex.exp ((k : ℂ) * (t : ℂ)) - q 1 * Complex.exp (-((k : ℂ) * (t : ℂ))) := by
      linear_combination h1 - h2
    have hrhs_y : rhs t = (k : ℂ) ^ 2 * y t := by simp only [rhs, y]; field_simp [hkC]
    rw [hrhs_y, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    simp only [cPos, cNeg]
    linear_combination ((k : ℂ) / 2) * h2ky
  have hu_exp : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      u t = cPos * (Real.exp (k * t) : ℂ) + cNeg * (Real.exp (-(k * t)) : ℂ) := by
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioi] with t ht hpos
    rw [ht, ← hrhs_exp t hpos]
  have hdec2 :
      MemLp (fun t : ℝ ↦ cNeg * (Real.exp (-(k * t)) : ℂ)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).aestronglyMeasurable
    · refine Integrable.congr
        ((integrableOn_exp_mul_Ioi (by linarith : -(2 * k) < 0) 0).const_mul (‖cNeg‖ ^ 2))
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_mul cNeg, mul_pow ‖cNeg‖, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
  have hgrow2 : MemLp (fun t : ℝ ↦ cPos * (Real.exp (k * t) : ℂ)) 2 (volume.restrict (Ioi 0)) :=
    (hu2.sub hdec2).ae_eq (by filter_upwards [hu_exp] with t ht; rw [Pi.sub_apply, ht]; ring)
  have hcPos : cPos = 0 := by
    by_contra hne
    have hsq := (memLp_two_iff_integrable_sq_norm hgrow2.aestronglyMeasurable).1 hgrow2
    have hpos_norm : 0 < ‖cPos‖ ^ 2 := by positivity
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp ((2 * k) * t)) (Ioi 0) volume := by
      refine (hsq.const_mul (‖cPos‖ ^ 2)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_mul cPos, mul_pow ‖cPos‖, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      have h2 : (2 : ℕ) * (k * t) = (2 * k) * t := by push_cast; ring
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hpos_norm.ne', one_mul]
    have hneg : 2 * k < 0 := (TauCeti.integrableOn_exp_mul_Ioi_iff (a := 2 * k) (c := 0)).1 hexp_int
    linarith
  refine ⟨cNeg, ?_⟩
  filter_upwards [hu_exp] with t ht
  rw [ht, hcPos, zero_mul, zero_add]

/-- Joint a.e.-strong measurability of the 1D parametric antiderivative
$(t, \xi') \mapsto \int_1^t f(r, \xi')\, dr$ on $\mathbb{R} \times \mathrm{Euclid2}$. -/
theorem aestronglyMeasurable_intervalIntegral_one {f : ℝ × Euclid2 → ℂ}
    (hf : AEStronglyMeasurable f (volume.prod volume)) :
    AEStronglyMeasurable (fun z : ℝ × Euclid2 ↦ ∫ r in (1 : ℝ)..z.1, f (r, z.2))
      (volume.prod volume) := by
  have h1 : ∀ z : ℝ × Euclid2, (∫ r in (1 : ℝ)..z.1, f (r, z.2)) =
      ∫ r : ℝ, (if 1 ≤ z.1 then (Ioc 1 z.1).indicator (fun r ↦ f (r, z.2)) r
        else -(Ioc z.1 1).indicator (fun r ↦ f (r, z.2)) r) := fun z ↦ by
    by_cases hz : 1 ≤ z.1
    · simp only [hz, ite_true, intervalIntegral.integral_of_le hz,
        integral_indicator measurableSet_Ioc]
    · have hz' : z.1 < 1 := not_le.1 hz
      simp only [hz, ite_false, intervalIntegral.integral_of_ge hz'.le,
        integral_neg, integral_indicator measurableSet_Ioc]
  have hm_f : AEStronglyMeasurable (fun p : (ℝ × Euclid2) × ℝ ↦ f (p.2, p.1.2))
      ((volume.prod volume).prod volume) := by
    have h1' : MeasurePreserving (fun p : (ℝ × Euclid2) × ℝ ↦ (p.1.1, (p.2, p.1.2)))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc volume volume volume)
    exact hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp h1'.quasiMeasurePreserving)
  let S1 : Set ((ℝ × Euclid2) × ℝ) := {p | 1 ≤ p.1.1 ∧ 1 < p.2 ∧ p.2 ≤ p.1.1}
  let S2 : Set ((ℝ × Euclid2) × ℝ) := {p | p.1.1 < 1 ∧ p.1.1 < p.2 ∧ p.2 ≤ 1}
  have hm_set1 : MeasurableSet S1 :=
    (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
  have hm_set2 : MeasurableSet S2 :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
      ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hm_full : AEStronglyMeasurable (fun p : (ℝ × Euclid2) × ℝ ↦
      if 1 ≤ p.1.1 then (Ioc 1 p.1.1).indicator (fun r ↦ f (r, p.1.2)) p.2
      else -(Ioc p.1.1 1).indicator (fun r ↦ f (r, p.1.2)) p.2)
      ((volume.prod volume).prod volume) := by
    refine ((hm_f.indicator hm_set1).add (hm_f.neg.indicator hm_set2)).congr
      (Eventually.of_forall fun p ↦ ?_)
    by_cases h11 : 1 ≤ p.1.1
    · have hp2 : p ∉ S2 := fun h ↦ not_lt.2 h11 h.1
      by_cases h22 : p.2 ∈ Ioc 1 p.1.1
      · have hp1 : p ∈ S1 := ⟨h11, h22.1, h22.2⟩
        simp only [Pi.add_apply, Set.indicator_of_mem hp1, Set.indicator_of_notMem hp2, add_zero,
          h11, ite_true, Set.indicator_of_mem h22]
      · have hp1 : p ∉ S1 := fun h ↦ h22 ⟨h.2.1, h.2.2⟩
        simp only [Pi.add_apply, Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2, add_zero,
          h11, ite_true, Set.indicator_of_notMem h22]
    · have h11' : p.1.1 < 1 := not_le.1 h11
      have hp1 : p ∉ S1 := fun h ↦ h11 h.1
      by_cases h22 : p.2 ∈ Ioc p.1.1 1
      · have hp2 : p ∈ S2 := ⟨h11', h22.1, h22.2⟩
        simp only [Pi.add_apply, Pi.neg_apply, Set.indicator_of_notMem hp1,
          Set.indicator_of_mem hp2, zero_add, h11, ite_false, Set.indicator_of_mem h22]
      · have hp2 : p ∉ S2 := fun h ↦ h22 ⟨h.2.1, h.2.2⟩
        simp only [Pi.add_apply, Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2, add_zero,
          h11, ite_false, Set.indicator_of_notMem h22, neg_zero]
  exact hm_full.integral_prod_right'.congr (Eventually.of_forall fun z ↦ (h1 z).symm)

end HalfSpaceNormalODE

end TauCeti.PDE
