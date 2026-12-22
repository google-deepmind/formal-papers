/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.LayerCake
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Heat Kernel Gradient, Sharp $L^p \to L^\infty$ Smoothing, and Radial Monotonicity

This module develops quantitative analytic and radial-monotonicity bounds for the Euclidean Gaussian
heat kernel `TauCeti.heatKernel` $K_t(x) = (4\pi t)^{-n/2} \exp(-\|x\|^2 / (4t))$ ($t > 0$) on a
real inner product space $E$:

1. **First-order spatial Fréchet derivative**: exact Fréchet derivative
   `MeasureTheory.hasFDerivAt_heatKernel`, pointwise directional evaluation
   `MeasureTheory.fderiv_heatKernel_apply`, and exact operator norm
   `MeasureTheory.norm_fderiv_heatKernel`.
2. **Exact $L^q$ norms and sharp $L^p \to L^\infty$ heat smoothing**: integrability of positive
   powers `MeasureTheory.integrable_heatKernel_rpow`, exact $L^q$ norm
   `MeasureTheory.eLpNorm_heatKernel_eq` ($0 < q < \infty$) and
   `MeasureTheory.eLpNorm_heatKernel_top` ($q = \infty$), sharp intermediate
   Young–Hölder estimate `MeasureTheory.enorm_heatKernel_convolution_le_sharp` and
   `MeasureTheory.norm_heatKernel_convolution_le_sharp` for $1 < p < \infty$, and $p = 1, \infty$
   endpoint bounds (`MeasureTheory.norm_heatKernel_convolution_le_one`,
   `MeasureTheory.norm_heatKernel_convolution_le_top`).
3. **Radial monotonicity and maximal domination**: `MeasureTheory.isRadial_heatKernel`,
   `MeasureTheory.isRadiallyDecreasing_heatKernel`, `MeasureTheory.heatKernel_eq_convDilate`,
   pointwise domination by `PaperLib.MeasureTheory.eConvMaximal` and `TauCeti.maximalFunction`,
   and preservation of radial decreasing monotonicity
   `MeasureTheory.isRadiallyDecreasing_heatKernel_convolution` (hence maximality at the origin
   `MeasureTheory.heatKernel_convolution_le_origin_of_radiallyDecreasing`).
4. **Concrete positive and sharpness/negative witnesses** on $\mathbb{R}^2$.

## Main declarations

* `MeasureTheory.hasFDerivAt_heatKernel`, `MeasureTheory.fderiv_heatKernel`,
  `MeasureTheory.fderiv_heatKernel_apply`, `MeasureTheory.norm_fderiv_heatKernel`:
  first-order spatial Fréchet derivative of `TauCeti.heatKernel`.
* `MeasureTheory.integrable_heatKernel_rpow`,
  `MeasureTheory.eLpNorm_heatKernel_eq`, `MeasureTheory.eLpNorm_heatKernel_top`:
  exact $L^q$ norms and power integrability of `TauCeti.heatKernel`.
* `MeasureTheory.enorm_heatKernel_convolution_le_sharp`,
  `MeasureTheory.norm_heatKernel_convolution_le_sharp`,
  `MeasureTheory.norm_heatKernel_convolution_le_one`,
  `MeasureTheory.norm_heatKernel_convolution_le_top`:
  sharp $L^p \to L^\infty$ smoothing bounds for $K_t \star f$.
* `MeasureTheory.isRadial_heatKernel`, `MeasureTheory.isRadiallyDecreasing_heatKernel`,
  `MeasureTheory.heatKernel_eq_convDilate`,
  `MeasureTheory.enorm_heatKernel_convolution_le_eConvMaximal`,
  `MeasureTheory.enorm_heatKernel_convolution_le_maximalFunction`,
  `MeasureTheory.heatKernel_convolution_le_convMaximal`,
  `MeasureTheory.heatKernel_convolution_le_maximalFunction`,
  `MeasureTheory.convolutionExists_heatKernel_of_isRadiallyDecreasing`,
  `MeasureTheory.isRadiallyDecreasing_heatKernel_convolution`,
  `MeasureTheory.heatKernel_convolution_le_origin_of_radiallyDecreasing`:
  radial monotonicity and maximal-operator domination.
* `MeasureTheory.eLpNorm_heatKernel_one_fin_two_two`, `MeasureTheory.fderiv_heatKernel_zero`,
  `MeasureTheory.norm_fderiv_heatKernel_single_zero`,
  `MeasureTheory.eLpNorm_heatKernel_one_fin_two_two_lt_bound`,
  `MeasureTheory.not_heatKernel_convolution_le_origin_shifted`:
  concrete positive and negative/sharpness witnesses.

## References

* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Module Real Set Topology TauCeti PaperLib.MeasureTheory
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. First-order spatial Fréchet derivative -/

section FirstDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact spatial Fréchet derivative of the heat kernel `heatKernel t` for `0 < t`. -/
theorem hasFDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatKernel t)
      ((-(2 * t)⁻¹ * heatKernel t x) • innerSL ℝ x) x := by
  set c : ℝ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  have heq : (heatKernel t : E → ℝ) = fun y ↦ c * exp (-(4 * t)⁻¹ * ‖y‖ ^ 2) :=
    funext fun y ↦ by
      dsimp only [c]
      rw [heatKernel_apply]
      congr 2
      ring
  have hsq : HasFDerivAt (fun y : E ↦ -(4 * t)⁻¹ * ‖y‖ ^ 2)
      ((-(4 * t)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(4 * t)⁻¹)
  have hexp := hsq.exp.const_mul c
  rw [← heq] at hexp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hval : heatKernel t x = c * exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
    dsimp only [c]
    rw [heatKernel_apply]
    congr 2
    ring
  rw [hval]
  have hne : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- Exact `fderiv ℝ (heatKernel t) x` for `0 < t`. -/
theorem fderiv_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    fderiv ℝ (heatKernel t) x = (-(2 * t)⁻¹ * heatKernel t x) • innerSL ℝ x :=
  (hasFDerivAt_heatKernel ht x).fderiv

/-- Directional evaluation of `fderiv ℝ (heatKernel t) x` for `0 < t`:
`fderiv ℝ (heatKernel t) x v = -(2 * t)⁻¹ * heatKernel t x * ⟪x, v⟫_ℝ`. -/
theorem fderiv_heatKernel_apply {t : ℝ} (ht : 0 < t) (x v : E) :
    fderiv ℝ (heatKernel t) x v = -(2 * t)⁻¹ * heatKernel t x * ⟪x, v⟫_ℝ := by
  rw [fderiv_heatKernel ht x, smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- Exact operator norm of `fderiv ℝ (heatKernel t) x` for `0 < t`:
`‖fderiv ℝ (heatKernel t) x‖ = (2 * t)⁻¹ * ‖x‖ * heatKernel t x`. -/
theorem norm_fderiv_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    ‖fderiv ℝ (heatKernel t) x‖ = (2 * t)⁻¹ * ‖x‖ * heatKernel t x := by
  rw [fderiv_heatKernel ht x, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (by positivity)), abs_of_pos (heatKernel_pos ht x),
    innerSL_apply_norm]
  ring

end FirstDeriv

/-! ### 2. Exact $L^q$ norms and sharp $L^p \to L^\infty$ smoothing -/

section SharpLpSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact $L^q$ power integral of `heatKernel t` for `0 < t` and `0 < q` (kept private until
`TauCeti.Analysis.PDE.HeatKernel.LpNorm` is hydrated in the cache). -/
private lemma integral_heatKernel_rpow {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    ∫ x : E, heatKernel t x ^ q =
      q ^ (-(finrank ℝ E : ℝ) / 2) *
        (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2 * (q - 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have h4πt : 0 < 4 * π * t := by positivity
  have hb : 0 < q / (4 * t) := by positivity
  have hfun : (fun x : E ↦ heatKernel t x ^ q) =
      fun x ↦ (4 * π * t) ^ (-n / 2 * q) * exp (-(q / (4 * t)) * ‖x‖ ^ 2) := by
    ext x
    rw [heatKernel_apply, Real.mul_rpow (rpow_nonneg h4πt.le _) (exp_pos _).le,
      ← rpow_mul h4πt.le, ← exp_mul]
    congr 2
    ring
  rw [hfun, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hπ : π / (q / (4 * t)) = (4 * π * t) * q⁻¹ := by
    field_simp
  rw [hπ, Real.mul_rpow h4πt.le (inv_nonneg.mpr hq.le), inv_rpow hq.le, ← rpow_neg hq.le]
  calc (4 * π * t) ^ (-n / 2 * q) * ((4 * π * t) ^ (n / 2) * q ^ (-(n / 2)))
      = q ^ (-n / 2) * ((4 * π * t) ^ (-n / 2 * q) * (4 * π * t) ^ (n / 2)) := by
        rw [neg_div]
        ring
    _ = q ^ (-n / 2) * (4 * π * t) ^ (-n / 2 * q + n / 2) := by
        rw [← rpow_add h4πt]
    _ = q ^ (-n / 2) * (4 * π * t) ^ (-n / 2 * (q - 1)) := by
        congr 2
        ring

/-- Any positive real power of `heatKernel t` is integrable for `0 < t` and `0 < q`. -/
theorem integrable_heatKernel_rpow {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : E ↦ heatKernel t x ^ q) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_heatKernel_rpow ht hq]
  positivity

/-- Exact finite-exponent $L^q$ norm of `heatKernel t` for `0 < t`, `q ≠ 0`, and `q ≠ ∞`. -/
theorem eLpNorm_heatKernel_eq {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    eLpNorm (heatKernel t : E → ℝ) q volume =
      ENNReal.ofReal (q.toReal ^ (-(finrank ℝ E : ℝ) / (2 * q.toReal)) *
        (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal))) := by
  have hm : AEStronglyMeasurable (heatKernel t : E → ℝ) volume :=
    (contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  set r : ℝ := q.toReal
  have heq : (fun x : E ↦ ‖heatKernel t x‖ₑ ^ r) =
      fun x : E ↦ ENNReal.ofReal (heatKernel t x ^ r) := by
    ext x
    rw [Real.eNorm_eq_ofReal (heatKernel_pos ht x).le,
      ENNReal.ofReal_rpow_of_nonneg (heatKernel_pos ht x).le hqpos.le]
  have hpos : 0 < r ^ (-(finrank ℝ E : ℝ) / 2) *
      (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2 * (r - 1)) := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm, heq,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_rpow ht hqpos)
      (ae_of_all _ fun x ↦ rpow_nonneg (heatKernel_pos ht x).le _),
    integral_heatKernel_rpow ht hqpos,
    ENNReal.ofReal_rpow_of_pos hpos,
    Real.mul_rpow (by positivity) (by positivity),
    ← rpow_mul hqpos.le, ← rpow_mul (by positivity : 0 ≤ 4 * π * t)]
  have h1 : -(finrank ℝ E : ℝ) / 2 * (1 / r) = -(finrank ℝ E : ℝ) / (2 * r) := by ring
  have h2 : -(finrank ℝ E : ℝ) / 2 * (r - 1) * (1 / r) =
      -(finrank ℝ E : ℝ) / 2 * (1 - 1 / r) := by
    field_simp
  rw [h1, h2]

/-- Exact $L^\infty$ norm of `heatKernel t` for `0 < t`:
`eLpNorm (heatKernel t) ∞ volume = ENNReal.ofReal ((4 * π * t) ^ (-n / 2))`. -/
theorem eLpNorm_heatKernel_top {t : ℝ} (ht : 0 < t) :
    eLpNorm (heatKernel t : E → ℝ) ∞ volume =
      ENNReal.ofReal ((4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)) := by
  have hm : AEStronglyMeasurable (heatKernel t : E → ℝ) volume :=
    (contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable
  refine le_antisymm ?_ ?_
  · simpa using eLpNorm_heatKernel_le (E := E) ht le_top
  · rw [eLpNorm_exponent_top hm]
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {x : E | eLpNormEssSup (heatKernel t : E → ℝ) volume <
        ‖heatKernel t x‖ₑ} :=
      isOpen_lt continuous_const (continuous_eNorm.comp (contDiff_heatKernel (k := ⊤) t).continuous)
    have hmem : (0 : E) ∈ {x : E | eLpNormEssSup (heatKernel t : E → ℝ) volume <
        ‖heatKernel t x‖ₑ} := by
      change eLpNormEssSup (heatKernel t : E → ℝ) volume < ‖heatKernel t 0‖ₑ
      refine hlt.trans_eq ?_
      rw [Real.eNorm_eq_ofReal (heatKernel_pos ht 0).le, heatKernel_apply]
      simp
    have hne : volume {x : E | eLpNormEssSup (heatKernel t : E → ℝ) volume <
        ‖heatKernel t x‖ₑ} ≠ 0 :=
      hopen.measure_ne_zero volume ⟨0, hmem⟩
    exact hne (meas_eLpNormEssSup_lt (f := (heatKernel t : E → ℝ)) (μ := volume))

/-- **Sharp $L^p \to L^\infty$ heat smoothing** (extended norm) for `0 < t`, `1 < p < ∞`, and
Hölder conjugate `q`: `‖(heatKernel t ⋆ f) x‖ₑ ≤ q^(-n/(2q)) (4πt)^(-n/(2p)) ‖f‖_p`. -/
theorem enorm_heatKernel_convolution_le_sharp {t : ℝ} (ht : 0 < t) {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) [hpq : p.HolderConjugate q]
    {f : E → F} (hf : AEStronglyMeasurable f volume) (x : E) :
    ‖(heatKernel t ⋆ f) x‖ₑ ≤
      ENNReal.ofReal (q.toReal ^ (-(finrank ℝ E : ℝ) / (2 * q.toReal)) *
        (4 * π * t) ^ (-(finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume := by
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hptop.lt_top
  have hqtop : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have h := eNorm_convolution_le (p := q) (q := p) (.lsmul ℝ ℝ)
    ((contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable) hf x
  have hi : 1 / q.toReal + 1 / p.toReal = 1 := by
    have hi := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one q p)
    rw [ENNReal.toReal_add
      (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.pos q p).ne')
      (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.pos p q).ne')] at hi
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_one, one_div] using hi
  have he : -(finrank ℝ E : ℝ) / 2 * (1 - 1 / q.toReal) =
      -(finrank ℝ E : ℝ) / (2 * p.toReal) := by
    rw [show 1 - 1 / q.toReal = 1 / p.toReal by linarith]
    ring
  calc ‖(heatKernel t ⋆ f) x‖ₑ
      ≤ eLpNorm (heatKernel t : E → ℝ) q volume * eLpNorm f p volume := by
        grw [ContinuousLinearMap.opENorm_lsmul_le, one_mul] at h
        exact h
    _ = ENNReal.ofReal (q.toReal ^ (-(finrank ℝ E : ℝ) / (2 * q.toReal)) *
          (4 * π * t) ^ (-(finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume := by
        rw [eLpNorm_heatKernel_eq ht hq0 hqtop, he]

/-- **Sharp $L^p \to L^\infty$ heat smoothing** (real norm) for `f ∈ L^p(volume)`, `1 < p < ∞`. -/
theorem norm_heatKernel_convolution_le_sharp {t : ℝ} (ht : 0 < t) {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) [hpq : p.HolderConjugate q]
    {f : E → F} (hf : MemLp f p volume) (x : E) :
    ‖(heatKernel t ⋆ f) x‖ ≤
      q.toReal ^ (-(finrank ℝ E : ℝ) / (2 * q.toReal)) *
        (4 * π * t) ^ (-(finrank ℝ E : ℝ) / (2 * p.toReal)) *
        (eLpNorm f p volume).toReal := by
  have h := enorm_heatKernel_convolution_le_sharp (p := p) (q := q)
    ht hp1 hptop hf.aestronglyMeasurable x
  have hne : ENNReal.ofReal (q.toReal ^ (-(finrank ℝ E : ℝ) / (2 * q.toReal)) *
      (4 * π * t) ^ (-(finrank ℝ E : ℝ) / (2 * p.toReal))) * eLpNorm f p volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hne h
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal

/-- Sharp $L^1 \to L^\infty$ pointwise heat smoothing for integrable `f`:
`‖(heatKernel t ⋆ f) x‖ ≤ (4 * π * t) ^ (-n / 2) * ∫ y, ‖f y‖`. -/
theorem norm_heatKernel_convolution_le_one {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : Integrable f volume) (x : E) :
    ‖(heatKernel t ⋆ f) x‖ ≤
      (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) * ∫ y : E, ‖f y‖ := by
  have h := enorm_heatKernel_convolution_le (E := E) ht le_rfl hf.aestronglyMeasurable x
  rw [ENNReal.toReal_one, mul_one, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf] at h
  have hne : ENNReal.ofReal ((4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)) *
      ENNReal.ofReal (∫ y : E, ‖f y‖) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne h
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hreal

/-- $L^\infty \to L^\infty$ heat contraction via `eLpNormEssSup` for `MemLp f ∞ volume`. -/
theorem norm_heatKernel_convolution_le_top {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : MemLp f ∞ volume) (x : E) :
    ‖(heatKernel t ⋆ f) x‖ ≤ (eLpNormEssSup f volume).toReal := by
  have h := enorm_heatKernel_convolution_le (E := E) ht le_top hf.aestronglyMeasurable x
  rw [ENNReal.toReal_top, mul_zero, div_zero, rpow_zero, ENNReal.ofReal_one, one_mul,
    eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  have hne : eLpNormEssSup f volume ≠ ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hne h
  rwa [toReal_eNorm] at hreal

end SharpLpSmoothing

/-! ### 3. Radial monotonicity and maximal domination -/

section RadialMaximal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `heatKernel t` is a radial function for every `t : ℝ`. -/
theorem isRadial_heatKernel (t : ℝ) : Function.IsRadial (heatKernel t : E → ℝ) :=
  (Function.isRadial_def _).2 fun hxy ↦ heatKernel_eq_of_norm_eq t hxy

/-- `heatKernel t` is radially decreasing for every `0 < t`. -/
theorem isRadiallyDecreasing_heatKernel {t : ℝ} (ht : 0 < t) :
    IsRadiallyDecreasing (heatKernel t : E → ℝ) :=
  (isRadiallyDecreasing_def _).2 fun _ _ hxy ↦ heatKernel_le_heatKernel_of_norm_le ht hxy

/-- Parabolic scaling written via `PaperLib.MeasureTheory.convDilate`:
`heatKernel t x = convDilate (heatKernel 1) (√t) x` for `0 < t`. -/
theorem heatKernel_eq_convDilate {t : ℝ} (ht : 0 < t) (x : E) :
    heatKernel t x = convDilate (heatKernel 1) (√t) x := by
  rw [heatKernel_eq_mul_heatKernel_one_smul ht.le x, convDilate_apply, inv_pow]

/-- Strict superlevel sets of `heatKernel t` are either empty or centered open balls. -/
private lemma superlevel_heatKernel_eq_empty_or_ball {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    {w : E | s < heatKernel t w} = ∅ ∨ ∃ R > 0, {w : E | s < heatKernel t w} = Metric.ball 0 R := by
  set c : ℝ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := by positivity
  by_cases hcs : c ≤ s
  · left
    ext w
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (heatKernel_le ht w).trans hcs
  · push Not at hcs
    have hlog : 0 < log (c / s) := log_pos ((one_lt_div hs).2 hcs)
    set R : ℝ := √(4 * t * log (c / s))
    refine ⟨R, sqrt_pos.2 (by positivity), ?_⟩ |> Or.inr
    ext w
    rw [mem_ofPred_eq, mem_ball_zero_iff, heatKernel_apply]
    have hRsq : R ^ 2 = 4 * t * log (c / s) := sq_sqrt (by positivity)
    constructor
    · intro hw
      have hw' : s / c < exp (-‖w‖ ^ 2 / (4 * t)) := by
        rw [div_lt_iff₀ hc]
        simpa [c, mul_comm c] using hw
      have hw'' : log (s / c) < -‖w‖ ^ 2 / (4 * t) := (log_lt_iff_lt_exp (div_pos hs hc)).2 hw'
      rw [neg_div] at hw''
      have hmul : ‖w‖ ^ 2 < -(log (s / c)) * (4 * t) :=
        (div_lt_iff₀ (by positivity)).1 (by linarith)
      have hw_sq : ‖w‖ ^ 2 < R ^ 2 := by
        rw [hRsq, ← inv_div s c, log_inv]
        linarith
      have hw_lt := sq_lt_sq.1 hw_sq
      rwa [abs_of_nonneg (norm_nonneg w), abs_of_pos (sqrt_pos.2 (by positivity))] at hw_lt
    · intro hw
      have hw_sq : ‖w‖ ^ 2 < R ^ 2 := sq_lt_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg w), abs_of_pos (sqrt_pos.2 (by positivity))]
        exact hw)
      rw [hRsq] at hw_sq
      have hlog_eq : log (s / c) = -log (c / s) := by rw [← inv_div c s, log_inv]
      have hexp : log (s / c) < -‖w‖ ^ 2 / (4 * t) := by
        rw [hlog_eq, neg_div]
        have h1 : ‖w‖ ^ 2 / (4 * t) < log (c / s) :=
          (div_lt_iff₀ (by positivity)).2 (by linarith)
        linarith
      have hexp' := exp_lt_exp.2 hexp
      rw [exp_log (div_pos hs hc), div_lt_iff₀ hc] at hexp'
      simpa [c, mul_comm c] using hexp'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise extended domination of `heatKernel t ⋆ u` by the convolution maximal operator
of `heatKernel 1`: `‖(heatKernel t ⋆ u) x‖ₑ ≤ eConvMaximal volume (heatKernel 1) u x`. -/
theorem enorm_heatKernel_convolution_le_eConvMaximal {t : ℝ} (ht : 0 < t) (u : E → ℝ) (x : E) :
    ‖(heatKernel t ⋆ u) x‖ₑ ≤ eConvMaximal volume (heatKernel 1) u x := by
  have hconv : (heatKernel t ⋆ u) x = ∫ y : E, heatKernel t (x - y) * u y := by
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
  rw [hconv]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (le_of_eq ?_).trans (lintegral_mul_convDilate_le_eConvMaximal (sqrt_pos.2 ht))
  refine lintegral_congr fun y ↦ ?_
  rw [eNorm_mul, mul_comm, Real.eNorm_eq_ofReal (heatKernel_pos ht (x - y)).le,
    heatKernel_eq_convDilate ht (x - y)]

/-- Pointwise extended domination of `heatKernel t ⋆ u` by the centered Hardy–Littlewood
maximal function `TauCeti.maximalFunction volume u`. -/
theorem enorm_heatKernel_convolution_le_maximalFunction {t : ℝ} (ht : 0 < t) (u : E → ℝ) (x : E) :
    ‖(heatKernel t ⋆ u) x‖ₑ ≤ maximalFunction volume u x :=
  (enorm_heatKernel_convolution_le_eConvMaximal ht u x).trans <|
    eConvMaximal_le_maximalFunction (fun y ↦ (heatKernel_pos one_pos y).le)
      (isRadiallyDecreasing_heatKernel one_pos) (integrable_heatKernel one_pos)
      (integral_heatKernel one_pos) u x

/-- Pointwise real-valued domination by `convMaximal volume (heatKernel 1) u` when finite. -/
theorem heatKernel_convolution_le_convMaximal {t : ℝ} (ht : 0 < t) {u : E → ℝ} {x : E}
    (hfin : eConvMaximal volume (heatKernel 1) u x ≠ ∞) :
    (heatKernel t ⋆ u) x ≤ convMaximal volume (heatKernel 1) u x := by
  refine (le_abs_self _).trans ?_
  have hreal := ENNReal.toReal_mono hfin (enorm_heatKernel_convolution_le_eConvMaximal ht u x)
  rwa [toReal_eNorm, Real.norm_eq_abs, ← convMaximal_def] at hreal

/-- Pointwise real-valued domination by `(maximalFunction volume u x).toReal` when finite. -/
theorem heatKernel_convolution_le_maximalFunction {t : ℝ} (ht : 0 < t) {u : E → ℝ} {x : E}
    (hfin : maximalFunction volume u x ≠ ∞) :
    (heatKernel t ⋆ u) x ≤ (maximalFunction volume u x).toReal := by
  refine (le_abs_self _).trans ?_
  have hreal := ENNReal.toReal_mono hfin (enorm_heatKernel_convolution_le_maximalFunction ht u x)
  rwa [toReal_eNorm, Real.norm_eq_abs] at hreal

/-- Every nonnegative radially decreasing function on `E` is bounded by `u 0` and measurable,
hence its convolution with `heatKernel t` exists everywhere for `0 < t`. -/
theorem convolutionExists_heatKernel_of_isRadiallyDecreasing {t : ℝ} (ht : 0 < t) {u : E → ℝ}
    (hu_nn : ∀ y, 0 ≤ u y) (hu_rd : IsRadiallyDecreasing u) :
    ConvolutionExists (heatKernel t) u (.lsmul ℝ ℝ) volume := by
  refine convolutionExists_of_integrable_of_ae_norm_le (M := u 0) (.lsmul ℝ ℝ)
    (integrable_heatKernel ht) hu_rd.measurable.aestronglyMeasurable ?_
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_of_nonneg (hu_nn y)]
  exact (isRadiallyDecreasing_def u).mp hu_rd (by simp [norm_nonneg])

/-- **Preservation of radial decreasing monotonicity under heat convolution.** If `u ≥ 0` is
radially decreasing, then `heatKernel t ⋆ u` is radially decreasing for every `0 < t`. -/
theorem isRadiallyDecreasing_heatKernel_convolution {t : ℝ} (ht : 0 < t) {u : E → ℝ}
    (hu_nn : ∀ y, 0 ≤ u y) (hu_rd : IsRadiallyDecreasing u) :
    IsRadiallyDecreasing (heatKernel t ⋆ u) := by
  rw [isRadiallyDecreasing_def]
  intro x x' hxx'
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim x' x]
  have hconv_ex := convolutionExists_heatKernel_of_isRadiallyDecreasing ht hu_nn hu_rd
  have hval (c : E) : ENNReal.ofReal ((heatKernel t ⋆ u) c) =
      ∫⁻ y : E, ENNReal.ofReal (u y) * ENNReal.ofReal (heatKernel t (c - y)) := by
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    have hint : Integrable fun y : E ↦ heatKernel t (c - y) * u y := by
      simpa only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hconv_ex c).integrable.comp_sub_left c
    have hnn : ∀ y : E, 0 ≤ heatKernel t (c - y) * u y := fun y ↦
      mul_nonneg (heatKernel_pos ht (c - y)).le (hu_nn y)
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    refine lintegral_congr fun y ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (hu_nn y)]
  have hnonneg (c : E) : 0 ≤ (heatKernel t ⋆ u) c := by
    rw [convolution_lsmul_swap]
    exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos ht (c - y)).le (hu_nn y)
  rw [← ENNReal.ofReal_le_ofReal_iff (hnonneg x), hval x', hval x]
  have hu_meas : Measurable (fun y : E ↦ ENNReal.ofReal (u y)) :=
    hu_rd.measurable.ennreal_ofReal
  have hK_meas (c : E) : Measurable (fun y : E ↦ ENNReal.ofReal (heatKernel t (c - y))) :=
    ((contDiff_heatKernel (k := ⊤) t).continuous.measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      hu_meas.aemeasurable (hK_meas x').aemeasurable,
    lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      hu_meas.aemeasurable (hK_meas x).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
  have hset_u : {y : E | ENNReal.ofReal r < ENNReal.ofReal (u y)} = {y : E | r < u y} := by
    ext y
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le
  have hset_K (c : E) :
      {y : E | ENNReal.ofReal s < ENNReal.ofReal (heatKernel t (c - y))} =
        (fun z : E ↦ c - z) ⁻¹' {w : E | s < heatKernel t w} := by
    ext y
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
  rw [hset_u, hset_K x', hset_K x]
  rcases superlevel_heatKernel_eq_empty_or_ball (E := E) ht hs with hK | ⟨R, _, hK⟩
  · simp [hK]
  have hpre (c : E) :
      (fun z : E ↦ c - z) ⁻¹' Metric.ball (0 : E) R = Metric.ball c R := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  rw [hK, hpre x', hpre x]
  set S : Set E := {y : E | r < u y}
  by_cases hempty : S = ∅
  · simp [hempty]
  have hne : S.Nonempty := Set.ne_empty_iff_nonempty.1 hempty
  by_cases hbd : BddAbove (norm '' S)
  · set ρ : ℝ := sSup (norm '' S)
    have hρ_nn : 0 ≤ ρ := by
      obtain ⟨z₀, hz₀⟩ := hne
      exact (norm_nonneg z₀).trans (le_csSup hbd ⟨z₀, hz₀, rfl⟩)
    have hsub_closed : S ⊆ Metric.closedBall (0 : E) ρ := fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      exact le_csSup hbd ⟨z, hz, rfl⟩
    rcases eq_or_lt_of_le hρ_nn with hρ0 | hρpos
    · have hS0 : S ⊆ {(0 : E)} := fun z hz ↦ by
        have := hsub_closed hz
        rw [← hρ0, Metric.closedBall_zero] at this
        exact this
      have hzero (c : E) : volume (S ∩ Metric.ball c R) = 0 :=
        measure_mono_null (inter_subset_left.trans hS0) (measure_singleton 0)
      rw [hzero x', hzero x]
    · have hball_sub : Metric.ball (0 : E) ρ ⊆ S := by
        intro z hz
        rw [mem_ball_zero_iff] at hz
        obtain ⟨_, ⟨w, hw, rfl⟩, hzw⟩ := exists_lt_of_lt_csSup (hne.image norm) hz
        exact lt_of_lt_of_le (show r < u w from hw) ((isRadiallyDecreasing_def u).mp hu_rd hzw.le)
      have hae_closed : Metric.closedBall (0 : E) ρ =ᵐ[volume] Metric.ball (0 : E) ρ :=
        Measure.addHaar_closedBall_ae_eq_ball volume 0 ρ
      have hsub1 : S \ Metric.ball (0 : E) ρ ⊆ Metric.closedBall (0 : E) ρ \ Metric.ball 0 ρ :=
        fun z hz ↦ ⟨hsub_closed hz.1, hz.2⟩
      have hsub2 : Metric.ball (0 : E) ρ \ S ⊆ Metric.ball (0 : E) ρ \ Metric.closedBall 0 ρ :=
        fun z hz ↦ ⟨hz.1, fun hzc ↦ absurd (hball_sub hz.1) hz.2⟩
      have hS_ae : S =ᵐ[volume] Metric.ball (0 : E) ρ :=
        ae_eq_set.2 ⟨measure_mono_null hsub1 (ae_eq_set.1 hae_closed).1,
          measure_mono_null hsub2 (ae_eq_set.1 hae_closed).2⟩
      rw [measure_congr (EventuallyEqSet.inter hS_ae EventuallyEqSet.rfl),
        measure_congr (EventuallyEqSet.inter hS_ae EventuallyEqSet.rfl),
        inter_comm (Metric.ball (0 : E) ρ), inter_comm (Metric.ball (0 : E) ρ)]
      exact measure_ball_inter_ball_anti volume hxx' R ρ
  · rw [not_bddAbove_iff] at hbd
    have hS_univ : S = univ := eq_univ_of_forall fun z ↦ by
      obtain ⟨_, ⟨w, hw, rfl⟩, hzw⟩ := hbd ‖z‖
      exact lt_of_lt_of_le (show r < u w from hw) ((isRadiallyDecreasing_def u).mp hu_rd hzw.le)
    rw [hS_univ, univ_inter, univ_inter,
      volume.addHaar_ball_center x', volume.addHaar_ball_center x]

/-- **Maximality at the origin for radially decreasing data.** If `u ≥ 0` is radially decreasing,
then `(heatKernel t ⋆ u) x ≤ (heatKernel t ⋆ u) 0` for every `0 < t` and `x : E`. -/
theorem heatKernel_convolution_le_origin_of_radiallyDecreasing {t : ℝ} (ht : 0 < t)
    {u : E → ℝ} (hu_nn : ∀ y, 0 ≤ u y) (hu_rd : IsRadiallyDecreasing u) (x : E) :
    (heatKernel t ⋆ u) x ≤ (heatKernel t ⋆ u) 0 :=
  (isRadiallyDecreasing_def _).mp
    (isRadiallyDecreasing_heatKernel_convolution ht hu_nn hu_rd) (by simp [norm_nonneg])

end RadialMaximal

/-! ### 4. Concrete positive and sharpness/negative witnesses -/

section Witnesses

/-- Positive witness: at `d = 2, t = 1, q = 2`, the exact `L²` norm of `heatKernel 1` on
`EuclideanSpace ℝ (Fin 2)` equals `ENNReal.ofReal (1 / √(8 * π))`. -/
theorem eLpNorm_heatKernel_one_fin_two_two :
    eLpNorm (heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume =
      ENNReal.ofReal (1 / √(8 * π)) := by
  rw [eLpNorm_heatKernel_eq one_pos (by norm_num) (by norm_num)]
  congr 1
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hdim]
  norm_num [one_div]
  rw [← mul_rpow (by positivity) (by positivity), show (2 : ℝ) * (4 * π) = 8 * π by ring,
    rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_mul (by positivity), mul_inv, mul_comm (√π)⁻¹]

/-- Positive witness: `fderiv ℝ (heatKernel t) 0 = 0` for all `0 < t`. -/
theorem fderiv_heatKernel_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (heatKernel t : E → ℝ) 0 = 0 := by
  rw [fderiv_heatKernel ht 0]
  simp

/-- Positive witness: at `x = EuclideanSpace.single 0 1` in `EuclideanSpace ℝ (Fin 2)` and
`t = 1`, `‖fderiv ℝ (heatKernel 1) x‖ = (2 : ℝ)⁻¹ * (4 * π)⁻¹ * exp (-(4 : ℝ)⁻¹)`. -/
theorem norm_fderiv_heatKernel_single_zero :
    ‖fderiv ℝ (heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) (EuclideanSpace.single 0 1)‖ =
      (2 : ℝ)⁻¹ * (4 * π)⁻¹ * exp (-(4 : ℝ)⁻¹) := by
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [norm_fderiv_heatKernel one_pos, hnorm, heatKernel_apply, hnorm]
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hdim]
  norm_num [rpow_neg_one]
  ring

/-- Sharpness witness: at `d = 2, t = 1, q = 2`, the exact `L²` norm strictly improves on the
bound from `TauCeti.eLpNorm_heatKernel_le`: `1 / √(8 * π) < 1 / √(4 * π)`. -/
theorem eLpNorm_heatKernel_one_fin_two_two_lt_bound :
    eLpNorm (heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume <
      ENNReal.ofReal ((4 * π * 1) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 *
        (1 - 1 / (2 : ℝ≥0∞).toReal))) := by
  rw [eLpNorm_heatKernel_one_fin_two_two]
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hdim, ENNReal.toReal_ofNat]
  rw [show (4 * π * 1) ^ (-(2 : ℝ) / 2 * (1 - 1 / 2)) = (4 * π) ^ (-(1 / 2 : ℝ)) by norm_num]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [rpow_neg (by positivity), ← sqrt_eq_rpow, one_div]
  rw [inv_lt_inv₀ (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by positivity))]
  exact sqrt_lt_sqrt (by positivity) (by linarith [pi_pos])

/-- Negative / hypothesis-sharpness witness: without radial decreasing monotonicity around the
origin, `heatKernel_convolution_le_origin_of_radiallyDecreasing` fails. Specifically, for the
shifted Gaussian `u y = heatKernel 1 (y - x₀)` at `x₀ = EuclideanSpace.single 0 1`,
`(heatKernel 1 ⋆ u) 0 < (heatKernel 1 ⋆ u) x₀`. -/
theorem not_heatKernel_convolution_le_origin_shifted :
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ heatKernel 1 (y - x₀)
    (∀ y, 0 ≤ u y) ∧ ¬ IsRadiallyDecreasing u ∧
      (heatKernel 1 ⋆ u) 0 < (heatKernel 1 ⋆ u) x₀ := by
  intro x₀ u
  have hx0_norm : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  have hconv (x : EuclideanSpace ℝ (Fin 2)) : (heatKernel 1 ⋆ u) x = heatKernel 2 (x - x₀) := by
    rw [convolution_lsmul]
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ heatKernel 1 y • u (x - y)) =
        fun y ↦ heatKernel 1 y • heatKernel 1 ((x - x₀) - y) := by
      ext y
      dsimp only [u]
      rw [sub_right_comm]
    rw [heq, ← convolution_lsmul (f := heatKernel 1) (g := heatKernel 1) (μ := volume),
      heatKernel_convolution_heatKernel one_pos one_pos]
    norm_num
  refine ⟨fun y ↦ (heatKernel_pos one_pos _).le, ?_, ?_⟩
  · intro h
    have hle : u x₀ ≤ u 0 := (isRadiallyDecreasing_def u).mp h (by simp [norm_nonneg])
    have hlt : u 0 < u x₀ := by
      dsimp only [u]
      rw [sub_self, zero_sub, heatKernel_neg, heatKernel_apply, heatKernel_apply, hx0_norm]
      have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
      rw [hdim]
      refine mul_lt_mul_of_pos_left (exp_lt_exp.2 (by norm_num)) (by positivity)
    linarith
  · rw [hconv 0, hconv x₀, sub_self, zero_sub, heatKernel_neg, heatKernel_apply, heatKernel_apply,
      hx0_norm]
    have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hdim]
    refine mul_lt_mul_of_pos_left (exp_lt_exp.2 (by norm_num)) (by positivity)

end Witnesses

end MeasureTheory
