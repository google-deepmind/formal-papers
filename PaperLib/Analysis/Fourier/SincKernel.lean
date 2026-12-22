/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Fourier.Convolution

/-!
# Fejér–Sinc Kernel, Tent Function, and Cubic-Decay Window

This module develops the canonical $1$-dimensional Fejér–sinc Fourier pair and its smoothed
trapezoidal Davenport–Heilbronn window function for analytic number theory and circle-method
estimates:

1. **Tent function and Fejér–sinc kernel**:
   `Fourier.tentFun x = max 0 (1 - |x|)` and `Fourier.sincSqKernel ξ = Real.sinc (Real.pi * ξ) ^ 2`,
   with basic algebraic, continuity, compact-support, and integrability APIs, the sharp lower
   bound `1 ≤ (Real.pi ^ 2 / 4) * sincSqKernel ξ` on `[-1/2, 1/2]`, and the exact Fourier
   transform pair
   $$\int_{\mathbb{R}} e(-x\xi)\,\mathrm{tentFun}(x)\,\mathrm{d}x = \mathrm{sincSqKernel}(\xi),
   \qquad
   \int_{\mathbb{R}} e(x\xi)\,\mathrm{sincSqKernel}(\delta \xi)\,\mathrm{d}\xi
     = \delta^{-1}\,\mathrm{tentFun}(x/\delta)$$
   for $\delta > 0$, where $e(\alpha) = \exp(2\pi i \alpha)$ is `CircleMethod.stdExp`.
2. **Trapezoid cubic-decay Davenport–Heilbronn window**:
   For half-width $a > 0$ and smoothing width $\eta > 0$,
   `Fourier.trapWindow a η = (η⁻¹ tentFun(· / η)) * 1_{[-a, a]}` and its Fourier transform
   `Fourier.trapFourier a η ξ = 2 a · Real.sinc (2 π a ξ) · sincSqKernel (η ξ)`, satisfying
   $[0, 1]$-range bounds, exact plateau $1$ on $[-(a-\eta), a-\eta]$, vanishing on
   $|x| \ge a + \eta$, indicator sandwich bounds for $\mathbf{1}_{(-\tau, \tau)}$, continuity,
   $L^1$ integrability, exact Fourier inversion, and cubic decay
   $|\mathrm{trapFourier}(a, \eta, \xi)| \le (\pi^3 \eta^2 |\xi|^3)^{-1}$.

## Main declarations

* `Fourier.tentFun`, `Fourier.tentFun_def`, `Fourier.tentFun_zero`, `Fourier.tentFun_neg`,
  `Fourier.tentFun_nonneg`, `Fourier.tentFun_le_one`, `Fourier.tentFun_eq_zero_of_one_le_abs`,
  `Fourier.tentFun_le_indicator_Ioo`, `Fourier.continuous_tentFun`,
  `Fourier.hasCompactSupport_tentFun`, `Fourier.integrable_tentFun`,
  `Fourier.tentFun_eq_convolution_indicator`: unit tent function and its basic properties.
* `Fourier.sincSqKernel`, `Fourier.sincSqKernel_def`, `Fourier.sincSqKernel_zero`,
  `Fourier.sincSqKernel_neg`, `Fourier.sincSqKernel_nonneg`, `Fourier.sincSqKernel_le_one`,
  `Fourier.sincSqKernel_le_inv_sq`, `Fourier.sincSqKernel_le_min`,
  `Fourier.continuous_sincSqKernel`, `Fourier.integrable_sincSqKernel`,
  `Fourier.one_le_pi_sq_div_four_mul_sincSqKernel`: Fejér–sinc kernel and central lower bound.
* `Fourier.fourier_tentFun`, `Fourier.integral_stdExp_neg_mul_tentFun`, `Fourier.integral_tentFun`,
  `Fourier.fourierInv_sincSqKernel`, `Fourier.integral_stdExp_mul_sincSqKernel`,
  `Fourier.integral_sincSqKernel`, `Fourier.integral_stdExp_mul_sincSqKernel_mul`,
  `Fourier.integral_sincSqKernel_mul`: exact Fourier transform pair and scaled inversion.
* `Fourier.trapWindow`, `Fourier.trapWindow_def`, `Fourier.trapWindow_eq_convolution`,
  `Fourier.trapWindow_neg_right`, `Fourier.trapWindow_nonneg`, `Fourier.trapWindow_le_one`,
  `Fourier.trapWindow_eq_one_of_abs_le`, `Fourier.trapWindow_eq_zero_of_add_le_abs`,
  `Fourier.trapWindow_eq_zero_of_nonpos`, `Fourier.trapWindow_sub_le_indicator_Ioo`,
  `Fourier.indicator_Ioo_le_trapWindow_add`, `Fourier.continuous_trapWindow`,
  `Fourier.hasCompactSupport_trapWindow`, `Fourier.integrable_trapWindow`:
  trapezoidal smoothing window.
* `Fourier.trapFourier`, `Fourier.trapFourier_def`, `Fourier.trapFourier_zero_right`,
  `Fourier.trapFourier_neg_right`, `Fourier.continuous_trapFourier`,
  `Fourier.integrable_trapFourier`, `Fourier.fourier_trapWindow`,
  `Fourier.fourierInv_trapFourier`, `Fourier.integral_stdExp_mul_trapFourier`,
  `Fourier.abs_trapFourier_le_two_mul`, `Fourier.abs_trapFourier_le_cubic`:
  Fourier transform, inversion, and cubic decay estimate.
* `Fourier.sincSqKernel_half`, `Fourier.sincSqKernel_one`, `Fourier.tentFun_two`,
  `Fourier.trapWindow_witness_plateau`, `Fourier.trapWindow_witness_zero`,
  `Fourier.trapFourier_witness_half`: concrete sharpness and non-vacuity witnesses.

## References

* Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*,
  arXiv:2608.18356 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Convolution FourierTransform Topology

namespace Fourier

/-! ### 1. Tent Function and Fejér–Sinc Kernel -/

section TentAndSincSq

/-- The unit tent function `max 0 (1 - |x|)` on `ℝ`. -/
def tentFun (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- Definitional unfolding of `Fourier.tentFun`. -/
theorem tentFun_def (x : ℝ) : tentFun x = max 0 (1 - |x|) := rfl

/-- Evaluation `tentFun 0 = 1`. -/
@[simp, grind =]
theorem tentFun_zero : tentFun 0 = 1 := by simp [tentFun]

/-- Evenness `tentFun (-x) = tentFun x`. -/
@[simp, grind =]
theorem tentFun_neg (x : ℝ) : tentFun (-x) = tentFun x := by simp [tentFun]

/-- `tentFun |x| = tentFun x`. -/
@[simp, grind =]
theorem tentFun_abs (x : ℝ) : tentFun |x| = tentFun x := by simp [tentFun]

/-- Nonnegativity `0 ≤ tentFun x`. -/
theorem tentFun_nonneg (x : ℝ) : 0 ≤ tentFun x := le_max_left 0 _

/-- Upper bound `tentFun x ≤ 1`. -/
theorem tentFun_le_one (x : ℝ) : tentFun x ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg x))

/-- On `[-1, 1]`, `tentFun x = 1 - |x|`. -/
theorem tentFun_eq_one_sub_abs {x : ℝ} (hx : |x| ≤ 1) : tentFun x = 1 - |x| :=
  max_eq_right (sub_nonneg.mpr hx)

/-- Vanishing `tentFun x = 0` outside `(-1, 1)`. -/
theorem tentFun_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tentFun x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

/-- Boundary evaluation `tentFun 1 = 0`. -/
@[simp, grind =]
theorem tentFun_one : tentFun 1 = 0 := tentFun_eq_zero_of_one_le_abs (by norm_num)

/-- Boundary evaluation `tentFun (-1) = 0`. -/
theorem tentFun_neg_one : tentFun (-1) = 0 := by simp

/-- Characterization of the zero locus of `Fourier.tentFun`: `tentFun x = 0 ↔ 1 ≤ |x|`. -/
theorem tentFun_eq_zero_iff {x : ℝ} : tentFun x = 0 ↔ 1 ≤ |x| := by
  rw [tentFun_def, max_eq_left_iff, sub_nonpos]

/-- Strict positivity characterization `0 < tentFun x ↔ |x| < 1`. -/
theorem tentFun_pos_iff {x : ℝ} : 0 < tentFun x ↔ |x| < 1 := by
  rw [tentFun_def, lt_max_iff]
  simp [sub_pos]

/-- Pointwise bound `tentFun x ≤ 1_{(-1, 1)}(x)`. -/
theorem tentFun_le_indicator_Ioo (x : ℝ) :
    tentFun x ≤ Set.indicator (Set.Ioo (-1) 1) (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    exact tentFun_le_one x
  · rw [Set.indicator_of_notMem hx]
    have habs : 1 ≤ |x| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hx1 | hx1
      · exact (le_abs_self (-x)).trans' (by linarith) |>.trans_eq (abs_neg x)
      · exact hx1.trans (le_abs_self x)
    exact (tentFun_eq_zero_of_one_le_abs habs).le

/-- Continuity of `Fourier.tentFun`. -/
@[fun_prop]
theorem continuous_tentFun : Continuous tentFun := by
  rw [show tentFun = fun x : ℝ ↦ max 0 (1 - |x|) from funext tentFun_def]
  fun_prop

/-- Closed support inclusion `tsupport tentFun ⊆ [-1, 1]`. -/
theorem tsupport_tentFun_subset : tsupport tentFun ⊆ Set.Icc (-1) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hx
  have hlt : |x| < 1 := by
    by_contra hge
    exact hx (tentFun_eq_zero_of_one_le_abs (not_lt.mp hge))
  exact abs_le.mp hlt.le

/-- `Fourier.tentFun` has compact support. -/
theorem hasCompactSupport_tentFun : HasCompactSupport tentFun :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans tsupport_tentFun_subset)

/-- `Fourier.tentFun` is integrable on `ℝ`. -/
theorem integrable_tentFun : Integrable tentFun :=
  continuous_tentFun.integrable_of_hasCompactSupport hasCompactSupport_tentFun

private lemma indicator_neg_half_half_conv (x : ℝ) :
    ∫ y : ℝ, (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) y *
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) (x - y) = tentFun x := by
  have hset : (fun y : ℝ ↦
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) y *
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) (x - y)) =
      (Set.Icc (max (-1 / 2 : ℝ) (x - 1 / 2)) (min (1 / 2 : ℝ) (x + 1 / 2))).indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) <;>
      by_cases hxy : x - y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have hmem : y ∈ Set.Icc (max (-1 / 2 : ℝ) (x - 1 / 2)) (min (1 / 2 : ℝ) (x + 1 / 2)) :=
        ⟨max_le hy.1 (by linarith [hxy.2]), le_min hy.2 (by linarith [hxy.1])⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, Set.indicator_of_mem hmem, mul_one]
    · have hnot : y ∉ Set.Icc (max (-1 / 2 : ℝ) (x - 1 / 2)) (min (1 / 2 : ℝ) (x + 1 / 2)) :=
        fun h ↦ hxy ⟨by linarith [le_min_iff.mp h.2], by linarith [max_le_iff.mp h.1]⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hxy, Set.indicator_of_notMem hnot,
        mul_zero]
    · have hnot : y ∉ Set.Icc (max (-1 / 2 : ℝ) (x - 1 / 2)) (min (1 / 2 : ℝ) (x + 1 / 2)) :=
        fun h ↦ hy ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot, zero_mul]
    · have hnot : y ∉ Set.Icc (max (-1 / 2 : ℝ) (x - 1 / 2)) (min (1 / 2 : ℝ) (x + 1 / 2)) :=
        fun h ↦ hy ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot, zero_mul]
  rw [hset, integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal', max_comm, tentFun_def]
  congr 1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- The unit tent function is the autoconvolution of the indicator of `[-1/2, 1/2]`. -/
theorem tentFun_eq_convolution_indicator (x : ℝ) :
    tentFun x =
      ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))) x :=
  (indicator_neg_half_half_conv x).symm

/-- The normalized Fejér–sinc squared kernel `Real.sinc (Real.pi * ξ) ^ 2` on `ℝ`. -/
def sincSqKernel (ξ : ℝ) : ℝ := Real.sinc (Real.pi * ξ) ^ 2

/-- Definitional unfolding of `Fourier.sincSqKernel`. -/
theorem sincSqKernel_def (ξ : ℝ) : sincSqKernel ξ = Real.sinc (Real.pi * ξ) ^ 2 := rfl

/-- Evaluation `sincSqKernel 0 = 1`. -/
@[simp, grind =]
theorem sincSqKernel_zero : sincSqKernel 0 = 1 := by simp [sincSqKernel]

/-- Evenness `sincSqKernel (-ξ) = sincSqKernel ξ`. -/
@[simp, grind =]
theorem sincSqKernel_neg (ξ : ℝ) : sincSqKernel (-ξ) = sincSqKernel ξ := by simp [sincSqKernel]

/-- `sincSqKernel |ξ| = sincSqKernel ξ`. -/
@[simp, grind =]
theorem sincSqKernel_abs (ξ : ℝ) : sincSqKernel |ξ| = sincSqKernel ξ := by
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
  · rw [abs_of_nonpos hξ, sincSqKernel_neg]

/-- Nonnegativity `0 ≤ sincSqKernel ξ`. -/
theorem sincSqKernel_nonneg (ξ : ℝ) : 0 ≤ sincSqKernel ξ := by
  rw [sincSqKernel_def]
  exact sq_nonneg _

/-- Upper bound `sincSqKernel ξ ≤ 1`. -/
theorem sincSqKernel_le_one (ξ : ℝ) : sincSqKernel ξ ≤ 1 := by
  rw [sincSqKernel_def, sq_le_one_iff_abs_le_one]
  exact Real.abs_sinc_le_one (Real.pi * ξ)

/-- Quadratic decay bound `sincSqKernel ξ ≤ ((Real.pi * ξ) ^ 2)⁻¹` for `ξ ≠ 0`. -/
theorem sincSqKernel_le_inv_sq {ξ : ℝ} (hξ : ξ ≠ 0) :
    sincSqKernel ξ ≤ ((Real.pi * ξ) ^ 2)⁻¹ := by
  have hpi : Real.pi * ξ ≠ 0 := mul_ne_zero Real.pi_ne_zero hξ
  rw [sincSqKernel_def, Real.sinc_of_ne_zero hpi, div_pow, ← one_div]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)

/-- Combined bound `sincSqKernel ξ ≤ min 1 ((Real.pi * ξ) ^ 2)⁻¹` for `ξ ≠ 0`. -/
theorem sincSqKernel_le_min {ξ : ℝ} (hξ : ξ ≠ 0) :
    sincSqKernel ξ ≤ min 1 ((Real.pi * ξ) ^ 2)⁻¹ :=
  le_min (sincSqKernel_le_one ξ) (sincSqKernel_le_inv_sq hξ)

/-- Continuity of `Fourier.sincSqKernel`. -/
@[fun_prop]
theorem continuous_sincSqKernel : Continuous sincSqKernel := by
  rw [show sincSqKernel = fun ξ : ℝ ↦ Real.sinc (Real.pi * ξ) ^ 2 from funext sincSqKernel_def]
  fun_prop

/-- Integrability of `Fourier.sincSqKernel` on `ℝ`. -/
theorem integrable_sincSqKernel : Integrable sincSqKernel := by
  have hbase : Integrable (fun ξ : ℝ ↦ 2 * (1 + (Real.pi * ξ) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' Real.pi_ne_zero).const_mul 2
  refine hbase.mono' continuous_sincSqKernel.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sincSqKernel_nonneg ξ)]
  by_cases hle : (Real.pi * ξ) ^ 2 ≤ 1
  · have h1 : 1 ≤ 2 * (1 + (Real.pi * ξ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      linarith
    exact (sincSqKernel_le_one ξ).trans h1
  · push Not at hle
    have hξ : ξ ≠ 0 := by
      rintro rfl
      norm_num at hle
    have hinv : ((Real.pi * ξ) ^ 2)⁻¹ ≤ 2 * (1 + (Real.pi * ξ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact (sincSqKernel_le_inv_sq hξ).trans hinv

/-- Integrability of `ξ ↦ sincSqKernel (δ * ξ)` on `ℝ` for `δ ≠ 0`. -/
theorem integrable_sincSqKernel_mul {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable (fun ξ : ℝ ↦ sincSqKernel (δ * ξ)) :=
  integrable_sincSqKernel.comp_mul_left' hδ

/-- Sharp central lower bound: for `|ξ| ≤ 1 / 2`, `1 ≤ (Real.pi ^ 2 / 4) * sincSqKernel ξ`. -/
theorem one_le_pi_sq_div_four_mul_sincSqKernel {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    1 ≤ (Real.pi ^ 2 / 4) * sincSqKernel ξ := by
  have hpi_abs : |Real.pi * ξ| ≤ |Real.pi / 2| := by
    calc
      |Real.pi * ξ| = Real.pi * |ξ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hξ Real.pi_pos.le
      _ = |Real.pi / 2| := by
        rw [abs_of_pos (by positivity : 0 < Real.pi / 2), mul_one_div]
  have hpi_half : |Real.pi / 2| ≤ Real.pi := by
    rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
    linarith [Real.pi_pos]
  have hsinc_le : 2 / Real.pi ≤ Real.sinc (Real.pi * ξ) := by
    rw [← Real.sinc_pi_div_two]
    exact Real.sinc_le_sinc_of_abs_le hpi_abs hpi_half
  have hsq : (2 / Real.pi) ^ 2 ≤ sincSqKernel ξ := by
    rw [sincSqKernel_def]
    exact pow_le_pow_left₀ (by positivity) hsinc_le 2
  calc
    1 = (Real.pi ^ 2 / 4) * (2 / Real.pi) ^ 2 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    _ ≤ (Real.pi ^ 2 / 4) * sincSqKernel ξ := mul_le_mul_of_nonneg_left hsq (by positivity)

end TentAndSincSq

/-! ### 2. Exact Fourier Transform Pair and Scaled Inversion -/

section FourierPair

private lemma stdExp_eq_fourierChar (α : ℝ) :
    CircleMethod.stdExp α = (Real.fourierChar α : ℂ) := by
  rw [CircleMethod.stdExp_def, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private lemma fourier_eq_integral_stdExp (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, CircleMethod.stdExp (-x * ξ) * f x := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, mul_comm ξ x, neg_mul,
    stdExp_eq_fourierChar, smul_eq_mul]

private lemma fourierInv_eq_integral_stdExp (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, CircleMethod.stdExp (x * ξ) * g ξ := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, stdExp_eq_fourierChar, smul_eq_mul]

private lemma integrable_indicator_Icc_complex (r : ℝ) :
    Integrable ((Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ))) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

private lemma integral_Icc_stdExp_neg_mul {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) :
    ∫ x : ℝ, CircleMethod.stdExp (-x * ξ) *
      (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) x =
      ((2 * r * Real.sinc (2 * Real.pi * r * ξ) : ℝ) : ℂ) := by
  have hintegrand :
      (fun x : ℝ ↦
        CircleMethod.stdExp (-x * ξ) * (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) x) =
      (Set.Icc (-r) r).indicator (fun x : ℝ ↦ CircleMethod.stdExp (-x * ξ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-r) r <;> simp [hx]
  rw [hintegrand, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · by_cases hξ : ξ = 0
    · subst hξ
      simp
      ring
    · set c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
      have hc : c ≠ 0 := by
        simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hξ]
      let F : ℝ → ℂ := fun x ↦ CircleMethod.stdExp (-x * ξ) / c
      have hderiv : ∀ x ∈ Set.uIcc (-r) r,
          HasDerivAt F (CircleMethod.stdExp (-x * ξ)) x := fun x _ ↦ by
        have hcexp : HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (-t * ξ))
            (c * CircleMethod.stdExp (-x * ξ)) x := by
          have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
          have hexp := hlin.cexp
          refine hexp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
          · rw [CircleMethod.stdExp_def]
            congr 1
            dsimp only [c]
            push_cast
            ring
          · rw [mul_comm _ c, CircleMethod.stdExp_def]
            congr 2
            dsimp only [c]
            push_cast
            ring
        simpa [F, mul_div_cancel_left₀ _ hc] using hcexp.div_const c
      have hcont : Continuous (fun t : ℝ ↦ CircleMethod.stdExp (-t * ξ)) :=
        CircleMethod.continuous_stdExp.comp (continuous_neg.mul continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-r) r)]
      dsimp only [F]
      rw [← sub_div, CircleMethod.stdExp_def, CircleMethod.stdExp_def]
      set z : ℂ := ((2 * Real.pi * r * ξ : ℝ) : ℂ)
      have harg1 : (2 * (Real.pi : ℂ) * Complex.I * ((-r * ξ : ℝ) : ℂ)) = (-z) * Complex.I := by
        dsimp only [z]
        push_cast
        ring
      have harg2 : (2 * (Real.pi : ℂ) * Complex.I * ((-(-r) * ξ : ℝ) : ℂ)) = z * Complex.I := by
        dsimp only [z]
        push_cast
        ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        show (Complex.cos z + -Complex.sin z * Complex.I) -
          (Complex.cos z + Complex.sin z * Complex.I) =
          -2 * Complex.I * Complex.sin z by ring]
      have hne : 2 * Real.pi * r * ξ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr_pos.ne') hξ
      rw [Real.sinc_of_ne_zero hne]
      dsimp only [z, c]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_ofNat]
      field_simp [Real.pi_ne_zero, hr_pos.ne', hξ, Complex.I_ne_zero]

/-- The Mathlib Fourier transform of the tent function `tentFun` is `sincSqKernel`. -/
theorem fourier_tentFun (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (tentFun x : ℂ)) ξ = (sincSqKernel ξ : ℂ) := by
  let b : ℝ → ℂ := (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ (1 : ℂ))
  have hb_int : Integrable b := integrable_indicator_Icc_complex (1 / 2)
  have hconv : (fun x : ℝ ↦ (tentFun x : ℂ)) = b ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply', b]
    rw [← indicator_neg_half_half_conv x, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
    by_cases hy : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) <;>
      by_cases hxy : x - y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, mul_one, Complex.ofReal_one]
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_notMem hxy, mul_zero,
        Complex.ofReal_zero]
    · simp only [Set.indicator_of_notMem hy, zero_mul, Complex.ofReal_zero]
    · simp only [Set.indicator_of_notMem hy, zero_mul, Complex.ofReal_zero]
  rw [hconv, Real.fourier_mul_convolution_eq hb_int hb_int ξ]
  have hFb : 𝓕 b ξ = (Real.sinc (Real.pi * ξ) : ℂ) := by
    rw [fourier_eq_integral_stdExp]
    have h0 := integral_Icc_stdExp_neg_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) ξ
    rw [show 2 * (1 / 2 : ℝ) = 1 by ring, one_mul,
      show 2 * Real.pi * (1 / 2 : ℝ) * ξ = Real.pi * ξ by ring] at h0
    exact h0
  rw [hFb, sincSqKernel_def]
  push_cast
  ring

/-- Exact Fourier transform of `tentFun` against `CircleMethod.stdExp`:
`∫ x, stdExp (-x * ξ) * tentFun x = sincSqKernel ξ`. -/
theorem integral_stdExp_neg_mul_tentFun (ξ : ℝ) :
    ∫ x : ℝ, CircleMethod.stdExp (-x * ξ) * (tentFun x : ℂ) = (sincSqKernel ξ : ℂ) := by
  rw [← fourier_eq_integral_stdExp, fourier_tentFun]

/-- Total mass `∫ x, tentFun x = 1`. -/
theorem integral_tentFun : ∫ x : ℝ, tentFun x = 1 := by
  have h0 := integral_stdExp_neg_mul_tentFun 0
  simp only [mul_zero, CircleMethod.stdExp_zero, one_mul, sincSqKernel_zero,
    Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- The Mathlib inverse Fourier transform of `sincSqKernel` is `tentFun`. -/
theorem fourierInv_sincSqKernel (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (sincSqKernel ξ : ℂ)) x = (tentFun x : ℂ) := by
  have hf_cont : Continuous (fun y : ℝ ↦ (tentFun y : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_tentFun
  have hf_int : Integrable (fun y : ℝ ↦ (tentFun y : ℂ)) := integrable_tentFun.ofReal
  have hF_eq : 𝓕 (fun y : ℝ ↦ (tentFun y : ℂ)) = fun ξ : ℝ ↦ (sincSqKernel ξ : ℂ) :=
    funext fourier_tentFun
  have hF_int : Integrable (𝓕 (fun y : ℝ ↦ (tentFun y : ℂ))) := by
    rw [hF_eq]
    exact integrable_sincSqKernel.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) x
  rwa [hF_eq] at hinv

/-- Exact inverse Fourier transform of `sincSqKernel` against `CircleMethod.stdExp`:
`∫ ξ, stdExp (x * ξ) * sincSqKernel ξ = tentFun x`. -/
theorem integral_stdExp_mul_sincSqKernel (x : ℝ) :
    ∫ ξ : ℝ, CircleMethod.stdExp (x * ξ) * (sincSqKernel ξ : ℂ) = (tentFun x : ℂ) := by
  rw [← fourierInv_eq_integral_stdExp, fourierInv_sincSqKernel]

/-- Total mass `∫ ξ, sincSqKernel ξ = 1`. -/
theorem integral_sincSqKernel : ∫ ξ : ℝ, sincSqKernel ξ = 1 := by
  have h0 := integral_stdExp_mul_sincSqKernel 0
  simp only [zero_mul, CircleMethod.stdExp_zero, one_mul, tentFun_zero,
    Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- Scaled Fourier inversion of `sincSqKernel (δ * ·)` for `δ > 0`:
`∫ ξ, stdExp (x * ξ) * sincSqKernel (δ * ξ) = δ⁻¹ * tentFun (x / δ)`. -/
theorem integral_stdExp_mul_sincSqKernel_mul {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ ξ : ℝ, CircleMethod.stdExp (x * ξ) * (sincSqKernel (δ * ξ) : ℂ) =
      (δ⁻¹ * tentFun (x / δ) : ℂ) := by
  have hsub : (fun ξ : ℝ ↦ CircleMethod.stdExp (x * ξ) * (sincSqKernel (δ * ξ) : ℂ)) =
      fun ξ : ℝ ↦ (fun u : ℝ ↦ CircleMethod.stdExp ((x / δ) * u) * (sincSqKernel u : ℂ))
        (δ * ξ) := by
    ext ξ
    congr 2
    field_simp [hδ.ne']
  rw [hsub, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ CircleMethod.stdExp ((x / δ) * u) * (sincSqKernel u : ℂ)) δ,
    abs_of_pos (inv_pos.mpr hδ), Complex.real_smul, integral_stdExp_mul_sincSqKernel]

/-- Scaled mass `∫ ξ, sincSqKernel (δ * ξ) = δ⁻¹` for `δ > 0`. -/
theorem integral_sincSqKernel_mul {δ : ℝ} (hδ : 0 < δ) :
    ∫ ξ : ℝ, sincSqKernel (δ * ξ) = δ⁻¹ := by
  rw [Measure.integral_comp_mul_left sincSqKernel δ, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul,
    integral_sincSqKernel, mul_one]

end FourierPair

/-! ### 3. Trapezoid Cubic-Decay Davenport–Heilbronn Window -/

section TrapWindow

/-- The trapezoid Davenport–Heilbronn smoothing window, defined by convolving `1_{[-a, a]}` with
the `L¹`-normalized tent kernel `y ↦ η⁻¹ * tentFun (y / η)`. -/
def trapWindow (a η x : ℝ) : ℝ :=
  ∫ y : ℝ, (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η))

/-- Definitional unfolding of `Fourier.trapWindow`. -/
theorem trapWindow_def (a η x : ℝ) :
    trapWindow a η x =
      ∫ y : ℝ, (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η)) :=
  rfl

/-- `Fourier.trapWindow a η` expressed as a Mathlib convolution
`(y ↦ η⁻¹ * tentFun (y / η)) ⋆ 1_{[-a, a]}`. -/
theorem trapWindow_eq_convolution (a η x : ℝ) :
    trapWindow a η x =
      ((fun y : ℝ ↦ η⁻¹ * tentFun (y / η)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ))) x := by
  rw [trapWindow_def, convolution_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.mul_apply', mul_comm]

private lemma integrable_dilate_tentFun (η : ℝ) :
    Integrable (fun y : ℝ ↦ η⁻¹ * tentFun (y / η)) := by
  by_cases hη : η = 0
  · subst hη
    simp
  · rw [show (fun y : ℝ ↦ η⁻¹ * tentFun (y / η)) = fun y : ℝ ↦ η⁻¹ * tentFun (η⁻¹ * y) by
      ext y; rw [div_eq_inv_mul]]
    exact (integrable_tentFun.comp_mul_left' (inv_ne_zero hη)).const_mul η⁻¹

private lemma integral_dilate_tentFun {η : ℝ} (hη : 0 < η) :
    ∫ y : ℝ, η⁻¹ * tentFun (y / η) = 1 := by
  have hdiv : (fun y : ℝ ↦ tentFun (y / η)) = fun y : ℝ ↦ tentFun (η⁻¹ * y) := by
    ext y
    rw [div_eq_inv_mul]
  rw [integral_const_mul, hdiv, Measure.integral_comp_mul_left tentFun η⁻¹,
    inv_inv, abs_of_pos hη, smul_eq_mul, integral_tentFun, mul_one,
    inv_mul_cancel₀ hη.ne']

private lemma integrable_trapWindow_integrand (a η x : ℝ) :
    Integrable (fun y : ℝ ↦
      (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η))) := by
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) *
        (η⁻¹ * tentFun (y / η))) volume :=
    ((measurable_const.indicator measurableSet_Icc).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (continuous_const.mul (continuous_tentFun.comp
        (continuous_id.div_const η))).aestronglyMeasurable
  refine (integrable_dilate_tentFun η).abs.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hxy : x - y ∈ Set.Icc (-a) a
  · simp [hxy]
  · simp only [Set.indicator_of_notMem hxy, abs_zero, zero_mul]
    positivity

/-- Evenness `trapWindow a η (-x) = trapWindow a η x`. -/
@[simp, grind =]
theorem trapWindow_neg_right (a η x : ℝ) : trapWindow a η (-x) = trapWindow a η x := by
  rw [trapWindow_def, trapWindow_def, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hmem : -(x - y) ∈ Set.Icc (-a) a ↔ x - y ∈ Set.Icc (-a) a := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [show -x - -y = -(x - y) by ring, show (-y) / η = -(y / η) by ring, tentFun_neg]
  by_cases h : x - y ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, zero_mul]

/-- Nonnegativity `0 ≤ trapWindow a η x` for `0 ≤ η`. -/
theorem trapWindow_nonneg (a : ℝ) {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : 0 ≤ trapWindow a η x := by
  rw [trapWindow_def]
  exact integral_nonneg fun y ↦ mul_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (mul_nonneg (inv_nonneg.mpr hη) (tentFun_nonneg _))

/-- Upper bound `trapWindow a η x ≤ 1` for `0 < η`. -/
theorem trapWindow_le_one (a : ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) : trapWindow a η x ≤ 1 := by
  rw [trapWindow_def]
  calc
    ∫ y : ℝ, (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η))
      ≤ ∫ y : ℝ, η⁻¹ * tentFun (y / η) := by
        refine integral_mono (integrable_trapWindow_integrand a η x)
          (integrable_dilate_tentFun η) fun y ↦ ?_
        have hk : 0 ≤ η⁻¹ * tentFun (y / η) :=
          mul_nonneg (inv_nonneg.mpr hη.le) (tentFun_nonneg _)
        by_cases hxy : x - y ∈ Set.Icc (-a) a
        · simp [hxy]
        · simpa [hxy] using hk
    _ = 1 := integral_dilate_tentFun hη

/-- Interior plateau value: if `0 < η` and `|x| ≤ a - η`, then `trapWindow a η x = 1`. -/
theorem trapWindow_eq_one_of_abs_le {a η x : ℝ} (hη : 0 < η) (hx : |x| ≤ a - η) :
    trapWindow a η x = 1 := by
  rw [trapWindow_def]
  have hpt : (fun y : ℝ ↦
      (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η))) =
      fun y : ℝ ↦ η⁻¹ * tentFun (y / η) := by
    ext y
    by_cases hy : |y| < η
    · have hmem : x - y ∈ Set.Icc (-a) a := by
        refine abs_le.mp ?_
        calc
          |x - y| ≤ |x| + |y| := abs_sub x y
          _ ≤ (a - η) + η := add_le_add hx hy.le
          _ = a := by ring
      simp [hmem]
    · push Not at hy
      have h1 : 1 ≤ |y / η| := by
        rw [abs_div, abs_of_pos hη, one_le_div hη]
        exact hy
      simp [tentFun_eq_zero_of_one_le_abs h1]
  rw [hpt, integral_dilate_tentFun hη]

/-- Exterior vanishing: if `0 < η` and `a + η ≤ |x|`, then `trapWindow a η x = 0`. -/
theorem trapWindow_eq_zero_of_add_le_abs {a η x : ℝ} (hη : 0 < η) (hx : a + η ≤ |x|) :
    trapWindow a η x = 0 := by
  rw [trapWindow_def]
  have hpt : ∀ y : ℝ,
      (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) (x - y) * (η⁻¹ * tentFun (y / η)) = 0 := by
    intro y
    by_cases hy : |y| < η
    · have hnot : x - y ∉ Set.Icc (-a) a := by
        intro hmem
        have hle : |x - y| ≤ a := abs_le.mpr hmem
        have htri := abs_sub_abs_le_abs_sub x y
        linarith
      simp [hnot]
    · push Not at hy
      have h1 : 1 ≤ |y / η| := by
        rw [abs_div, abs_of_pos hη, one_le_div hη]
        exact hy
      simp [tentFun_eq_zero_of_one_le_abs h1]
  simp_rw [hpt]
  simp

/-- Vanishing of `trapWindow a η x` whenever `a ≤ 0`. -/
theorem trapWindow_eq_zero_of_nonpos {a : ℝ} (ha : a ≤ 0) (η x : ℝ) : trapWindow a η x = 0 := by
  rw [trapWindow_def]
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hae] with y hy
  have hnot : x - y ∉ Set.Icc (-a) a := by
    intro hmem
    have hxy : x - y = 0 := by
      have h1 : -a ≤ x - y := hmem.1
      have h2 : x - y ≤ a := hmem.2
      linarith
    exact hy (sub_eq_zero.mp hxy).symm
  simp [hnot]

/-- Lower sandwich inequality `trapWindow (τ - η) η x ≤ 1_{(-τ, τ)}(x)` for `0 < η`. -/
theorem trapWindow_sub_le_indicator_Ioo {τ η : ℝ} (hη : 0 < η) (x : ℝ) :
    trapWindow (τ - η) η x ≤ Set.indicator (Set.Ioo (-τ) τ) (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Ioo (-τ) τ
  · rw [Set.indicator_of_mem hx]
    exact trapWindow_le_one (τ - η) hη x
  · rw [Set.indicator_of_notMem hx]
    rcases le_or_gt τ 0 with hτ | hτ
    · exact (trapWindow_eq_zero_of_nonpos (by linarith) η x).le
    · have habs : τ ≤ |x| := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
        rcases hx with hx1 | hx1
        · exact (le_abs_self (-x)).trans' (by linarith) |>.trans_eq (abs_neg x)
        · exact hx1.trans (le_abs_self x)
      exact (trapWindow_eq_zero_of_add_le_abs hη (by linarith)).le

/-- Upper sandwich inequality `1_{(-τ, τ)}(x) ≤ trapWindow (τ + η) η x` for `0 < η`. -/
theorem indicator_Ioo_le_trapWindow_add {τ η : ℝ} (hη : 0 < η) (x : ℝ) :
    Set.indicator (Set.Ioo (-τ) τ) (fun _ ↦ (1 : ℝ)) x ≤ trapWindow (τ + η) η x := by
  by_cases hx : x ∈ Set.Ioo (-τ) τ
  · rw [Set.indicator_of_mem hx]
    have habs : |x| ≤ (τ + η) - η := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (trapWindow_eq_one_of_abs_le hη habs).symm.le
  · rw [Set.indicator_of_notMem hx]
    exact trapWindow_nonneg (τ + η) hη.le x

/-- Continuity of `Fourier.trapWindow a η`. -/
@[fun_prop]
theorem continuous_trapWindow (a η : ℝ) : Continuous (trapWindow a η) := by
  have heq : trapWindow a η = fun x : ℝ ↦
      ∫ u : ℝ, (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) u *
        (η⁻¹ * tentFun ((x - u) / η)) := by
    ext x
    rw [trapWindow_def, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp
  rw [heq]
  let bound : ℝ → ℝ := (Set.Icc (-a) a).indicator (fun _ ↦ |η⁻¹|)
  have hbound_int : Integrable bound :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro x
    have hmeas1 : AEStronglyMeasurable ((Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (fun u : ℝ ↦ η⁻¹ * tentFun ((x - u) / η)) volume :=
      (continuous_const.mul (continuous_tentFun.comp
        ((continuous_const.sub continuous_id).div_const η))).aestronglyMeasurable
    exact hmeas1.mul hmeas2
  · intro x
    refine .of_forall fun u ↦ ?_
    by_cases hu : u ∈ Set.Icc (-a) a
    · simp only [bound, Set.indicator_of_mem hu, one_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [tentFun_nonneg ((x - u) / η)],
          tentFun_le_one ((x - u) / η)⟩)
    · simp [bound, hu]
  · refine .of_forall fun u ↦ ?_
    fun_prop

/-- Closed support inclusion `tsupport (trapWindow a η) ⊆ [-(max a 0 + η), max a 0 + η]`
for `0 < η`. -/
theorem tsupport_trapWindow_subset {a η : ℝ} (hη : 0 < η) :
    tsupport (trapWindow a η) ⊆ Set.Icc (-(max a 0 + η)) (max a 0 + η) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hx
  have hlt : |x| < max a 0 + η := by
    by_contra hge
    push Not at hge
    have hle : a + η ≤ |x| := by linarith [le_max_left a 0]
    exact hx (trapWindow_eq_zero_of_add_le_abs hη hle)
  exact abs_le.mp hlt.le

/-- Compact support of `Fourier.trapWindow a η` for `0 < η`. -/
theorem hasCompactSupport_trapWindow {a η : ℝ} (hη : 0 < η) :
    HasCompactSupport (trapWindow a η) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans (tsupport_trapWindow_subset hη))

/-- Integrability of `Fourier.trapWindow a η` on `ℝ` for `0 < η`. -/
theorem integrable_trapWindow {a η : ℝ} (hη : 0 < η) : Integrable (trapWindow a η) :=
  (continuous_trapWindow a η).integrable_of_hasCompactSupport (hasCompactSupport_trapWindow hη)

/-- The Fourier transform of `Fourier.trapWindow a η`, given explicitly by
`2 * a * Real.sinc (2 * Real.pi * a * ξ) * sincSqKernel (η * ξ)`. -/
def trapFourier (a η ξ : ℝ) : ℝ :=
  2 * a * Real.sinc (2 * Real.pi * a * ξ) * sincSqKernel (η * ξ)

/-- Definitional unfolding of `Fourier.trapFourier`. -/
theorem trapFourier_def (a η ξ : ℝ) :
    trapFourier a η ξ = 2 * a * Real.sinc (2 * Real.pi * a * ξ) * sincSqKernel (η * ξ) :=
  rfl

/-- Evaluation at zero frequency `trapFourier a η 0 = 2 * a`. -/
@[simp, grind =]
theorem trapFourier_zero_right (a η : ℝ) : trapFourier a η 0 = 2 * a := by
  simp [trapFourier]

/-- Evenness `trapFourier a η (-ξ) = trapFourier a η ξ` in frequency. -/
@[simp, grind =]
theorem trapFourier_neg_right (a η ξ : ℝ) : trapFourier a η (-ξ) = trapFourier a η ξ := by
  simp [trapFourier]

/-- Continuity of `Fourier.trapFourier a η`. -/
@[fun_prop]
theorem continuous_trapFourier (a η : ℝ) : Continuous (trapFourier a η) := by
  rw [show trapFourier a η =
      fun ξ : ℝ ↦ 2 * a * Real.sinc (2 * Real.pi * a * ξ) * sincSqKernel (η * ξ) from
    funext (trapFourier_def a η)]
  fun_prop

/-- Global `L^∞` bound `|trapFourier a η ξ| ≤ 2 * a` for `0 ≤ a`. -/
theorem abs_trapFourier_le_two_mul {a : ℝ} (ha : 0 ≤ a) (η ξ : ℝ) :
    |trapFourier a η ξ| ≤ 2 * a := by
  rw [trapFourier_def, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two ha),
    abs_of_nonneg (sincSqKernel_nonneg (η * ξ))]
  calc
    2 * a * |Real.sinc (2 * Real.pi * a * ξ)| * sincSqKernel (η * ξ)
      ≤ 2 * a * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _)
          (mul_nonneg zero_le_two ha)) (sincSqKernel_le_one _) (sincSqKernel_nonneg _)
          (by positivity)
    _ = 2 * a := by ring

/-- Cubic frequency decay `|trapFourier a η ξ| ≤ 1 / (Real.pi ^ 3 * η ^ 2 * |ξ| ^ 3)` for
`0 < η` and `ξ ≠ 0`. -/
theorem abs_trapFourier_le_cubic (a : ℝ) {η : ℝ} (hη : 0 < η) {ξ : ℝ} (hξ : ξ ≠ 0) :
    |trapFourier a η ξ| ≤ 1 / (Real.pi ^ 3 * η ^ 2 * |ξ| ^ 3) := by
  rw [trapFourier_def, abs_mul]
  have hfirst : |2 * a * Real.sinc (2 * Real.pi * a * ξ)| ≤ 1 / (Real.pi * |ξ|) := by
    by_cases ha : a = 0
    · subst ha
      simp only [mul_zero, zero_mul, Real.sinc_zero, abs_zero]
      positivity
    · have harg : 2 * Real.pi * a * ξ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha) hξ
      rw [Real.sinc_of_ne_zero harg, abs_mul, abs_div, abs_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.two_pi_pos]
      have hfac : (2 * |a|) * (|Real.sin (2 * Real.pi * a * ξ)| / (2 * Real.pi * |a| * |ξ|)) =
          |Real.sin (2 * Real.pi * a * ξ)| / (Real.pi * |ξ|) := by
        field_simp [ha, Real.pi_ne_zero, hξ]
      rw [hfac]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hsecond : |sincSqKernel (η * ξ)| ≤ 1 / (Real.pi ^ 2 * η ^ 2 * |ξ| ^ 2) := by
    rw [abs_of_nonneg (sincSqKernel_nonneg _)]
    have hηξ : η * ξ ≠ 0 := mul_ne_zero hη.ne' hξ
    refine (sincSqKernel_le_inv_sq hηξ).trans_eq ?_
    rw [← one_div, mul_pow, mul_pow, sq_abs]
    ring
  calc
    |2 * a * Real.sinc (2 * Real.pi * a * ξ)| * |sincSqKernel (η * ξ)|
      ≤ (1 / (Real.pi * |ξ|)) * (1 / (Real.pi ^ 2 * η ^ 2 * |ξ| ^ 2)) :=
        mul_le_mul hfirst hsecond (abs_nonneg _) (by positivity)
    _ = 1 / (Real.pi ^ 3 * η ^ 2 * |ξ| ^ 3) := by ring

/-- Integrability of `Fourier.trapFourier a η` on `ℝ` for `η ≠ 0`. -/
theorem integrable_trapFourier (a : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (trapFourier a η) := by
  refine ((integrable_sincSqKernel_mul hη).const_mul |2 * a|).mono'
    (continuous_trapFourier a η).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, trapFourier_def, abs_mul, abs_mul,
    abs_of_nonneg (sincSqKernel_nonneg (η * ξ))]
  calc
    |2 * a| * |Real.sinc (2 * Real.pi * a * ξ)| * sincSqKernel (η * ξ)
      ≤ |2 * a| * 1 * sincSqKernel (η * ξ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _))
          (sincSqKernel_nonneg _)
    _ = |2 * a| * sincSqKernel (η * ξ) := by ring

/-- The Mathlib Fourier transform of `Fourier.trapWindow a η` equals `Fourier.trapFourier a η`
when `0 ≤ a` and `0 < η`. -/
theorem fourier_trapWindow {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (trapWindow a η x : ℂ)) ξ = (trapFourier a η ξ : ℂ) := by
  let k : ℝ → ℂ := fun y ↦ ((η⁻¹ * tentFun (y / η) : ℝ) : ℂ)
  let b : ℝ → ℂ := (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))
  have hk_int : Integrable k := (integrable_dilate_tentFun η).ofReal
  have hb_int : Integrable b := integrable_indicator_Icc_complex a
  have hconv : (fun x : ℝ ↦ (trapWindow a η x : ℂ)) = k ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    rw [trapWindow_eq_convolution, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.mul_apply', k, b]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hxy : x - y ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy, mul_one, mul_one]
    · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hxy, mul_zero, mul_zero,
        Complex.ofReal_zero]
  have hFk : 𝓕 k ξ = (sincSqKernel (η * ξ) : ℂ) := by
    rw [fourier_eq_integral_stdExp]
    have hdiv : (fun y : ℝ ↦ CircleMethod.stdExp (-y * ξ) * k y) =
        fun y : ℝ ↦ (η⁻¹ : ℂ) *
          (fun u : ℝ ↦ CircleMethod.stdExp (-u * (η * ξ)) * (tentFun u : ℂ)) (η⁻¹ * y) := by
      ext y
      dsimp only [k]
      rw [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_inv_mul,
        show -y * ξ = -(η⁻¹ * y) * (η * ξ) by field_simp [hη.ne']]
      ring
    rw [hdiv, integral_const_mul, Measure.integral_comp_mul_left
        (fun u : ℝ ↦ CircleMethod.stdExp (-u * (η * ξ)) * (tentFun u : ℂ)) η⁻¹,
      inv_inv, abs_of_pos hη, Complex.real_smul, integral_stdExp_neg_mul_tentFun]
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hη.ne'), one_mul]
  have hFb : 𝓕 b ξ = ((2 * a * Real.sinc (2 * Real.pi * a * ξ) : ℝ) : ℂ) := by
    rw [fourier_eq_integral_stdExp]
    exact integral_Icc_stdExp_neg_mul ha ξ
  rw [hconv, Real.fourier_mul_convolution_eq hk_int hb_int ξ, hFk, hFb, trapFourier_def]
  push_cast
  ring

/-- The Mathlib inverse Fourier transform of `Fourier.trapFourier a η` equals
`Fourier.trapWindow a η` when `0 ≤ a` and `0 < η`. -/
theorem fourierInv_trapFourier {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (trapFourier a η ξ : ℂ)) x = (trapWindow a η x : ℂ) := by
  have hf_cont : Continuous (fun y : ℝ ↦ (trapWindow a η y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_trapWindow a η)
  have hf_int : Integrable (fun y : ℝ ↦ (trapWindow a η y : ℂ)) :=
    (integrable_trapWindow hη).ofReal
  have hF_eq : 𝓕 (fun y : ℝ ↦ (trapWindow a η y : ℂ)) = fun ξ : ℝ ↦ (trapFourier a η ξ : ℂ) :=
    funext (fourier_trapWindow ha hη)
  have hF_int : Integrable (𝓕 (fun y : ℝ ↦ (trapWindow a η y : ℂ))) := by
    rw [hF_eq]
    exact (integrable_trapFourier a hη.ne').ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) x
  rwa [hF_eq] at hinv

/-- Exact Fourier inversion of `Fourier.trapFourier a η` against `CircleMethod.stdExp`:
`∫ ξ, stdExp (x * ξ) * trapFourier a η ξ = trapWindow a η x` for `0 ≤ a` and `0 < η`. -/
theorem integral_stdExp_mul_trapFourier {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (x : ℝ) :
    ∫ ξ : ℝ, CircleMethod.stdExp (x * ξ) * (trapFourier a η ξ : ℂ) = (trapWindow a η x : ℂ) := by
  rw [← fourierInv_eq_integral_stdExp, fourierInv_trapFourier ha hη]

end TrapWindow

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness witness for `one_le_pi_sq_div_four_mul_sincSqKernel` at `ξ = 1 / 2`:
`sincSqKernel (1 / 2) = 4 / Real.pi ^ 2`. -/
theorem sincSqKernel_half : sincSqKernel (1 / 2) = 4 / Real.pi ^ 2 := by
  rw [sincSqKernel_def, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sinc_pi_div_two]
  ring

/-- First positive zero witness `sincSqKernel 1 = 0`. -/
theorem sincSqKernel_one : sincSqKernel 1 = 0 := by
  simp [sincSqKernel_def, Real.sinc_pi]

/-- Exterior vanishing witness `tentFun 2 = 0`. -/
theorem tentFun_two : tentFun 2 = 0 :=
  tentFun_eq_zero_of_one_le_abs (by norm_num)

/-- Plateau non-vacuity witness `trapWindow 1 (1 / 2) 0 = 1`. -/
theorem trapWindow_witness_plateau : trapWindow 1 (1 / 2) 0 = 1 :=
  trapWindow_eq_one_of_abs_le (by norm_num) (by norm_num)

/-- Exterior support witness `trapWindow 1 (1 / 2) 2 = 0`. -/
theorem trapWindow_witness_zero : trapWindow 1 (1 / 2) 2 = 0 :=
  trapWindow_eq_zero_of_add_le_abs (by norm_num) (by norm_num)

/-- Zero-crossing witness `trapFourier 1 (1 / 2) (1 / 2) = 0`. -/
theorem trapFourier_witness_half : trapFourier 1 (1 / 2) (1 / 2) = 0 := by
  rw [trapFourier_def, show 2 * Real.pi * 1 * (1 / 2) = Real.pi by ring, Real.sinc_pi]
  ring

end Witnesses

end Fourier
