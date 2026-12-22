module

public import PaperLib.Probability.StochasticWishart.SemicircleHarmonic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Majorant and Fourier Expansion for Double Semicircle Integrands

This module supplies the `L¹` logarithmic majorant on `(0, π] × (0, π]` at boundary parameters
`1 / 2 ≤ |u| ≤ 1`, product integrability of the real double semicircle logarithmic integrand for
`|q| θ √(μ₁ ν₁) √(μ₂ ν₂) ≤ 1`, and the uniformly convergent Fourier sine series expansion for
`|u| < 1`.

## Main declarations

* `ProbabilityTheory.abs_add_two_sqrt_cos_pow_le`, `ProbabilityTheory.norm_add_two_re_pow_le`:
  uniform polynomial-envelope bounds on `μ + ν + 2 √(μν) cos φ` and `μ + ν + 2 Re z`.
* `ProbabilityTheory.norm_sub_semicircle_ratio_eq`: scaling reduction of the semicircle log ratio.
* `ProbabilityTheory.log_ratio_norm_one_sub_exp_bound`: pointwise boundary logarithmic bound for
  `1 / 2 ≤ |u| ≤ 1` away from `φ₁ = φ₂` and `φ₁ + φ₂ = π`.
* `ProbabilityTheory.integrableOn_doubleSemicircleLogMajorant`,
  `ProbabilityTheory.ae_Ioo_ne_and_add_ne_pi`: `L¹` integrability of the boundary logarithmic
  majorant on `(0, π] × (0, π]` and full-measure interior domain.
* `ProbabilityTheory.doubleSemicircleLogRealIntegrand_aestronglyMeasurable`,
  `ProbabilityTheory.doubleSemicircleLogRealIntegrand_ae_bound`,
  `ProbabilityTheory.integrableOn_doubleSemicircleLogRealIntegrand`: measurability, majorant
  domination, and product integrability of the real double semicircle logarithmic integrand
  whenever `|q| θ √(μ₁ ν₁) √(μ₂ ν₂) ≤ 1`.
* `ProbabilityTheory.hasSum_log_ratio_of_norm_lt_one`: Fourier sine series of the logarithmic ratio
  for `|u| < 1`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Real
open scoped Interval

namespace ProbabilityTheory

/-- Uniform bound on `|μ + ν + 2 √(μν) cos φ| ^ k` for `μ, ν ≥ 0`. -/
theorem abs_add_two_sqrt_cos_pow_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (k : ℕ) (φ : ℝ) :
    |μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos φ| ^ k ≤
      (μ + ν + 2 * Real.sqrt (μ * ν)) ^ k := by
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  calc
    |μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos φ|
        ≤ |μ + ν| + |2 * Real.sqrt (μ * ν) * Real.cos φ| := abs_add_le _ _
    _ = μ + ν + 2 * Real.sqrt (μ * ν) * |Real.cos φ| := by
      rw [abs_of_nonneg (add_nonneg hμ hν), abs_mul,
        abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
    _ ≤ μ + ν + 2 * Real.sqrt (μ * ν) := by
      nlinarith [Real.abs_cos_le_one φ, Real.sqrt_nonneg (μ * ν)]

/-- Norm bound `‖(μ + ν + 2 z.re : ℂ) ^ k‖ ≤ (μ + ν + 2 r) ^ k` when `‖z‖ = r` and `μ, ν ≥ 0`. -/
theorem norm_add_two_re_pow_le {μ ν r : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖((μ + ν + 2 * z.re : ℝ) : ℂ) ^ k‖ ≤ (μ + ν + 2 * r) ^ k := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  calc
    |μ + ν + 2 * z.re| ≤ |μ + ν| + |2 * z.re| := abs_add_le _ _
    _ ≤ μ + ν + 2 * ‖z‖ := by
      rw [abs_of_nonneg (add_nonneg hμ hν), abs_mul, abs_of_pos two_pos]
      gcongr; exact Complex.abs_re_le_norm z
    _ = μ + ν + 2 * r := by rw [hz]

/-- Reduction of `‖θ⁻¹ - q ζ₁ ζ₂‖ / ‖θ⁻¹ - q ζ₁ conj ζ₂‖` to normalized angular exponentials
for `θ > 0`. -/
theorem norm_sub_semicircle_ratio_eq (r₁ r₂ θ q φ₁ φ₂ : ℝ) (hθ : 0 < θ) :
    ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ * semicircleParam r₂ φ₂‖ /
        ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
          starRingEnd ℂ (semicircleParam r₂ φ₂)‖ =
      ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ := by
  have hθ0 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hnum : (θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ * semicircleParam r₂ φ₂ =
      (θ⁻¹ : ℂ) * ((1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
        Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_assoc, semicircleParam_mul, semicircleParam_def]; push_cast; field_simp [hθ0]
  have hden : (θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
        starRingEnd ℂ (semicircleParam r₂ φ₂) =
      (θ⁻¹ : ℂ) * ((1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
        Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_assoc, semicircleParam_mul_conj, semicircleParam_def]
    push_cast; field_simp [hθ0]
  rw [hnum, hden, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hθ.le,
    mul_div_mul_left _ _ (inv_ne_zero hθ.ne')]

private lemma norm_one_sub_mul_exp_sq (u α : ℝ) :
    ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * u * Real.cos α + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
    mul_one, zero_sub]
  linear_combination (u ^ 2) * Real.cos_sq_add_sin_sq α

private lemma abs_sin_half_le_norm_one_sub_mul_exp {u : ℝ} (hu₁ : 1 / 2 ≤ u) (α : ℝ) :
    |Real.sin (α / 2)| ≤ ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_one_sub_mul_exp_sq]
  have hsin : Real.sin (α / 2) ^ 2 = (1 - Real.cos α) / 2 := by
    have := Real.sin_sq_eq_half_sub (α / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith
  have hcos : Real.cos α ≤ 1 := Real.cos_le_one α
  rw [hsin]
  nlinarith [sq_nonneg (u - 1), mul_nonneg (by linarith : 0 ≤ 2 * u - 1)
    (by linarith : 0 ≤ 1 - Real.cos α)]

private lemma abs_cos_half_le_norm_one_sub_mul_exp {u : ℝ} (hu₂ : u ≤ -1 / 2) (α : ℝ) :
    |Real.cos (α / 2)| ≤ ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_one_sub_mul_exp_sq]
  have hcos2 : Real.cos (α / 2) ^ 2 = (1 + Real.cos α) / 2 := by
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    have hsin := Real.sin_sq_eq_half_sub (α / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hsin
    linarith
  have hcos : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  rw [hcos2]
  nlinarith [sq_nonneg (u + 1), mul_nonneg (by linarith : 0 ≤ -2 * u - 1)
    (by linarith : 0 ≤ 1 + Real.cos α)]

private lemma abs_log_le_of_div_pi_le {y X : ℝ} (hy : 0 < y)
    (hL : y / Real.pi ≤ X) (hX2 : X ≤ 2) :
    |Real.log X| ≤ Real.log 2 + Real.log Real.pi + |Real.log y| := by
  have hLpos : 0 < y / Real.pi := div_pos hy Real.pi_pos
  have hXpos : 0 < X := hLpos.trans_le hL
  have h1 : Real.log X ≤ Real.log 2 := Real.log_le_log hXpos hX2
  have h2 : Real.log (y / Real.pi) ≤ Real.log X := Real.log_le_log hLpos hL
  have h2pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hpipos : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [Real.log_div hy.ne' Real.pi_ne_zero] at h2
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs (Real.log y)], by linarith [abs_nonneg (Real.log y)]⟩

private lemma sin_half_add_ge_min {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ioo 0 Real.pi)
    (hφ₂ : φ₂ ∈ Set.Ioo 0 Real.pi) :
    min φ₁ (Real.pi - φ₁) / Real.pi ≤ |Real.sin ((φ₁ + φ₂) / 2)| := by
  rcases le_or_gt (φ₁ + φ₂) Real.pi with hle | hgt
  · have hsin := Real.mul_le_sin (x := (φ₁ + φ₂) / 2) (by linarith [hφ₁.1, hφ₂.1]) (by linarith)
    have h1 : min φ₁ (Real.pi - φ₁) / Real.pi ≤ (φ₁ + φ₂) / Real.pi := by
      gcongr; exact (min_le_left _ _).trans (by linarith [hφ₂.1])
    exact h1.trans ((by ring : (φ₁ + φ₂) / Real.pi = 2 / Real.pi * ((φ₁ + φ₂) / 2)) ▸
      hsin.trans (le_abs_self _))
  · have hsin := Real.mul_le_sin (x := Real.pi - (φ₁ + φ₂) / 2)
      (by linarith [hφ₁.2, hφ₂.2]) (by linarith)
    have h1 : min φ₁ (Real.pi - φ₁) / Real.pi ≤ (2 * Real.pi - (φ₁ + φ₂)) / Real.pi := by
      gcongr; exact (min_le_right _ _).trans (by linarith [hφ₂.2])
    rw [← Real.sin_pi_sub]
    exact h1.trans ((by ring :
      (2 * Real.pi - (φ₁ + φ₂)) / Real.pi = 2 / Real.pi * (Real.pi - (φ₁ + φ₂) / 2)) ▸
      hsin.trans (le_abs_self _))

private lemma cos_half_sub_ge_min {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ioo 0 Real.pi)
    (hφ₂ : φ₂ ∈ Set.Ioo 0 Real.pi) :
    min φ₁ (Real.pi - φ₁) / Real.pi ≤ |Real.cos ((φ₁ - φ₂) / 2)| := by
  have hcos_eq : |Real.cos ((φ₁ - φ₂) / 2)| =
      |Real.sin (Real.pi / 2 - |φ₁ - φ₂| / 2)| := by
    rw [Real.sin_pi_div_two_sub, ← Real.cos_abs ((φ₁ - φ₂) / 2), abs_div, abs_two]
  have habs : |φ₁ - φ₂| ≤ Real.pi := abs_le.mpr
    ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
  have hsin := Real.mul_le_sin (x := Real.pi / 2 - |φ₁ - φ₂| / 2)
    (by linarith) (by linarith [abs_nonneg (φ₁ - φ₂)])
  have hmin : min φ₁ (Real.pi - φ₁) ≤ Real.pi - |φ₁ - φ₂| := by
    rcases le_total φ₁ φ₂ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact (min_le_left _ _).trans (by linarith [hφ₂.2])
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (min_le_right _ _).trans (by linarith [hφ₂.1])
  have h1 : min φ₁ (Real.pi - φ₁) / Real.pi ≤ (Real.pi - |φ₁ - φ₂|) / Real.pi := by gcongr
  rw [hcos_eq]
  exact h1.trans ((by ring :
    (Real.pi - |φ₁ - φ₂|) / Real.pi = 2 / Real.pi * (Real.pi / 2 - |φ₁ - φ₂| / 2)) ▸
    hsin.trans (le_abs_self _))

/-- Pointwise positivity and logarithmic majorant bound on `(0, π) × (0, π)` away from
`φ₁ = φ₂` and `φ₁ + φ₂ = π` when `1 / 2 ≤ |u| ≤ 1`. -/
theorem log_ratio_norm_one_sub_exp_bound
    {u : ℝ} (hu₁ : 1 / 2 ≤ |u|) (hu₂ : |u| ≤ 1)
    {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ioo 0 Real.pi) (hφ₂ : φ₂ ∈ Set.Ioo 0 Real.pi)
    (hne : φ₁ ≠ φ₂) (hadd : φ₁ + φ₂ ≠ Real.pi) :
    0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ ∧
    0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ ∧
    |Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖)| ≤
      2 * Real.log 2 + 2 * Real.log Real.pi +
        |Real.log φ₁| + |Real.log (Real.pi - φ₁)| +
        |Real.log (abs (φ₁ - φ₂))| + |Real.log (abs (φ₁ + φ₂ - Real.pi))| := by
  have hmin_pos : 0 < min φ₁ (Real.pi - φ₁) := lt_min hφ₁.1 (sub_pos.mpr hφ₁.2)
  have hmin_log : |Real.log (min φ₁ (Real.pi - φ₁))| ≤
      |Real.log φ₁| + |Real.log (Real.pi - φ₁)| := by
    rcases le_total φ₁ (Real.pi - φ₁) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
  have hsub_pos : 0 < abs (φ₁ - φ₂) := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hadd_pos : 0 < abs (φ₁ + φ₂ - Real.pi) := abs_pos.mpr (sub_ne_zero.mpr hadd)
  have hle2 (α : ℝ) : ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖
          ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + |u| := by
        rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_eq_abs]
      _ ≤ 2 := by linarith
  have hsub_le : abs (φ₁ - φ₂) ≤ Real.pi := abs_le.mpr
    ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
  have hadd_le : abs (φ₁ + φ₂ - Real.pi) ≤ Real.pi := abs_le.mpr
    ⟨by linarith [hφ₁.1, hφ₂.1], by linarith [hφ₁.2, hφ₂.2]⟩
  rcases le_or_gt 0 u with hu_nn | hu_neg
  · have hu1' : 1 / 2 ≤ u := by rwa [abs_of_nonneg hu_nn] at hu₁
    have hu2' : u ≤ 1 := by rwa [abs_of_nonneg hu_nn] at hu₂
    have hL1 : min φ₁ (Real.pi - φ₁) / Real.pi ≤
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (sin_half_add_ge_min hφ₁ hφ₂).trans (abs_sin_half_le_norm_one_sub_mul_exp hu1' _)
    have hL2 : abs (φ₁ - φ₂) / Real.pi ≤
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ := by
      have hsin := Real.mul_abs_le_abs_sin (x := (φ₁ - φ₂) / 2)
        (by rw [abs_div, abs_two]; linarith)
      exact ((by rw [abs_div, abs_two]; ring :
        abs (φ₁ - φ₂) / Real.pi = 2 / Real.pi * |(φ₁ - φ₂) / 2|) ▸ hsin).trans
        (abs_sin_half_le_norm_one_sub_mul_exp hu1' _)
    have hn1 : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (div_pos hmin_pos Real.pi_pos).trans_le hL1
    have hn2 : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (div_pos hsub_pos Real.pi_pos).trans_le hL2
    refine ⟨hn1, hn2, ?_⟩
    rw [Real.log_div hn1.ne' hn2.ne']
    have h1 := abs_log_le_of_div_pi_le hmin_pos hL1 (hle2 _)
    have h2 := abs_log_le_of_div_pi_le hsub_pos hL2 (hle2 _)
    exact (abs_sub _ _).trans (by linarith [abs_nonneg (Real.log (abs (φ₁ + φ₂ - Real.pi)))])
  · have hu2' : u ≤ -1 / 2 := by have := abs_of_neg hu_neg; linarith
    have hL1 : abs (φ₁ + φ₂ - Real.pi) / Real.pi ≤
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ := by
      have hcos_eq : |Real.cos ((φ₁ + φ₂) / 2)| = |Real.sin ((φ₁ + φ₂ - Real.pi) / 2)| := by
        rw [show (φ₁ + φ₂) / 2 = (φ₁ + φ₂ - Real.pi) / 2 + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, abs_neg]
      have hsin := Real.mul_abs_le_abs_sin (x := (φ₁ + φ₂ - Real.pi) / 2)
        (by rw [abs_div, abs_two]; linarith)
      exact ((by rw [abs_div, abs_two]; ring :
        abs (φ₁ + φ₂ - Real.pi) / Real.pi = 2 / Real.pi * |(φ₁ + φ₂ - Real.pi) / 2|) ▸
        hsin).trans (hcos_eq ▸ abs_cos_half_le_norm_one_sub_mul_exp hu2' _)
    have hL2 : min φ₁ (Real.pi - φ₁) / Real.pi ≤
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (cos_half_sub_ge_min hφ₁ hφ₂).trans (abs_cos_half_le_norm_one_sub_mul_exp hu2' _)
    have hn1 : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (div_pos hadd_pos Real.pi_pos).trans_le hL1
    have hn2 : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖ :=
      (div_pos hmin_pos Real.pi_pos).trans_le hL2
    refine ⟨hn1, hn2, ?_⟩
    rw [Real.log_div hn1.ne' hn2.ne']
    have h1 := abs_log_le_of_div_pi_le hadd_pos hL1 (hle2 _)
    have h2 := abs_log_le_of_div_pi_le hmin_pos hL2 (hle2 _)
    exact (abs_sub _ _).trans (by linarith [abs_nonneg (Real.log (abs (φ₁ - φ₂)))])

private lemma integrableOn_abs_log_abs_add_fn (s : ℝ → ℝ) (hs : Continuous s)
    (hb : ∀ x ∈ Set.Ioc 0 Real.pi, -Real.pi ≤ s x ∧ s x ≤ 0) :
    IntegrableOn (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.2 + s φ.1))|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  have hmeas : AEStronglyMeasurable (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.2 + s φ.1))|)
      (μ.prod μ) :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp
      (continuous_snd.add (hs.comp continuous_fst)).abs.measurable)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have hi : IntervalIntegrable (fun y : ℝ ↦ |Real.log (y - (-s x))|) volume 0 Real.pi := by
      simpa using ((intervalIntegral.intervalIntegrable_log'
        (a := 0 - (-s x)) (b := Real.pi - (-s x))).abs).comp_sub_right (-s x)
    have hcongr : (fun y : ℝ ↦ |Real.log (abs (y + s x))|) = fun y ↦ |Real.log (y - (-s x))| := by
      ext y; rw [Real.log_abs, sub_neg_eq_add]
    rw [hcongr]
    exact hi.1
  · let C : ℝ := ∫ u in (-Real.pi)..Real.pi, |Real.log u|
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) : Integrable (fun _ : ℝ ↦ C) μ).mono'
      hmeas.norm.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      ∫ y in Set.Ioc 0 Real.pi, ‖|Real.log (abs (y + s x))|‖
          = ∫ y in (0 : ℝ)..Real.pi, |Real.log (y + s x)| := by
            rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            simp only [Real.norm_eq_abs, abs_abs, Real.log_abs]
      _ = ∫ u in (0 + s x)..(Real.pi + s x), |Real.log u| :=
            intervalIntegral.integral_comp_add_right (fun u ↦ |Real.log u|) (s x)
      _ ≤ C := intervalIntegral.integral_mono_interval (by linarith [(hb x hx).1])
            (by linarith [Real.pi_pos]) (by linarith [(hb x hx).2])
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            intervalIntegral.intervalIntegrable_log'.abs

/-- `L¹` integrability of the boundary logarithmic majorant on `(0, π] × (0, π]`. -/
theorem integrableOn_doubleSemicircleLogMajorant :
    IntegrableOn
      (fun φ : ℝ × ℝ ↦ 2 * Real.log 2 + 2 * Real.log Real.pi +
        |Real.log φ.1| + |Real.log (Real.pi - φ.1)| +
        |Real.log (abs (φ.1 - φ.2))| + |Real.log (abs (φ.1 + φ.2 - Real.pi))|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ 2 * Real.log 2 + 2 * Real.log Real.pi)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) :=
    integrableOn_const (hs := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne)
  have h1 : IntegrableOn (fun φ : ℝ × ℝ ↦ |Real.log φ.1|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (intervalIntegral.intervalIntegrable_log'.abs (a := 0) (b := Real.pi)).1.comp_fst
      (volume.restrict (Set.Ioc 0 Real.pi))
  have h2 : IntegrableOn (fun φ : ℝ × ℝ ↦ |Real.log (Real.pi - φ.1)|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have hi : IntervalIntegrable (fun x : ℝ ↦ |Real.log (Real.pi - x)|) volume 0 Real.pi := by
      simpa using (((intervalIntegral.intervalIntegrable_log'
        (a := (0 : ℝ)) (b := Real.pi)).abs).comp_sub_left Real.pi).symm
    exact hi.1.comp_fst (volume.restrict (Set.Ioc 0 Real.pi))
  have h3 : IntegrableOn (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.1 - φ.2))|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
    have hcongr : (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.1 - φ.2))|) =
        fun φ ↦ |Real.log (abs (φ.2 + (-φ.1)))| := by
      ext φ; rw [← abs_neg (φ.1 - φ.2)]; ring_nf
    rw [hcongr]
    exact integrableOn_abs_log_abs_add_fn (fun x ↦ -x) continuous_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h4 : IntegrableOn (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.1 + φ.2 - Real.pi))|)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
    have hcongr : (fun φ : ℝ × ℝ ↦ |Real.log (abs (φ.1 + φ.2 - Real.pi))|) =
        fun φ ↦ |Real.log (abs (φ.2 + (φ.1 - Real.pi)))| := by
      ext φ; ring_nf
    rw [hcongr]
    exact integrableOn_abs_log_abs_add_fn (fun x ↦ x - Real.pi) (continuous_id.sub continuous_const)
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (((hc.add h1).add h2).add h3).add h4

/-- Almost everywhere on `(0, π] × (0, π]`, both coordinates lie in `(0, π)` with `φ₁ ≠ φ₂`
and `φ₁ + φ₂ ≠ π`. -/
theorem ae_Ioo_ne_and_add_ne_pi :
    ∀ᵐ φ ∂volume.restrict (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi),
      φ.1 ∈ Set.Ioo 0 Real.pi ∧ φ.2 ∈ Set.Ioo 0 Real.pi ∧
        φ.1 ≠ φ.2 ∧ φ.1 + φ.2 ≠ Real.pi := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  have hm : MeasurableSet {φ : ℝ × ℝ | φ.1 ∈ Set.Ioo 0 Real.pi ∧ φ.2 ∈ Set.Ioo 0 Real.pi ∧
      φ.1 ≠ φ.2 ∧ φ.1 + φ.2 ≠ Real.pi} :=
    ((measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi)).preimage measurable_fst).inter
      (((measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi)).preimage measurable_snd).inter
        ((isClosed_diagonal.measurableSet.compl).inter
          ((measurableSet_singleton Real.pi).preimage (measurable_fst.add measurable_snd)).compl))
  rw [Measure.ae_prod_iff_ae_ae hm]
  have hpi : ∀ᵐ x ∂μ, x ∈ Set.Ioo 0 Real.pi := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono Measure.restrict_le_self (volume.ae_ne Real.pi)] with x hx hne
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  filter_upwards [hpi] with φ₁ hφ₁
  filter_upwards [hpi, ae_mono Measure.restrict_le_self (volume.ae_ne φ₁),
    ae_mono Measure.restrict_le_self (volume.ae_ne (Real.pi - φ₁))] with φ₂ hφ₂ hne₁ hne₂
  exact ⟨hφ₁, hφ₂, hne₁.symm, fun h ↦ hne₂ (by linarith)⟩

/-- `AEStronglyMeasurable` on `(0, π] × (0, π]` for the real double semicircle logarithmic
integrand. -/
theorem doubleSemicircleLogRealIntegrand_aestronglyMeasurable
    (μ₁ ν₁ μ₂ ν₂ r₁ r₂ u : ℝ) (p₁ p₂ : ℕ) :
    AEStronglyMeasurable
      (fun φ : ℝ × ℝ ↦
        (μ₁ + ν₁ + 2 * r₁ * Real.cos φ.1) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * r₂ * Real.cos φ.2) ^ (p₂ - 1) *
        Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
          ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
        Real.sin φ.1 * Real.sin φ.2)
      (volume.restrict (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi)) := by
  refine Measurable.aestronglyMeasurable ?_
  refine ((((Measurable.pow_const (by fun_prop) _).mul
    (Measurable.pow_const (by fun_prop) _)).mul ?_).mul (by fun_prop)).mul (by fun_prop)
  exact Real.measurable_log.comp
    ((Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop)))

/-- Almost-everywhere bound on `(0, π] × (0, π]` for the real double semicircle logarithmic
integrand when `1 / 2 ≤ |u| ≤ 1`. -/
theorem doubleSemicircleLogRealIntegrand_ae_bound
    {μ₁ ν₁ μ₂ ν₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (p₁ p₂ : ℕ) {u : ℝ} (hu₁ : 1 / 2 ≤ |u|) (hu₂ : |u| ≤ 1) :
    ∀ᵐ φ ∂volume.restrict (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi),
      ‖(μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ.1) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ.2) ^ (p₂ - 1) *
        Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
          ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
        Real.sin φ.1 * Real.sin φ.2‖ ≤
      ((μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁)) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂)) ^ (p₂ - 1)) *
        (2 * Real.log 2 + 2 * Real.log Real.pi +
          |Real.log φ.1| + |Real.log (Real.pi - φ.1)| +
          |Real.log (abs (φ.1 - φ.2))| + |Real.log (abs (φ.1 + φ.2 - Real.pi))|) := by
  filter_upwards [ae_Ioo_ne_and_add_ne_pi] with φ hφ
  have hlog := (log_ratio_norm_one_sub_exp_bound hu₁ hu₂ hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2).2.2
  have hB_nn := le_trans (abs_nonneg _) hlog
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  have h1 := mul_le_mul (abs_add_two_sqrt_cos_pow_le hμ₁ hν₁ (p₁ - 1) φ.1)
    (abs_add_two_sqrt_cos_pow_le hμ₂ hν₂ (p₂ - 1) φ.2) (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hlog (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (Real.abs_sin_le_one φ.1) (abs_nonneg _)
    (mul_nonneg (by positivity) hB_nn)
  have h4 := mul_le_mul h3 (Real.abs_sin_le_one φ.2) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) hB_nn) zero_le_one)
  exact h4.trans_eq (by ring)

/-- Product integrability of the real double semicircle logarithmic integrand on
`(0, π] × (0, π]` whenever `|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) ≤ 1`. -/
theorem integrableOn_doubleSemicircleLogRealIntegrand
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    IntegrableOn
      (fun φ : ℝ × ℝ ↦
        (μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ.1) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ.2) ^ (p₂ - 1) *
        Real.log (‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
            Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
            Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
          ‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
            Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
            Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
        Real.sin φ.1 * Real.sin φ.2)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
  let u := q * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)
  have hu_le : |u| ≤ 1 := by
    simpa [u, abs_mul, abs_of_pos hθ, abs_of_nonneg (Real.sqrt_nonneg _)] using hq
  by_cases hu_lt : |u| < 1 / 2
  · have hne (α : ℝ) :
        0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have := congrArg norm h
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith)
    have hcont : ContinuousOn
        (fun φ : ℝ × ℝ ↦
          (μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ.1) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ.2) ^ (p₂ - 1) *
          Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
            ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
          Real.sin φ.1 * Real.sin φ.2)
        (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) := by
      refine ((((Continuous.continuousOn (by fun_prop)).mul
        (Continuous.continuousOn (by fun_prop))).mul ?_).mul
        (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop))
      exact ContinuousOn.log
        (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop)) fun φ _ ↦ (hne _).ne')
        fun φ _ ↦ (div_pos (hne _) (hne _)).ne'
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  · exact (integrableOn_doubleSemicircleLogMajorant.const_mul _).mono'
      (doubleSemicircleLogRealIntegrand_aestronglyMeasurable μ₁ ν₁ μ₂ ν₂
        (Real.sqrt (μ₁ * ν₁)) (Real.sqrt (μ₂ * ν₂)) u p₁ p₂)
      (doubleSemicircleLogRealIntegrand_ae_bound hμ₁ hν₁ hμ₂ hν₂ p₁ p₂
        (le_of_not_gt hu_lt) hu_le)

/-- Fourier sine series expansion of
`log (‖1 - u exp((φ₁ + φ₂) I)‖ / ‖1 - u exp((φ₁ - φ₂) I)‖)` for `|u| < 1`. -/
theorem hasSum_log_ratio_of_norm_lt_one {u : ℝ} (hu : |u| < 1) (φ₁ φ₂ : ℝ) :
    HasSum
      (fun n : ℕ ↦ (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * φ₁) * Real.sin (((n + 1 : ℕ) : ℝ) * φ₂))
      (Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖)) := by
  let w₁ : ℂ := (u : ℂ) * Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)
  let w₂ : ℂ := (u : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)
  have hw₁ : ‖w₁‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hu
  have hw₂ : ‖w₂‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hu
  have hn₁ : ‖(1 : ℂ) - w₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith)
  have hn₂ : ‖(1 : ℂ) - w₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith)
  have hsub := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hw₂)).sub
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hw₁))
  rw [show (-Complex.log (1 - w₂)).re - (-Complex.log (1 - w₁)).re =
      Real.log (‖(1 : ℂ) - w₁‖ / ‖(1 : ℂ) - w₂‖) by
    rw [Complex.neg_re, Complex.neg_re, Complex.log_re, Complex.log_re, Real.log_div hn₁ hn₂]
    ring] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hre (α : ℝ) :
      ((((u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ (n + 1) / ((n : ℂ) + 1)).re) =
        u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * α) := by
    have hpow : ((u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ (n + 1) =
        ((u ^ (n + 1) : ℝ) : ℂ) *
          Complex.exp (((((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]
      push_cast
      simp only [mul_assoc]
    rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv,
      ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    ring
  rw [show (w₂ ^ (n + 1) / ((n : ℂ) + 1)).re - (w₁ ^ (n + 1) / ((n : ℂ) + 1)).re =
      u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * (φ₁ - φ₂)) -
          Real.cos (((n + 1 : ℕ) : ℝ) * (φ₁ + φ₂))) by rw [hre, hre]; ring]
  have htrig := Real.two_mul_sin_mul_sin (((n + 1 : ℕ) : ℝ) * φ₁) (((n + 1 : ℕ) : ℝ) * φ₂)
  rw [← mul_sub, ← mul_add] at htrig
  rw [show (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.sin (((n + 1 : ℕ) : ℝ) * φ₁) *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ₂) =
      u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
        (2 * Real.sin (((n + 1 : ℕ) : ℝ) * φ₁) * Real.sin (((n + 1 : ℕ) : ℝ) * φ₂)) by ring,
    htrig]

end ProbabilityTheory
