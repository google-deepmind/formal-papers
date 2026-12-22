module

public import PaperLib.Probability.StochasticWishart.SemicircleHarmonic

import PaperLib.Probability.StochasticWishart.ContourSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double Semicircle Contour Kernels

This module defines the double semicircle logarithmic kernel `doubleSemicircleLogKernel` (`K_log`)
and error kernel `doubleSemicircleErrKernel` (`K_err`), establishes product integrability for
`|q| θ √(μ₁ ν₁) √(μ₂ ν₂) ≤ 1`, proves their finite Narayana-weight evaluations, and proves the
double full-circle `circleIntegral` integration-by-parts representation for
`|q| θ √(μ₁ ν₁) √(μ₂ ν₂) < 1`.

## Main declarations

* `ProbabilityTheory.doubleSemicircleLogKernel`: double semicircle logarithmic contour kernel.
* `ProbabilityTheory.doubleSemicircleErrKernel`: double semicircle error contour kernel.
* `ProbabilityTheory.integrableOn_doubleSemicircleLogIntegrand`,
  `ProbabilityTheory.ae_intervalIntegrable_doubleSemicircleLogIntegrand`: integrability on
  `(0, π] × (0, π]` and a.e. inner `IntervalIntegrable` on `0..π` for `|q| θ r₁ r₂ ≤ 1`.
* `ProbabilityTheory.doubleSemicircleLogKernel_eq_sum`: Narayana-weight expansion of `K_log(q)`
  for `|q| θ r₁ r₂ ≤ 1`.
* `ProbabilityTheory.doubleSemicircleErrKernel_eq`: Narayana-weight evaluation of `K_err(κ)`.
* `ProbabilityTheory.circleIntegrable_doubleSemicircleInner`,
  `ProbabilityTheory.circleIntegrable_doubleSemicircleOuter`: circle integrability for
  `|q| θ r₁ r₂ < 1`.
* `ProbabilityTheory.doubleCircleIntegral_eq_doubleSemicircleLogKernel`,
  `ProbabilityTheory.doubleSemicircleLogKernel_eq_circleIntegral`: full-circle contour integral
  representations of `K_log(q)` for `|q| θ r₁ r₂ < 1`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Real
open scoped Interval Topology

namespace ProbabilityTheory

section DoubleSemicircleKernel

/-- The double semicircle logarithmic contour kernel `K_log(q)`:
`(4 p₁ p₂ / (β (i π)²)) ∫_0^π ∫_0^π (μ₁ + ν₁ + 2 Re ζ₁)^{p₁ - 1} (μ₂ + ν₂ + 2 Re ζ₂)^{p₂ - 1}`
`· log |(θ⁻¹ - q ζ₁ ζ₂) / (θ⁻¹ - q ζ₁ conj ζ₂)| (Im ζ₁ / ζ₁) (Im ζ₂ / ζ₂) ζ₁' ζ₂' dφ₂ dφ₁`
for `1 ≤ p₁` and `1 ≤ p₂`, and `0` otherwise. -/
@[expose] noncomputable def doubleSemicircleLogKernel
    (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) (q : ℝ) : ℝ :=
  if 1 ≤ p₁ ∧ 1 ≤ p₂ then
    (((4 * (p₁ : ℂ) * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
      ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
          Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
            ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
  else 0

/-- Definitional expansion of `ProbabilityTheory.doubleSemicircleLogKernel`. -/
theorem doubleSemicircleLogKernel_def
    (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) (q : ℝ) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      if 1 ≤ p₁ ∧ 1 ≤ p₂ then
        (((4 * (p₁ : ℂ) * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
          ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
            (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
              Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                  semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
                ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                  starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
            (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
            (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
            semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
      else 0 := rfl

/-- Unconditional expansion of `doubleSemicircleLogKernel` for `1 ≤ p₁` and `1 ≤ p₂`. -/
theorem doubleSemicircleLogKernel_of_le
    (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (q : ℝ) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      (((4 * (p₁ : ℂ) * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
        ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
          (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
            Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
              ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
          (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
            semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
          (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
          semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re := by
  rw [doubleSemicircleLogKernel_def, ite_eq_left ⟨hp₁, hp₂⟩]

@[simp, grind =]
theorem doubleSemicircleLogKernel_zero_p₁ (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₂ : ℕ) (q : ℝ) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ 0 p₂ q = 0 := by
  simp [doubleSemicircleLogKernel_def]

@[simp, grind =]
theorem doubleSemicircleLogKernel_zero_p₂ (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ : ℕ) (q : ℝ) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ 0 q = 0 := by
  simp [doubleSemicircleLogKernel_def]

theorem doubleSemicircleLogKernel_zero_beta (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) (q : ℝ) :
    doubleSemicircleLogKernel 0 μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q = 0 := by
  simp [doubleSemicircleLogKernel_def]

/-- The double semicircle error contour kernel `K_err(κ)`:
`(4 κ θ p₁ p₂ / (π i)²) ∫_0^π ∫_0^π (μ₁ + ν₁ + 2 Re ζ₁)^{p₁ - 1} (μ₂ + ν₂ + 2 Re ζ₂)^{p₂ - 1}`
`· ((Im ζ₁)² / ζ₁) ((Im ζ₂)² / ζ₂) ζ₁' ζ₂' dφ₂ dφ₁`
for `1 ≤ p₁` and `1 ≤ p₂`, and `0` otherwise. -/
@[expose] noncomputable def doubleSemicircleErrKernel
    (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) (κ : ℝ) : ℝ :=
  if 1 ≤ p₁ ∧ 1 ≤ p₂ then
    (((4 * (κ : ℂ) * θ * p₁ * p₂) / ((Real.pi : ℂ) * Complex.I) ^ 2) *
      ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
  else 0

/-- Definitional expansion of `ProbabilityTheory.doubleSemicircleErrKernel`. -/
theorem doubleSemicircleErrKernel_def
    (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ κ =
      if 1 ≤ p₁ ∧ 1 ≤ p₂ then
        (((4 * (κ : ℂ) * θ * p₁ * p₂) / ((Real.pi : ℂ) * Complex.I) ^ 2) *
          ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
            (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) : ℝ) :
                ℂ) *
            (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
            (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
            semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
      else 0 := rfl

/-- Unconditional expansion of `doubleSemicircleErrKernel` for `1 ≤ p₁` and `1 ≤ p₂`. -/
theorem doubleSemicircleErrKernel_of_le
    (μ₁ ν₁ μ₂ ν₂ θ : ℝ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ κ =
      (((4 * (κ : ℂ) * θ * p₁ * p₂) / ((Real.pi : ℂ) * Complex.I) ^ 2) *
        ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
          (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) : ℝ) :
              ℂ) *
          (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
            semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
          (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
          semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re := by
  rw [doubleSemicircleErrKernel_def, ite_eq_left ⟨hp₁, hp₂⟩]

@[simp, grind =]
theorem doubleSemicircleErrKernel_zero_p₁ (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₂ : ℕ) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ 0 p₂ κ = 0 := by
  simp [doubleSemicircleErrKernel_def]

@[simp, grind =]
theorem doubleSemicircleErrKernel_zero_p₂ (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ : ℕ) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ 0 κ = 0 := by
  simp [doubleSemicircleErrKernel_def]

@[simp, grind =]
theorem doubleSemicircleErrKernel_zero_kappa (μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ 0 = 0 := by
  simp [doubleSemicircleErrKernel_def]

@[simp, grind =]
theorem doubleSemicircleErrKernel_zero_theta (μ₁ ν₁ μ₂ ν₂ : ℝ) (p₁ p₂ : ℕ) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ 0 p₁ p₂ κ = 0 := by
  simp [doubleSemicircleErrKernel_def]

private lemma doubleSemicircleLogIntegrand_eq
    (μ₁ ν₁ μ₂ ν₂ θ q φ₁ φ₂ : ℝ) (p₁ p₂ : ℕ) (hθ : 0 < θ) :
    (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
        Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
          ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
            starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
      (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
        semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
      (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
        semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
      semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
      semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂ =
    ((-(Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) *
      ((μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ₁) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ₂) ^ (p₂ - 1) *
        Real.log (‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
            Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
          ‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
            Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) *
        Real.sin φ₁ * Real.sin φ₂)) : ℝ) : ℂ) := by
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  rw [semicircleParam_re, semicircleParam_re, norm_sub_semicircle_ratio_eq r₁ r₂ θ q φ₁ φ₂ hθ]
  calc
    _ = (((μ₁ + ν₁ + 2 * (r₁ * Real.cos φ₁)) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (r₂ * Real.cos φ₂)) ^ (p₂ - 1) *
          Real.log (‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
            ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) : ℝ) : ℂ) *
        ((((semicircleParam r₁ φ₁).im : ℂ) / semicircleParam r₁ φ₁) *
          semicircleParamDeriv r₁ φ₁) *
        ((((semicircleParam r₂ φ₂).im : ℂ) / semicircleParam r₂ φ₂) *
          semicircleParamDeriv r₂ φ₂) := by ring
    _ = (((μ₁ + ν₁ + 2 * (r₁ * Real.cos φ₁)) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (r₂ * Real.cos φ₂)) ^ (p₂ - 1) *
          Real.log (‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
            ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) : ℝ) : ℂ) *
        ((r₁ * Real.sin φ₁ : ℝ) : ℂ) * ((r₂ * Real.sin φ₂ : ℝ) : ℂ) *
        (Complex.I * Complex.I) := by
      rw [im_div_semicircleParam_mul_deriv r₁ φ₁, im_div_semicircleParam_mul_deriv r₂ φ₂]; ring
    _ = _ := by
      rw [Complex.I_mul_I, mul_neg_one]
      simp only [← Complex.ofReal_mul]
      rw [← Complex.ofReal_neg]
      congr 1
      dsimp only [r₁, r₂]
      ring

private lemma doubleSemicircleLogKernel_eq_realIntegral
    (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hθ : 0 < θ) (q : ℝ) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      (4 * (p₁ : ℝ) * p₂ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) / (β * Real.pi ^ 2)) *
        ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
          (μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ₁) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ₂) ^ (p₂ - 1) *
          Real.log (‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
              Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
              Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
            ‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
              Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
              Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) *
          Real.sin φ₁ * Real.sin φ₂ := by
  rw [doubleSemicircleLogKernel_of_le β μ₁ ν₁ μ₂ ν₂ θ hp₁ hp₂ q]
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  let F : ℝ → ℝ → ℝ := fun φ₁ φ₂ ↦
    (μ₁ + ν₁ + 2 * r₁ * Real.cos φ₁) ^ (p₁ - 1) *
    (μ₂ + ν₂ + 2 * r₂ * Real.cos φ₂) ^ (p₂ - 1) *
    Real.log (‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
        Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
      ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
        Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) *
    Real.sin φ₁ * Real.sin φ₂
  have hcongr : ∀ φ₁ : ℝ, (∫ φ₂ in (0 : ℝ)..Real.pi,
      (((μ₁ + ν₁ + 2 * (semicircleParam r₁ φ₁).re) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * (semicircleParam r₂ φ₂).re) ^ (p₂ - 1) *
        Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
            semicircleParam r₂ φ₂‖ /
          ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
            starRingEnd ℂ (semicircleParam r₂ φ₂)‖) : ℝ) : ℂ) *
        (((semicircleParam r₁ φ₁).im : ℂ) / semicircleParam r₁ φ₁) *
        (((semicircleParam r₂ φ₂).im : ℂ) / semicircleParam r₂ φ₂) *
        semicircleParamDeriv r₁ φ₁ * semicircleParamDeriv r₂ φ₂) =
      ((-(r₁ * r₂) * ∫ φ₂ in (0 : ℝ)..Real.pi, F φ₁ φ₂ : ℝ) : ℂ) := by
    intro φ₁
    have hc : (∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam r₁ φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam r₂ φ₂).re) ^ (p₂ - 1) *
          Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
              semicircleParam r₂ φ₂‖ /
            ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam r₁ φ₁ *
              starRingEnd ℂ (semicircleParam r₂ φ₂)‖) : ℝ) : ℂ) *
          (((semicircleParam r₁ φ₁).im : ℂ) / semicircleParam r₁ φ₁) *
          (((semicircleParam r₂ φ₂).im : ℂ) / semicircleParam r₂ φ₂) *
          semicircleParamDeriv r₁ φ₁ * semicircleParamDeriv r₂ φ₂) =
        ∫ φ₂ in (0 : ℝ)..Real.pi, (((-(r₁ * r₂) * F φ₁ φ₂ : ℝ)) : ℂ) := by
      refine intervalIntegral.integral_congr fun φ₂ _ ↦ ?_
      rw [doubleSemicircleLogIntegrand_eq μ₁ ν₁ μ₂ ν₂ θ q φ₁ φ₂ p₁ p₂ hθ]
      congr 1; simp only [F, r₁, r₂]; ring
    rw [hc, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hcongr_out : (∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
      (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
        Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
          ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
            starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂) =
      ∫ φ₁ in (0 : ℝ)..Real.pi,
        ((-(r₁ * r₂) * ∫ φ₂ in (0 : ℝ)..Real.pi, F φ₁ φ₂ : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun φ₁ _ ↦ hcongr φ₁
  rw [hcongr_out, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    show (Complex.I * Real.pi) ^ 2 = ((-(Real.pi ^ 2) : ℝ) : ℂ) by
      rw [mul_pow, Complex.I_sq]; push_cast; ring]
  have hcast : ((4 * (p₁ : ℂ) * p₂) / ((β : ℂ) * ((-(Real.pi ^ 2) : ℝ) : ℂ)) *
      ((-(r₁ * r₂) * ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi, F φ₁ φ₂ : ℝ) : ℂ)) =
      (((4 * (p₁ : ℝ) * p₂ * r₁ * r₂ / (β * Real.pi ^ 2)) *
        ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi, F φ₁ φ₂ : ℝ) : ℂ) := by
    push_cast
    by_cases hβ : β = 0
    · simp [hβ]
    · field_simp [hβ, Real.pi_ne_zero]
  rw [hcast, Complex.ofReal_re]

/-- Absolute integrability of the double semicircle logarithmic contour integrand over
`(0, π] × (0, π]` whenever `|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) ≤ 1`. -/
theorem integrableOn_doubleSemicircleLogIntegrand
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    IntegrableOn
      (fun φ : ℝ × ℝ ↦
        (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ.1).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ.2).re) ^ (p₂ - 1) *
          Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ.1 *
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ.2‖ /
            ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ.1 *
              starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ.2)‖) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ.1).im : ℂ) /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ.1) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ.2).im : ℂ) /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ.2) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ.1 *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ.2)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) := by
  have hcplx : IntegrableOn
      (fun φ : ℝ × ℝ ↦
        ((-(Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)) *
          ((μ₁ + ν₁ + 2 * Real.sqrt (μ₁ * ν₁) * Real.cos φ.1) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * Real.sqrt (μ₂ * ν₂) * Real.cos φ.2) ^ (p₂ - 1) *
            Real.log (‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
                Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
                Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
              ‖(1 : ℂ) - ((q * θ * Real.sqrt (μ₁ * ν₁) *
                Real.sqrt (μ₂ * ν₂) : ℝ) : ℂ) *
                Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
            Real.sin φ.1 * Real.sin φ.2) : ℝ) : ℂ))
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi) :=
    ((integrableOn_doubleSemicircleLogRealIntegrand hμ₁ hν₁ hμ₂ hν₂ hθ p₁ p₂ hq).const_mul
      (-(Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)))).ofReal (𝕜 := ℂ)
  refine IntegrableOn.congr_fun hcplx (fun φ _ ↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [doubleSemicircleLogIntegrand_eq μ₁ ν₁ μ₂ ν₂ θ q φ.1 φ.2 p₁ p₂ hθ]
  congr 1; ring

/-- Almost-everywhere inner `IntervalIntegrable` on `0..π` for the double semicircle logarithmic
integrand when `|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) ≤ 1`. -/
theorem ae_intervalIntegrable_doubleSemicircleLogIntegrand
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    ∀ᵐ φ₁ ∂volume.restrict (Set.Ioc 0 Real.pi),
      IntervalIntegrable
        (fun φ₂ : ℝ ↦
          (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) *
            Real.log (‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
              ‖(θ⁻¹ : ℂ) - (q : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
          (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
            semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
          (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
          semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂)
        volume 0 Real.pi := by
  have hint := integrableOn_doubleSemicircleLogIntegrand hμ₁ hν₁ hμ₂ hν₂ hθ p₁ p₂ hq
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  filter_upwards [hint.prod_right_ae] with φ₁ hφ₁
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hφ₁

private lemma doubleSemicircleLogKernel_sum_term
    {β μ₁ ν₁ μ₂ ν₂ r₁ r₂ q θ : ℝ} (p₁ p₂ : ℕ)
    (hβ : β ≠ 0) (hr₁ : r₁ ^ 2 = μ₁ * ν₁) (hr₂ : r₂ ^ 2 = μ₂ * ν₂)
    (n : ℕ) (W₁val W₂val : ℝ) :
    (4 * (p₁ : ℝ) * p₂ * r₁ * r₂ / (β * Real.pi ^ 2)) *
      ((2 * (q * θ * r₁ * r₂) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        ((Real.pi / 2) * (r₁ ^ n * W₁val)) * ((Real.pi / 2) * (r₂ ^ n * W₂val))) =
      (2 * (p₁ : ℝ) * p₂ / β) *
        (((q * θ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          ((μ₁ * ν₁) ^ (n + 1) * W₁val) * ((μ₂ * ν₂) ^ (n + 1) * W₂val)) := by
  have hpow₁ : r₁ * r₁ ^ (n + 1) * r₁ ^ n = (μ₁ * ν₁) ^ (n + 1) := by
    rw [← pow_succ', ← pow_add, show n + 1 + 1 + n = 2 * (n + 1) by ring, pow_mul, hr₁]
  have hpow₂ : r₂ * r₂ ^ (n + 1) * r₂ ^ n = (μ₂ * ν₂) ^ (n + 1) := by
    rw [← pow_succ', ← pow_add, show n + 1 + 1 + n = 2 * (n + 1) by ring, pow_mul, hr₂]
  have hpi : (4 : ℝ) / (β * Real.pi ^ 2) * (2 * (Real.pi / 2) * (Real.pi / 2)) = 2 / β := by
    field_simp [hβ, Real.pi_ne_zero]; norm_num
  rw [mul_pow, mul_pow]
  calc
    (4 * (p₁ : ℝ) * p₂ * r₁ * r₂ / (β * Real.pi ^ 2)) *
        ((2 * ((q * θ) ^ (n + 1) * r₁ ^ (n + 1) * r₂ ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) *
          ((Real.pi / 2) * (r₁ ^ n * W₁val)) * ((Real.pi / 2) * (r₂ ^ n * W₂val)))
        = ((4 : ℝ) / (β * Real.pi ^ 2) * (2 * (Real.pi / 2) * (Real.pi / 2))) *
            ((p₁ : ℝ) * p₂) * (((q * θ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
              ((r₁ * r₁ ^ (n + 1) * r₁ ^ n) * W₁val) *
              ((r₂ * r₂ ^ (n + 1) * r₂ ^ n) * W₂val)) := by ring
    _ = _ := by rw [hpi, hpow₁, hpow₂]; ring

private lemma doubleSemicircleLogKernel_eq_sum_of_lt
    {β μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hβ : β ≠ 0) (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {q : ℝ} (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      (2 * (p₁ : ℝ) * p₂ / β) *
        ∑ m ∈ Finset.Icc 1 (min p₁ p₂),
          ((q * θ) ^ m / (m : ℝ)) *
            ((μ₁ * ν₁) ^ m * narayanaWalkWeight p₁ m μ₁ ν₁) *
            ((μ₂ * ν₂) ^ m * narayanaWalkWeight p₂ m μ₂ ν₂) := by
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  let u := q * θ * r₁ * r₂
  have hu : |u| < 1 := by
    simpa [u, r₁, r₂, abs_mul, abs_of_pos hθ, abs_of_nonneg (Real.sqrt_nonneg _)] using hq
  let W₁ : ℝ → ℝ := fun φ₁ ↦ (μ₁ + ν₁ + 2 * r₁ * Real.cos φ₁) ^ (p₁ - 1) * Real.sin φ₁
  let W₂ : ℝ → ℝ := fun φ₂ ↦ (μ₂ + ν₂ + 2 * r₂ * Real.cos φ₂) ^ (p₂ - 1) * Real.sin φ₂
  let M₁ : ℝ := (μ₁ + ν₁ + 2 * r₁) ^ (p₁ - 1)
  let M₂ : ℝ := (μ₂ + ν₂ + 2 * r₂) ^ (p₂ - 1)
  let F : ℕ → ℝ × ℝ → ℝ := fun n φ ↦
    (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (W₁ φ.1 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.1)) *
      (W₂ φ.2 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.2))
  let f : ℝ × ℝ → ℝ := fun φ ↦
    W₁ φ.1 * W₂ φ.2 *
      Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖)
  let bound : ℕ → ℝ × ℝ → ℝ := fun n _ ↦ 2 * M₁ * M₂ * |u| ^ (n + 1)
  have hsum_bd : Summable fun n : ℕ ↦ 2 * M₁ * M₂ * |u| ^ (n + 1) := by
    refine ((summable_geometric_of_lt_one (abs_nonneg u) hu).mul_left
      (2 * M₁ * M₂ * |u|)).congr fun n ↦ by rw [pow_succ']; ring
  have hS_fin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
  have hhasSum : HasSum
      (fun n : ℕ ↦ ∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), F n φ)
      (∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), f φ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound
      (fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ hsum_bd)
      (integrable_const (∑' n : ℕ, 2 * M₁ * M₂ * |u| ^ (n + 1))) ?_
    · refine Filter.Eventually.of_forall fun φ ↦ ?_
      have hW₁ : |W₁ φ.1| ≤ M₁ := by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul (abs_add_two_sqrt_cos_pow_le hμ₁.le hν₁.le _ _)
          (Real.abs_sin_le_one _) (abs_nonneg _) (pow_nonneg (by positivity) _)).trans_eq
          (mul_one _)
      have hW₂ : |W₂ φ.2| ≤ M₂ := by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul (abs_add_two_sqrt_cos_pow_le hμ₂.le hν₂.le _ _)
          (Real.abs_sin_le_one _) (abs_nonneg _) (pow_nonneg (by positivity) _)).trans_eq
          (mul_one _)
      have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2pos : (0 : ℝ) < 2 := two_pos
      have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.norm_eq_abs]
      calc
        |F n φ| = (2 * |u| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            (|W₁ φ.1| * |Real.sin (((n + 1 : ℕ) : ℝ) * φ.1)|) *
            (|W₂ φ.2| * |Real.sin (((n + 1 : ℕ) : ℝ) * φ.2)|) := by
          simp only [F, abs_mul, abs_div, abs_of_pos h2pos, abs_pow, abs_of_pos hn1pos]
        _ ≤ (2 * |u| ^ (n + 1) / 1) * (M₁ * 1) * (M₂ * 1) := by
          gcongr <;> exact Real.abs_sin_le_one _
        _ = bound n φ := by ring
    · refine Filter.Eventually.of_forall fun φ ↦ ?_
      exact ((hasSum_log_ratio_of_norm_lt_one hu φ.1 φ.2).mul_left (W₁ φ.1 * W₂ φ.2)).congr_fun
        fun n ↦ by simp only [F]; ring
  have hterm : ∀ n : ℕ,
      (∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), F n φ) =
        (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          ((Real.pi / 2) * semicircleHarmonic p₁ (n + 1) μ₁ ν₁) *
          ((Real.pi / 2) * semicircleHarmonic p₂ (n + 1) μ₂ ν₂) := by
    intro n
    have hF_split : F n = fun φ : ℝ × ℝ ↦
        ((2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          (W₁ φ.1 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.1))) *
        (W₂ φ.2 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.2)) := by
      ext φ; simp only [F]
    rw [hF_split]
    change (∫ φ : ℝ × ℝ in Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi,
        ((2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          (W₁ φ.1 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.1))) *
        (W₂ φ.2 * Real.sin (((n + 1 : ℕ) : ℝ) * φ.2))) = _
    rw [Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.setIntegral_prod_mul
        (f := fun x : ℝ ↦ (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          (W₁ x * Real.sin (((n + 1 : ℕ) : ℝ) * x)))
        (g := fun y : ℝ ↦ W₂ y * Real.sin (((n + 1 : ℕ) : ℝ) * y))]
    have hpi : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      semicircleHarmonic_of_le hp₁ (Nat.succ_pos n), semicircleHarmonic_of_le hp₂ (Nat.succ_pos n),
      ← mul_assoc (Real.pi / 2), hpi, one_mul, ← mul_assoc (Real.pi / 2), hpi, one_mul]
  have hprod : (∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), f φ) =
      ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi, f (φ₁, φ₂) := by
    have hf_int := integrableOn_doubleSemicircleLogRealIntegrand
      hμ₁.le hν₁.le hμ₂.le hν₂.le hθ p₁ p₂ hq.le
    rw [show f = fun φ : ℝ × ℝ ↦
        (μ₁ + ν₁ + 2 * r₁ * Real.cos φ.1) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * r₂ * Real.cos φ.2) ^ (p₂ - 1) *
        Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
          ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
        Real.sin φ.1 * Real.sin φ.2 by ext φ; simp only [f, W₁, W₂]; ring,
      Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.setIntegral_prod _ (by simpa only [← Measure.volume_eq_prod ℝ ℝ] using hf_int),
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hreal_eq : (∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
      (μ₁ + ν₁ + 2 * r₁ * Real.cos φ₁) ^ (p₁ - 1) *
      (μ₂ + ν₂ + 2 * r₂ * Real.cos φ₂) ^ (p₂ - 1) *
      Real.log (‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - ((q * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)‖) *
      Real.sin φ₁ * Real.sin φ₂) =
      ∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), f φ := by
    rw [hprod]
    exact intervalIntegral.integral_congr fun φ₁ _ ↦ intervalIntegral.integral_congr fun φ₂ _ ↦ by
      simp only [f, W₁, W₂, u]; ring
  have hsum_val : (∫ φ in (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi), f φ) =
      ∑ n ∈ Finset.range (min p₁ p₂),
        (2 * u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          ((Real.pi / 2) * semicircleHarmonic p₁ (n + 1) μ₁ ν₁) *
          ((Real.pi / 2) * semicircleHarmonic p₂ (n + 1) μ₂ ν₂) := by
    rw [← hhasSum.tsum_eq, tsum_congr hterm]
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hn
    rcases min_le_iff.mp hn with h1 | h2
    · rw [semicircleHarmonic_eq_zero_of_lt hp₁ (by omega) hμ₁.le hν₁.le]; ring
    · rw [semicircleHarmonic_eq_zero_of_lt hp₂ (by omega) hμ₂.le hν₂.le]; ring
  have hIcc : Finset.Icc 1 (min p₁ p₂) =
      (Finset.range (min p₁ p₂)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
  rw [doubleSemicircleLogKernel_eq_realIntegral β μ₁ ν₁ μ₂ ν₂ θ hp₁ hp₂ hθ q,
    hreal_eq, hsum_val, Finset.mul_sum, hIcc, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  rw [semicircleHarmonic_eq_mul_narayanaWalkWeight hp₁ (Nat.succ_pos n) hμ₁.le hν₁.le,
    semicircleHarmonic_eq_mul_narayanaWalkWeight hp₂ (Nat.succ_pos n) hμ₂.le hν₂.le]
  exact doubleSemicircleLogKernel_sum_term p₁ p₂ hβ
    (Real.sq_sqrt (mul_nonneg hμ₁.le hν₁.le))
    (Real.sq_sqrt (mul_nonneg hμ₂.le hν₂.le)) n _ _

/-- Evaluation of `doubleSemicircleLogKernel` for `β ≠ 0`, `μ₁, ν₁, μ₂, ν₂ > 0`, `θ > 0`,
`p₁, p₂ ≥ 1`, and `|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) ≤ 1` as the finite Narayana-weighted sum over
`1 ≤ m ≤ min p₁ p₂`. -/
theorem doubleSemicircleLogKernel_eq_sum
    {β μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hβ : β ≠ 0) (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {q : ℝ} (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      (2 * (p₁ : ℝ) * p₂ / β) *
        ∑ m ∈ Finset.Icc 1 (min p₁ p₂),
          ((q * θ) ^ m / (m : ℝ)) *
            ((μ₁ * ν₁) ^ m * narayanaWalkWeight p₁ m μ₁ ν₁) *
            ((μ₂ * ν₂) ^ m * narayanaWalkWeight p₂ m μ₂ ν₂) := by
  rcases eq_or_lt_of_le hq with h_eq | h_lt
  · let r₁ := Real.sqrt (μ₁ * ν₁)
    let r₂ := Real.sqrt (μ₂ * ν₂)
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    let qn : ℕ → ℝ := fun n ↦ t n * q
    have ht_half : ∀ n : ℕ, 1 / 2 ≤ t n := fun n ↦ by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [t]; linarith
    have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [t]; linarith
    have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 1) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [t] using tendsto_const_nhds.sub hdiv
    have hqn_lim : Filter.Tendsto qn Filter.atTop (𝓝 q) := by
      simpa [qn] using ht_lim.mul tendsto_const_nhds
    have hqn_lt : ∀ n : ℕ, |qn n| * θ * r₁ * r₂ < 1 := fun n ↦ by
      rw [show |qn n| * θ * r₁ * r₂ = t n * (|q| * θ * r₁ * r₂) by
        simp only [qn, abs_mul, abs_of_pos (by linarith [ht_half n] : 0 < t n)]; ring,
        h_eq, mul_one]
      exact ht_lt n
    let F : ℝ → ℝ × ℝ → ℝ := fun q' φ ↦
      (μ₁ + ν₁ + 2 * r₁ * Real.cos φ.1) ^ (p₁ - 1) *
      (μ₂ + ν₂ + 2 * r₂ * Real.cos φ.2) ^ (p₂ - 1) *
      Real.log (‖(1 : ℂ) - ((q' * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
        ‖(1 : ℂ) - ((q' * θ * r₁ * r₂ : ℝ) : ℂ) *
          Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖) *
      Real.sin φ.1 * Real.sin φ.2
    let S : Set (ℝ × ℝ) := Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 Real.pi
    let B : ℝ × ℝ → ℝ := fun φ ↦
      ((μ₁ + ν₁ + 2 * r₁) ^ (p₁ - 1) * (μ₂ + ν₂ + 2 * r₂) ^ (p₂ - 1)) *
        (2 * Real.log 2 + 2 * Real.log Real.pi +
          |Real.log φ.1| + |Real.log (Real.pi - φ.1)| +
          |Real.log (abs (φ.1 - φ.2))| + |Real.log (abs (φ.1 + φ.2 - Real.pi))|)
    have h_bd : ∀ n : ℕ, ∀ᵐ φ ∂volume.restrict S, ‖F (qn n) φ‖ ≤ B φ := fun n ↦ by
      have hu1 : 1 / 2 ≤ |qn n * θ * r₁ * r₂| := by
        rw [show |qn n * θ * r₁ * r₂| = t n * (|q| * θ * r₁ * r₂) by
          simp only [qn, abs_mul, abs_of_pos (by linarith [ht_half n] : 0 < t n),
            abs_of_pos hθ]
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]; ring,
          h_eq, mul_one]
        exact ht_half n
      have hu2 : |qn n * θ * r₁ * r₂| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (hqn_lt n).le
      exact doubleSemicircleLogRealIntegrand_ae_bound hμ₁.le hν₁.le hμ₂.le hν₂.le p₁ p₂ hu1 hu2
    have h_lim : ∀ᵐ φ ∂volume.restrict S,
        Filter.Tendsto (fun n ↦ F (qn n) φ) Filter.atTop (𝓝 (F q φ)) := by
      filter_upwards [ae_Ioo_ne_and_add_ne_pi] with φ hφ
      have hu1 : 1 / 2 ≤ |q * θ * r₁ * r₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), h_eq]
        norm_num
      have hu2 : |q * θ * r₁ * r₂| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), h_eq]
      have hpos := log_ratio_norm_one_sub_exp_bound hu1 hu2 hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2
      have hnum : Continuous fun x : ℝ ↦
          ‖(1 : ℂ) - ((x * θ * r₁ * r₂ : ℝ) : ℂ) *
            Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ := by fun_prop
      have hden : Continuous fun x : ℝ ↦
          ‖(1 : ℂ) - ((x * θ * r₁ * r₂ : ℝ) : ℂ) *
            Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖ := by fun_prop
      have hlog_c : ContinuousAt (fun x : ℝ ↦
          Real.log (‖(1 : ℂ) - ((x * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ.1 + φ.2 : ℝ) : ℂ) * Complex.I)‖ /
            ‖(1 : ℂ) - ((x * θ * r₁ * r₂ : ℝ) : ℂ) *
              Complex.exp (((φ.1 - φ.2 : ℝ) : ℂ) * Complex.I)‖)) q :=
        (hnum.continuousAt.div hden.continuousAt hpos.2.1.ne').log
          (div_pos hpos.1 hpos.2.1).ne'
      have hcont_at : ContinuousAt (fun x : ℝ ↦ F x φ) q :=
        ((continuousAt_const.mul hlog_c).mul continuousAt_const).mul continuousAt_const
      exact hcont_at.tendsto.comp hqn_lim
    have h_int_lim := MeasureTheory.tendsto_integral_of_dominated_convergence B
      (fun n ↦ doubleSemicircleLogRealIntegrand_aestronglyMeasurable μ₁ ν₁ μ₂ ν₂ r₁ r₂
        (qn n * θ * r₁ * r₂) p₁ p₂)
      (integrableOn_doubleSemicircleLogMajorant.const_mul _) h_bd h_lim
    have hK_eq : ∀ q' : ℝ, |q'| * θ * r₁ * r₂ ≤ 1 →
        doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q' =
          (4 * (p₁ : ℝ) * p₂ * r₁ * r₂ / (β * Real.pi ^ 2)) * ∫ φ in S, F q' φ := by
      intro q' hq'
      rw [doubleSemicircleLogKernel_eq_realIntegral β μ₁ ν₁ μ₂ ν₂ θ hp₁ hp₂ hθ q']
      have hF_int := integrableOn_doubleSemicircleLogRealIntegrand
        hμ₁.le hν₁.le hμ₂.le hν₂.le hθ p₁ p₂ hq'
      rw [Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.setIntegral_prod _
          (by simpa only [← Measure.volume_eq_prod ℝ ℝ] using hF_int),
        ← intervalIntegral.integral_of_le Real.pi_pos.le]
      congr 1; refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h_lhs_lim : Filter.Tendsto
        (fun n ↦ doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (qn n)) Filter.atTop
        (𝓝 (doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q)) := by
      simp_rw [fun n ↦ hK_eq (qn n) (hqn_lt n).le, hK_eq q h_eq.le]
      exact tendsto_const_nhds.mul h_int_lim
    have h_rhs_cont : Continuous fun x : ℝ ↦ (2 * (p₁ : ℝ) * p₂ / β) *
        ∑ m ∈ Finset.Icc 1 (min p₁ p₂), ((x * θ) ^ m / (m : ℝ)) *
          ((μ₁ * ν₁) ^ m * narayanaWalkWeight p₁ m μ₁ ν₁) *
          ((μ₂ * ν₂) ^ m * narayanaWalkWeight p₂ m μ₂ ν₂) := by fun_prop
    have h_rhs_lim := h_rhs_cont.continuousAt.tendsto.comp hqn_lim
    rw [show (fun n ↦ doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (qn n)) = _ from
      funext fun n ↦ doubleSemicircleLogKernel_eq_sum_of_lt hβ hμ₁ hν₁ hμ₂ hν₂ hθ hp₁ hp₂
        (hqn_lt n)] at h_lhs_lim
    exact tendsto_nhds_unique h_lhs_lim h_rhs_lim
  · exact doubleSemicircleLogKernel_eq_sum_of_lt hβ hμ₁ hν₁ hμ₂ hν₂ hθ hp₁ hp₂ h_lt

/-- Evaluation of `doubleSemicircleErrKernel` for `μ₁, ν₁, μ₂, ν₂ ≥ 0` and `p₁, p₂ ≥ 1`:
`K_err(κ) = κ θ p₁ p₂ (μ₁ ν₁ W_{p₁, 1}(μ₁, ν₁)) (μ₂ ν₂ W_{p₂, 1}(μ₂, ν₂))`. -/
theorem doubleSemicircleErrKernel_eq
    {μ₁ ν₁ μ₂ ν₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (θ : ℝ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (κ : ℝ) :
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ κ =
      κ * θ * (p₁ : ℝ) * p₂ *
        (μ₁ * ν₁ * narayanaWalkWeight p₁ 1 μ₁ ν₁) *
        (μ₂ * ν₂ * narayanaWalkWeight p₂ 1 μ₂ ν₂) := by
  rw [doubleSemicircleErrKernel_of_le μ₁ ν₁ μ₂ ν₂ θ hp₁ hp₂ κ]
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  let A₁ : ℝ → ℝ := fun φ₁ ↦ (μ₁ + ν₁ + 2 * r₁ * Real.cos φ₁) ^ (p₁ - 1) * Real.sin φ₁ ^ 2
  let A₂ : ℝ → ℝ := fun φ₂ ↦ (μ₂ + ν₂ + 2 * r₂ * Real.cos φ₂) ^ (p₂ - 1) * Real.sin φ₂ ^ 2
  have hinner : ∀ φ₁ : ℝ, (∫ φ₂ in (0 : ℝ)..Real.pi,
      (((μ₁ + ν₁ + 2 * (semicircleParam r₁ φ₁).re) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * (semicircleParam r₂ φ₂).re) ^ (p₂ - 1) : ℝ) : ℂ) *
      (((semicircleParam r₁ φ₁).im : ℂ) ^ 2 / semicircleParam r₁ φ₁) *
      (((semicircleParam r₂ φ₂).im : ℂ) ^ 2 / semicircleParam r₂ φ₂) *
      semicircleParamDeriv r₁ φ₁ * semicircleParamDeriv r₂ φ₂) =
      ((-(r₁ ^ 2 * r₂ ^ 2 * A₁ φ₁) * ∫ φ₂ in (0 : ℝ)..Real.pi, A₂ φ₂ : ℝ) : ℂ) := by
    intro φ₁
    have hc : (∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam r₁ φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam r₂ φ₂).re) ^ (p₂ - 1) : ℝ) : ℂ) *
        (((semicircleParam r₁ φ₁).im : ℂ) ^ 2 / semicircleParam r₁ φ₁) *
        (((semicircleParam r₂ φ₂).im : ℂ) ^ 2 / semicircleParam r₂ φ₂) *
        semicircleParamDeriv r₁ φ₁ * semicircleParamDeriv r₂ φ₂) =
        ∫ φ₂ in (0 : ℝ)..Real.pi, (((-(r₁ ^ 2 * r₂ ^ 2 * A₁ φ₁) * A₂ φ₂ : ℝ)) : ℂ) := by
      refine intervalIntegral.integral_congr fun φ₂ _ ↦ ?_
      rw [semicircleParam_re, semicircleParam_re]
      calc
        _ = (((μ₁ + ν₁ + 2 * (r₁ * Real.cos φ₁)) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (r₂ * Real.cos φ₂)) ^ (p₂ - 1) : ℝ) : ℂ) *
            ((((semicircleParam r₁ φ₁).im : ℂ) ^ 2 / semicircleParam r₁ φ₁) *
              semicircleParamDeriv r₁ φ₁) *
            ((((semicircleParam r₂ φ₂).im : ℂ) ^ 2 / semicircleParam r₂ φ₂) *
              semicircleParamDeriv r₂ φ₂) := by ring
        _ = (((μ₁ + ν₁ + 2 * (r₁ * Real.cos φ₁)) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (r₂ * Real.cos φ₂)) ^ (p₂ - 1) : ℝ) : ℂ) *
            (((r₁ * Real.sin φ₁) ^ 2 : ℝ) : ℂ) * (((r₂ * Real.sin φ₂) ^ 2 : ℝ) : ℂ) *
            (Complex.I * Complex.I) := by
          rw [im_sq_div_semicircleParam_mul_deriv, im_sq_div_semicircleParam_mul_deriv]; ring
        _ = (((-(r₁ ^ 2 * r₂ ^ 2 * A₁ φ₁) * A₂ φ₂ : ℝ)) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast [A₁, A₂]; ring
    rw [hc, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hinner_out : (∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
      (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
        (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₂ - 1) : ℝ) : ℂ) *
      (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
        semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
      (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
        semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
      semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
      semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂) =
      ∫ φ₁ in (0 : ℝ)..Real.pi,
        ((-(r₁ ^ 2 * r₂ ^ 2 * A₁ φ₁) * ∫ φ₂ in (0 : ℝ)..Real.pi, A₂ φ₂ : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun φ₁ _ ↦ hinner φ₁
  rw [hinner_out, intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    show ((Real.pi : ℂ) * Complex.I) ^ 2 = ((-(Real.pi ^ 2) : ℝ) : ℂ) by
      rw [mul_pow, Complex.I_sq]; push_cast; ring]
  have hcast : ((4 * (κ : ℂ) * θ * p₁ * p₂ / ((-(Real.pi ^ 2) : ℝ) : ℂ)) *
      ((-(r₁ ^ 2 * r₂ ^ 2 * ∫ φ₁ in (0 : ℝ)..Real.pi, A₁ φ₁) *
        (∫ φ₂ in (0 : ℝ)..Real.pi, A₂ φ₂) : ℝ) : ℂ)) =
      (((4 * κ * θ * (p₁ : ℝ) * p₂ * r₁ ^ 2 * r₂ ^ 2 / Real.pi ^ 2) *
        (∫ φ₁ in (0 : ℝ)..Real.pi, A₁ φ₁) * (∫ φ₂ in (0 : ℝ)..Real.pi, A₂ φ₂) : ℝ) : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hcast, Complex.ofReal_re]
  have hi (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) {p : ℕ} (hp : 1 ≤ p) :
      (∫ φ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos φ) ^ (p - 1) * Real.sin φ ^ 2) =
      (Real.pi / 2) * narayanaWalkWeight p 1 μ ν := by
    have hsh := semicircleHarmonic_eq_mul_narayanaWalkWeight hp le_rfl hμ hν
    rw [semicircleHarmonic_of_le hp le_rfl, Nat.sub_self, pow_zero, one_mul] at hsh
    have hcongr : (∫ φ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos φ) ^ (p - 1) * Real.sin φ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ (p - 1) *
            Real.sin θ * Real.sin (((1 : ℕ) : ℝ) * θ) :=
      intervalIntegral.integral_congr fun φ _ ↦ by
        simp only [Nat.cast_one, one_mul, sq]; ring
    rw [hcongr, ← hsh]
    field_simp [Real.pi_ne_zero]
  rw [show (∫ φ₁ in (0 : ℝ)..Real.pi, A₁ φ₁) = (Real.pi / 2) * narayanaWalkWeight p₁ 1 μ₁ ν₁ from
      hi μ₁ ν₁ hμ₁ hν₁ hp₁,
    show (∫ φ₂ in (0 : ℝ)..Real.pi, A₂ φ₂) = (Real.pi / 2) * narayanaWalkWeight p₂ 1 μ₂ ν₂ from
      hi μ₂ ν₂ hμ₂ hν₂ hp₂,
    show r₁ ^ 2 = μ₁ * ν₁ from Real.sq_sqrt (mul_nonneg hμ₁ hν₁),
    show r₂ ^ 2 = μ₂ * ν₂ from Real.sq_sqrt (mul_nonneg hμ₂ hν₂)]
  field_simp [Real.pi_ne_zero]; ring

private lemma norm_sub_inv_theta_gt_zero
    {θ q r₁ r₂ : ℝ} (hθ : 0 < θ) (hq : |q| * θ * r₁ * r₂ < 1)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = r₁) (hz₂ : ‖z₂‖ = r₂) :
    ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2 ≠ 0 := by
  have hnorm : ‖(q : ℂ) * z₁ * z₂‖ < ‖(θ⁻¹ : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hθ.le, hz₁, hz₂, ← one_div, lt_div_iff₀ hθ]
    linarith
  exact pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hnorm.ne (congrArg norm h).symm)

/-- Inner circle integrability for the double circle-integral representation whenever
`|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`. -/
theorem circleIntegrable_doubleSemicircleInner
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.sphere (0 : ℂ) (Real.sqrt (μ₁ * ν₁))) :
    CircleIntegrable
      (fun z₂ : ℂ ↦
        (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ * ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
        ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2)
      0 (Real.sqrt (μ₂ * ν₂)) := by
  refine ContinuousOn.circleIntegrable (Real.sqrt_nonneg _) ?_
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun z₂ hz₂ ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hz₁ hz₂
  exact norm_sub_inv_theta_gt_zero hθ hq hz₁ hz₂

/-- Outer circle integrability for the double circle-integral representation whenever
`|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`. -/
theorem circleIntegrable_doubleSemicircleOuter
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    CircleIntegrable
      (fun z₁ : ℂ ↦ ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
        (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ * ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
        ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2)
      0 (Real.sqrt (μ₁ * ν₁)) := by
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  refine ContinuousOn.circleIntegrable (Real.sqrt_nonneg _) fun z₁ hz₁ ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hz₁
  have hgap : 0 < θ⁻¹ - |q| * r₁ * r₂ := by
    have : |q| * r₁ * r₂ < θ⁻¹ := by rw [← one_div, lt_div_iff₀ hθ]; linarith
    linarith
  let bound_c : ℝ := r₂ * (μ₁ + ν₁ + 2 * r₁) ^ p₁ * (μ₂ + ν₂ + 2 * r₂) ^ p₂ *
    (θ⁻¹ - |q| * r₁ * r₂)⁻¹ ^ 2
  have hcont_unfold : ContinuousWithinAt
      (fun z : ℂ ↦ ∫ φ₂ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 r₂) φ₂ *
          ((((μ₁ + ν₁ + 2 * z.re : ℝ) : ℂ) ^ p₁ *
            ((μ₂ + ν₂ + 2 * (circleMap 0 r₂ φ₂).re : ℝ) : ℂ) ^ p₂) /
            ((θ⁻¹ : ℂ) - (q : ℂ) * z * circleMap 0 r₂ φ₂) ^ 2))
      (Metric.sphere (0 : ℂ) r₁) z₁ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ bound_c) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hcont_z : Continuous fun φ₂ : ℝ ↦
          deriv (circleMap 0 r₂) φ₂ *
            ((((μ₁ + ν₁ + 2 * z.re : ℝ) : ℂ) ^ p₁ *
              ((μ₂ + ν₂ + 2 * (circleMap 0 r₂ φ₂).re : ℝ) : ℂ) ^ p₂) /
              ((θ⁻¹ : ℂ) - (q : ℂ) * z * circleMap 0 r₂ φ₂) ^ 2) := by
        simp_rw [deriv_circleMap]
        refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) ?_)
        intro φ₂
        have hcm₂ : ‖circleMap 0 r₂ φ₂‖ = Real.sqrt (μ₂ * ν₂) := by
          rw [norm_circleMap_zero, abs_of_nonneg hr₂]
        exact norm_sub_inv_theta_gt_zero hθ hq hz hcm₂
      exact hcont_z.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine Filter.Eventually.of_forall fun φ₂ _ ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hcm₂ : ‖circleMap 0 r₂ φ₂‖ = r₂ := by
        simpa [dist_zero_right] using circleMap_mem_sphere 0 hr₂ φ₂
      have hd : ‖deriv (circleMap 0 r₂) φ₂‖ = r₂ := by
        simp [deriv_circleMap, abs_of_nonneg hr₂]
      have hden : θ⁻¹ - |q| * r₁ * r₂ ≤
          ‖(θ⁻¹ : ℂ) - (q : ℂ) * z * circleMap 0 r₂ φ₂‖ := by
        have hqnorm : ‖(q : ℂ) * z * circleMap 0 r₂ φ₂‖ = |q| * r₁ * r₂ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, hcm₂]
        calc
          θ⁻¹ - |q| * r₁ * r₂
              = ‖(θ⁻¹ : ℂ)‖ - ‖(q : ℂ) * z * circleMap 0 r₂ φ₂‖ := by
                rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hθ.le, hqnorm]
          _ ≤ _ := norm_sub_norm_le _ _
      have hinv : ‖((θ⁻¹ : ℂ) - (q : ℂ) * z * circleMap 0 r₂ φ₂) ^ 2‖⁻¹ ≤
          (θ⁻¹ - |q| * r₁ * r₂)⁻¹ ^ 2 := by
        rw [norm_pow, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hgap hden) 2
      rw [norm_mul, norm_div, norm_mul, hd, div_eq_mul_inv]
      calc
        r₂ * (‖((μ₁ + ν₁ + 2 * z.re : ℝ) : ℂ) ^ p₁‖ *
            ‖((μ₂ + ν₂ + 2 * (circleMap 0 r₂ φ₂).re : ℝ) : ℂ) ^ p₂‖ *
            ‖((θ⁻¹ : ℂ) - (q : ℂ) * z * circleMap 0 r₂ φ₂) ^ 2‖⁻¹)
            ≤ r₂ * ((μ₁ + ν₁ + 2 * r₁) ^ p₁ * (μ₂ + ν₂ + 2 * r₂) ^ p₂ *
              (θ⁻¹ - |q| * r₁ * r₂)⁻¹ ^ 2) := by
              gcongr
              · exact norm_add_two_re_pow_le hμ₁ hν₁ p₁ hz
              · exact norm_add_two_re_pow_le hμ₂ hν₂ p₂ hcm₂
        _ = bound_c := by ring
    · refine Filter.Eventually.of_forall fun φ₂ _ ↦ ?_
      refine ContinuousWithinAt.mul continuousWithinAt_const
        (ContinuousWithinAt.div (Continuous.continuousWithinAt (by fun_prop))
          (Continuous.continuousWithinAt (by fun_prop)) ?_)
      have hcm₂ : ‖circleMap 0 r₂ φ₂‖ = r₂ := by
        simpa [dist_zero_right] using circleMap_mem_sphere 0 hr₂ φ₂
      exact norm_sub_inv_theta_gt_zero hθ hq hz₁ hcm₂
  simpa only [circleIntegral, smul_eq_mul] using hcont_unfold

private lemma doubleCircleIntegral_inv_sub_sq_hasSum
    {μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hμ₁ : 0 ≤ μ₁) (hν₁ : 0 ≤ ν₁) (hμ₂ : 0 ≤ μ₂) (hν₂ : 0 ≤ ν₂)
    (hθ : 0 < θ) (p₁ p₂ : ℕ) {q : ℝ}
    (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    HasSum
      (fun m : ℕ ↦ ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) *
        (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)),
          ((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ * z₁ ^ m) *
        (∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
          ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂ * z₂ ^ m))
      (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)), ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
        (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ *
          ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
        ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2) := by
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  let ρ := |q| * θ * r₁ * r₂
  have hρ_nn : 0 ≤ ρ := by positivity
  let P₁ : ℂ → ℂ := fun z₁ ↦ ((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁
  let P₂ : ℂ → ℂ := fun z₂ ↦ ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂
  let M₁ : ℝ := (μ₁ + ν₁ + 2 * r₁) ^ p₁
  let M₂ : ℝ := (μ₂ + ν₂ + 2 * r₂) ^ p₂
  have hnorm_m (m : ℕ) : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hqθ : ‖(q : ℂ) * θ‖ = |q| * θ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hθ.le]
  have hseries : ∀ z₁ ∈ Metric.sphere (0 : ℂ) r₁, ∀ z₂ ∈ Metric.sphere (0 : ℂ) r₂,
      HasSum
        (fun m : ℕ ↦ ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) * z₁ ^ m * z₂ ^ m)
        (1 / ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2) := by
    intro z₁ hz₁ z₂ hz₂
    rw [Metric.mem_sphere, dist_zero_right] at hz₁ hz₂
    have hw : ‖((q * θ : ℝ) : ℂ) * z₁ * z₂‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz₁, hz₂, abs_mul,
        abs_of_pos hθ]
      exact hq
    have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hw).mul_left ((θ : ℂ) ^ 2)
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
    have heq : (θ : ℂ) ^ 2 * (1 / (1 - ((q * θ : ℝ) : ℂ) * z₁ * z₂) ^ 2) =
        1 / ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2 := by
      push_cast; field_simp [hθc]
    rw [heq] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [Nat.choose_one_right, mul_pow, mul_pow]; push_cast; ring
  have hsum_bd : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * ρ ^ m :=
    (summable_choose_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hρ_nn]; exact hq)).congr fun m ↦ by
      rw [Nat.choose_one_right]; push_cast; ring
  have hinner_sum : ∀ z₁ ∈ Metric.sphere (0 : ℂ) r₁,
      HasSum
        (fun m : ℕ ↦ ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m) * P₁ z₁ * z₁ ^ m) *
          ∮ z₂ in C(0, r₂), P₂ z₂ * z₂ ^ m)
        (∮ z₂ in C(0, r₂), P₁ z₁ * P₂ z₂ / ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2) := by
    intro z₁ hz₁
    have hz₁' : ‖z₁‖ = r₁ := by rwa [Metric.mem_sphere, dist_zero_right] at hz₁
    have hP₁ : ‖P₁ z₁‖ ≤ M₁ := norm_add_two_re_pow_le hμ₁ hν₁ p₁ hz₁'
    let F₂ : ℕ → ℝ → ℂ := fun m φ₂ ↦
      deriv (circleMap 0 r₂) φ₂ *
        (P₁ z₁ * P₂ (circleMap 0 r₂ φ₂) *
          (((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) * z₁ ^ m *
            (circleMap 0 r₂ φ₂) ^ m))
    let c₂ : ℕ → ℝ := fun m ↦ r₂ * M₁ * M₂ * θ ^ 2 * (((m : ℝ) + 1) * ρ ^ m)
    have hs₂ : HasSum (fun m : ℕ ↦ ∫ φ₂ in (0 : ℝ)..2 * Real.pi, F₂ m φ₂)
        (∫ φ₂ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r₂) φ₂ *
          (P₁ z₁ * P₂ (circleMap 0 r₂ φ₂) /
            ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * circleMap 0 r₂ φ₂) ^ 2)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ ↦ c₂ m)
        (fun m ↦ Continuous.aestronglyMeasurable (by simp only [F₂, deriv_circleMap]; fun_prop))
        (fun m ↦ Filter.Eventually.of_forall fun φ₂ _ ↦ ?_)
        (Filter.Eventually.of_forall fun _ _ ↦ hsum_bd.mul_left _)
        (intervalIntegrable_const (c := ∑' m : ℕ, c₂ m))
        (Filter.Eventually.of_forall fun φ₂ _ ↦ ?_)
      · have hcm₂ : ‖circleMap 0 r₂ φ₂‖ = r₂ := by
          simpa [dist_zero_right] using circleMap_mem_sphere 0 hr₂ φ₂
        have hP₂' : ‖P₂ (circleMap 0 r₂ φ₂)‖ ≤ M₂ := norm_add_two_re_pow_le hμ₂ hν₂ p₂ hcm₂
        have hd₂ : ‖deriv (circleMap 0 r₂) φ₂‖ = r₂ := by
          simp [deriv_circleMap, abs_of_nonneg hr₂]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          hd₂, norm_pow (θ : ℂ), norm_pow ((q : ℂ) * θ), norm_pow z₁, norm_pow (circleMap 0 r₂ φ₂),
          hz₁', hcm₂, Complex.norm_real, Real.norm_of_nonneg hθ.le, hnorm_m, hqθ]
        calc
          r₂ * (‖P₁ z₁‖ * ‖P₂ (circleMap 0 r₂ φ₂)‖ *
              (θ ^ 2 * ((m : ℝ) + 1) * (|q| * θ) ^ m * r₁ ^ m * r₂ ^ m))
              ≤ r₂ * (M₁ * M₂ * (θ ^ 2 * ((m : ℝ) + 1) * (|q| * θ) ^ m * r₁ ^ m * r₂ ^ m)) := by
                gcongr
          _ = c₂ m := by simp only [c₂, ρ, mul_pow]; ring
      · have hs := (hseries z₁ hz₁ (circleMap 0 r₂ φ₂) (circleMap_mem_sphere 0 hr₂ φ₂)).mul_left
          (deriv (circleMap 0 r₂) φ₂ * (P₁ z₁ * P₂ (circleMap 0 r₂ φ₂)))
        convert hs using 1
        · ext m; simp only [F₂]; ring
        · rw [← mul_div_assoc, mul_one_div]
    simp only [circleIntegral, smul_eq_mul] at hs₂ ⊢
    refine hs₂.congr_fun fun m ↦ ?_
    have hf : (fun φ₂ : ℝ ↦ deriv (circleMap 0 r₂) φ₂ * (P₁ z₁ * P₂ (circleMap 0 r₂ φ₂) *
          ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * (q * θ : ℂ) ^ m * z₁ ^ m * (circleMap 0 r₂ φ₂) ^ m))) =
        fun φ₂ ↦ ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * (q * θ : ℂ) ^ m * P₁ z₁ * z₁ ^ m) *
          (deriv (circleMap 0 r₂) φ₂ * (P₂ (circleMap 0 r₂ φ₂) * (circleMap 0 r₂ φ₂) ^ m)) := by
      ext φ₂; ring
    rw [hf, intervalIntegral.integral_const_mul]
  let I₂ : ℕ → ℂ := fun m ↦ ∮ z₂ in C(0, r₂), P₂ z₂ * z₂ ^ m
  have hI₂_bd : ∀ m : ℕ, ‖I₂ m‖ ≤ 2 * Real.pi * r₂ * M₂ * r₂ ^ m := fun m ↦ by
    refine (circleIntegral.norm_integral_le_of_norm_le_const (C := M₂ * r₂ ^ m) hr₂
      fun z₂ hz₂ ↦ ?_).trans_eq (by ring)
    have hz₂' : ‖z₂‖ = r₂ := by rwa [Metric.mem_sphere, dist_zero_right] at hz₂
    rw [norm_mul, norm_pow z₂ m, hz₂']
    exact mul_le_mul_of_nonneg_right
      (norm_add_two_re_pow_le hμ₂ hν₂ p₂ hz₂') (pow_nonneg hr₂ _)
  let F₁ : ℕ → ℝ → ℂ := fun m φ₁ ↦
    deriv (circleMap 0 r₁) φ₁ *
      ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m) *
        P₁ (circleMap 0 r₁ φ₁) * (circleMap 0 r₁ φ₁) ^ m * I₂ m)
  let c₁ : ℕ → ℝ := fun m ↦ r₁ * θ ^ 2 * (2 * Real.pi * r₂ * M₁ * M₂) * (((m : ℝ) + 1) * ρ ^ m)
  have hs₁ : HasSum (fun m : ℕ ↦ ∫ φ₁ in (0 : ℝ)..2 * Real.pi, F₁ m φ₁)
      (∫ φ₁ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r₁) φ₁ *
        ∮ z₂ in C(0, r₂), P₁ (circleMap 0 r₁ φ₁) * P₂ z₂ /
          ((θ⁻¹ : ℂ) - (q : ℂ) * circleMap 0 r₁ φ₁ * z₂) ^ 2) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ ↦ c₁ m)
      (fun m ↦ Continuous.aestronglyMeasurable (by simp only [F₁, deriv_circleMap]; fun_prop))
      (fun m ↦ Filter.Eventually.of_forall fun φ₁ _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hsum_bd.mul_left _)
      (intervalIntegrable_const (c := ∑' m : ℕ, c₁ m))
      (Filter.Eventually.of_forall fun φ₁ _ ↦ ?_)
    · have hcm₁ : ‖circleMap 0 r₁ φ₁‖ = r₁ := by
        simpa [dist_zero_right] using circleMap_mem_sphere 0 hr₁ φ₁
      have hP₁' : ‖P₁ (circleMap 0 r₁ φ₁)‖ ≤ M₁ := norm_add_two_re_pow_le hμ₁ hν₁ p₁ hcm₁
      have hd₁ : ‖deriv (circleMap 0 r₁) φ₁‖ = r₁ := by
        simp [deriv_circleMap, abs_of_nonneg hr₁]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        hd₁, norm_pow (θ : ℂ), norm_pow ((q : ℂ) * θ), norm_pow (circleMap 0 r₁ φ₁),
        hcm₁, Complex.norm_real, Real.norm_of_nonneg hθ.le, hnorm_m, hqθ]
      calc
        r₁ * (θ ^ 2 * ((m : ℝ) + 1) * (|q| * θ) ^ m *
            ‖P₁ (circleMap 0 r₁ φ₁)‖ * r₁ ^ m * ‖I₂ m‖)
            ≤ r₁ * (θ ^ 2 * ((m : ℝ) + 1) * (|q| * θ) ^ m * M₁ * r₁ ^ m *
              (2 * Real.pi * r₂ * M₂ * r₂ ^ m)) := by gcongr; exact hI₂_bd m
        _ = c₁ m := by simp only [c₁, ρ, mul_pow]; ring
    · exact ((hinner_sum (circleMap 0 r₁ φ₁) (circleMap_mem_sphere 0 hr₁ φ₁)).mul_left
        (deriv (circleMap 0 r₁) φ₁)).congr_fun fun m ↦ by simp only [F₁, I₂]
  simp only [circleIntegral, smul_eq_mul] at hs₁ ⊢
  refine hs₁.congr_fun fun m ↦ ?_
  have hf : (fun φ₁ : ℝ ↦ deriv (circleMap 0 r₁) φ₁ *
        ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * (q * θ : ℂ) ^ m *
          P₁ (circleMap 0 r₁ φ₁) * (circleMap 0 r₁ φ₁) ^ m * I₂ m)) =
      fun φ₁ ↦ ((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * (q * θ : ℂ) ^ m *
          (∫ φ₂ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 r₂) φ₂ *
            (P₂ (circleMap 0 r₂ φ₂) * (circleMap 0 r₂ φ₂) ^ m))) *
        (deriv (circleMap 0 r₁) φ₁ * (P₁ (circleMap 0 r₁ φ₁) * (circleMap 0 r₁ φ₁) ^ m)) := by
    ext φ₁; simp only [I₂, circleIntegral, smul_eq_mul]; ring
  rw [hf, intervalIntegral.integral_const_mul]; ring

/-- Double full-circle `circleIntegral` representation of `(doubleSemicircleLogKernel ... : ℂ)`
for `β ≠ 0`, `μ₁, ν₁, μ₂, ν₂ > 0`, `θ > 0`, `p₁, p₂ ≥ 1`, and
`|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`. -/
theorem doubleCircleIntegral_eq_doubleSemicircleLogKernel
    {β μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hβ : β ≠ 0) (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {q : ℝ} (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2)) *
      (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)), ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
        (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ *
          ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
        ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2) =
      (doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q : ℂ) := by
  let r₁ := Real.sqrt (μ₁ * ν₁)
  let r₂ := Real.sqrt (μ₂ * ν₂)
  have hscaled := (doubleCircleIntegral_inv_sub_sq_hasSum
    hμ₁.le hν₁.le hμ₂.le hν₂.le hθ p₁ p₂ hq).mul_left
    (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2))
  have hterm_eq : ∀ m : ℕ,
      (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2)) *
        (((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) *
          (∮ z₁ in C(0, r₁), ((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ * z₁ ^ m) *
          (∮ z₂ in C(0, r₂), ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂ * z₂ ^ m)) =
      (((2 * (p₁ : ℝ) * p₂ / β) * ((q * θ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
        ((μ₁ * ν₁) ^ (m + 1) * narayanaWalkWeight p₁ (m + 1) μ₁ ν₁) *
        ((μ₂ * ν₂) ^ (m + 1) * narayanaWalkWeight p₂ (m + 1) μ₂ ν₂) : ℝ) : ℂ) := by
    intro m
    rw [circleIntegral_add_two_re_pow_mul_pow hp₁ m hμ₁.le hν₁.le,
      circleIntegral_add_two_re_pow_mul_pow hp₂ m hμ₂.le hν₂.le,
      semicircleHarmonic_eq_mul_narayanaWalkWeight hp₁ (Nat.succ_pos m) hμ₁.le hν₁.le,
      semicircleHarmonic_eq_mul_narayanaWalkWeight hp₂ (Nat.succ_pos m) hμ₂.le hν₂.le]
    have hr₁pow : r₁ ^ (m + 2) * r₁ ^ m = (μ₁ * ν₁) ^ (m + 1) := by
      rw [← pow_add, show m + 2 + m = 2 * (m + 1) by ring, pow_mul,
        Real.sq_sqrt (mul_nonneg hμ₁.le hν₁.le)]
    have hr₂pow : r₂ ^ (m + 2) * r₂ ^ m = (μ₂ * ν₂) ^ (m + 1) := by
      rw [← pow_add, show m + 2 + m = 2 * (m + 1) by ring, pow_mul,
        Real.sq_sqrt (mul_nonneg hμ₂.le hν₂.le)]
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hm1c : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos m).ne'
    calc
      (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2)) *
          (((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) *
            (Complex.I * ((2 * Real.pi * (p₁ : ℝ) * r₁ ^ (m + 2) / ((m : ℝ) + 1) *
              (r₁ ^ m * narayanaWalkWeight p₁ (m + 1) μ₁ ν₁) : ℝ) : ℂ)) *
            (Complex.I * ((2 * Real.pi * (p₂ : ℝ) * r₂ ^ (m + 2) / ((m : ℝ) + 1) *
              (r₂ ^ m * narayanaWalkWeight p₂ (m + 1) μ₂ ν₂) : ℝ) : ℂ)))
          = (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2)) *
              (((θ : ℂ) ^ 2 * ((m : ℂ) + 1) * ((q * θ : ℂ) ^ m)) *
                ((2 * Real.pi * (p₁ : ℝ) * (r₁ ^ (m + 2) * r₁ ^ m) / ((m : ℝ) + 1) *
                  narayanaWalkWeight p₁ (m + 1) μ₁ ν₁ : ℝ) : ℂ) *
                ((2 * Real.pi * (p₂ : ℝ) * (r₂ ^ (m + 2) * r₂ ^ m) / ((m : ℝ) + 1) *
                  narayanaWalkWeight p₂ (m + 1) μ₂ ν₂ : ℝ) : ℂ)) *
              (Complex.I * Complex.I) := by push_cast; ring
      _ = _ := by
        rw [Complex.I_mul_I, hr₁pow, hr₂pow]; push_cast; field_simp [hθc, hβc, hpic, hm1c]; ring
  rw [← hscaled.tsum_eq, tsum_congr hterm_eq,
    tsum_eq_sum (s := Finset.range (min p₁ p₂)) fun m hm ↦ ?_]
  · have hIcc : Finset.Icc 1 (min p₁ p₂) =
        (Finset.range (min p₁ p₂)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
    rw [doubleSemicircleLogKernel_eq_sum hβ hμ₁ hν₁ hμ₂ hν₂ hθ hp₁ hp₂ hq.le,
      hIcc, Finset.sum_map]
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    push_cast
    ring
  · rw [Finset.mem_range, not_lt] at hm
    rcases min_le_iff.mp hm with h1 | h2
    · rw [narayanaWalkWeight_eq_zero_of_lt (by omega : p₁ < m + 1)]; simp
    · rw [narayanaWalkWeight_eq_zero_of_lt (by omega : p₂ < m + 1)]; simp

/-- Real `.re` form of the double full-circle `circleIntegral` representation of
`doubleSemicircleLogKernel` for `β ≠ 0`, `μ₁, ν₁, μ₂, ν₂ > 0`, `θ > 0`, `p₁, p₂ ≥ 1`, and
`|q| * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`. -/
theorem doubleSemicircleLogKernel_eq_circleIntegral
    {β μ₁ ν₁ μ₂ ν₂ θ : ℝ} (hβ : β ≠ 0) (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {q : ℝ} (hq : |q| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ q =
      -(q * θ⁻¹ / (2 * β * Real.pi ^ 2)) *
        (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)), ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
          (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ *
            ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
          ((θ⁻¹ : ℂ) - (q : ℂ) * z₁ * z₂) ^ 2).re := by
  have h := congrArg Complex.re
    (doubleCircleIntegral_eq_doubleSemicircleLogKernel hβ hμ₁ hν₁ hμ₂ hν₂ hθ hp₁ hp₂ hq)
  rw [Complex.ofReal_re,
    show (-((q : ℂ) * (θ⁻¹ : ℂ)) / (2 * (β : ℂ) * (Real.pi : ℂ) ^ 2)) =
      ((-(q * θ⁻¹ / (2 * β * Real.pi ^ 2)) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul] at h
  exact h.symm

end DoubleSemicircleKernel

end ProbabilityTheory
