/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Fourier.SharpHausdorffYoung.GaussianHypercontractivity
import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Beckner's Sharp One-Dimensional Hausdorff–Young Inequality

This module provides Beckner's (1975) sharp one-dimensional Hausdorff–Young inequality on `ℝ`
for `1 < p ≤ 2` and Hölder conjugate exponent `p' = p.conjExponent`:
$$\|\mathcal{F}f\|_{L^{p'}(\mathbb{R})} \le C_p \|f\|_{L^p(\mathbb{R})}, \qquad
  C_p = \left(\frac{p^{1/p}}{(p')^{1/p'}}\right)^{1/2} = \mathrm{becknerYoungConst}(p),$$
together with the Schwartz-space variant and exact equality on the centered Gaussian
$g(x) = e^{-x^2}$.

The `L^p(ℝ)` and `L¹(ℝ)` inequalities are specialized directly from the full-range (`1 ≤ p ≤ 2`)
theorems in `PaperLib.Analysis.Fourier.SharpHausdorffYoung.GaussianHypercontractivity`.

## Main declarations

* `MeasureTheory.norm_fourierTransformLp_real_le_becknerYoungConst`: operator norm bound
  `‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal` for `1 < p ≤ 2`.
* `MeasureTheory.eLpNorm_fourierTransformLp_real_le_becknerYoungConst`: `eLpNorm` bound
  `eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤`
  `ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`.
* `MeasureTheory.Integrable.eLpNorm_fourier_real_le_becknerYoungConst`: pointwise Fourier integral
  `eLpNorm` bound for integrable functions `f : ℝ → ℂ`.
* `SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst`: sharp Hausdorff–Young `eLpNorm` bound
  for Schwartz functions `φ : 𝓢(ℝ, ℂ)`.
* `SchwartzMap.eLpNorm_fourier_gaussian_real_eq_becknerYoungConst`: exact equality on the centered
  Gaussian `SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one`.

## References

* Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, Altyn Urynbassarova, *Quadratic phase
  wave packet transform*, arXiv:2202.12942 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MeasureTheory

/-- **Beckner's sharp 1D Hausdorff–Young `eLpNorm` inequality on `L^p(ℝ)`**: for `1 < p ≤ 2`
and any `f ∈ L^p(ℝ)`, `eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_real_le_becknerYoungConst {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume :=
  @eLpNorm_fourierTransformLp_oneDim_le_becknerYoungConst p ⟨hp₁.le⟩ hp₂ f

/-- **Beckner's sharp 1D Hausdorff–Young operator norm bound on `L^p(ℝ)`**: for `1 < p ≤ 2`,
`‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal`. -/
theorem norm_fourierTransformLp_real_le_becknerYoungConst {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal :=
  @norm_fourierTransformLp_oneDim_le_becknerYoungConst p ⟨hp₁.le⟩ hp₂

/-- **Beckner's sharp 1D Hausdorff–Young inequality for integrable functions**: for `1 < p ≤ 2`
and `f ∈ L^1(ℝ, ℂ)`, `eLpNorm (𝓕 f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_real_le_becknerYoungConst {f : ℝ → ℂ} (hf : Integrable f)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume :=
  hf.eLpNorm_fourier_oneDim_le_becknerYoungConst hp₁.le hp₂

end MeasureTheory

namespace SchwartzMap

/-- **Beckner's sharp 1D Hausdorff–Young inequality on Schwartz space**: for `1 < p ≤ 2` and any
`φ : 𝓢(ℝ, ℂ)`, `eLpNorm (𝓕 (φ : ℝ → ℂ)) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm φ p volume`. -/
theorem eLpNorm_fourier_real_le_becknerYoungConst (φ : 𝓢(ℝ, ℂ)) {p : ℝ≥0∞}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 (φ : ℝ → ℂ)) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm φ p volume :=
  φ.integrable.eLpNorm_fourier_oneDim_le_becknerYoungConst hp₁.le hp₂

/-- **Gaussian sharpness of Beckner's 1D Hausdorff–Young inequality**: for every `1 < p ≤ 2`,
the centered Gaussian $g(x) = e^{-x^2}$ achieves exact equality in Beckner's sharp inequality. -/
theorem eLpNorm_fourier_gaussian_real_eq_becknerYoungConst {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 (gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one : ℝ → ℂ)) p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal) *
        eLpNorm (gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one) p volume := by
  let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one
  have hp₀_gt : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne).mpr hp₁
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans hp₀_gt
  have hconj : p.HolderConjugate p.conjExponent := .conjExponent hp₁.le
  have hq_ne_top : p.conjExponent ≠ ∞ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one p.conjExponent p).mpr hp₁.ne'
  have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal hp₀_gt
  set p₀ : ℝ := p.toReal; set q₀ : ℝ := p.conjExponent.toReal
  have hq₀_pos : 0 < q₀ := hconj_real.symm.pos
  rw [← ofReal_lpNorm (g.memLp p (zero_lt_one.trans hp₁).ne' volume),
    ← ofReal_lpNorm (by
      rw [← fourier_coe]; exact (𝓕 g).memLp p.conjExponent hconj.symm.pos.ne' volume),
    lpNorm_eq_integral_norm_rpow_toReal (zero_lt_one.trans hp₁).ne'
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne g.continuous.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hconj.symm.pos.ne' hq_ne_top
      (by rw [← fourier_coe]; exact (𝓕 g).continuous.aestronglyMeasurable),
    ← ENNReal.ofReal_mul (becknerYoungConst_pos hp₀_gt).le]
  change ENNReal.ofReal ((∫ ξ : ℝ, ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ q₀) ^ q₀⁻¹) =
    ENNReal.ofReal (becknerYoungConst p₀ * (∫ x : ℝ, ‖g x‖ ^ p₀) ^ p₀⁻¹)
  congr 1
  rw [show (fun x : ℝ ↦ ‖g x‖ ^ p₀) = fun x : ℝ ↦ Real.exp (-p₀ * x ^ 2) by
      ext x; dsimp only [g]; rw [gaussian_apply, Complex.norm_exp,
        show (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2).re = -x ^ 2 by
          rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, neg_one_mul, Complex.neg_re,
            Complex.ofReal_re], ← Real.exp_mul]; congr 1; ring,
    integral_gaussian p₀, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * p₀⁻¹ = 1 / (2 * p₀) by ring,
    show (fun ξ : ℝ ↦ ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ q₀) =
        fun ξ : ℝ ↦ Real.pi ^ (q₀ / 2) * Real.exp (-(q₀ * Real.pi ^ 2) * ξ ^ 2) by
      ext ξ; dsimp only [g]
      rw [← fourier_coe, fourier_gaussian_real_apply (E := ℝ) zero_lt_one ξ,
        gaussian_apply, Module.finrank_self, Nat.cast_one, div_one, div_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
        Complex.norm_exp,
        show (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2).re = -Real.pi ^ 2 * ξ ^ 2 by
          rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re],
        Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_mul]; congr 2 <;> ring,
    integral_const_mul, integral_gaussian (q₀ * Real.pi ^ 2),
    Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul Real.pi_pos.le,
    show Real.sqrt (Real.pi / (q₀ * Real.pi ^ 2)) ^ q₀⁻¹ =
        Real.pi ^ (-(1 / (2 * q₀))) * q₀ ^ (-(1 / (2 * q₀))) by
      rw [(show Real.pi / (q₀ * Real.pi ^ 2) = (Real.pi * q₀)⁻¹ by
          field_simp [Real.pi_ne_zero, hq₀_pos.ne']), Real.sqrt_eq_rpow,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul (by positivity), Real.mul_rpow Real.pi_pos.le hq₀_pos.le]
      congr 1 <;> (congr 1; ring), ← mul_assoc, ← Real.rpow_add Real.pi_pos,
    show q₀ / 2 * q₀⁻¹ + -(1 / (2 * q₀)) = 1 / (2 * p₀) by
      have hinv := hconj_real.inv_add_inv_eq_one
      field_simp [hp₀_pos.ne', hq₀_pos.ne'] at hinv ⊢; linear_combination -hinv,
    becknerYoungConst_eq_of_holderConjugate hconj_real, Real.sqrt_eq_rpow,
    Real.div_rpow (Real.rpow_nonneg hp₀_pos.le _) (Real.rpow_nonneg hq₀_pos.le _),
    ← Real.rpow_mul hp₀_pos.le, ← Real.rpow_mul hq₀_pos.le,
    Real.div_rpow Real.pi_pos.le hp₀_pos.le, div_eq_mul_inv (p₀ ^ _), ← Real.rpow_neg hq₀_pos.le,
    div_eq_mul_inv (Real.pi ^ _), ← Real.rpow_neg hp₀_pos.le,
    show Real.pi ^ (1 / (2 * p₀)) * q₀ ^ (-(1 / (2 * q₀))) = Real.pi ^ (1 / (2 * p₀)) *
        ((p₀ ^ (1 / p₀ * (1 / 2)) * p₀ ^ (-(1 / (2 * p₀)))) * q₀ ^ (-(1 / q₀ * (1 / 2)))) by
      rw [← Real.rpow_add hp₀_pos, show 1 / p₀ * (1 / 2) + -(1 / (2 * p₀)) = 0 by ring,
        Real.rpow_zero, one_mul, show 1 / q₀ * (1 / 2) = 1 / (2 * q₀) by ring]]; ring

end SchwartzMap
