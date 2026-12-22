/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MellinTransform.Strip
public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import PaperLib.Probability.Distributions.GammaProduct
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Cumulative Distribution Function, Meijer-$G$ Inversion, and Large-Shape Limit of Product Gamma

This module establishes the cumulative distribution function (CDF) theory for the product
`P = X * Y` of two independent standard Gamma random variables `X ∼ gammaMeasure a 1` and
`Y ∼ gammaMeasure b 1` (`0 < a`, `0 < b`, law `gammaProductMeasure a b`):

1. **Integral CDF and Meijer-$G$ contour representation**:
   `cdf_gammaProductMeasure_eq_integral` and `cdf_gammaProductMeasure_eq_meijerG`,
   identifying `cdf (gammaProductMeasure a b) x` with
   `(Real.Gamma a * Real.Gamma b)⁻¹ * Real.meijerG 2 1 ![1] ![a, b, 0] x` from
   `PaperLib.Analysis.SpecialFunctions.MeijerG`.
2. **Large-shape Gamma convergence**: `tendsto_cdf_gammaProductMeasure_mul_atTop` and
   `tendsto_cdf_gammaProductMeasure_mul_atTop_regularizedGamma`, showing that as `a → ∞` with
   `b > 0` and `y ∈ ℝ`, `cdf (gammaProductMeasure a b) (a * y) → cdf (gammaMeasure b 1) y =
   TauCeti.regularizedGamma b y`.
3. **Positivity witness**: `gammaProductPDFReal_one_one_one_pos`.

## Main declarations

- `ProbabilityTheory.cdf_gammaProductMeasure_eq_integral`,
  `ProbabilityTheory.cdf_gammaProductMeasure_eq_meijerG`.
- `ProbabilityTheory.tendsto_cdf_gammaProductMeasure_mul_atTop`,
  `ProbabilityTheory.tendsto_cdf_gammaProductMeasure_mul_atTop_regularizedGamma`.
- `ProbabilityTheory.gammaProductPDFReal_one_one_one_pos`.

## References

* Thanh Luan Nguyen, Georges Kaddoum, Tri Nhu Do, Zygmunt J. Haas, *Ground-to-UAV and
  RIS-assisted UAV-to-Ground Communication Under Channel Aging: Statistical Characterization and
  Outage Performance*, arXiv:2408.00600 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-- Cumulative distribution function of `gammaProductMeasure a b` (`0 < a`, `0 < b`) as the
integral of `gammaProductPDFReal a b` over `(0, x]` (and `0` for `x ≤ 0`). -/
theorem cdf_gammaProductMeasure_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cdf (gammaProductMeasure a b) x =
      if x ≤ 0 then 0 else ∫ t in Ioc 0 x, gammaProductPDFReal a b t := by
  have : IsProbabilityMeasure (gammaProductMeasure a b) :=
    isProbabilityMeasure_gammaProductMeasure ha hb
  rw [cdf_eq_real]
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, gammaProductMeasure_eq_withDensity ha hb]
    have hm := TauCeti.MeasureTheory.measureReal_withDensity_ofReal (μ := volume) (s := Iic x)
      (ae_of_all _ (gammaProductPDFReal_nonneg a b)) measurableSet_Iic.nullMeasurableSet
      (integrable_gammaProductPDFReal ha hb).aemeasurable.restrict
    change (volume.withDensity (gammaProductPDF a b)).real (Iic x) = 0
    rw [show volume.withDensity (gammaProductPDF a b) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (gammaProductPDFReal a b t)) by
          congr 1; funext t; exact gammaProductPDF_eq_ofReal a b t, hm]
    have hzero : ∀ t ∈ Iic x, gammaProductPDFReal a b t = 0 := fun t ht ↦
      gammaProductPDFReal_of_nonpos (ht.trans hx)
    rw [setIntegral_congr_fun measurableSet_Iic hzero, integral_zero]
  · rw [ite_eq_right hx, gammaProductMeasure_eq_withDensity ha hb]
    have hm := TauCeti.MeasureTheory.measureReal_withDensity_ofReal (μ := volume) (s := Iic x)
      (ae_of_all _ (gammaProductPDFReal_nonneg a b)) measurableSet_Iic.nullMeasurableSet
      (integrable_gammaProductPDFReal ha hb).aemeasurable.restrict
    change (volume.withDensity (gammaProductPDF a b)).real (Iic x) =
      ∫ t in Ioc 0 x, gammaProductPDFReal a b t
    rw [show volume.withDensity (gammaProductPDF a b) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (gammaProductPDFReal a b t)) by
          congr 1; funext t; exact gammaProductPDF_eq_ofReal a b t, hm]
    have hx_pos : 0 < x := lt_of_not_ge hx
    rw [← Iic_union_Ioc_eq_Iic hx_pos.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrable_gammaProductPDFReal ha hb).integrableOn
        (integrable_gammaProductPDFReal ha hb).integrableOn]
    have hzero : ∫ t in Iic (0 : ℝ), gammaProductPDFReal a b t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic fun t ht ↦ gammaProductPDFReal_of_nonpos ht,
        integral_zero]
    rw [hzero, zero_add]

private lemma complex_integral_rpow_gammaMeasure {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 < a + s.re) :
    ∫ x : ℝ, (x : ℂ) ^ s ∂gammaMeasure a 1 =
      Complex.Gamma (a + s) / Complex.Gamma a := by
  have h1 : Integrable (fun x : ℝ ↦ (x : ℂ) ^ s) (gammaMeasure a 1) := by
    rw [TauCeti.Probability.integrable_gammaMeasure_iff ha one_pos]
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, ?_⟩
    · refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
      rw [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_smul]
    · have hint_real : Integrable (fun x : ℝ ↦ x ^ s.re) (gammaMeasure a 1) :=
        (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha one_pos s.re).mpr
          (by linarith)
      rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha one_pos] at hint_real
      refine Integrable.mono' hint_real (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [gammaPDFReal_of_nonneg hx.le]
      have hpos : 0 ≤ (1 : ℝ) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) := by
        have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
        positivity
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, smul_eq_mul]
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha one_pos]
  have hcongr : EqOn
      (fun x : ℝ ↦ ((1 : ℝ) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x))) •
        (x : ℂ) ^ s)
      (fun x : ℝ ↦ ((Real.Gamma a : ℂ)⁻¹) * ((x : ℂ) ^ (a + s - 1) * Real.exp (-(1 * x))))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [Real.one_rpow, one_div, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow hx.le, Complex.ofReal_sub, Complex.ofReal_one]
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpow : ((x : ℂ) ^ ((a : ℂ) - 1)) * (x : ℂ) ^ s = (x : ℂ) ^ (a + s - 1) := by
      rw [← Complex.cpow_add _ _ hx0]
      congr 1
      ring
    calc
      ((Real.Gamma a : ℂ)⁻¹ * (x : ℂ) ^ ((a : ℂ) - 1) * (Real.exp (-(1 * x)) : ℂ)) *
          (x : ℂ) ^ s
          = (Real.Gamma a : ℂ)⁻¹ *
              (((x : ℂ) ^ ((a : ℂ) - 1) * (x : ℂ) ^ s) * (Real.exp (-(1 * x)) : ℂ)) := by
            ring
      _ = (Real.Gamma a : ℂ)⁻¹ * ((x : ℂ) ^ (a + s - 1) * (Real.exp (-(1 * x)) : ℂ)) := by
            rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := a + s) (r := 1)
    (by simpa using hs) one_pos
  simp only [Complex.ofReal_one, div_one, Complex.one_cpow, one_mul] at hgam
  have heq : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a + s - 1) * (Real.exp (-(1 * x)) : ℂ)) =
      Complex.Gamma (a + s) := by
    simpa [neg_mul] using hgam
  rw [heq, Complex.Gamma_ofReal, div_eq_mul_inv, mul_comm]

private lemma complex_verticalIntegrable_meijerKernel {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ_lo : -min a b < σ) (hσ_hi : σ < 0) :
    Complex.VerticalIntegrable
      (fun s : ℂ ↦
        (Complex.Gamma (-s) * Complex.Gamma (a + s) * Complex.Gamma (b + s)) /
          (Complex.Gamma (1 - s) * Complex.Gamma a * Complex.Gamma b)) σ := by
  let φ : ℂ → ℂ := fun s ↦
    (Complex.Gamma (-s) * Complex.Gamma (a + s) * Complex.Gamma (b + s)) /
      (Complex.Gamma (1 - s) * Complex.Gamma a * Complex.Gamma b)
  change Integrable (fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I))
  have haσ : 0 < a + σ := by linarith [min_le_left a b]
  have hbσ : 0 < b + σ := by linarith [min_le_right a b]
  have hline_cont : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne_neg : ∀ y : ℝ, ∀ m : ℕ, -((σ : ℂ) + (y : ℂ) * Complex.I) ≠ -m := fun y m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_one : ∀ y : ℝ, ∀ m : ℕ, 1 - ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ -m := fun y m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_a : ∀ y : ℝ, ∀ m : ℕ, (a : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ -m := fun y m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_b : ∀ y : ℝ, ∀ m : ℕ, (b : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ -m := fun y m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcont : Continuous (fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine Continuous.div ?_ ?_ fun y ↦ ?_
    · refine ((Continuous.mul ?_ ?_).mul ?_)
      · refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        have h1 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (-z))
            ((σ : ℂ) + (y : ℂ) * Complex.I) :=
          (Complex.differentiableAt_Gamma _ (hne_neg y)).continuousAt.comp
            continuous_neg.continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
          h1 (hline_cont.continuousAt (x := y))
      · refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        have h1 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma ((a : ℂ) + z))
            ((σ : ℂ) + (y : ℂ) * Complex.I) :=
          (Complex.differentiableAt_Gamma _ (hne_a y)).continuousAt.comp
            (continuous_const.add continuous_id).continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
          h1 (hline_cont.continuousAt (x := y))
      · refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        have h1 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma ((b : ℂ) + z))
            ((σ : ℂ) + (y : ℂ) * Complex.I) :=
          (Complex.differentiableAt_Gamma _ (hne_b y)).continuousAt.comp
            (continuous_const.add continuous_id).continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
          h1 (hline_cont.continuousAt (x := y))
    · refine ((Continuous.mul ?_ continuous_const).mul continuous_const)
      refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      have h1 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 - z))
          ((σ : ℂ) + (y : ℂ) * Complex.I) :=
        (Complex.differentiableAt_Gamma _ (hne_one y)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
        h1 (hline_cont.continuousAt (x := y))
    · have h1 : Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
        apply Complex.Gamma_ne_zero_of_re_pos
        simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero]
        linarith
      have hGa : (Complex.Gamma a : ℂ) ≠ 0 := by
        rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
        exact (Real.Gamma_pos_of_pos ha).ne'
      have hGb : (Complex.Gamma b : ℂ) ≠ 0 := by
        rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
        exact (Real.Gamma_pos_of_pos hb).ne'
      exact mul_ne_zero (mul_ne_zero h1 hGa) hGb
  obtain ⟨_, c₂, _, hc₂, hGa_bd⟩ := Complex.exists_vertical_Gamma_bounds (a + σ)
  obtain ⟨_, d₂, _, hd₂, hGb_bd⟩ := Complex.exists_vertical_Gamma_bounds (b + σ)
  have hGamma_ratio : ∀ y : ℝ,
      ‖Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ (-σ)⁻¹ := by
    intro y
    have hs_ne : -((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, Complex.zero_re] at hre
      linarith
    have hrec : Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        (-((σ : ℂ) + (y : ℂ) * Complex.I)) * Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [show 1 - ((σ : ℂ) + (y : ℂ) * Complex.I) = -((σ : ℂ) + (y : ℂ) * Complex.I) + 1 by ring]
      exact Complex.Gamma_add_one (-((σ : ℂ) + (y : ℂ) * Complex.I)) hs_ne
    have hgnz : Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      simp [hσ_hi]
    rw [hrec, mul_comm (-_) _, div_mul_eq_div_div, div_self hgnz, one_div, norm_inv]
    have hnorm : -σ ≤ ‖-((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
      calc -σ = (-((σ : ℂ) + (y : ℂ) * Complex.I)).re := by simp
        _ ≤ |(-((σ : ℂ) + (y : ℂ) * Complex.I)).re| := le_abs_self _
        _ ≤ ‖-((σ : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    exact inv_anti₀ (neg_pos.mpr hσ_hi) hnorm
  let Cconst : ℝ := (-σ)⁻¹ * c₂ * d₂ / (Real.Gamma a * Real.Gamma b)
  have hdecay : ∀ y : ℝ, 1 ≤ |y| →
      ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Cconst * |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|) := by
    intro y hy
    have h1 : ‖Complex.Gamma (a + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        c₂ * |y| ^ ((a + σ) - 1 / 2) * Real.exp (-π * |y| / 2) := by
      have := (hGa_bd y hy).2
      rwa [show ((a + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        a + ((σ : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring] at this
    have h2 : ‖Complex.Gamma (b + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        d₂ * |y| ^ ((b + σ) - 1 / 2) * Real.exp (-π * |y| / 2) := by
      have := (hGb_bd y hy).2
      rwa [show ((b + σ : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        b + ((σ : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring] at this
    have hdiv : φ ((σ : ℂ) + (y : ℂ) * Complex.I) =
        (Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I))) *
          Complex.Gamma (a + ((σ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.Gamma (b + ((σ : ℂ) + (y : ℂ) * Complex.I)) /
          (Complex.Gamma a * Complex.Gamma b) := by
      dsimp only [φ]
      ring
    rw [hdiv, norm_div, norm_mul, norm_mul, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)).le]
    have hpos_rhs1 : 0 ≤ c₂ * |y| ^ ((a + σ) - 1 / 2) * Real.exp (-π * |y| / 2) :=
      mul_nonneg (mul_nonneg hc₂.le (Real.rpow_nonneg (abs_nonneg y) _)) (Real.exp_pos _).le
    have h3 : ‖Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (a + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (b + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (-σ)⁻¹ * (c₂ * |y| ^ ((a + σ) - 1 / 2) * Real.exp (-π * |y| / 2)) *
          (d₂ * |y| ^ ((b + σ) - 1 / 2) * Real.exp (-π * |y| / 2)) :=
      mul_le_mul (mul_le_mul (hGamma_ratio y) h1 (norm_nonneg _)
        (inv_nonneg.mpr (neg_pos.mpr hσ_hi).le)) h2 (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hσ_hi).le) hpos_rhs1)
    have hypos : 0 < |y| := lt_of_lt_of_le one_pos hy
    have hrpow : |y| ^ ((a + σ) - 1 / 2) * |y| ^ ((b + σ) - 1 / 2) =
        |y| ^ (a + b + 2 * σ - 1) := by
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    have hexp : Real.exp (-π * |y| / 2) * Real.exp (-π * |y| / 2) = Real.exp (-π * |y|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hden_pos : 0 < Real.Gamma a * Real.Gamma b :=
      mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)
    calc
      ‖Complex.Gamma (-((σ : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (a + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖Complex.Gamma (b + ((σ : ℂ) + (y : ℂ) * Complex.I))‖ /
          (Real.Gamma a * Real.Gamma b)
          ≤ (-σ)⁻¹ * (c₂ * |y| ^ ((a + σ) - 1 / 2) * Real.exp (-π * |y| / 2)) *
              (d₂ * |y| ^ ((b + σ) - 1 / 2) * Real.exp (-π * |y| / 2)) /
              (Real.Gamma a * Real.Gamma b) := div_le_div_of_nonneg_right h3 hden_pos.le
      _ = Cconst * |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|) := by
            dsimp only [Cconst]
            rw [← hrpow, ← hexp]
            ring
  have htail_pos : IntegrableOn (fun y : ℝ ↦ y ^ (a + b + 2 * σ - 1) * Real.exp (-π * y))
      (Ioi 1) := by
    let k : ℕ := Nat.ceil (max (a + b + 2 * σ) 0)
    have hk : a + b + 2 * σ - 1 ≤ (k : ℝ) := by
      have := Nat.le_ceil (max (a + b + 2 * σ) 0)
      linarith [le_max_left (a + b + 2 * σ) 0]
    have hgamma : IntegrableOn (fun y : ℝ ↦ y ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-(π * y)))
        (Ioi 0) := by
      simpa [Real.rpow_one, neg_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := ((k + 1 : ℕ) : ℝ))
          (b := π) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) one_pos Real.pi_pos
    refine Integrable.mono' (hgamma.mono_set (Ioi_subset_Ioi zero_le_one)) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_pos _).le)]
    have hpow : y ^ (a + b + 2 * σ - 1) ≤ y ^ ((k + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy.le (by push_cast; linarith)
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have htail_neg : IntegrableOn (fun y : ℝ ↦ |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|))
      (Iio (-1)) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|))
        (Ioi 1) := by
      refine htail_pos.congr_fun (fun y (hy : 1 < y) ↦ ?_) measurableSet_Ioi
      rw [abs_of_pos (zero_lt_one.trans hy)]
    have hcomp := h1.comp_neg
    have hneg_eq : (-Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
      ext y; simp [lt_neg]
    rw [hneg_eq] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Iio
    simp [abs_neg]
  have hmid : IntegrableOn (fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (Icc (-1) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hright : IntegrableOn (fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (Ioi 1) := by
    refine Integrable.mono' (htail_pos.const_mul Cconst) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy1 : 1 ≤ |y| := by rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
    calc ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ Cconst * |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|) := hdecay y hy1
      _ = Cconst * (y ^ (a + b + 2 * σ - 1) * Real.exp (-π * y)) := by
            rw [abs_of_pos (zero_lt_one.trans hy), mul_assoc]
  have hleft : IntegrableOn (fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (Iic (-1)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine Integrable.mono' (htail_neg.const_mul Cconst) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y (hy : y < -1)
    have hy1 : 1 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
    calc ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ Cconst * |y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|) := hdecay y hy1
      _ = Cconst * (|y| ^ (a + b + 2 * σ - 1) * Real.exp (-π * |y|)) := by ring
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = (Iic (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : y ≤ -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : y ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [huniv]
  exact (hleft.union hmid).union hright

/-- Exact Meijer-$G$ Mellin–Barnes representation of the cumulative distribution function of
`gammaProductMeasure a b`: for `0 < a`, `0 < b`, and `x ∈ ℝ`,
`cdf (gammaProductMeasure a b) x =
  (Real.Gamma a * Real.Gamma b)⁻¹ * Real.meijerG 2 1 ![1] ![a, b, 0] x`. -/
theorem cdf_gammaProductMeasure_eq_meijerG
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cdf (gammaProductMeasure a b) x =
      (Real.Gamma a * Real.Gamma b)⁻¹ * Real.meijerG 2 1 ![1] ![a, b, 0] x := by
  have : IsProbabilityMeasure (gammaProductMeasure a b) :=
    isProbabilityMeasure_gammaProductMeasure ha hb
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_gammaProductMeasure_eq_integral ha hb x, ite_eq_left hx,
      Real.meijerG_of_nonpos 2 1 ![1] ![a, b, 0] hx, mul_zero]
  · have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
    have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
    have hsep : Real.MeijerGSeparated 2 1 ![1] ![a, b, 0] := by
      rw [Real.meijerGSeparated_iff]
      refine ⟨by decide, by decide, fun j k hj hk ↦ ?_⟩
      fin_cases j
      fin_cases k <;> simp at hk <;> simp [ha, hb]
    have hvalid :=
      (Real.meijerGValidAbscissa_iff).mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
    let c : ℝ := Real.meijerGAbscissa 2 1 ![1] ![a, b, 0]
    have hca : -a < c := by simpa [c] using hvalid.2.2.1 0 (by decide)
    have hcb : -b < c := by simpa [c] using hvalid.2.2.1 1 (by decide)
    have hc_lo : -min a b < c := by
      rcases le_total a b with hab | hba
      · simpa [min_eq_left hab] using hca
      · simpa [min_eq_right hba] using hcb
    have hc_hi : c < 0 := by simpa [c] using hvalid.2.2.2 0 (by decide)
    let F : ℝ → ℂ := fun t ↦ ((cdf (gammaProductMeasure a b) t : ℝ) : ℂ)
    let φ : ℂ → ℂ := fun s ↦
      (Complex.Gamma (-s) * Complex.Gamma (a + s) * Complex.Gamma (b + s)) /
        (Complex.Gamma (1 - s) * Complex.Gamma a * Complex.Gamma b)
    have hF_cont : Continuous F := by
      have : NullSingletonClass (gammaProductMeasure a b) := by
        rw [gammaProductMeasure_eq_withDensity ha hb]
        infer_instance
      exact Complex.continuous_ofReal.comp
        (Measure.continuous_cdf_of_noAtoms (gammaProductMeasure a b))
    have hF_conv : MellinConvergent F c := by
      let b₀ : ℝ := c - (c - (-min a b)) / 2
      have hb₀_lt : b₀ < (c : ℂ).re := by dsimp only [b₀]; simp; linarith
      refine mellinConvergent_of_isBigO_rpow (a := (0 : ℝ)) (b := b₀)
        (hF_cont.locallyIntegrable.locallyIntegrableOn _) ?_ (by simp [hc_hi]) ?_ hb₀_lt
      · refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        rw [Complex.norm_real, Real.norm_of_nonneg (cdf_nonneg _ _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        simp only [neg_zero, Real.rpow_zero, one_mul]
        exact cdf_le_one _ _
      · let q : ℝ := -b₀
        have hq_pos : 0 < q := by dsimp only [q, b₀]; linarith
        have hq_mem : -min a b < -q := by dsimp only [q, b₀]; linarith
        have hint_q : Integrable (fun p : ℝ ↦ p ^ (-q)) (gammaProductMeasure a b) :=
          (integrable_rpow_gammaProductMeasure_iff ha hb (-q)).mpr hq_mem
        let C₀ : ℝ := ∫ p : ℝ, p ^ (-q) ∂gammaProductMeasure a b
        have hC₀_nn : 0 ≤ C₀ := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_pos_gammaProductMeasure ha hb] with p hp
          exact Real.rpow_nonneg hp.le (-q)
        refine Asymptotics.IsBigO.of_bound C₀ ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Complex.norm_real, Real.norm_of_nonneg (cdf_nonneg _ _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        have hcdf_bound : cdf (gammaProductMeasure a b) t ≤ t ^ q * C₀ := by
          rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
          have h1 : (∫ p : ℝ, (Iic t).indicator (1 : ℝ → ℝ) p ∂gammaProductMeasure a b) ≤
              ∫ p : ℝ, t ^ q * p ^ (-q) ∂gammaProductMeasure a b := by
            refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
              (hint_q.const_mul (t ^ q)) ?_
            filter_upwards [ae_pos_gammaProductMeasure ha hb] with p (hp : 0 < p)
            by_cases hpt : p ≤ t
            · rw [Set.indicator_of_mem hpt, Pi.one_apply]
              have hpow_le : p ^ q ≤ t ^ q := Real.rpow_le_rpow hp.le hpt hq_pos.le
              calc
                (1 : ℝ) = p ^ q * p ^ (-q) := by
                  rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
                _ ≤ t ^ q * p ^ (-q) :=
                  mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hp.le (-q))
            · rw [Set.indicator_of_notMem hpt]
              exact mul_nonneg (Real.rpow_nonneg ht.le q) (Real.rpow_nonneg hp.le (-q))
          rw [integral_const_mul] at h1
          exact h1
        linarith [mul_comm (t ^ q) C₀]
    have hmellin_eq : ∀ y : ℝ, mellin F ((c : ℂ) + (y : ℂ) * Complex.I) =
        φ ((c : ℂ) + (y : ℂ) * Complex.I) := by
      intro y
      let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
      have hs_re : s.re = c := by simp [s]
      have has : 0 < a + s.re := by rw [hs_re]; linarith
      have hbs : 0 < b + s.re := by rw [hs_re]; linarith
      have hprod_int_rpow : Integrable (fun p : ℝ ↦ p ^ s.re) (gammaProductMeasure a b) :=
        (integrable_rpow_gammaProductMeasure_iff ha hb s.re).mpr (by rw [hs_re]; exact hc_lo)
      let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (gammaProductMeasure a b)
      let g : ℝ × ℝ → ℂ := fun q ↦
        {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (s - 1)) q
      have hg_meas : Measurable g :=
        (Complex.measurable_ofReal.comp measurable_fst |>.pow_const (s - 1)).indicator
          (measurableSet_le measurable_snd measurable_fst)
      have hinner_eval : ∀ p : ℝ, 0 < p →
          (∫ t in Ioi (0 : ℝ), {q : ℝ × ℝ | q.2 ≤ q.1}.indicator
            (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (s - 1)) (t, p)) = -(p : ℂ) ^ s / s := by
        intro p hp
        have hs_ne : s ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp [hs_re] at this
          linarith
        have hcongr : EqOn
            (fun t : ℝ ↦ {q : ℝ × ℝ | q.2 ≤ q.1}.indicator
              (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (s - 1)) (t, p))
            ((Ici p).indicator (fun t : ℝ ↦ (t : ℂ) ^ (s - 1))) (Ioi 0) := by
          intro t _
          by_cases hpt : p ≤ t
          · simp [Set.indicator_of_mem, hpt]
          · simp [Set.indicator_of_notMem, hpt]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          setIntegral_indicator measurableSet_Ici,
          inter_eq_right.mpr (Ici_subset_Ioi.mpr hp),
          integral_Ici_eq_integral_Ioi]
        have hftoc := integral_Ioi_of_hasDerivAt_of_tendsto
          (f := fun t : ℝ ↦ (t : ℂ) ^ s / s)
          (f' := fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (a := p) (m := 0)
          ((Complex.continuousAt_ofReal_cpow_const p s (Or.inr hp.ne')).div_const
            s).continuousWithinAt
          (fun t (ht : p < t) ↦ by
            have h := hasDerivAt_ofReal_cpow_const' (x := t) (hp.trans ht).ne'
              (r := s - 1) (by simpa [sub_add_cancel] using hs_ne)
            simpa [sub_add_cancel] using h)
          (by
            have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Ioi p) :=
              integrableOn_Ioi_rpow_of_lt (by linarith [hs_re]) hp
            refine Integrable.mono' hint_real
              ((Complex.measurable_ofReal.pow_const (s - 1)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : p < t)
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans ht), Complex.sub_re, Complex.one_re])
          (by
            have htend : Tendsto (fun t : ℝ ↦ t ^ s.re) atTop (𝓝 0) := by
              simpa [neg_neg] using tendsto_rpow_neg_atTop (y := -s.re) (by linarith [hs_re])
            rw [tendsto_zero_iff_norm_tendsto_zero] at htend ⊢
            have hnorm_eq : (fun t : ℝ ↦ ‖(t : ℂ) ^ s / s‖) =ᶠ[atTop]
                fun t : ℝ ↦ ‖t ^ s.re‖ * ‖s‖⁻¹ := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
                Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), div_eq_mul_inv]
            have htend' : Tendsto (fun t : ℝ ↦ ‖t ^ s.re‖ * ‖s‖⁻¹) atTop (𝓝 0) := by
              simpa using htend.mul_const ‖s‖⁻¹
            refine htend'.congr' ?_
            filter_upwards [hnorm_eq] with t ht
            exact ht.symm)
        rw [hftoc]
        ring
      have hg_int : Integrable g ν := by
        rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_pos_gammaProductMeasure ha hb] with p (hp : 0 < p)
          have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Ioi p) :=
            integrableOn_Ioi_rpow_of_lt (by linarith [hs_re]) hp
          have hint_ind : Integrable ((Ioi p).indicator (fun t : ℝ ↦ t ^ (s.re - 1)))
              (volume.restrict (Ioi (0 : ℝ))) := by
            rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
              Measure.restrict_restrict measurableSet_Ioi,
              inter_eq_left.mpr (Ioi_subset_Ioi hp.le)]
            exact hint_real
          refine Integrable.mono' hint_ind
            (hg_meas.comp measurable_prodMk_right).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae ((volume : Measure ℝ).ae_ne p)] with t (ht : 0 < t) htp
          dsimp only [g]
          by_cases hle : p ≤ t
          · have hlt : p < t := lt_of_le_of_ne hle (Ne.symm htp)
            rw [Set.indicator_of_mem hle, Set.indicator_of_mem hlt,
              Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
          · rw [Set.indicator_of_notMem hle,
              Set.indicator_of_notMem (not_lt.mpr (le_of_not_ge hle)), norm_zero]
        · have hnorm_int : Integrable (fun p : ℝ ↦ p ^ s.re / (-s.re))
              (gammaProductMeasure a b) :=
            hprod_int_rpow.div_const (-s.re)
          refine Integrable.mono' hnorm_int
            (hg_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
          filter_upwards [ae_pos_gammaProductMeasure ha hb] with p (hp : 0 < p)
          have hcongr_ae : (fun t : ℝ ↦ ‖g (t, p)‖) =ᵐ[volume.restrict (Ioi 0)]
              (Ioi p).indicator (fun t : ℝ ↦ t ^ (s.re - 1)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi,
              ae_restrict_of_ae ((volume : Measure ℝ).ae_ne p)] with t (ht : 0 < t) htp
            dsimp only [g]
            by_cases hle : p ≤ t
            · have hlt : p < t := lt_of_le_of_ne hle (Ne.symm htp)
              rw [Set.indicator_of_mem hle, Set.indicator_of_mem hlt,
                Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
            · rw [Set.indicator_of_notMem hle,
                Set.indicator_of_notMem (not_lt.mpr (le_of_not_ge hle)), norm_zero]
          calc
            ‖∫ t in Ioi (0 : ℝ), ‖g (t, p)‖‖
                = ∫ t in Ioi (0 : ℝ), ‖g (t, p)‖ :=
                  Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ norm_nonneg _)
            _ = ∫ t in Ioi (0 : ℝ), (Ioi p).indicator (fun t : ℝ ↦ t ^ (s.re - 1)) t :=
                  integral_congr_ae hcongr_ae
            _ = ∫ t in Ioi p, t ^ (s.re - 1) := by
                  rw [setIntegral_indicator measurableSet_Ioi,
                    inter_eq_right.mpr (Ioi_subset_Ioi hp.le)]
            _ = p ^ s.re / (-s.re) := by
                  have hftoc := integral_Ioi_of_hasDerivAt_of_tendsto
                    (f := fun t : ℝ ↦ t ^ s.re / s.re)
                    (f' := fun t : ℝ ↦ t ^ (s.re - 1)) (a := p) (m := 0)
                    ((Real.continuousAt_rpow_const p s.re (Or.inl hp.ne')).div_const
                      s.re).continuousWithinAt
                    (fun t (ht : p < t) ↦ by
                      have h := Real.hasDerivAt_rpow_const (x := t) (Or.inl (hp.trans ht).ne')
                        (p := s.re)
                      have hdiv := h.div_const s.re
                      have hsne : s.re ≠ 0 := by linarith [hs_re]
                      simpa [mul_div_cancel_left₀ _ hsne] using hdiv)
                    (integrableOn_Ioi_rpow_of_lt (by linarith [hs_re]) hp)
                    (by
                      have htend : Tendsto (fun t : ℝ ↦ t ^ s.re) atTop (𝓝 0) := by
                        simpa [neg_neg] using
                          tendsto_rpow_neg_atTop (y := -s.re) (by linarith [hs_re])
                      simpa using htend.div_const s.re)
                  rw [hftoc]
                  ring
            _ ≤ p ^ s.re / (-s.re) := le_rfl
      have hswap := integral_prod_symm g hg_int
      have h_mellin_eq_lhs : mellin F s = ∫ q : ℝ × ℝ, g q ∂ν := by
        rw [mellin, integral_prod g hg_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [F, g]
        rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, smul_eq_mul]
        have hreal_cast :
            (((∫ p : ℝ, (Iic t).indicator (1 : ℝ → ℝ) p ∂gammaProductMeasure a b : ℝ) : ℂ)) =
              ∫ p : ℝ, (((Iic t).indicator (1 : ℝ → ℝ) p : ℝ) : ℂ) ∂gammaProductMeasure a b :=
          (integral_ofReal (μ := gammaProductMeasure a b)
            (f := fun p ↦ (Iic t).indicator (1 : ℝ → ℝ) p)).symm
        rw [hreal_cast, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases hpt : p ≤ t
        · simp [Set.indicator_of_mem, hpt]
        · simp [Set.indicator_of_notMem, hpt]
      rw [h_mellin_eq_lhs, hswap]
      have hrhs_ae : (fun p : ℝ ↦ ∫ t in Ioi (0 : ℝ), g (t, p)) =ᵐ[gammaProductMeasure a b]
          fun p : ℝ ↦ -(p : ℂ) ^ s / s := by
        filter_upwards [ae_pos_gammaProductMeasure ha hb] with p (hp : 0 < p)
        exact hinner_eval p hp
      rw [integral_congr_ae hrhs_ae]
      have hdom : 0 < a ∧ 0 < b := ⟨ha, hb⟩
      have hae_prod :
          (fun p : ℝ × ℝ ↦ -((p.1 * p.2 : ℝ) : ℂ) ^ s / s)
            =ᵐ[(gammaMeasure a 1).prod (gammaMeasure b 1)]
          fun p : ℝ × ℝ ↦ (-1 / s) * ((p.1 : ℂ) ^ s * (p.2 : ℂ) ^ s) := by
        filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with p hp
        rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hp.1.le]
        ring
      have hsne : s ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [hs_re] at this; linarith [hc_hi]
      have haesm_map : AEStronglyMeasurable (fun p : ℝ ↦ -(p : ℂ) ^ s / s)
          (((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
        ((Complex.measurable_ofReal.pow_const s).neg.div_const s).aestronglyMeasurable
      rw [gammaProductMeasure_def, ite_eq_left hdom,
        integral_map (by fun_prop) haesm_map,
        integral_congr_ae hae_prod]
      change ∫ p : ℝ × ℝ, (-1 / s) * ((p.1 : ℂ) ^ s * (p.2 : ℂ) ^ s)
          ∂((gammaMeasure a 1).prod (gammaMeasure b 1)) = φ s
      rw [integral_const_mul,
        integral_prod_mul (fun x : ℝ ↦ (x : ℂ) ^ s) (fun y : ℝ ↦ (y : ℂ) ^ s),
        complex_integral_rpow_gammaMeasure ha has,
        complex_integral_rpow_gammaMeasure hb hbs]
      have hrec : Complex.Gamma (1 - s) = (-s) * Complex.Gamma (-s) := by
        rw [show 1 - s = -s + 1 by ring]
        exact Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hsne)
      have hgnz : Complex.Gamma (-s) ≠ 0 := by
        apply Complex.Gamma_ne_zero_of_re_pos
        simp [hs_re, hc_hi]
      dsimp only [φ]
      rw [hrec]
      field_simp [hgnz, hsne]
    let K : ℂ := ((Real.Gamma a * Real.Gamma b : ℝ) : ℂ)
    have hK_eq : ∀ u : ℂ,
        Complex.meijerGKernel 2 1 (fun j ↦ ((![1] j : ℝ) : ℂ))
          (fun k ↦ ((![a, b, 0] k : ℝ) : ℂ)) u = K * φ u := by
      intro u
      simp only [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one]
      norm_num
      have hGa : (Real.Gamma a : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
      have hGb : (Real.Gamma b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hb).ne'
      dsimp only [K, φ]
      rw [Complex.ofReal_mul, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      field_simp [hGa, hGb]
    let f : ℝ → ℝ := fun t ↦ Real.Gamma a * Real.Gamma b * cdf (gammaProductMeasure a b) t
    have hf_cont : ContinuousAt f x := by
      have : NullSingletonClass (gammaProductMeasure a b) := by
        rw [gammaProductMeasure_eq_withDensity ha hb]
        infer_instance
      exact (continuous_const.mul (Measure.continuous_cdf_of_noAtoms
        (gammaProductMeasure a b))).continuousAt
    have hf_cast : (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ K • F t := by
      ext t
      simp [f, K, F, smul_eq_mul]
    have hf_conv : MellinConvergent (fun t : ℝ ↦ (f t : ℂ)) c := by
      rw [hf_cast]
      exact hF_conv.const_smul K
    have hmellin_f : ∀ t : ℝ,
        mellin (fun y : ℝ ↦ (f y : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) =
          Complex.meijerGKernel 2 1 (fun j ↦ ((![1] j : ℝ) : ℂ))
            (fun k ↦ ((![a, b, 0] k : ℝ) : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      rw [hf_cast, mellin_const_smul, hmellin_eq t, smul_eq_mul, hK_eq]
    have hvert : Complex.VerticalIntegrable
        (Complex.meijerGKernel 2 1 (fun j ↦ ((![1] j : ℝ) : ℂ))
          (fun k ↦ ((![a, b, 0] k : ℝ) : ℂ))) c := by
      have hVφ := (complex_verticalIntegrable_meijerKernel ha hb hc_lo hc_hi).const_mul K
      exact hVφ.congr (ae_of_all _ fun y ↦ (hK_eq _).symm)
    have hmg := Real.meijerG_eq_of_mellin hx hsep hf_cont hf_conv hmellin_f hvert
    have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hGb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
    have hGab_ne : Real.Gamma a * Real.Gamma b ≠ 0 := (mul_pos hGa_pos hGb_pos).ne'
    dsimp only [f] at hmg
    rw [hmg, ← mul_assoc, inv_mul_cancel₀ hGab_ne, one_mul]

/-- Large-shape limit of `cdf (gammaProductMeasure a b) (a * y)`: as `a → ∞` with `b > 0`
and `y ∈ ℝ`, `cdf (gammaProductMeasure a b) (a * y) → cdf (gammaMeasure b 1) y`. -/
theorem tendsto_cdf_gammaProductMeasure_mul_atTop {b : ℝ} (hb : 0 < b) (y : ℝ) :
    Tendsto (fun a : ℝ ↦ cdf (gammaProductMeasure a b) (a * y)) atTop
      (𝓝 (cdf (gammaMeasure b 1) y)) := by
  have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  rcases le_or_gt y 0 with hy | hy
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hay : a * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hy
    rw [cdf_gammaProductMeasure_eq_integral ha hb (a * y), ite_eq_left hay,
      TauCeti.Probability.cdf_gammaMeasure_eq hb one_pos y, one_mul,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right b hy]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun t : ℝ ↦ cdf (gammaMeasure b 1) t) y :=
      (TauCeti.Probability.continuous_cdf_gammaMeasure hb one_pos).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hη, hη_close⟩ := hcont (ε / 2) (half_pos hε)
    let δ₁ : ℝ := min (1 / 2) (η / (2 * (η + y)))
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₁_lt : δ₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1le : δ₁ ≤ 1 / 2 := min_le_left _ _
    have h2le : δ₁ * (2 * (η + y)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hhi_dist : dist (y / (1 - δ₁)) y < η := by
      have h1sub : 0 < 1 - δ₁ := sub_pos.mpr hδ₁_lt
      have hpos_val : 0 ≤ y / (1 - δ₁) - y := by
        rw [sub_nonneg, le_div_iff₀ h1sub]
        nlinarith [hy.le, hδ₁_pos.le]
      rw [Real.dist_eq, abs_of_nonneg hpos_val]
      have hsub : y / (1 - δ₁) - y = y * δ₁ / (1 - δ₁) := by
        field_simp [h1sub.ne']
        ring
      rw [hsub, div_lt_iff₀ h1sub]
      nlinarith
    have hlo_dist : dist (y / (1 + δ₁)) y < η := by
      have h1add : 0 < 1 + δ₁ := by linarith
      have hneg_val : 0 ≤ y - y / (1 + δ₁) := by
        rw [sub_nonneg, div_le_iff₀ h1add]
        nlinarith [hy.le, hδ₁_pos.le]
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hneg_val]
      have hsub : y - y / (1 + δ₁) = y * δ₁ / (1 + δ₁) := by
        field_simp [h1add.ne']
        ring
      rw [hsub, div_lt_iff₀ h1add]
      nlinarith
    have hcdflo : cdf (gammaMeasure b 1) y - ε / 2 < cdf (gammaMeasure b 1) (y / (1 + δ₁)) := by
      have := Real.dist_eq _ _ ▸ hη_close hlo_dist
      linarith [abs_sub_lt_iff.mp this]
    have hcdfhi : cdf (gammaMeasure b 1) (y / (1 - δ₁)) < cdf (gammaMeasure b 1) y + ε / 2 := by
      have := Real.dist_eq _ _ ▸ hη_close hhi_dist
      linarith [abs_sub_lt_iff.mp this]
    refine ⟨max 1 (3 / (ε * δ₁ ^ 2)), fun a ha ↦ ?_⟩
    have ha_pos : 0 < a := lt_of_lt_of_le one_pos (ha.trans' (le_max_left _ _))
    have ha_inv : 1 / (a * δ₁ ^ 2) < ε / 2 := by
      have hbound : 3 / (ε * δ₁ ^ 2) ≤ a := (le_max_right _ _).trans ha
      have hden : 0 < ε * δ₁ ^ 2 := by positivity
      have hmul : 3 ≤ a * (ε * δ₁ ^ 2) := (div_le_iff₀ hden).mp hbound
      have hmul2 : 3 ≤ ε * (a * δ₁ ^ 2) := by convert hmul using 1; ring
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      ring_nf at hmul2 ⊢
      linarith
    have : IsProbabilityMeasure (gammaMeasure a 1) :=
      isProbabilityMeasure_gammaMeasure ha_pos one_pos
    have hdom : 0 < a ∧ 0 < b := ⟨ha_pos, hb⟩
    have hcdf_eq : cdf (gammaProductMeasure a b) (a * y) =
        ((gammaMeasure a 1).prod (gammaMeasure b 1)).real
          {p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y} := by
      rw [gammaProductMeasure_def, ite_eq_left hdom]
      change cdf (((gammaMeasure a 1).prod (gammaMeasure b 1)).map (Prod.fst * Prod.snd))
        (a * y) = _
      rw [Measure.cdf_map _ _ (measurable_fst.mul measurable_snd).aemeasurable]
      congr 2
      ext p
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, Pi.mul_apply]
      rw [div_mul_eq_mul_div, div_le_iff₀ ha_pos, mul_comm y a]
    have hcheb : (gammaMeasure a 1).real {x : ℝ | δ₁ ≤ |x / a - 1|} ≤ 1 / (a * δ₁ ^ 2) := by
      let X : ℝ → ℝ := fun x ↦ x / a
      have hL2 : MemLp X 2 (gammaMeasure a 1) := by
        simpa [X, div_eq_inv_mul] using
          (TauCeti.Probability.memLp_id_gammaMeasure ha_pos one_pos).const_mul a⁻¹
      have hmean : ∫ x, X x ∂gammaMeasure a 1 = 1 := by
        dsimp only [X]
        simp_rw [div_eq_inv_mul]
        rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha_pos one_pos,
          div_one, inv_mul_cancel₀ ha_pos.ne']
      have hvar : variance X (gammaMeasure a 1) = 1 / a := by
        dsimp only [X]
        simp_rw [div_eq_inv_mul]
        rw [variance_const_mul]
        change a⁻¹ ^ 2 * variance id (gammaMeasure a 1) = a⁻¹ * 1
        rw [TauCeti.Probability.variance_id_gammaMeasure ha_pos one_pos]
        simp only [one_pow, div_one]
        field_simp [ha_pos.ne']
      have hm := ProbabilityTheory.meas_ge_le_variance_div_sq hL2 hδ₁_pos
      rw [hmean, hvar] at hm
      rw [measureReal_def]
      calc
        ((gammaMeasure a 1) {x : ℝ | δ₁ ≤ |x / a - 1|}).toReal
            ≤ (ENNReal.ofReal ((1 / a) / δ₁ ^ 2)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        _ = 1 / (a * δ₁ ^ 2) := by
              rw [ENNReal.toReal_ofReal (by positivity), div_div]
    have hupper :
        ((gammaMeasure a 1).prod (gammaMeasure b 1)).real {p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y} ≤
          cdf (gammaMeasure b 1) (y / (1 - δ₁)) +
            (gammaMeasure a 1).real {x | δ₁ ≤ |x / a - 1|} := by
      have hsub : {p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y} ⊆
          ({p : ℝ × ℝ | p.2 ≤ y / (1 - δ₁)} ∪ {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|}) := by
        intro p hp
        by_cases hbad : δ₁ ≤ |p.1 / a - 1|
        · exact Or.inr hbad
        · left
          simp only [mem_ofPred_eq] at hp ⊢
          have hlt : |p.1 / a - 1| < δ₁ := not_le.mp hbad
          have hlo : 1 - δ₁ ≤ p.1 / a := by linarith [(abs_lt.mp hlt).1]
          have h1sub : 0 < 1 - δ₁ := sub_pos.mpr hδ₁_lt
          rcases le_or_gt 0 p.2 with hp2 | hp2
          · rw [le_div_iff₀ h1sub]
            calc
              p.2 * (1 - δ₁) = (1 - δ₁) * p.2 := mul_comm _ _
              _ ≤ (p.1 / a) * p.2 := mul_le_mul_of_nonneg_right hlo hp2
              _ ≤ y := hp
          · exact hp2.le.trans (div_nonneg hy.le h1sub.le)
      calc
        ((gammaMeasure a 1).prod (gammaMeasure b 1)).real {p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y}
            ≤ ((gammaMeasure a 1).prod (gammaMeasure b 1)).real
                ({p : ℝ × ℝ | p.2 ≤ y / (1 - δ₁)} ∪ {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|}) :=
              measureReal_mono hsub
        _ ≤ ((gammaMeasure a 1).prod (gammaMeasure b 1)).real {p : ℝ × ℝ | p.2 ≤ y / (1 - δ₁)} +
              ((gammaMeasure a 1).prod (gammaMeasure b 1)).real {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|} :=
            measureReal_union_le _ _
        _ = cdf (gammaMeasure b 1) (y / (1 - δ₁)) +
              (gammaMeasure a 1).real {x : ℝ | δ₁ ≤ |x / a - 1|} := by
            congr 1
            · rw [measureReal_def,
                show {p : ℝ × ℝ | p.2 ≤ y / (1 - δ₁)} = (univ : Set ℝ) ×ˢ Iic (y / (1 - δ₁)) by
                  ext p; simp,
                Measure.prod_prod, measure_univ, one_mul, ← measureReal_def, ← cdf_eq_real]
            · rw [measureReal_def,
                show {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|} =
                  {x : ℝ | δ₁ ≤ |x / a - 1|} ×ˢ (univ : Set ℝ) by ext p; simp,
                Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hlower :
        cdf (gammaMeasure b 1) (y / (1 + δ₁)) - (gammaMeasure a 1).real {x | δ₁ ≤ |x / a - 1|} ≤
          ((gammaMeasure a 1).prod (gammaMeasure b 1)).real {p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y} := by
      have hsub : {p : ℝ × ℝ | p.2 ≤ y / (1 + δ₁)} ⊆
          ({p : ℝ × ℝ | (p.1 / a) * p.2 ≤ y} ∪ {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|}) := by
        intro p hp
        by_cases hbad : δ₁ ≤ |p.1 / a - 1|
        · exact Or.inr hbad
        · left
          simp only [mem_ofPred_eq] at hp ⊢
          have hlt : |p.1 / a - 1| < δ₁ := not_le.mp hbad
          have hhi : p.1 / a ≤ 1 + δ₁ := by linarith [(abs_lt.mp hlt).2]
          have h1add : 0 < 1 + δ₁ := by linarith
          rcases le_or_gt 0 p.2 with hp2 | hp2
          · have hmul : (p.1 / a) * p.2 ≤ (1 + δ₁) * p.2 :=
              mul_le_mul_of_nonneg_right hhi hp2
            exact hmul.trans (by rw [mul_comm]; exact (le_div_iff₀ h1add).mp hp)
          · have hnonneg : 0 ≤ p.1 / a := by linarith [(abs_lt.mp hlt).1]
            exact (mul_nonpos_of_nonneg_of_nonpos hnonneg hp2.le).trans hy.le
      have hle := measureReal_mono hsub (μ := (gammaMeasure a 1).prod (gammaMeasure b 1))
      have hle2 := hle.trans (measureReal_union_le _ _)
      have hlhs : ((gammaMeasure a 1).prod (gammaMeasure b 1)).real
          {p : ℝ × ℝ | p.2 ≤ y / (1 + δ₁)} = cdf (gammaMeasure b 1) (y / (1 + δ₁)) := by
        rw [measureReal_def,
          show {p : ℝ × ℝ | p.2 ≤ y / (1 + δ₁)} = (univ : Set ℝ) ×ˢ Iic (y / (1 + δ₁)) by
            ext p; simp,
          Measure.prod_prod, measure_univ, one_mul, ← measureReal_def, ← cdf_eq_real]
      have hrhs : ((gammaMeasure a 1).prod (gammaMeasure b 1)).real
          {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|} = (gammaMeasure a 1).real {x | δ₁ ≤ |x / a - 1|} := by
        rw [measureReal_def,
          show {p : ℝ × ℝ | δ₁ ≤ |p.1 / a - 1|} = {x : ℝ | δ₁ ≤ |x / a - 1|} ×ˢ (univ : Set ℝ) by
            ext p; simp,
          Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
      rw [hlhs, hrhs] at hle2
      linarith
    rw [Real.dist_eq, abs_lt, hcdf_eq]
    constructor <;> linarith

/-- Explicit regularized lower incomplete Gamma form of the large-shape limit
`cdf (gammaProductMeasure a b) (a * y) → TauCeti.regularizedGamma b y`. -/
theorem tendsto_cdf_gammaProductMeasure_mul_atTop_regularizedGamma {b : ℝ} (hb : 0 < b) (y : ℝ) :
    Tendsto (fun a : ℝ ↦ cdf (gammaProductMeasure a b) (a * y)) atTop
      (𝓝 (TauCeti.regularizedGamma b y)) := by
  have h := tendsto_cdf_gammaProductMeasure_mul_atTop hb y
  rwa [TauCeti.Probability.cdf_gammaMeasure_eq hb one_pos y, one_mul] at h

/-- Concrete positivity witness: `gammaProductPDFReal 1 1 1 > 0`. -/
theorem gammaProductPDFReal_one_one_one_pos : 0 < gammaProductPDFReal 1 1 1 := by
  rw [gammaProductPDFReal_of_pos one_pos one_pos one_pos]
  have hK : 0 < Real.besselK 0 2 := Real.besselK_pos 0 (by norm_num)
  rw [Real.Gamma_one, one_mul, div_one]
  simpa using hK

end ProbabilityTheory

