/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Cauchy.PDF

/-!
# Relative Entropy of Cauchy Measures

This module develops the Kullback–Leibler divergence theory of univariate real Cauchy Borel
probability measures (`ProbabilityTheory.cauchyMeasure`), verified under standard Lean axioms:

1. **Mutual absolute continuity and log-likelihood ratio**: nondegenerate Cauchy measures are
   mutually absolutely continuous with respect to Lebesgue measure and each other, with explicit
   rational-logarithmic log-likelihood ratio.
2. **Closed-form relative entropy, symmetry, and quadratic bound**: for nonzero scales `γ₁, γ₂`,
   `klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂)` is finite and equals
   `ENNReal.ofReal (Real.log (((γ₁ + γ₂) ^ 2 + (x₁ - x₂) ^ 2) / (4 * γ₁ * γ₂)))`, symmetric in
   `(x₁, γ₁)` and `(x₂, γ₂)`, specializing at `γ₁ = γ₂ = γ` to
   `ENNReal.ofReal (Real.log (1 + (x₁ - x₂) ^ 2 / (4 * γ ^ 2)))` and bounded above by
   `ENNReal.ofReal ((x₁ - x₂) ^ 2 / (4 * γ ^ 2))`.
3. **Degenerate scale boundary and non-vacuity**: complete evaluation at zero scale (`dirac`),
   finiteness characterization across `(γ₁, γ₂) ∈ ℝ≥0 × ℝ≥0`, and a positive finite witness.

## Main results

* `InformationTheory.cauchyMeasure_absolutelyContinuous_volume`,
  `InformationTheory.volume_absolutelyContinuous_cauchyMeasure`,
  `InformationTheory.cauchyMeasure_absolutelyContinuous_cauchyMeasure`,
  `InformationTheory.llr_cauchyMeasure_ae_volume`,
  `InformationTheory.llr_cauchyMeasure_ae`: mutual absolute continuity and
  log-likelihood ratio of nondegenerate univariate Cauchy measures.
* `InformationTheory.integrable_llr_cauchyMeasure`,
  `InformationTheory.klDiv_cauchyMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_cauchyMeasure`,
  `InformationTheory.klDiv_cauchyMeasure`,
  `InformationTheory.toReal_klDiv_cauchyMeasure_same_scale`,
  `InformationTheory.klDiv_cauchyMeasure_same_scale`,
  `InformationTheory.klDiv_cauchyMeasure_comm`,
  `InformationTheory.klDiv_cauchyMeasure_le`: integrability, closed-form evaluation,
  symmetry, and quadratic upper bound for Kullback–Leibler divergence of Cauchy laws.
* `InformationTheory.klDiv_cauchyMeasure_zero_left`,
  `InformationTheory.klDiv_cauchyMeasure_zero_right`,
  `InformationTheory.klDiv_cauchyMeasure_zero_zero`,
  `InformationTheory.klDiv_cauchyMeasure_ne_top_iff`,
  `InformationTheory.exists_cauchyMeasure_klDiv_pos_lt_top`: degenerate zero-scale
  boundary evaluations, finiteness characterization, and strictly positive finite witness.

## References

* Frédéric Chyzak and Frank Nielsen (2019), *A closed-form formula for the Kullback-Leibler
  divergence between Cauchy distributions*, `arXiv:1905.10965`,
  `doi:10.48550/arxiv.1905.10965`.
* Solomon Kullback and Richard A. Leibler (1951), *On Information and Sufficiency*, The Annals
  of Mathematical Statistics, `doi:10.1214/aoms/1177729694`.
* John C. Duchi, Saminul Haque, *An information-theoretic lower bound in time-uniform
  estimation*, arXiv:2402.08794 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Mutual absolute continuity and log-likelihood ratio -/

section LlrAndAbsoluteContinuity

/-- Any Cauchy measure on `ℝ` with nonzero scale is absolutely continuous with respect to
Lebesgue measure. -/
theorem cauchyMeasure_absolutelyContinuous_volume (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    cauchyMeasure x₀ γ ≪ volume := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  exact withDensity_absolutelyContinuous volume (cauchyPDF x₀ γ)

/-- Lebesgue measure on `ℝ` is absolutely continuous with respect to any Cauchy measure with
nonzero scale. -/
theorem volume_absolutelyContinuous_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    volume ≪ cauchyMeasure x₀ γ := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  exact absolutelyContinuous_withDensity_ofReal (measurable_cauchyPDFReal x₀ γ).aemeasurable
    (ae_of_all _ fun x ↦ cauchyPDF_pos x₀ hγ x)

/-- Two Cauchy measures on `ℝ` with nonzero scales are mutually absolutely continuous. -/
theorem cauchyMeasure_absolutelyContinuous_cauchyMeasure (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    cauchyMeasure x₁ γ₁ ≪ cauchyMeasure x₂ γ₂ :=
  (cauchyMeasure_absolutelyContinuous_volume x₁ hγ₁).trans
    (volume_absolutelyContinuous_cauchyMeasure x₂ hγ₂)

/-- For nonzero scales `γ₁` and `γ₂`, the log-likelihood ratio between `cauchyMeasure x₁ γ₁` and
`cauchyMeasure x₂ γ₂` agrees Lebesgue-almost everywhere with
`x ↦ log (γ₁ / γ₂) + log (((x - x₂) ^ 2 + γ₂ ^ 2) / ((x - x₁) ^ 2 + γ₁ ^ 2))`. -/
theorem llr_cauchyMeasure_ae_volume (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    llr (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) =ᵐ[volume]
      fun x ↦ Real.log ((γ₁ : ℝ) / γ₂) +
        Real.log (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)) := by
  have hdiv := (volume_absolutelyContinuous_cauchyMeasure x₂ hγ₂).ae_le
    (Measure.rnDeriv_eq_div (cauchyMeasure_absolutelyContinuous_volume x₁ hγ₁)
      (cauchyMeasure_absolutelyContinuous_volume x₂ hγ₂))
  filter_upwards [hdiv, TauCeti.Probability.rnDeriv_cauchyMeasure x₁ γ₁,
    TauCeti.Probability.rnDeriv_cauchyMeasure x₂ γ₂] with x hx h₁ h₂
  have hp₁ := cauchyPDF_pos x₁ hγ₁ x
  have hp₂ := cauchyPDF_pos x₂ hγ₂ x
  have hγ₁' : (0 : ℝ) < γ₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₁)
  have hγ₂' : (0 : ℝ) < γ₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₂)
  have hratio : cauchyPDFReal x₁ γ₁ x / cauchyPDFReal x₂ γ₂ x =
      ((γ₁ : ℝ) / γ₂) * (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)) := by
    rw [cauchyPDFReal_def, cauchyPDFReal_def]; field_simp [hγ₁'.ne', hγ₂'.ne']
  rw [llr, hx, h₁, h₂, ENNReal.toReal_div, cauchyPDF_def, cauchyPDF_def,
    ENNReal.toReal_ofReal hp₁.le, ENNReal.toReal_ofReal hp₂.le, hratio,
    Real.log_mul (div_pos hγ₁' hγ₂').ne' (by positivity)]

/-- For nonzero scales `γ₁` and `γ₂`, the log-likelihood ratio between `cauchyMeasure x₁ γ₁` and
`cauchyMeasure x₂ γ₂` agrees `cauchyMeasure x₁ γ₁`-almost everywhere with
`x ↦ log (γ₁ / γ₂) + log (((x - x₂) ^ 2 + γ₂ ^ 2) / ((x - x₁) ^ 2 + γ₁ ^ 2))`. -/
theorem llr_cauchyMeasure_ae (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    llr (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) =ᵐ[cauchyMeasure x₁ γ₁]
      fun x ↦ Real.log ((γ₁ : ℝ) / γ₂) +
        Real.log (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)) :=
  (cauchyMeasure_absolutelyContinuous_volume x₁ hγ₁).ae_le
    (llr_cauchyMeasure_ae_volume x₁ x₂ hγ₁ hγ₂)

end LlrAndAbsoluteContinuity

/-! ### Closed-form relative entropy, symmetry, and quadratic upper bound -/

section ClosedForm

private noncomputable def cauchyLogRatio (a s y : ℝ) : ℝ :=
  Real.log (((y - a) ^ 2 + s ^ 2) / (y ^ 2 + 1))

private lemma abs_cauchyLogRatio_le (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |cauchyLogRatio a s y| ≤ M := by
  let C : ℝ := max (2 + 2 * a ^ 2 + s ^ 2) (2 + (2 * a ^ 2 + 1) / s ^ 2) + 1
  have hC1 : 1 ≤ C := by
    have : 0 ≤ max (2 + 2 * a ^ 2 + s ^ 2) (2 + (2 * a ^ 2 + 1) / s ^ 2) :=
      le_max_of_le_left (by positivity)
    linarith
  refine ⟨Real.log C, Real.log_nonneg hC1, fun y ↦ ?_⟩
  have hden : 0 < y ^ 2 + 1 := by positivity
  have hupper : ((y - a) ^ 2 + s ^ 2) / (y ^ 2 + 1) ≤ C := by
    rw [div_le_iff₀ hden]
    have h1 : (y - a) ^ 2 ≤ 2 * y ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (y + a)]
    have h2 : 2 + 2 * a ^ 2 + s ^ 2 ≤ C :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    nlinarith [sq_nonneg y]
  have hlower : C⁻¹ ≤ ((y - a) ^ 2 + s ^ 2) / (y ^ 2 + 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden]
    have h1 : y ^ 2 ≤ 2 * (y - a) ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (y - 2 * a)]
    have h2 : 2 + (2 * a ^ 2 + 1) / s ^ 2 ≤ C :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hC2 : 2 ≤ C := by
      have h0 : 0 ≤ (2 * a ^ 2 + 1) / s ^ 2 := by positivity
      linarith
    have hCs : 2 * a ^ 2 + 1 ≤ C * s ^ 2 := by
      have h3 : (2 + (2 * a ^ 2 + 1) / s ^ 2) * s ^ 2 = 2 * s ^ 2 + 2 * a ^ 2 + 1 := by
        field_simp; ring
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
      nlinarith [sq_nonneg s]
    nlinarith [sq_nonneg (y - a)]
  rw [abs_le, cauchyLogRatio, ← Real.log_inv]
  exact ⟨Real.log_le_log (by positivity) hlower, Real.log_le_log (by positivity) hupper⟩

private lemma integrable_cauchyPDFReal_mul_cauchyLogRatio (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y ↦ cauchyPDFReal 0 1 y * cauchyLogRatio a s y) := by
  obtain ⟨M, _, hbound⟩ := abs_cauchyLogRatio_le a hs
  refine ((integrable_cauchyPDFReal (γ := 1) 0).const_mul M).mono'
    (by unfold cauchyLogRatio; fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyPDF_pos 0 one_ne_zero y).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound y) (cauchyPDF_pos 0 one_ne_zero y).le

private noncomputable def cauchyLogIntegral (a s : ℝ) : ℝ :=
  ∫ y, cauchyPDFReal 0 1 y * cauchyLogRatio a s y

private lemma tendsto_div_one_add_sq_atTop : Tendsto (fun t : ℝ ↦ t / (1 + t ^ 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
    div_le_iff₀ (by positivity), le_inv_mul_iff₀ ht]
  nlinarith

private lemma tendsto_div_one_add_sq_atBot : Tendsto (fun t : ℝ ↦ t / (1 + t ^ 2)) atBot (𝓝 0) := by
  have heq : (fun t : ℝ ↦ t / (1 + t ^ 2)) = fun t : ℝ ↦ -((-t) / (1 + (-t) ^ 2)) := by ext t; ring
  rw [heq, ← neg_zero]
  exact (tendsto_div_one_add_sq_atTop.comp tendsto_neg_atBot_atTop).neg

private lemma integral_inv_one_add_sq_sq : ∫ y : ℝ, ((1 + y ^ 2) ^ 2)⁻¹ = Real.pi / 2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
      (2 * ((1 + y ^ 2) ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) y := fun y ↦ by
    convert (hasDerivAt_id' y).div ((hasDerivAt_pow 2 y).const_add 1) (by positivity) using 1
    field_simp; ring
  have hint2 : Integrable (fun y : ℝ ↦ ((1 + y ^ 2) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg y]))
  have h0 := integral_of_hasDerivAt_of_tendsto hd
    ((hint2.const_mul 2).sub integrable_inv_one_add_sq)
    tendsto_div_one_add_sq_atBot tendsto_div_one_add_sq_atTop
  rw [sub_zero, integral_sub (hint2.const_mul 2) integrable_inv_one_add_sq, integral_const_mul,
    integral_univ_inv_one_add_sq] at h0
  linarith

private lemma integrable_inv_sub_sq_add_sq (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable fun y : ℝ ↦ ((y - a) ^ 2 + s ^ 2)⁻¹ := by
  have heq : (fun y : ℝ ↦ ((y - a) ^ 2 + s ^ 2)⁻¹) =
      fun y : ℝ ↦ s ^ (-2 : ℝ) * (1 + (s⁻¹ * (y - a)) ^ 2)⁻¹ := by
    ext y; rw [Real.rpow_neg hs.le, Real.rpow_two]; field_simp; ring
  rw [heq]
  exact ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hs.ne')).comp_sub_right
    a).const_mul _

private lemma integral_inv_sub_sq_add_sq (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, ((y - a) ^ 2 + s ^ 2)⁻¹ = Real.pi / s := by
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ (y ^ 2 + s ^ 2)⁻¹)]
  have hrew : (fun y : ℝ ↦ (y ^ 2 + s ^ 2)⁻¹) =
      fun y : ℝ ↦ s ^ (-2 : ℝ) * (1 + (s⁻¹ * y) ^ 2)⁻¹ := by
    ext y; rw [Real.rpow_neg hs.le, Real.rpow_two]; field_simp; ring
  rw [hrew, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hs),
    Real.rpow_neg hs.le, Real.rpow_two]
  field_simp

private lemma integrable_cauchyLog_deriv (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable fun y : ℝ ↦ 2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2) := by
  let M : ℝ := 2 * |a| + 2 * |1 - a ^ 2 - s ^ 2| + 2 * |a|
  let K : ℝ := 2 + (2 * a ^ 2 + 1) / s ^ 2
  have hK : 0 < K := by positivity
  refine (integrable_inv_one_add_sq.const_mul (M * K)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hratio : 2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2) =
      (2 * a * y ^ 2 + 2 * (1 - a ^ 2 - s ^ 2) * y - 2 * a) /
        (((y - a) ^ 2 + s ^ 2) * (1 + y ^ 2)) := by field_simp; ring
  rw [hratio, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < ((y - a) ^ 2 + s ^ 2) * (1 + y ^ 2)),
    div_le_iff₀ (by positivity)]
  have hy : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have hnum_le : |2 * a * y ^ 2 + 2 * (1 - a ^ 2 - s ^ 2) * y - 2 * a| ≤ M * (1 + y ^ 2) := by
    have htri : |2 * a * y ^ 2 + 2 * (1 - a ^ 2 - s ^ 2) * y - 2 * a| ≤
        2 * |a| * y ^ 2 + 2 * |1 - a ^ 2 - s ^ 2| * |y| + 2 * |a| := by
      have := abs_sub (2 * a * y ^ 2 + 2 * (1 - a ^ 2 - s ^ 2) * y) (2 * a)
      have := abs_add_le (2 * a * y ^ 2) (2 * (1 - a ^ 2 - s ^ 2) * y)
      simp only [abs_mul, Nat.abs_ofNat, abs_pow, sq_abs] at *; linarith
    have : M * (1 + y ^ 2) = 2 * |a| * (1 + y ^ 2) + 2 * |1 - a ^ 2 - s ^ 2| * (1 + y ^ 2) +
        2 * |a| * (1 + y ^ 2) := by simp [M]; ring
    nlinarith [abs_nonneg a, abs_nonneg (1 - a ^ 2 - s ^ 2), sq_nonneg y]
  have hden_ge : 1 + y ^ 2 ≤ K * ((y - a) ^ 2 + s ^ 2) := by
    have h1 : y ^ 2 ≤ 2 * (y - a) ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (y - 2 * a)]
    have h3 : K * s ^ 2 = 2 * s ^ 2 + 2 * a ^ 2 + 1 := by simp [K]; field_simp; ring
    nlinarith [sq_nonneg (y - a), sq_nonneg s]
  calc |2 * a * y ^ 2 + 2 * (1 - a ^ 2 - s ^ 2) * y - 2 * a|
    _ ≤ M * (1 + y ^ 2) := hnum_le
    _ ≤ M * (K * ((y - a) ^ 2 + s ^ 2)) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
    _ = M * K * (1 + y ^ 2)⁻¹ * (((y - a) ^ 2 + s ^ 2) * (1 + y ^ 2)) := by field_simp

private lemma integral_cauchyLog_deriv_eq_zero (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, (2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2)) = 0 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.log (((t - a) ^ 2 + s ^ 2) / (1 + t ^ 2)))
      (2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2)) y := fun y ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 + s ^ 2) (2 * (y - a)) y := by
      simpa using ((hasDerivAt_id' y).sub_const a |>.pow 2).add_const (s ^ 2)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have hdiv := hnum.div hden (by positivity : 1 + y ^ 2 ≠ 0)
    have hpos : ((y - a) ^ 2 + s ^ 2) / (1 + y ^ 2) ≠ 0 := by positivity
    convert hdiv.log hpos using 1; simp only [Pi.div_apply]; field_simp
  have hlim_top (b : ℝ) : Tendsto (fun t : ℝ ↦ Real.log (((t - b) ^ 2 + s ^ 2) / (1 + t ^ 2)))
      atTop (𝓝 0) := by
    rw [← Real.log_one]
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    have hsplit : (fun t : ℝ ↦ ((t - b) ^ 2 + s ^ 2) / (1 + t ^ 2)) = fun t : ℝ ↦
        1 + (-2 * b) * (t / (1 + t ^ 2)) + (b ^ 2 + s ^ 2 - 1) * (1 + t ^ 2)⁻¹ := by
      ext t; field_simp; ring
    rw [hsplit]
    have hinv0 : Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero))
    simpa using (tendsto_const_nhds.add
      (tendsto_div_one_add_sq_atTop.const_mul (-2 * b))).add (hinv0.const_mul (b ^ 2 + s ^ 2 - 1))
  have hlim_bot : Tendsto (fun t : ℝ ↦ Real.log (((t - a) ^ 2 + s ^ 2) / (1 + t ^ 2)))
      atBot (𝓝 0) := by
    have heq : (fun t : ℝ ↦ Real.log (((t - a) ^ 2 + s ^ 2) / (1 + t ^ 2))) =
        fun t : ℝ ↦ Real.log ((((-t) - (-a)) ^ 2 + s ^ 2) / (1 + (-t) ^ 2)) := by
      ext t; congr 1; ring
    rw [heq]; exact (hlim_top (-a)).comp tendsto_neg_atBot_atTop
  simpa using integral_of_hasDerivAt_of_tendsto hd (integrable_cauchyLog_deriv a hs)
    hlim_bot (hlim_top a)

private lemma hasDerivAt_cauchyLogIntegral_left (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ cauchyLogIntegral x s) (2 * a / ((s + 1) ^ 2 + a ^ 2)) a := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ cauchyPDFReal 0 1 y * cauchyLogRatio x s y
  let F' : ℝ → ℝ → ℝ := fun x y ↦ cauchyPDFReal 0 1 y * (-2 * (y - x) / ((y - x) ^ 2 + s ^ 2))
  -- Step 1: Differentiate under the integral sign with respect to `x`.
  have hdiff : ∀ (x y : ℝ), HasDerivAt (F · y) (F' x y) x := fun x y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (y - t) ^ 2 + s ^ 2) (-2 * (y - x)) x := by
      convert (((hasDerivAt_id' x).const_sub y).pow 2).add_const (s ^ 2) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ cauchyLogRatio t s y)
        (-2 * (y - x) / ((y - x) ^ 2 + s ^ 2)) x := by
      unfold cauchyLogRatio
      have hdiv := h1.div_const (y ^ 2 + 1)
      have hpos : ((y - x) ^ 2 + s ^ 2) / (y ^ 2 + 1) ≠ 0 := by positivity
      convert hdiv.log hpos using 1; field_simp
    simpa [F, F'] using h2.const_mul (cauchyPDFReal 0 1 y)
  have hbound : ∀ (y x : ℝ), ‖F' x y‖ ≤ cauchyPDFReal 0 1 y * s⁻¹ := fun y x ↦ by
    have hpdf := (cauchyPDF_pos 0 one_ne_zero y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf]
    refine mul_le_mul_of_nonneg_left ?_ hpdf
    rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < (y - x) ^ 2 + s ^ 2),
      div_le_iff₀ (by positivity), le_inv_mul_iff₀ hs]
    nlinarith [sq_abs (y - x), sq_nonneg (s - |y - x|)]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) univ_mem
    (Eventually.of_forall fun x ↦
      (integrable_cauchyPDFReal_mul_cauchyLogRatio x hs).aestronglyMeasurable)
    (integrable_cauchyPDFReal_mul_cauchyLogRatio a hs) (by unfold F'; fun_prop)
    (ae_of_all _ fun y x _ ↦ hbound y x) ((integrable_cauchyPDFReal (γ := 1) 0).mul_const s⁻¹)
    (ae_of_all _ fun y x _ ↦ hdiff x y)).2
  -- Step 2: Evaluate `∫ y, F' a y` by oddness at `a = 0` and partial fractions for `a ≠ 0`.
  suffices hint_eq : ∫ y, F' a y = 2 * a / ((s + 1) ^ 2 + a ^ 2) by
    simpa [F, cauchyLogIntegral, hint_eq] using hmain
  by_cases ha : a = 0
  · subst ha
    have hodd : ∀ y : ℝ, F' 0 (-1 * y) = -F' 0 y := fun y ↦ by
      simp [F', cauchyPDFReal_def]; ring
    have hneg := Measure.integral_comp_mul_left (F' 0) (-1 : ℝ)
    simp only [smul_eq_mul] at hneg
    simp_rw [hodd, integral_neg] at hneg
    simp only [mul_zero, zero_div]; linarith
  · let P : ℝ := (s + 1) ^ 2 + a ^ 2
    let Q : ℝ := (s - 1) ^ 2 + a ^ 2
    have hP : 0 < P := by positivity
    have hQ : 0 < Q := by positivity
    let C : ℝ := (-a ^ 2 + s ^ 2 - 1) / (P * Q)
    let A : ℝ := (1 + (1 - a ^ 2 - s ^ 2) * C) / a
    let B : ℝ := -A - 2 * a * C
    have h1 : a * A = 1 + (1 - a ^ 2 - s ^ 2) * C := by simp [A]; field_simp
    have h2 : P * Q * C = -a ^ 2 + s ^ 2 - 1 := by simp [C]; field_simp
    have hpf : ∀ y : ℝ, F' a y =
        (Real.pi⁻¹ * A) * (1 + y ^ 2)⁻¹ + (Real.pi⁻¹ * B) * ((y - a) ^ 2 + s ^ 2)⁻¹ +
        (Real.pi⁻¹ * C) * (2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2)) := by
      intro y
      have hPQ : P * Q = (a ^ 2 + s ^ 2 - 1) ^ 2 + 4 * a ^ 2 := by simp [P, Q]; ring
      have hc0 : (a ^ 2 + s ^ 2) * A + B - 2 * a * C = 2 * a := by
        apply mul_left_cancel₀ ha
        calc a * ((a ^ 2 + s ^ 2) * A + B - 2 * a * C)
          _ = (s ^ 2 - 1 + a ^ 2) * (a * A) - 4 * a ^ 2 * C := by dsimp only [B]; ring
          _ = (s ^ 2 - 1 + a ^ 2) - P * Q * C := by rw [h1, hPQ]; ring
          _ = a * (2 * a) := by rw [h2]; ring
      have hc1 : -2 * a * A + 2 * (1 - a ^ 2 - s ^ 2) * C = -2 := by linarith [h1]
      have hc2 : A + B + 2 * a * C = 0 := by dsimp only [B]; ring
      have hpoly : A * ((y - a) ^ 2 + s ^ 2) + B * (1 + y ^ 2) +
          C * (2 * (y - a) * (1 + y ^ 2) - 2 * y * ((y - a) ^ 2 + s ^ 2)) = -2 * (y - a) := by
        calc _ = (A + B + 2 * a * C) * y ^ 2 + (-2 * a * A + 2 * (1 - a ^ 2 - s ^ 2) * C) * y +
              ((a ^ 2 + s ^ 2) * A + B - 2 * a * C) := by ring
          _ = -2 * (y - a) := by rw [hc2, hc1, hc0]; ring
      have hden1 : 1 + y ^ 2 ≠ 0 := by positivity
      have hden2 : (y - a) ^ 2 + s ^ 2 ≠ 0 := by positivity
      simp only [F', cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow, sub_zero]
      rw [show y ^ 2 + 1 = 1 + y ^ 2 by ring]
      apply mul_right_cancel₀ (mul_ne_zero hden1 hden2)
      have hlhs : Real.pi⁻¹ * (1 + y ^ 2)⁻¹ * (-2 * (y - a) / ((y - a) ^ 2 + s ^ 2)) *
          ((1 + y ^ 2) * ((y - a) ^ 2 + s ^ 2)) = Real.pi⁻¹ * (-2 * (y - a)) := by field_simp
      have hrhs : (Real.pi⁻¹ * A * (1 + y ^ 2)⁻¹ + Real.pi⁻¹ * B * ((y - a) ^ 2 + s ^ 2)⁻¹ +
          Real.pi⁻¹ * C * (2 * (y - a) / ((y - a) ^ 2 + s ^ 2) - 2 * y / (1 + y ^ 2))) *
          ((1 + y ^ 2) * ((y - a) ^ 2 + s ^ 2)) =
          Real.pi⁻¹ * (A * ((y - a) ^ 2 + s ^ 2) + B * (1 + y ^ 2) +
            C * (2 * (y - a) * (1 + y ^ 2) - 2 * y * ((y - a) ^ 2 + s ^ 2))) := by
        calc _ = Real.pi⁻¹ * A * ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)) * ((y - a) ^ 2 + s ^ 2) +
              Real.pi⁻¹ * B * (((y - a) ^ 2 + s ^ 2)⁻¹ * ((y - a) ^ 2 + s ^ 2)) * (1 + y ^ 2) +
              Real.pi⁻¹ * C * (2 * (y - a) * (((y - a) ^ 2 + s ^ 2)⁻¹ * ((y - a) ^ 2 + s ^ 2)) *
                (1 + y ^ 2) - 2 * y * ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)) * ((y - a) ^ 2 + s ^ 2)) := by
              simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [inv_mul_cancel₀ hden1, inv_mul_cancel₀ hden2]; ring
      rw [hlhs, hrhs, hpoly]
    -- Step 3: Integrate each partial-fraction term and simplify coefficients.
    have hi1 := integrable_inv_one_add_sq.const_mul (Real.pi⁻¹ * A)
    have hi2 := (integrable_inv_sub_sq_add_sq a hs).const_mul (Real.pi⁻¹ * B)
    have hi3 := (integrable_cauchyLog_deriv a hs).const_mul (Real.pi⁻¹ * C)
    simp_rw [hpf]
    rw [integral_add (f := fun y ↦ Real.pi⁻¹ * A * (1 + y ^ 2)⁻¹ +
          Real.pi⁻¹ * B * ((y - a) ^ 2 + s ^ 2)⁻¹) (hi1.add hi2) hi3,
      integral_add (f := fun y ↦ Real.pi⁻¹ * A * (1 + y ^ 2)⁻¹) hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_univ_inv_one_add_sq, integral_inv_sub_sq_add_sq a hs,
      integral_cauchyLog_deriv_eq_zero a hs]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have halg : A + B / s = 2 * a / P := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hs.ne') hP.ne')
      calc a * s * P * (A + B / s)
        _ = P * (s * (a * A) + a * B) := by field_simp
        _ = P * ((s - 1) * (a * A) - 2 * a ^ 2 * C) := by dsimp only [B]; ring
        _ = (s - 1) * P - (s + 1) * (P * Q * C) := by rw [h1]; simp [P, Q]; ring
        _ = a * s * P * (2 * a / P) := by
            rw [h2, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hP.ne']; ring
    calc Real.pi⁻¹ * A * Real.pi + Real.pi⁻¹ * B * (Real.pi / s) + Real.pi⁻¹ * C * 0
      _ = (Real.pi⁻¹ * Real.pi) * (A + B / s) := by ring
      _ = A + B / s := by rw [inv_mul_cancel₀ hpi, one_mul]
      _ = 2 * a / P := halg

private lemma cauchyLogIntegral_sub_zero (a : ℝ) {s : ℝ} (hs : 0 < s) :
    cauchyLogIntegral a s - cauchyLogIntegral 0 s =
      Real.log (((s + 1) ^ 2 + a ^ 2) / (s + 1) ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ cauchyLogIntegral x s - Real.log (((s + 1) ^ 2 + x ^ 2) / (s + 1) ^ 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f 0 x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (s + 1) ^ 2 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add ((s + 1) ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (((s + 1) ^ 2 + t ^ 2) / (s + 1) ^ 2))
        (2 * x / ((s + 1) ^ 2 + x ^ 2)) x := by
      have hdiv := h1.div_const ((s + 1) ^ 2)
      have hpos : ((s + 1) ^ 2 + x ^ 2) / (s + 1) ^ 2 ≠ 0 := by positivity
      convert hdiv.log hpos using 1; field_simp
    convert (hasDerivAt_cauchyLogIntegral_left x hs).sub h2 using 1; simp
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hf_deriv x).differentiableAt)
    (fun x ↦ (hf_deriv x).deriv) a 0
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hconst
  rw [div_self (by positivity), Real.log_one, sub_zero] at hconst
  linarith

private lemma hasDerivAt_cauchyLogIntegral_right {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ cauchyLogIntegral 0 t) (2 / (s + 1)) s := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ cauchyPDFReal 0 1 y * cauchyLogRatio 0 t y
  let F' : ℝ → ℝ → ℝ := fun t y ↦ cauchyPDFReal 0 1 y * (2 * t / (y ^ 2 + t ^ 2))
  let U : Set ℝ := Ioo (s / 2) (s + 1)
  have hU : U ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hdiff : ∀ (y : ℝ), ∀ t ∈ U, HasDerivAt (F · y) (F' t y) t := fun y t ht ↦ by
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have h1 : HasDerivAt (fun r : ℝ ↦ (y - 0) ^ 2 + r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add ((y - 0) ^ 2)
    have h2 : HasDerivAt (fun r : ℝ ↦ cauchyLogRatio 0 r y) (2 * t / (y ^ 2 + t ^ 2)) t := by
      unfold cauchyLogRatio
      have hdiv := h1.div_const (y ^ 2 + 1)
      have hpos : ((y - 0) ^ 2 + t ^ 2) / (y ^ 2 + 1) ≠ 0 :=
        div_ne_zero (by nlinarith [ht0]) (by positivity)
      convert hdiv.log hpos using 1; field_simp; ring
    simpa [F, F'] using h2.const_mul (cauchyPDFReal 0 1 y)
  have hbound : ∀ (y : ℝ), ∀ t ∈ U,
      ‖F' t y‖ ≤ cauchyPDFReal 0 1 y * (2 * (s + 1) / (s / 2) ^ 2) := fun y t ht ↦ by
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hpdf := (cauchyPDF_pos 0 one_ne_zero y).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf]
    refine mul_le_mul_of_nonneg_left ?_ hpdf
    rw [abs_of_pos (div_pos (by linarith [ht0]) (by nlinarith [ht0]))]
    exact div_le_div₀ (by positivity) (by linarith [ht.2]) (by positivity)
      (by nlinarith [sq_nonneg y, ht.1])
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hU] with t ht
    exact (integrable_cauchyPDFReal_mul_cauchyLogRatio 0
      (lt_trans (by positivity) ht.1)).aestronglyMeasurable
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hU hmeas
    (integrable_cauchyPDFReal_mul_cauchyLogRatio 0 hs) (by unfold F'; fun_prop)
    (ae_of_all _ hbound) ((integrable_cauchyPDFReal (γ := 1) 0).mul_const _)
    (ae_of_all _ hdiff)).2
  suffices hint_eq : ∫ y, F' s y = 2 / (s + 1) by simpa [F, cauchyLogIntegral, hint_eq] using hmain
  by_cases hs1 : s = 1
  · subst hs1
    have heq : F' 1 = fun y : ℝ ↦ (2 * Real.pi⁻¹) * ((1 + y ^ 2) ^ 2)⁻¹ := by
      ext y; simp only [F', cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow, sub_zero]
      rw [show y ^ 2 + 1 = 1 + y ^ 2 by ring, ← inv_pow]; ring
    rw [heq, integral_const_mul, integral_inv_one_add_sq_sq]
    field_simp [Real.pi_ne_zero]; norm_num
  · have hsub1 : s ^ 2 - 1 ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (by linear_combination h0 : (s - 1) * (s + 1) = 0) with h | h
      · exact hs1 (sub_eq_zero.mp h)
      · linarith
    have heq : F' s = fun y : ℝ ↦ (Real.pi⁻¹ * (2 * s / (s ^ 2 - 1))) *
        ((1 + y ^ 2)⁻¹ - ((y - 0) ^ 2 + s ^ 2)⁻¹) := by
      ext y; simp only [F', cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow, sub_zero]
      field_simp; ring
    rw [heq, integral_const_mul,
      integral_sub integrable_inv_one_add_sq (integrable_inv_sub_sq_add_sq 0 hs),
      integral_univ_inv_one_add_sq, integral_inv_sub_sq_add_sq 0 hs,
      show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    field_simp [Real.pi_ne_zero]

private lemma cauchyLogIntegral_zero {s : ℝ} (hs : 0 < s) :
    cauchyLogIntegral 0 s = 2 * Real.log ((s + 1) / 2) := by
  let g : ℝ → ℝ := fun t ↦ cauchyLogIntegral 0 t - 2 * Real.log ((t + 1) / 2)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) / 2) (2⁻¹) t := by
      simpa using ((hasDerivAt_id' t).add_const 1).div_const 2
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * Real.log ((r + 1) / 2)) (2 / (t + 1)) t := by
      convert (h1.log (by positivity)).const_mul 2 using 1; field_simp
    convert (hasDerivAt_cauchyLogIntegral_right ht0).sub h2 using 1; simp
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg_deriv t ht).deriv) hs (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
  have hg1 : g 1 = 0 := by
    have h0 : cauchyLogIntegral 0 1 = 0 := by simp [cauchyLogIntegral, cauchyLogRatio]
    simp [g, h0]
  linarith [hconst]

private lemma cauchyLogIntegral_eq (a : ℝ) {s : ℝ} (hs : 0 < s) :
    cauchyLogIntegral a s = Real.log (((s + 1) ^ 2 + a ^ 2) / 4) := by
  have h1 := cauchyLogIntegral_sub_zero a hs
  have h3 : 2 * Real.log ((s + 1) / 2) = Real.log (((s + 1) / 2) ^ 2) := by rw [Real.log_pow]; ring
  rw [cauchyLogIntegral_zero hs, h3, sub_eq_iff_eq_add, add_comm,
    ← Real.log_mul (by positivity) (by positivity)] at h1
  have hrat : ((s + 1) / 2) ^ 2 * (((s + 1) ^ 2 + a ^ 2) / (s + 1) ^ 2) =
      ((s + 1) ^ 2 + a ^ 2) / 4 := by field_simp; ring
  rwa [hrat] at h1

/-- For nonzero scales `γ₁` and `γ₂`, the log-likelihood ratio
`llr (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂)` is integrable under `cauchyMeasure x₁ γ₁`. -/
theorem integrable_llr_cauchyMeasure (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    Integrable (llr (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂)) (cauchyMeasure x₁ γ₁) := by
  rw [integrable_congr (llr_cauchyMeasure_ae x₁ x₂ hγ₁ hγ₂)]
  have hγ₁' : (0 : ℝ) < γ₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₁)
  have hγ₂' : (0 : ℝ) < γ₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₂)
  obtain ⟨M, _, hbound⟩ := abs_cauchyLogRatio_le ((x₂ - x₁) / γ₁) (div_pos hγ₂' hγ₁')
  refine (integrable_const _).add
    (Integrable.of_bound (Measurable.log (by fun_prop)).aestronglyMeasurable M
      (ae_of_all _ fun x ↦ ?_))
  have hrel : Real.log (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)) =
      cauchyLogRatio ((x₂ - x₁) / γ₁) (γ₂ / γ₁) ((x - x₁) / γ₁) := by
    simp only [cauchyLogRatio]; congr 1; field_simp; ring
  rw [Real.norm_eq_abs, hrel]; exact hbound ((x - x₁) / γ₁)

/-- Relative entropy between two nondegenerate univariate Cauchy measures on `ℝ` is finite. -/
theorem klDiv_cauchyMeasure_ne_top {x₁ x₂ : ℝ} {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) ≠ ∞ :=
  klDiv_ne_top (cauchyMeasure_absolutelyContinuous_cauchyMeasure x₁ x₂ hγ₁ hγ₂)
    (integrable_llr_cauchyMeasure x₁ x₂ hγ₁ hγ₂)

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Cauchy measures on `ℝ`. -/
theorem toReal_klDiv_cauchyMeasure (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    (klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂)).toReal =
      Real.log ((((γ₁ : ℝ) + γ₂) ^ 2 + (x₁ - x₂) ^ 2) / (4 * (γ₁ : ℝ) * γ₂)) := by
  have hac := cauchyMeasure_absolutelyContinuous_cauchyMeasure x₁ x₂ hγ₁ hγ₂
  have hγ₁' : (0 : ℝ) < γ₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₁)
  have hγ₂' : (0 : ℝ) < γ₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ₂)
  -- Step 1: Express `klDiv` as a Lebesgue integral against the Cauchy density.
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_cauchyMeasure_ae x₁ x₂ hγ₁ hγ₂),
    cauchyMeasure_of_scale_ne_zero x₁ hγ₁,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF x₁ γ₁)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew1 : (fun x : ℝ ↦ (cauchyPDF x₁ γ₁ x).toReal •
      (Real.log ((γ₁ : ℝ) / γ₂) +
        Real.log (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)))) =
      fun x : ℝ ↦ cauchyPDFReal x₁ γ₁ x * (Real.log ((γ₁ : ℝ) / γ₂) +
        Real.log (((x - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) / ((x - x₁) ^ 2 + (γ₁ : ℝ) ^ 2))) := by
    ext x; rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos x₁ hγ₁ x).le, smul_eq_mul]
  -- Step 2: Standardize to `cauchyPDFReal 0 1` via `x = x₁ + γ₁ * y` and evaluate
  -- `cauchyLogIntegral`.
  rw [hrew1, ← integral_add_left_eq_self _ x₁]
  have hscale : ∀ f : ℝ → ℝ, ∫ u, f u = (γ₁ : ℝ) * ∫ y, f ((γ₁ : ℝ) * y) := fun f ↦ by
    rw [Measure.integral_comp_mul_left f (γ₁ : ℝ), abs_inv, abs_of_pos hγ₁', smul_eq_mul,
      mul_inv_cancel_left₀ hγ₁'.ne']
  rw [hscale, ← integral_const_mul]
  let a : ℝ := (x₂ - x₁) / γ₁
  let s : ℝ := (γ₂ : ℝ) / γ₁
  have hs : 0 < s := div_pos hγ₂' hγ₁'
  have hrew2 : (fun y : ℝ ↦ (γ₁ : ℝ) * (cauchyPDFReal x₁ γ₁ (x₁ + (γ₁ : ℝ) * y) *
      (Real.log ((γ₁ : ℝ) / γ₂) +
        Real.log (((x₁ + (γ₁ : ℝ) * y - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) /
          ((x₁ + (γ₁ : ℝ) * y - x₁) ^ 2 + (γ₁ : ℝ) ^ 2))))) =
      fun y : ℝ ↦ cauchyPDFReal 0 1 y * Real.log ((γ₁ : ℝ) / γ₂) +
        cauchyPDFReal 0 1 y * cauchyLogRatio a s y := by
    ext y
    have hpdf : (γ₁ : ℝ) * cauchyPDFReal x₁ γ₁ (x₁ + (γ₁ : ℝ) * y) = cauchyPDFReal 0 1 y := by
      simp only [cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow]; field_simp; ring
    have hlog : Real.log (((x₁ + (γ₁ : ℝ) * y - x₂) ^ 2 + (γ₂ : ℝ) ^ 2) /
        ((x₁ + (γ₁ : ℝ) * y - x₁) ^ 2 + (γ₁ : ℝ) ^ 2)) = cauchyLogRatio a s y := by
      simp only [cauchyLogRatio, a, s]; congr 1; field_simp; ring
    rw [← mul_assoc, hpdf, hlog, mul_add]
  rw [hrew2, integral_add (f := fun y ↦ cauchyPDFReal 0 1 y * Real.log ((γ₁ : ℝ) / γ₂))
      ((integrable_cauchyPDFReal (γ := 1) 0).mul_const _)
      (integrable_cauchyPDFReal_mul_cauchyLogRatio a hs),
    integral_mul_const, integral_cauchyPDFReal_eq_one 0 one_ne_zero, one_mul]
  change Real.log ((γ₁ : ℝ) / γ₂) + cauchyLogIntegral a s = _
  rw [cauchyLogIntegral_eq a hs, ← Real.log_mul (by positivity) (by positivity)]
  congr 1; simp only [a, s]; field_simp; ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Cauchy measures on `ℝ`. -/
theorem klDiv_cauchyMeasure (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) =
      ENNReal.ofReal (Real.log ((((γ₁ : ℝ) + γ₂) ^ 2 + (x₁ - x₂) ^ 2) / (4 * (γ₁ : ℝ) * γ₂))) := by
  rw [← ENNReal.ofReal_toReal (klDiv_cauchyMeasure_ne_top hγ₁ hγ₂),
    toReal_klDiv_cauchyMeasure x₁ x₂ hγ₁ hγ₂]

/-- Real-valued closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Cauchy measures with the same scale `γ`. -/
theorem toReal_klDiv_cauchyMeasure_same_scale (x₁ x₂ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (klDiv (cauchyMeasure x₁ γ) (cauchyMeasure x₂ γ)).toReal =
      Real.log (1 + (x₁ - x₂) ^ 2 / (4 * (γ : ℝ) ^ 2)) := by
  have hγ' : (γ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hγ
  rw [toReal_klDiv_cauchyMeasure x₁ x₂ hγ hγ]; congr 1; field_simp [hγ']; ring

/-- Extended-nonnegative closed form for the Kullback–Leibler divergence between two nondegenerate
univariate Cauchy measures with the same scale `γ`. -/
theorem klDiv_cauchyMeasure_same_scale (x₁ x₂ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ) (cauchyMeasure x₂ γ) =
      ENNReal.ofReal (Real.log (1 + (x₁ - x₂) ^ 2 / (4 * (γ : ℝ) ^ 2))) := by
  rw [← ENNReal.ofReal_toReal (klDiv_cauchyMeasure_ne_top hγ hγ),
    toReal_klDiv_cauchyMeasure_same_scale x₁ x₂ hγ]

/-- Symmetry of the Kullback–Leibler divergence between two nondegenerate Cauchy measures on `ℝ`. -/
theorem klDiv_cauchyMeasure_comm (x₁ x₂ : ℝ) {γ₁ γ₂ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) =
      klDiv (cauchyMeasure x₂ γ₂) (cauchyMeasure x₁ γ₁) := by
  rw [klDiv_cauchyMeasure x₁ x₂ hγ₁ hγ₂, klDiv_cauchyMeasure x₂ x₁ hγ₂ hγ₁]; congr 2; ring

/-- Quadratic upper bound for the Kullback–Leibler divergence between two nondegenerate Cauchy
measures with the same scale `γ`. -/
theorem klDiv_cauchyMeasure_le (x₁ x₂ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ) (cauchyMeasure x₂ γ) ≤
      ENNReal.ofReal ((x₁ - x₂) ^ 2 / (4 * (γ : ℝ) ^ 2)) := by
  rw [klDiv_cauchyMeasure_same_scale x₁ x₂ hγ]
  exact ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))

end ClosedForm

/-! ### Degenerate scale boundary and non-vacuity -/

section BoundaryAndWitness

/-- A Dirac Cauchy measure (`γ₁ = 0`) has infinite Kullback–Leibler divergence relative to any
nondegenerate Cauchy measure (`γ₂ ≠ 0`). -/
theorem klDiv_cauchyMeasure_zero_left (x₁ x₂ : ℝ) {γ₂ : ℝ≥0} (hγ₂ : γ₂ ≠ 0) :
    klDiv (cauchyMeasure x₁ 0) (cauchyMeasure x₂ γ₂) = ∞ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h1 : cauchyMeasure x₁ 0 {x₁} = 0 :=
    hac (cauchyMeasure_absolutelyContinuous_volume x₂ hγ₂ Real.volume_singleton)
  simp at h1

/-- A nondegenerate Cauchy measure (`γ₁ ≠ 0`) has infinite Kullback–Leibler divergence relative to
any Dirac Cauchy measure (`γ₂ = 0`). -/
theorem klDiv_cauchyMeasure_zero_right (x₁ x₂ : ℝ) {γ₁ : ℝ≥0} (hγ₁ : γ₁ ≠ 0) :
    klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ 0) = ∞ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h1 : cauchyMeasure x₁ γ₁ {x₂}ᶜ = 0 := hac (by simp)
  have h2 : cauchyMeasure x₁ γ₁ {x₂} = 0 :=
    cauchyMeasure_absolutelyContinuous_volume x₁ hγ₁ Real.volume_singleton
  have htot := measure_add_measure_compl (μ := cauchyMeasure x₁ γ₁) (measurableSet_singleton x₂)
  rw [h1, h2, add_zero, measure_univ] at htot
  exact one_ne_zero htot.symm

/-- Between two zero-scale Cauchy measures (Dirac masses), the Kullback–Leibler divergence is `0`
when the locations coincide and `∞` otherwise. -/
theorem klDiv_cauchyMeasure_zero_zero (x₁ x₂ : ℝ) :
    klDiv (cauchyMeasure x₁ 0) (cauchyMeasure x₂ 0) = if x₁ = x₂ then 0 else ∞ := by
  split_ifs with h
  · subst h; exact klDiv_self _
  · refine klDiv_of_not_ac fun hac ↦ ?_
    have h1 : cauchyMeasure x₁ 0 {x₁} = 0 := hac (by
      simp [cauchyMeasure_zero_scale, Measure.dirac_apply' _ (measurableSet_singleton _), h])
    simp at h1

/-- Exact finiteness characterization for the Kullback–Leibler divergence between two univariate
Cauchy measures on `ℝ`. -/
theorem klDiv_cauchyMeasure_ne_top_iff (x₁ x₂ : ℝ) (γ₁ γ₂ : ℝ≥0) :
    klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) ≠ ∞ ↔
      (γ₁ ≠ 0 ∧ γ₂ ≠ 0) ∨ (γ₁ = 0 ∧ γ₂ = 0 ∧ x₁ = x₂) := by
  by_cases hγ₁ : γ₁ = 0 <;> by_cases hγ₂ : γ₂ = 0
  · subst hγ₁ hγ₂; rw [klDiv_cauchyMeasure_zero_zero]; split_ifs with hx <;> simp [hx]
  · subst hγ₁; rw [klDiv_cauchyMeasure_zero_left x₁ x₂ hγ₂]; simp [hγ₂]
  · subst hγ₂; rw [klDiv_cauchyMeasure_zero_right x₁ x₂ hγ₁]; simp [hγ₁]
  · simp [hγ₁, hγ₂, klDiv_cauchyMeasure_ne_top hγ₁ hγ₂]

/-- Non-vacuity witness: two distinct nondegenerate Cauchy laws have strictly positive, finite
Kullback–Leibler divergence. -/
theorem exists_cauchyMeasure_klDiv_pos_lt_top :
    ∃ (x₁ x₂ : ℝ) (γ₁ γ₂ : ℝ≥0),
      0 < klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) ∧
      klDiv (cauchyMeasure x₁ γ₁) (cauchyMeasure x₂ γ₂) < ∞ := by
  refine ⟨0, 1, 1, 1, ?_, (klDiv_cauchyMeasure_ne_top one_ne_zero one_ne_zero).lt_top⟩
  rw [klDiv_cauchyMeasure_same_scale 0 1 one_ne_zero]
  exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))

end BoundaryAndWitness

end InformationTheory
