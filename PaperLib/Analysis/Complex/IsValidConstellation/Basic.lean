/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import PaperLib.Analysis.Fourier.CyclicPlancherel
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Rotationally Symmetric Unit-Power Complex Constellations and Cyclic `{0, 1}` Spectral Moments

This module provides paper-independent textbook foundations for two tightly coupled concepts in
complex harmonic analysis and stochastic signal processing:

1. **Rotationally symmetric unit-power complex constellations (`Complex.IsUnitPowerConstellation`,
   `Complex.IsRotationallySymmetricConstellation`, `Complex.IsRotSymUnitConstellation`)**:
   independent random complex symbol families `x : ι → Ω → ℂ` with finite fourth moment `μ₄`,
   unit power `𝔼[‖x_i‖^2] = 1`, zero mean `𝔼[x_i] = 0`, and zero pseudo-variance `𝔼[x_i^2] = 0`.
   We establish domination-based integrability of `x_i`, `x_i^2`, `‖x_i‖^2`, `‖x_i‖^2 ‖x_j‖^2`,
   and four-fold products, together with the fourth-order mixed-moment identities
   `𝔼[‖x_u‖^2 ‖x_v‖^2] = δ_{u,v} μ₄ + (1 - δ_{u,v})` and
   `𝔼[x_a x_b^* x_c^* x_d] = 1_{a = c ∧ b = d}` (for `a ≠ b`, `c ≠ d`), plus canonical QPSK
   witnesses and counterexamples (`const 1`, `const 0`).
2. **Cyclic `{0, 1}` sequences, periodic autocorrelation, unitary DFT fourth-norm, and power
   spectral variance (`Complex.IsBinaryUnitSeq`, `Complex.cyclicMean`, `Complex.cyclicAutoCorr`,
   `Complex.unitaryDFT`, `Complex.dftFourthNormPow`, `Complex.powerSpectralVariance`)**:
   Parseval's identity, the Wiener–Khinchin DFT-autocorrelation theorem, the fourth-norm identity
   `∑_k r_k^2 = N ‖F x‖_4^4`, the power spectral variance expansion
   `PSV(x) = N⁻¹ ‖F x‖_4^4 - ρ^2`, the `(0, 1) ↔ (±1)` affine autocorrelation shift
   `r_{1 - 2x}(k) = N(1 - 4ρ) + 4 r_x(k)`, and indicator-set identities.

## Main declarations

- **Constellation predicates & moments**: `Complex.IsUnitPowerConstellation`,
  `Complex.isUnitPowerConstellation_def`, `Complex.isUnitPowerConstellation_iff`,
  `Complex.IsRotationallySymmetricConstellation`,
  `Complex.isRotationallySymmetricConstellation_def`,
  `Complex.isRotationallySymmetricConstellation_iff`, `Complex.IsRotSymUnitConstellation`,
  `Complex.IsRotSymUnitConstellation.integrable`,
  `Complex.IsRotSymUnitConstellation.integrable_sq`,
  `Complex.IsRotSymUnitConstellation.integrable_norm_sq`,
  `Complex.IsRotSymUnitConstellation.integrable_norm_sq_mul`,
  `Complex.IsRotSymUnitConstellation.integrable_four_mul`,
  `Complex.IsRotSymUnitConstellation.integral_norm_sq_mul`,
  `Complex.IsRotSymUnitConstellation.integral_four_mul`, `Complex.qpskPoint`,
  `Complex.qpskPoint_zero`, `Complex.qpskPoint_one`, `Complex.qpskPoint_two`,
  `Complex.qpskPoint_three`, `Complex.isRotSymUnitConstellation_qpsk_pi`,
  `Complex.isRotSymUnitConstellation_qpsk_infinitePi`,
  `Complex.not_isRotSymUnitConstellation_const_one`,
  `Complex.not_isRotSymUnitConstellation_const_zero`.
- **Cyclic `{0, 1}` sequences & DFT/ACF identities**: `Complex.IsBinaryUnitSeq`,
  `Complex.isBinaryUnitSeq_def`, `Complex.isBinaryUnitSeq_iff`, `Complex.cyclicMean`,
  `Complex.cyclicMean_def`, `Complex.cyclicAutoCorr`, `Complex.cyclicAutoCorr_def`,
  `Complex.cyclicAutoCorr_apply`, `Complex.unitaryDFT`, `Complex.unitaryDFT_def`,
  `Complex.unitaryDFT_apply`, `Complex.dftFourthNormPow`, `Complex.dftFourthNormPow_def`,
  `Complex.powerSpectralVariance`, `Complex.powerSpectralVariance_def`,
  `Complex.cyclicAutoCorr_zero_of_isBinaryUnitSeq`, `Complex.sum_cyclicAutoCorr`,
  `Complex.sum_norm_unitaryDFT_sq`, `Complex.sum_norm_unitaryDFT_sq_of_isBinaryUnitSeq`,
  `Complex.dft_cyclicAutoCorr`, `Complex.cyclicAutoCorr_neg`,
  `Complex.cyclicAutoCorr_eq_dft_norm_sq`, `Complex.sum_cyclicAutoCorr_sq`,
  `Complex.powerSpectralVariance_eq_of_isBinaryUnitSeq`, `Complex.powerSpectralVariance_nonneg`,
  `Complex.one_sub_two_mul_mem_pm_one`, `Complex.cyclicAutoCorr_one_sub_two_mul`,
  `Complex.isBinaryUnitSeq_indicator`, `Complex.cyclicMean_indicator`,
  `Complex.cyclicAutoCorr_indicator`.

## References

* Yifeng Xiong, Junsheng Mu, Shuangyang Li, Marco Lops, Jianhua Zhang, *Masked Modulation:
  High-Throughput Half-Duplex ISAC Transmission Waveform Design*, arXiv:2502.08996 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section Constellations

/-- A family of complex random variables `x : ι → Ω → ℂ` on `(Ω, P)` has **unit power** if every
coordinate satisfies `𝔼[‖x_i‖^2] = 1`. -/
def IsUnitPowerConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) : Prop :=
  ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 2 ∂P = 1

/-- Definitional expansion of `Complex.IsUnitPowerConstellation`. -/
theorem isUnitPowerConstellation_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) :
    IsUnitPowerConstellation P x = ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 2 ∂P = 1 := by rfl

/-- Pointwise characterization of `Complex.IsUnitPowerConstellation`. -/
@[simp]
theorem isUnitPowerConstellation_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} :
    IsUnitPowerConstellation P x ↔ ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 2 ∂P = 1 := by rfl

/-- A family of complex random variables `x : ι → Ω → ℂ` on `(Ω, P)` is **second-order
rotationally symmetric** if every coordinate has zero mean `𝔼[x_i] = 0` and zero pseudo-variance
`𝔼[x_i^2] = 0`. -/
def IsRotationallySymmetricConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) : Prop :=
  (∀ i : ι, ∫ ω, x i ω ∂P = 0) ∧ (∀ i : ι, ∫ ω, (x i ω) ^ 2 ∂P = 0)

/-- Definitional expansion of `Complex.IsRotationallySymmetricConstellation`. -/
theorem isRotationallySymmetricConstellation_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) :
    IsRotationallySymmetricConstellation P x =
      ((∀ i : ι, ∫ ω, x i ω ∂P = 0) ∧ (∀ i : ι, ∫ ω, (x i ω) ^ 2 ∂P = 0)) := by rfl

/-- Coordinatewise characterization of `Complex.IsRotationallySymmetricConstellation`. -/
@[simp]
theorem isRotationallySymmetricConstellation_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} :
    IsRotationallySymmetricConstellation P x ↔
      (∀ i : ι, ∫ ω, x i ω ∂P = 0) ∧ (∀ i : ι, ∫ ω, (x i ω) ^ 2 ∂P = 0) := by rfl

/-- Independent complex symbol process `x : ι → Ω → ℂ` with unit power, second-order rotational
symmetry, and finite fourth moment `μ₄ = 𝔼[‖x_i‖^4]`. -/
structure IsRotSymUnitConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) (μ₄ : ℝ) : Prop where
  /-- Each symbol coordinate `x i` is measurable. -/
  measurable : ∀ i : ι, Measurable (x i)
  /-- Each symbol coordinate has integrable fourth power `‖x i‖^4`. -/
  integrable_fourth : ∀ i : ι, Integrable (fun ω ↦ ‖x i ω‖ ^ 4) P
  /-- The symbol coordinates `(x_i)_{i ∈ ι}` are mutually independent under `P`. -/
  indep : iIndepFun x P
  /-- Each symbol coordinate has unit average power `𝔼[‖x_i‖^2] = 1`. -/
  unitPower : IsUnitPowerConstellation P x
  /-- Each symbol coordinate has zero mean and zero pseudo-variance. -/
  rotSym : IsRotationallySymmetricConstellation P x
  /-- Every symbol coordinate has fourth moment `𝔼[‖x_i‖^4] = μ₄`. -/
  fourthMoment : ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 4 ∂P = μ₄

namespace IsRotSymUnitConstellation

private lemma norm_le_one_add_norm_pow_four (z : ℂ) : ‖z‖ ≤ 1 + ‖z‖ ^ 4 := by
  have h1 : 0 ≤ (‖z‖ ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (‖z‖ - 1 / 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma norm_sq_le_one_add_norm_pow_four (z : ℂ) : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 4 := by
  have h1 : 0 ≤ (‖z‖ ^ 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

private lemma integrable_one_add_norm_pow_four {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ι → Ω → ℂ} {μ₄ : ℝ}
    (hx : IsRotSymUnitConstellation P x μ₄) (i : ι) :
    Integrable (fun ω ↦ 1 + ‖x i ω‖ ^ 4) P :=
  (integrable_const (1 : ℝ)).add (hx.integrable_fourth i)

/-- Every coordinate `x i` of a finite-fourth-moment constellation over a probability space is
Bochner integrable. -/
theorem integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄) (i : ι) :
    Integrable (x i) P :=
  (integrable_one_add_norm_pow_four hx i).mono' (hx.measurable i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ norm_le_one_add_norm_pow_four (x i ω))

/-- Every squared coordinate `(x i)^2` of a finite-fourth-moment constellation over a probability
space is Bochner integrable. -/
theorem integrable_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄) (i : ι) :
    Integrable (fun ω ↦ (x i ω) ^ 2) P := by
  refine (integrable_one_add_norm_pow_four hx i).mono'
    ((hx.measurable i).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_pow]
  exact norm_sq_le_one_add_norm_pow_four (x i ω)

/-- Every instantaneous power `‖x i‖^2` of a finite-fourth-moment constellation over a probability
space is Bochner integrable. -/
theorem integrable_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ι → Ω → ℂ} {μ₄ : ℝ}
    (hx : IsRotSymUnitConstellation P x μ₄) (i : ι) :
    Integrable (fun ω ↦ ‖x i ω‖ ^ 2) P := by
  refine (integrable_one_add_norm_pow_four hx i).mono'
    ((hx.measurable i).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq_le_one_add_norm_pow_four (x i ω)

/-- Every pairwise squared-modulus product `‖x u‖^2 ‖x v‖^2` is integrable. -/
theorem integrable_norm_sq_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄) (u v : ι) :
    Integrable (fun ω ↦ ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2) P := by
  refine ((hx.integrable_fourth u).add (hx.integrable_fourth v)).mono'
    (((hx.measurable u).norm.pow_const 2).mul
      ((hx.measurable v).norm.pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hsq : 0 ≤ (‖x u ω‖ ^ 2 - ‖x v ω‖ ^ 2) ^ 2 := sq_nonneg _
  have hle : 2 * (‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2) ≤ (‖x u ω‖ ^ 2) ^ 2 + (‖x v ω‖ ^ 2) ^ 2 := by
    linarith
  have hp : (‖x u ω‖ ^ 2) ^ 2 = ‖x u ω‖ ^ 4 := by ring
  have hq : (‖x v ω‖ ^ 2) ^ 2 = ‖x v ω‖ ^ 4 := by ring
  have hnn : 0 ≤ ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2 ≤ ‖x u ω‖ ^ 4 + ‖x v ω‖ ^ 4
  linarith

/-- Every four-symbol complex product `x_a x_b^* x_c^* x_d` is integrable. -/
theorem integrable_four_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄) (a b c d : ι) :
    Integrable (fun ω ↦ x a ω * star (x b ω) * star (x c ω) * x d ω) P := by
  have hmeas : Measurable (fun ω ↦ x a ω * star (x b ω) * star (x c ω) * x d ω) := by
    refine (((hx.measurable a).mul (continuous_star.measurable.comp (hx.measurable b))).mul
      (continuous_star.measurable.comp (hx.measurable c))).mul (hx.measurable d)
  have hint : Integrable (fun ω ↦ ‖x a ω‖ ^ 4 + ‖x b ω‖ ^ 4 + ‖x c ω‖ ^ 4 + ‖x d ω‖ ^ 4) P :=
    (((hx.integrable_fourth a).add (hx.integrable_fourth b)).add
      (hx.integrable_fourth c)).add (hx.integrable_fourth d)
  refine hint.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
  have h1 : 0 ≤ (‖x a ω‖ ^ 2 - ‖x b ω‖ ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (‖x c ω‖ ^ 2 - ‖x d ω‖ ^ 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (‖x a ω‖ * ‖x b ω‖ - ‖x c ω‖ * ‖x d ω‖) ^ 2 := sq_nonneg _
  have ha : (‖x a ω‖ ^ 2) ^ 2 = ‖x a ω‖ ^ 4 := by ring
  have hb : (‖x b ω‖ ^ 2) ^ 2 = ‖x b ω‖ ^ 4 := by ring
  have hc : (‖x c ω‖ ^ 2) ^ 2 = ‖x c ω‖ ^ 4 := by ring
  have hd : (‖x d ω‖ ^ 2) ^ 2 = ‖x d ω‖ ^ 4 := by ring
  have hprod : (‖x a ω‖ * ‖x b ω‖) ^ 2 + (‖x c ω‖ * ‖x d ω‖) ^ 2 =
      (‖x a ω‖ ^ 2) * (‖x b ω‖ ^ 2) + (‖x c ω‖ ^ 2) * (‖x d ω‖ ^ 2) := by ring
  nlinarith

/-- Second-moment correlation of squared magnitudes
`𝔼[‖x_u‖^2 ‖x_v‖^2] = δ_{u, v} μ₄ + (1 - δ_{u, v})`. -/
theorem integral_norm_sq_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄) (u v : ι) :
    ∫ ω, ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2 ∂P = by
      classical
      exact if u = v then μ₄ else 1 := by
  classical
  have hunit := isUnitPowerConstellation_iff.mp hx.unitPower
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hpow : (fun ω ↦ ‖x u ω‖ ^ 2 * ‖x u ω‖ ^ 2) = fun ω ↦ ‖x u ω‖ ^ 4 := by
      ext ω
      ring
    rw [hpow]
    exact hx.fourthMoment u
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    have hind : x u ⟂ᵢ[P] x v := hx.indep.indepFun huv
    have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
    have hprod := hind.integral_fun_comp_mul_comp
      (hx.measurable u).aemeasurable (hx.measurable v).aemeasurable
      hcont.aestronglyMeasurable hcont.aestronglyMeasurable
    rw [hprod, hunit u, hunit v, mul_one]

private def fourIndexFactor {ι : Type*} [DecidableEq ι] (a b c d i : ι) (z : ℂ) : ℂ :=
  (if i = a then z else 1) * (if i = b then star z else 1) *
    (if i = c then star z else 1) * (if i = d then z else 1)

private lemma measurable_fourIndexFactor {ι : Type*} [DecidableEq ι] (a b c d i : ι) :
    Measurable (fourIndexFactor a b c d i) := by
  unfold fourIndexFactor
  by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;>
      by_cases hd : i = d <;> simp only [ha, hb, hc, hd, ↓reduceIte] <;> fun_prop

private lemma prod_fourIndexFactor {ι : Type*} [DecidableEq ι] (a b c d : ι) (z : ι → ℂ) :
    ∏ i ∈ ({a, b, c, d} : Finset ι), fourIndexFactor a b c d i (z i) =
      z a * star (z b) * star (z c) * z d := by
  let s : Finset ι := {a, b, c, d}
  have ha : a ∈ s := by simp [s]
  have hb : b ∈ s := by simp [s]
  have hc : c ∈ s := by simp [s]
  have hd : d ∈ s := by simp [s]
  change ∏ i ∈ s, fourIndexFactor a b c d i (z i) = z a * star (z b) * star (z c) * z d
  simp only [fourIndexFactor, Finset.prod_mul_distrib]
  have pa : ∏ i ∈ s, (if i = a then z i else 1) = z a := by simp [Finset.prod_ite_eq', ha]
  have pb : ∏ i ∈ s, (if i = b then star (z i) else 1) = star (z b) := by
    simp [Finset.prod_ite_eq', hb]
  have pc : ∏ i ∈ s, (if i = c then star (z i) else 1) = star (z c) := by
    simp [Finset.prod_ite_eq', hc]
  have pd : ∏ i ∈ s, (if i = d then z i else 1) = z d := by simp [Finset.prod_ite_eq', hd]
  rw [pa, pb, pc, pd]

private lemma integral_fourIndexFactor_eq_zero_of_distinct {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {x : ι → Ω → ℂ} {μ₄ : ℝ}
    (hx : IsRotSymUnitConstellation P x μ₄) {a b c d i : ι}
    (h_one : (i = a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) ∨
      (i ≠ a ∧ i = b ∧ i ≠ c ∧ i ≠ d) ∨
      (i ≠ a ∧ i ≠ b ∧ i = c ∧ i ≠ d) ∨
      (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i = d) ∨
      (i = a ∧ i ≠ b ∧ i ≠ c ∧ i = d) ∨
      (i ≠ a ∧ i = b ∧ i = c ∧ i ≠ d)) :
    ∫ ω, fourIndexFactor a b c d i (x i ω) ∂P = 0 := by
  have hrot := isRotationallySymmetricConstellation_iff.mp hx.rotSym
  rcases h_one with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) = fun ω ↦ x i ω := by
      ext ω
      simp only [fourIndexFactor, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), mul_one]
    rw [hfun]
    exact hrot.1 i
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) =
        fun ω ↦ starRingEnd ℂ (x i ω) := by
      ext ω
      simp only [fourIndexFactor, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), one_mul, mul_one]
      rfl
    rw [hfun, integral_conj, hrot.1 i, map_zero]
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) =
        fun ω ↦ starRingEnd ℂ (x i ω) := by
      ext ω
      simp only [fourIndexFactor, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), one_mul, mul_one]
      rfl
    rw [hfun, integral_conj, hrot.1 i, map_zero]
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) = fun ω ↦ x i ω := by
      ext ω
      simp only [fourIndexFactor, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_left_iff.mpr (fun h ↦ absurd h4 h), one_mul]
    rw [hfun]
    exact hrot.1 i
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) = fun ω ↦ (x i ω) ^ 2 := by
      ext ω
      simp only [fourIndexFactor, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
        ite_eq_left_iff.mpr (fun h ↦ absurd h4 h), mul_one, sq]
    rw [hfun]
    exact hrot.2 i
  · have hfun : (fun ω ↦ fourIndexFactor a b c d i (x i ω)) =
        fun ω ↦ starRingEnd ℂ ((x i ω) ^ 2) := by
      ext ω
      simp only [fourIndexFactor, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h4), one_mul, mul_one, sq, map_mul]
      rfl
    rw [hfun, integral_conj, hrot.2 i, map_zero]

/-- Fourth-order mixed moment `𝔼[x_a x_b^* x_c^* x_d] = 1_{a = c ∧ b = d}` for `a ≠ b` and
`c ≠ d`. -/
theorem integral_four_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hx : IsRotSymUnitConstellation P x μ₄)
    {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, x a ω * star (x b ω) * star (x c ω) * x d ω ∂P = by
      classical
      exact if a = c ∧ b = d then 1 else 0 := by
  classical
  by_cases hpair : a = c ∧ b = d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpair h]
    rcases hpair with ⟨rfl, rfl⟩
    have hfun : (fun ω ↦ x a ω * star (x b ω) * star (x a ω) * x b ω) =
        fun ω ↦ ((‖x a ω‖ ^ 2 * ‖x b ω‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      have ha : x a ω * star (x a ω) = ((‖x a ω‖ ^ 2 : ℝ) : ℂ) := by
        change x a ω * starRingEnd ℂ (x a ω) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hb : x b ω * star (x b ω) = ((‖x b ω‖ ^ 2 : ℝ) : ℂ) := by
        change x b ω * starRingEnd ℂ (x b ω) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc x a ω * star (x b ω) * star (x a ω) * x b ω
          = (x a ω * star (x a ω)) * (x b ω * star (x b ω)) := by ring
        _ = ((‖x a ω‖ ^ 2 : ℝ) : ℂ) * ((‖x b ω‖ ^ 2 : ℝ) : ℂ) := by rw [ha, hb]
        _ = ((‖x a ω‖ ^ 2 * ‖x b ω‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hreal : ∫ ω, ((‖x a ω‖ ^ 2 * ‖x b ω‖ ^ 2 : ℝ) : ℂ) ∂P =
        ((∫ ω, ‖x a ω‖ ^ 2 * ‖x b ω‖ ^ 2 ∂P : ℝ) : ℂ) :=
      integral_ofReal
    rw [hfun, hreal, hx.integral_norm_sq_mul a b,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpair]
    let s : Finset ι := {a, b, c, d}
    have hprod : (fun ω ↦ x a ω * star (x b ω) * star (x c ω) * x d ω) =
        fun ω ↦ ∏ j : s, fourIndexFactor a b c d j.val (x j.val ω) := by
      ext ω
      rw [Finset.prod_coe_sort s (fun i ↦ fourIndexFactor a b c d i (x i ω)),
        prod_fourIndexFactor]
    rw [hprod]
    have hX' : iIndepFun (fun j : s ↦ x j.val) P := hx.indep.precomp Subtype.coe_injective
    rw [hX'.integral_fun_prod_comp (fun j ↦ (hx.measurable j.val).aemeasurable)
      (fun j ↦ (measurable_fourIndexFactor a b c d j.val).aestronglyMeasurable)]
    refine Finset.prod_eq_zero_iff.mpr ?_
    by_cases hac : a = c
    · have hbd : b ≠ d := fun h ↦ hpair ⟨hac, h⟩
      refine ⟨⟨b, by simp [s]⟩, Finset.mem_univ _, ?_⟩
      refine integral_fourIndexFactor_eq_zero_of_distinct hx ?_
      exact Or.inr (Or.inl ⟨hab.symm, rfl, hac ▸ hab.symm, hbd⟩)
    · by_cases had : a = d
      · by_cases hbc : b = c
        · refine ⟨⟨a, by simp [s]⟩, Finset.mem_univ _, ?_⟩
          refine integral_fourIndexFactor_eq_zero_of_distinct hx ?_
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hab, hac, had⟩))))
        · refine ⟨⟨c, by simp [s]⟩, Finset.mem_univ _, ?_⟩
          refine integral_fourIndexFactor_eq_zero_of_distinct hx ?_
          exact Or.inr (Or.inr (Or.inl ⟨Ne.symm hac, Ne.symm hbc, rfl, hcd⟩))
      · refine ⟨⟨a, by simp [s]⟩, Finset.mem_univ _, ?_⟩
        refine integral_fourIndexFactor_eq_zero_of_distinct hx ?_
        exact Or.inl ⟨rfl, hab, hac, had⟩

end IsRotSymUnitConstellation

/-- Standard unit-power QPSK constellation symbols `{1, i, -1, -i}` indexed by `Fin 4`. -/
@[expose] def qpskPoint (c : Fin 4) : ℂ :=
  ![1, Complex.I, -1, -Complex.I] c

/-- Evaluation of `Complex.qpskPoint` at `0`. -/
@[simp] lemma qpskPoint_zero : qpskPoint 0 = 1 := rfl

/-- Evaluation of `Complex.qpskPoint` at `1`. -/
@[simp] lemma qpskPoint_one : qpskPoint 1 = Complex.I := rfl

/-- Evaluation of `Complex.qpskPoint` at `2`. -/
@[simp] lemma qpskPoint_two : qpskPoint 2 = -1 := rfl

/-- Evaluation of `Complex.qpskPoint` at `3`. -/
@[simp] lemma qpskPoint_three : qpskPoint 3 = -Complex.I := rfl

private lemma qpsk_eval_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → Fin 4) (he : MeasurePreserving e P (((4 : ℝ≥0∞)⁻¹) • Measure.count))
    (g : ℂ → ℝ) :
    ∫ ω, g (qpskPoint (e ω)) ∂P =
      (g 1 + g Complex.I + g (-1) + g (-Complex.I)) / 4 := by
  let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have hcomp : ∫ ω, g (qpskPoint (e ω)) ∂P = ∫ c : Fin 4, g (qpskPoint c) ∂μ₀ := by
    dsimp only [μ₀]
    rw [← he.map_eq,
      integral_map he.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hcomp, integral_smul_measure, integral_count _, Fin.sum_univ_four]
  simp only [qpskPoint_zero, qpskPoint_one, qpskPoint_two, qpskPoint_three,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma qpsk_eval_complex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → Fin 4) (he : MeasurePreserving e P (((4 : ℝ≥0∞)⁻¹) • Measure.count))
    (g : ℂ → ℂ) :
    ∫ ω, g (qpskPoint (e ω)) ∂P =
      (g 1 + g Complex.I + g (-1) + g (-Complex.I)) / 4 := by
  let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have hcomp : ∫ ω, g (qpskPoint (e ω)) ∂P = ∫ c : Fin 4, g (qpskPoint c) ∂μ₀ := by
    dsimp only [μ₀]
    rw [← he.map_eq,
      integral_map he.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hcomp, integral_smul_measure, integral_count _, Fin.sum_univ_four]
  simp only [qpskPoint_zero, qpskPoint_one, qpskPoint_two, qpskPoint_three,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  ring

/-- Canonical finite product-measure realization of an i.i.d. uniform QPSK constellation
(`μ₄ = 1`) over any finite index type `ι`. -/
theorem isRotSymUnitConstellation_qpsk_pi {ι : Type*} [Fintype ι] :
    let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    IsRotSymUnitConstellation (Measure.pi fun _ : ι ↦ μ₀)
      (fun (i : ι) (ω : ι → Fin 4) ↦ qpskPoint (ω i)) 1 := by
  let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  let P : Measure (ι → Fin 4) := Measure.pi fun _ : ι ↦ μ₀
  have hmeas_qpsk : Measurable qpskPoint := Measurable.of_discrete
  exact
    { measurable := fun i ↦ hmeas_qpsk.comp (measurable_pi_apply i)
      integrable_fourth := fun i ↦
        ((measurePreserving_eval (fun _ : ι ↦ μ₀) i).integrable_comp
          (g := fun c : Fin 4 ↦ ‖qpskPoint c‖ ^ 4)
          Measurable.of_discrete.aestronglyMeasurable).mpr Integrable.of_finite
      indep := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
      unitPower := isUnitPowerConstellation_iff.mpr fun i ↦ by
        rw [qpsk_eval_real P (Function.eval i) (measurePreserving_eval _ i) (fun z ↦ ‖z‖ ^ 2)]
        simp only [norm_one, Complex.norm_I, norm_neg, one_pow]
        norm_num
      rotSym := isRotationallySymmetricConstellation_iff.mpr
        ⟨fun i ↦ by
            simpa [id] using
              qpsk_eval_complex P (Function.eval i) (measurePreserving_eval _ i) id,
          fun i ↦ by
            rw [qpsk_eval_complex P (Function.eval i) (measurePreserving_eval _ i) (fun z ↦ z ^ 2)]
            simp [Complex.I_sq]⟩
      fourthMoment := fun i ↦ by
        rw [qpsk_eval_real P (Function.eval i) (measurePreserving_eval _ i) (fun z ↦ ‖z‖ ^ 4)]
        simp only [norm_one, Complex.norm_I, norm_neg, one_pow]
        norm_num }

/-- Canonical infinite product-measure realization of an i.i.d. uniform QPSK constellation
(`μ₄ = 1`) over an arbitrary index type `ι`. -/
theorem isRotSymUnitConstellation_qpsk_infinitePi {ι : Type*} :
    let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    IsRotSymUnitConstellation (Measure.infinitePi fun _ : ι ↦ μ₀)
      (fun (i : ι) (ω : ι → Fin 4) ↦ qpskPoint (ω i)) 1 := by
  let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  let P : Measure (ι → Fin 4) := Measure.infinitePi fun _ : ι ↦ μ₀
  have hmeas_qpsk : Measurable qpskPoint := Measurable.of_discrete
  have hmp : ∀ i : ι, MeasurePreserving (Function.eval i) P μ₀ := fun i ↦
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ι ↦ μ₀) i⟩
  exact
    { measurable := fun i ↦ hmeas_qpsk.comp (measurable_pi_apply i)
      integrable_fourth := fun i ↦ by
        have hm4 : Measurable (fun c : Fin 4 ↦ ‖qpskPoint c‖ ^ 4) := Measurable.of_discrete
        refine Integrable.of_bound (hm4.comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
        filter_upwards with ω
        match ω i with
        | 0 | 1 | 2 | 3 => simp
      indep := iIndepFun_infinitePi fun _ ↦ hmeas_qpsk
      unitPower := isUnitPowerConstellation_iff.mpr fun i ↦ by
        rw [qpsk_eval_real P (Function.eval i) (hmp i) (fun z ↦ ‖z‖ ^ 2)]
        simp only [norm_one, Complex.norm_I, norm_neg, one_pow]
        norm_num
      rotSym := isRotationallySymmetricConstellation_iff.mpr
        ⟨fun i ↦ by simpa [id] using qpsk_eval_complex P (Function.eval i) (hmp i) id,
          fun i ↦ by
            rw [qpsk_eval_complex P (Function.eval i) (hmp i) (fun z ↦ z ^ 2)]
            simp [Complex.I_sq]⟩
      fourthMoment := fun i ↦ by
        rw [qpsk_eval_real P (Function.eval i) (hmp i) (fun z ↦ ‖z‖ ^ 4)]
        simp only [norm_one, Complex.norm_I, norm_neg, one_pow]
        norm_num }

/-- A constant unit-modulus constellation `x_i ≡ 1` fails rotational symmetry (`𝔼[x_i] = 1 ≠ 0`).
-/
theorem not_isRotSymUnitConstellation_const_one {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ₄ : ℝ) :
    ¬ IsRotSymUnitConstellation P (fun (_ : ι) (_ : Ω) ↦ (1 : ℂ)) μ₄ := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmean := (isRotationallySymmetricConstellation_iff.mp h.rotSym).1 i₀
  simp at hmean

/-- A zero constellation `x_i ≡ 0` fails the unit-power condition (`𝔼[‖x_i‖^2] = 0 ≠ 1`). -/
theorem not_isRotSymUnitConstellation_const_zero {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    (P : Measure Ω) (μ₄ : ℝ) :
    ¬ IsRotSymUnitConstellation P (fun (_ : ι) (_ : Ω) ↦ (0 : ℂ)) μ₄ := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpow := (isUnitPowerConstellation_iff.mp h.unitPower) i₀
  simp at hpow

end Constellations

section CyclicBinaryDFT

/-- A periodic length-`N` real sequence `x : ZMod N → ℝ` is `{0, 1}`-binary if every entry lies
in `{0, 1}`. -/
def IsBinaryUnitSeq {N : ℕ} (x : ZMod N → ℝ) : Prop :=
  ∀ n : ZMod N, x n = 0 ∨ x n = 1

/-- Definitional expansion of `Complex.IsBinaryUnitSeq`. -/
theorem isBinaryUnitSeq_def {N : ℕ} (x : ZMod N → ℝ) :
    IsBinaryUnitSeq x = ∀ n : ZMod N, x n = 0 ∨ x n = 1 := by rfl

/-- Pointwise characterization of `Complex.IsBinaryUnitSeq`. -/
@[simp]
theorem isBinaryUnitSeq_iff {N : ℕ} {x : ZMod N → ℝ} :
    IsBinaryUnitSeq x ↔ ∀ n : ZMod N, x n = 0 ∨ x n = 1 := by rfl

/-- Cyclic mean `(1 / N) ∑_{n ∈ ZMod N} x(n)` of a real length-`N` sequence. -/
noncomputable def cyclicMean {N : ℕ} [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  (∑ n : ZMod N, x n) / (N : ℝ)

/-- Definitional expansion of `Complex.cyclicMean`. -/
theorem cyclicMean_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    cyclicMean x = (∑ n : ZMod N, x n) / (N : ℝ) := by rfl

/-- Periodic autocorrelation `r_x(k) = ∑_{n ∈ ZMod N} x(n) x(n - k)` of a real length-`N`
sequence. -/
def cyclicAutoCorr {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) : ℝ :=
  ∑ n : ZMod N, x n * x (n - k)

/-- Definitional expansion of `Complex.cyclicAutoCorr`. -/
theorem cyclicAutoCorr_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    cyclicAutoCorr x = fun k ↦ ∑ n : ZMod N, x n * x (n - k) := by rfl

/-- Pointwise evaluation of `Complex.cyclicAutoCorr`. -/
@[simp]
theorem cyclicAutoCorr_apply {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    cyclicAutoCorr x k = ∑ n : ZMod N, x n * x (n - k) := by rfl

/-- Unitary discrete Fourier transform `(F x)_k = N^{-1/2} (ZMod.dft x)_k` of a real length-`N`
sequence. -/
noncomputable def unitaryDFT {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.dft (fun j : ZMod N ↦ (x j : ℂ)) k

/-- Definitional expansion of `Complex.unitaryDFT`. -/
theorem unitaryDFT_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    unitaryDFT x = fun k ↦
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.dft (fun j : ZMod N ↦ (x j : ℂ)) k := by rfl

/-- Pointwise evaluation of `Complex.unitaryDFT`. -/
@[simp]
theorem unitaryDFT_apply {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    unitaryDFT x k =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.dft (fun j : ZMod N ↦ (x j : ℂ)) k := by rfl

/-- Fourth-power `ℓ_4`-norm `‖F x‖_4^4 = ∑_{k ∈ ZMod N} ‖(F x)_k‖^4` of the unitary DFT. -/
noncomputable def dftFourthNormPow {N : ℕ} [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  ∑ k : ZMod N, ‖unitaryDFT x k‖ ^ 4

/-- Definitional expansion of `Complex.dftFourthNormPow`. -/
theorem dftFourthNormPow_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    dftFourthNormPow x = ∑ k : ZMod N, ‖unitaryDFT x k‖ ^ 4 := by rfl

/-- Power spectral variance
`PSV(x) = (1 / N) ∑_{k ∈ ZMod N} (‖(F x)_k‖^2 - (1 / N) ∑_{j ∈ ZMod N} ‖(F x)_j‖^2)^2`. -/
noncomputable def powerSpectralVariance {N : ℕ} [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  (∑ k : ZMod N,
    (‖unitaryDFT x k‖ ^ 2 - (∑ j : ZMod N, ‖unitaryDFT x j‖ ^ 2) / (N : ℝ)) ^ 2) / (N : ℝ)

/-- Definitional expansion of `Complex.powerSpectralVariance`. -/
theorem powerSpectralVariance_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    powerSpectralVariance x =
      (∑ k : ZMod N,
        (‖unitaryDFT x k‖ ^ 2 - (∑ j : ZMod N, ‖unitaryDFT x j‖ ^ 2) / (N : ℝ)) ^ 2) / (N : ℝ) :=
  by rfl

private lemma isBinaryUnitSeq_sq {N : ℕ} {x : ZMod N → ℝ} (hx : IsBinaryUnitSeq x)
    (n : ZMod N) : (x n) ^ 2 = x n := by
  rcases (isBinaryUnitSeq_iff.mp hx) n with h | h <;> simp [h]

private lemma sum_zmod_sub {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ZMod N → M)
    (k : ZMod N) : ∑ n : ZMod N, f (n - k) = ∑ n : ZMod N, f n :=
  Fintype.sum_equiv (Equiv.subRight k) _ _ fun _ ↦ rfl

private lemma starRingEnd_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

/-- Zero-delay autocorrelation of a `{0, 1}`-binary sequence equals `cyclicMean x * N`. -/
theorem cyclicAutoCorr_zero_of_isBinaryUnitSeq {N : ℕ} [NeZero N] {x : ZMod N → ℝ}
    (hx : IsBinaryUnitSeq x) : cyclicAutoCorr x 0 = cyclicMean x * (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [cyclicAutoCorr_apply, cyclicMean_def, div_mul_cancel₀ _ hN]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sub_zero, ← sq, isBinaryUnitSeq_sq hx n]

/-- Total sum of the periodic autocorrelation: `∑_k r_x(k) = (cyclicMean x * N)^2`. -/
theorem sum_cyclicAutoCorr {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    ∑ k : ZMod N, cyclicAutoCorr x k = (cyclicMean x * (N : ℝ)) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [cyclicAutoCorr_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ZMod N, (∑ k : ZMod N, x n * x (n - k)) = x n * ∑ j : ZMod N, x j := by
    intro n
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subLeft n) _ _ fun _ ↦ rfl
  simp_rw [hinner, ← Finset.sum_mul, cyclicMean_def, div_mul_cancel₀ _ hN, sq]

private lemma norm_unitaryDFT_sq {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ‖unitaryDFT x k‖ ^ 2 = (N : ℝ)⁻¹ * ‖ZMod.dft (fun j ↦ (x j : ℂ)) k‖ ^ 2 := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [unitaryDFT_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hNpos]

/-- Parseval identity for `Complex.unitaryDFT`: `∑_k ‖(F x)_k‖^2 = ∑_n (x n)^2`. -/
theorem sum_norm_unitaryDFT_sq {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    ∑ k : ZMod N, ‖unitaryDFT x k‖ ^ 2 = ∑ n : ZMod N, (x n) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [norm_unitaryDFT_sq, ← Finset.mul_sum]
  rw [ZMod.sum_norm_dft_sq_eq (E := ℂ), inv_mul_cancel_left₀ hN]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Parseval specialization for `{0, 1}`-binary sequences:
`∑_k ‖(F x)_k‖^2 = cyclicMean x * N`. -/
theorem sum_norm_unitaryDFT_sq_of_isBinaryUnitSeq {N : ℕ} [NeZero N] {x : ZMod N → ℝ}
    (hx : IsBinaryUnitSeq x) :
    ∑ k : ZMod N, ‖unitaryDFT x k‖ ^ 2 = cyclicMean x * (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [sum_norm_unitaryDFT_sq, cyclicMean_def, div_mul_cancel₀ _ hN]
  refine Finset.sum_congr rfl fun n _ ↦ isBinaryUnitSeq_sq hx n

/-- Wiener–Khinchin identity: `ZMod.dft` of `cyclicAutoCorr x` equals `N * ‖unitaryDFT x‖^2`. -/
theorem dft_cyclicAutoCorr {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun j ↦ (cyclicAutoCorr x j : ℂ)) k = (N : ℂ) * (‖unitaryDFT x k‖ ^ 2 : ℂ) := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hnorm_sq : (‖unitaryDFT x k‖ ^ 2 : ℂ) = ((‖unitaryDFT x k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hrhs : (N : ℂ) * (‖unitaryDFT x k‖ ^ 2 : ℂ) =
      ZMod.dft (fun j ↦ (x j : ℂ)) k * starRingEnd ℂ (ZMod.dft (fun j ↦ (x j : ℂ)) k) := by
    rw [hnorm_sq, norm_unitaryDFT_sq, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_assoc, mul_inv_cancel₀ hN_c, one_mul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hrhs, ZMod.dft_apply]
  simp_rw [smul_eq_mul, cyclicAutoCorr_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ZMod N,
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * ((x n : ℂ) * (x (n - j) : ℂ))) =
        (ZMod.stdAddChar (-(n * k)) * (x n : ℂ)) *
          ∑ l : ZMod N, ZMod.stdAddChar (l * k) * (x l : ℂ) := by
    intro n
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subLeft n) _ _ fun l ↦ ?_).symm
    change ZMod.stdAddChar (-(n * k)) * (x n : ℂ) * (ZMod.stdAddChar (l * k) * (x l : ℂ)) =
      ZMod.stdAddChar (-((n - l) * k)) * ((x n : ℂ) * (x (n - (n - l)) : ℂ))
    have harg : -((n - l) * k) = -(n * k) + l * k := by ring
    rw [sub_sub_cancel, harg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(starRingEnd ℂ).map_mul, starRingEnd_stdAddChar, neg_neg, Complex.conj_ofReal]

/-- The periodic autocorrelation of a real sequence is even: `r_x(-k) = r_x(k)`. -/
theorem cyclicAutoCorr_neg {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    cyclicAutoCorr x (-k) = cyclicAutoCorr x k := by
  rw [cyclicAutoCorr_apply, cyclicAutoCorr_apply]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun n ↦ ?_
  change x n * x (n - -k) = x (n + k) * x (n + k - k)
  rw [sub_neg_eq_add, add_sub_cancel_right, mul_comm]

/-- Frequency-domain representation of the periodic autocorrelation:
`(r_x(j) : ℂ) = ZMod.dft (fun k ↦ ‖(F x)_k‖^2) j`. -/
theorem cyclicAutoCorr_eq_dft_norm_sq {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (j : ZMod N) :
    (cyclicAutoCorr x j : ℂ) = ZMod.dft (fun k ↦ (‖unitaryDFT x k‖ ^ 2 : ℂ)) j := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdft_fun : ZMod.dft (fun i ↦ (cyclicAutoCorr x i : ℂ)) =
      fun k ↦ (N : ℂ) * (‖unitaryDFT x k‖ ^ 2 : ℂ) :=
    funext (dft_cyclicAutoCorr x)
  have hinv := congr_fun (congrArg ZMod.dft hdft_fun) j
  rw [congr_fun (ZMod.dft_dft _) j, smul_eq_mul, cyclicAutoCorr_neg,
    ZMod.dft_const_mul] at hinv
  exact mul_left_cancel₀ hN_c hinv

/-- Fourth-norm identity `∑_k r_x(k)^2 = N * ‖F x‖_4^4`. -/
theorem sum_cyclicAutoCorr_sq {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    ∑ k : ZMod N, (cyclicAutoCorr x k) ^ 2 = (N : ℝ) * dftFourthNormPow x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hparseval := ZMod.sum_norm_dft_sq_eq (E := ℂ) (fun j ↦ (cyclicAutoCorr x j : ℂ))
  have hlhs : ∑ k : ZMod N, ‖ZMod.dft (fun j ↦ (cyclicAutoCorr x j : ℂ)) k‖ ^ 2 =
      (N : ℝ) ^ 2 * dftFourthNormPow x := by
    rw [dftFourthNormPow_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_cyclicAutoCorr, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, norm_norm]
    ring
  have hrhs : (N : ℝ) * ∑ j : ZMod N, ‖(cyclicAutoCorr x j : ℂ)‖ ^ 2 =
      (N : ℝ) * ∑ j : ZMod N, (cyclicAutoCorr x j) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs, hrhs] at hparseval
  exact mul_left_cancel₀ hN (by linarith)

/-- Power spectral variance expansion `PSV(x) = (1 / N) ‖F x‖_4^4 - (cyclicMean x)^2` for
`{0, 1}`-binary sequences. -/
theorem powerSpectralVariance_eq_of_isBinaryUnitSeq {N : ℕ} [NeZero N] {x : ZMod N → ℝ}
    (hx : IsBinaryUnitSeq x) :
    powerSpectralVariance x = dftFourthNormPow x / (N : ℝ) - (cyclicMean x) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmean : (∑ j : ZMod N, ‖unitaryDFT x j‖ ^ 2) / (N : ℝ) = cyclicMean x := by
    rw [sum_norm_unitaryDFT_sq_of_isBinaryUnitSeq hx, mul_div_cancel_right₀ _ hN]
  rw [powerSpectralVariance_def, hmean]
  have hexp : ∑ k : ZMod N, (‖unitaryDFT x k‖ ^ 2 - cyclicMean x) ^ 2 =
      dftFourthNormPow x - (N : ℝ) * (cyclicMean x) ^ 2 := by
    calc ∑ k : ZMod N, (‖unitaryDFT x k‖ ^ 2 - cyclicMean x) ^ 2
        = ∑ k : ZMod N,
            (‖unitaryDFT x k‖ ^ 4 - 2 * cyclicMean x * ‖unitaryDFT x k‖ ^ 2 +
              (cyclicMean x) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = dftFourthNormPow x - 2 * cyclicMean x * (∑ k : ZMod N, ‖unitaryDFT x k‖ ^ 2) +
            (N : ℝ) * (cyclicMean x) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, dftFourthNormPow_def]
      _ = dftFourthNormPow x - (N : ℝ) * (cyclicMean x) ^ 2 := by
          rw [sum_norm_unitaryDFT_sq_of_isBinaryUnitSeq hx]
          ring
  rw [hexp]
  field_simp [hN]

/-- Power spectral variance is always nonnegative. -/
theorem powerSpectralVariance_nonneg {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    0 ≤ powerSpectralVariance x := by
  rw [powerSpectralVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- If `x` is a `{0, 1}`-binary sequence, then `y = 1 - 2x` takes values in `{+1, -1}`. -/
theorem one_sub_two_mul_mem_pm_one {N : ℕ} {x : ZMod N → ℝ} (hx : IsBinaryUnitSeq x)
    (n : ZMod N) : 1 - 2 * x n = 1 ∨ 1 - 2 * x n = -1 := by
  rcases (isBinaryUnitSeq_iff.mp hx) n with h | h
  · left; simp [h]
  · right; simp [h]; norm_num

/-- Affine relation between the periodic autocorrelation of the `(±1)`-sequence `1 - 2x` and the
periodic autocorrelation of `x`: `r_{1 - 2x}(k) = N(1 - 4 cyclicMean x) + 4 r_x(k)`. -/
theorem cyclicAutoCorr_one_sub_two_mul {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    cyclicAutoCorr (fun n ↦ 1 - 2 * x n) k =
      (N : ℝ) * (1 - 4 * cyclicMean x) + 4 * cyclicAutoCorr x k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [cyclicAutoCorr_apply, cyclicAutoCorr_apply, cyclicMean_def]
  have hexp : ∀ n : ZMod N,
      (1 - 2 * x n) * (1 - 2 * x (n - k)) =
        1 - 2 * x n - 2 * x (n - k) + 4 * (x n * x (n - k)) := fun n ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_zmod_sub x k]
  field_simp [hN]
  ring

/-- The indicator function `n ↦ if n ∈ C then 1 else 0` of a subset `C ⊆ ZMod N` is
`{0, 1}`-binary. -/
theorem isBinaryUnitSeq_indicator {N : ℕ} (C : Finset (ZMod N)) :
    IsBinaryUnitSeq (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) := by
  rw [isBinaryUnitSeq_iff]
  intro n
  by_cases hn : n ∈ C
  · right; simp [hn]
  · left; simp [hn]

/-- The cyclic mean of the indicator sequence of `C ⊆ ZMod N` equals `C.card / N`. -/
theorem cyclicMean_indicator {N : ℕ} [NeZero N] (C : Finset (ZMod N)) :
    cyclicMean (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) / (N : ℝ) := by
  simp [cyclicMean_def]

private lemma card_filter_mem_and_sub_mem {N : ℕ} [NeZero N] (C : Finset (ZMod N))
    (k : ZMod N) :
    ((Finset.univ : Finset (ZMod N)).filter fun n ↦ n ∈ C ∧ n - k ∈ C).card =
      ((C ×ˢ C).filter fun p ↦ p.1 - p.2 = k).card := by
  refine Finset.card_bij (fun n _ ↦ (n, n - k)) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_product.mpr hn.2, sub_sub_cancel n k⟩
  · intro n₁ _ n₂ _ heq
    exact (Prod.ext_iff.mp heq).1
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hy : x - k = y := by
      rw [← hp.2]
      ring
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp.1.1, hy.symm ▸ hp.1.2⟩, ?_⟩
    exact Prod.ext rfl hy

/-- Periodic autocorrelation of the indicator sequence of `C ⊆ ZMod N` counts representations
`x - y = k` in `C × C`. -/
theorem cyclicAutoCorr_indicator {N : ℕ} [NeZero N] (C : Finset (ZMod N)) (k : ZMod N) :
    cyclicAutoCorr (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) k =
      (((C ×ˢ C).filter fun p ↦ p.1 - p.2 = k).card : ℝ) := by
  rw [cyclicAutoCorr_apply, ← card_filter_mem_and_sub_mem C k]
  have hterm : ∀ n : ZMod N,
      (if n ∈ C then (1 : ℝ) else 0) * (if n - k ∈ C then 1 else 0) =
        if n ∈ C ∧ n - k ∈ C then 1 else 0 := fun n ↦ by
    by_cases h1 : n ∈ C <;> by_cases h2 : n - k ∈ C <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_boole]

end CyclicBinaryDFT

end Complex
