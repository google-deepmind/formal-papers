/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.DiskSpace.Bloch

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Zero-Smoothness Analytic Besov Spaces $\mathcal{B}^0_{p,q}(\mathbb{D})$: Seminorm Core

Auxiliary core for `PaperLib.Analysis.Complex.AnalyticBesov.Basic`, developing the radial
slice $L^p(\mathbb{T})$ norms `Complex.radialSliceELpNorm`, the $\mathcal{B}^0_{p,q}(\mathbb{D})$
extended seminorm `Complex.analyticBesovESeminorm`, the membership predicate
`Complex.SatisfiesAnalyticBesovBound`, monotonicity in both exponents `p` and `q`, and
boundedness for functions holomorphic on a larger disc `Metric.ball (0 : ℂ) R` (`1 < R`).

## Main declarations

* `Complex.radialSliceELpNorm`: radial $L^p(\mathbb{T})$ norm (`ℝ≥0∞`-valued) of `g` on the
  circle of radius `r`, with bridges to `Complex.DiskHardySpace.radialMean` (`p < ⊤`),
  essential-supremum characterization (`p = ⊤`), exponent monotonicity
  `radialSliceELpNorm_le_of_le`, and radial monotonicity `radialSliceELpNorm_mono` for holomorphic
  functions on `ball (0 : ℂ) 1`.
* `Complex.analyticBesovESeminorm` and `Complex.SatisfiesAnalyticBesovBound`: the
  $\mathcal{B}^0_{p,q}$ seminorm in `ℝ≥0∞`, real-integral bridge, triangle inequality,
  homogeneity, monotonicity embeddings in `p` and `q`, boundedness on `ball 0 R` (`1 < R`),
  and vanishing of `deriv f` on `ball 0 1` when `analyticBesovESeminorm p q f = 0`.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Section 1: Radial Slice $L^p$ Norms on $\mathbb{T}$ -/

section RadialSlice

/-- The radial $L^p(\mathbb{T})$ norm (`ℝ≥0∞`-valued) of `g : ℂ → ℂ` at radius `r`, computed with
respect to `PolydiscHardyCore.unitCircleMeasure` and `PolydiscHardyCore.circleChar`. -/
def radialSliceELpNorm (p : ℝ≥0∞) (g : ℂ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
    p PolydiscHardyCore.unitCircleMeasure

/-- Definitional unfolding of `Complex.radialSliceELpNorm`. -/
theorem radialSliceELpNorm_def (p : ℝ≥0∞) (g : ℂ → ℂ) (r : ℝ) :
    radialSliceELpNorm p g r =
      eLpNorm (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        p PolydiscHardyCore.unitCircleMeasure :=
  rfl

/-- `radialSliceELpNorm` at exponent `0` vanishes for measurable slices. -/
theorem radialSliceELpNorm_zero_exp {g : ℂ → ℂ} {r : ℝ}
    (hm : AEStronglyMeasurable
      (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure) :
    radialSliceELpNorm 0 g r = 0 := by
  rw [radialSliceELpNorm_def, eLpNorm_exponent_zero hm]

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

private lemma continuous_radialSlice {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hr0 hr1)

/-- Congruence of `radialSliceELpNorm` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem radialSliceELpNorm_congr_ball (p : ℝ≥0∞) {g₁ g₂ : ℂ → ℂ}
    (h : EqOn g₁ g₂ (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialSliceELpNorm p g₁ r = radialSliceELpNorm p g₂ r := by
  simp only [radialSliceELpNorm_def]
  congr 1; funext θ
  exact h (mul_circleChar_mem_ball hr0 hr1 θ)

/-- Exponent monotonicity of `radialSliceELpNorm`: since `PolydiscHardyCore.unitCircleMeasure`
is a probability measure, `p₁ ≤ p₂` implies `radialSliceELpNorm p₁ g r ≤ radialSliceELpNorm p₂ g r`.
-/
theorem radialSliceELpNorm_le_of_le {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (g : ℂ → ℂ) (r : ℝ) :
    radialSliceELpNorm p₁ g r ≤ radialSliceELpNorm p₂ g r :=
  eLpNorm_le_eLpNorm_of_exponent_le hp

/-- Bridge between `radialSliceELpNorm` and `Complex.DiskHardySpace.radialMean` for finite
positive exponents `p`. -/
theorem radialSliceELpNorm_eq_ofReal_radialMean {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialSliceELpNorm p g r =
      ENNReal.ofReal ((DiskHardySpace.radialMean p.toReal g r) ^ (1 / p.toReal)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hc := continuous_radialSlice hg hr0 hr1
  rw [radialSliceELpNorm_def, eLpNorm_eq_eLpNorm' hp0 hp_top hc.aestronglyMeasurable, eLpNorm']
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p.toReal)
      PolydiscHardyCore.unitCircleMeasure :=
    (hc.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin : (∫⁻ θ, ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ p.toReal
      ∂PolydiscHardyCore.unitCircleMeasure) =
      ENNReal.ofReal (DiskHardySpace.radialMean p.toReal g r) := by
    rw [DiskHardySpace.radialMean_def, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    refine lintegral_congr fun θ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp_pos.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg (DiskHardySpace.radialMean_nonneg p.toReal g r)
    (by positivity)]

/-- `p.toReal`-th power of `radialSliceELpNorm` in terms of `DiskHardySpace.radialMean`. -/
theorem radialSliceELpNorm_rpow_eq_ofReal_radialMean {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialSliceELpNorm p g r ^ p.toReal =
      ENNReal.ofReal (DiskHardySpace.radialMean p.toReal g r) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hnn : 0 ≤ DiskHardySpace.radialMean p.toReal g r ^ (1 / p.toReal) :=
    Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p.toReal g r) _
  rw [radialSliceELpNorm_eq_ofReal_radialMean hp0 hp_top hg hr0 hr1,
    ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le,
    ← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p.toReal g r),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Upper bound for `radialSliceELpNorm ⊤ g r` from a uniform pointwise bound on the circle
when `g` is continuous on `ball 0 1`. -/
theorem radialSliceELpNorm_top_le_of_forall {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {C : ℝ≥0∞}
    (h : ∀ θ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤ C) :
    radialSliceELpNorm ⊤ g r ≤ C := by
  rw [radialSliceELpNorm_def,
    eLpNorm_exponent_top (continuous_radialSlice hg hr0 hr1).aestronglyMeasurable]
  exact essSup_le_of_ae_le C (Eventually.of_forall h)

private lemma isOpenPosMeasure_unitCircleMeasure :
    PolydiscHardyCore.unitCircleMeasure.IsOpenPosMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

/-- Pointwise bound by `radialSliceELpNorm ⊤ g r` when `g` is continuous on `ball 0 1`. -/
theorem enorm_le_radialSliceELpNorm_top {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤ radialSliceELpNorm ⊤ g r := by
  have _ := isOpenPosMeasure_unitCircleMeasure
  have hc := continuous_radialSlice hg hr0 hr1
  rw [radialSliceELpNorm_def, eLpNorm_exponent_top hc.aestronglyMeasurable]
  by_contra hlt
  push Not at hlt
  let u : AddCircle (1 : ℝ) → ℝ≥0∞ :=
    fun φ ↦ ‖g ((r : ℂ) * PolydiscHardyCore.circleChar φ)‖ₑ
  let M : ℝ≥0∞ := eLpNormEssSup (fun ψ ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
    PolydiscHardyCore.unitCircleMeasure
  have hopen : IsOpen {φ : AddCircle (1 : ℝ) | M < u φ} :=
    isOpen_lt continuous_const hc.eNorm
  have hpos : 0 < PolydiscHardyCore.unitCircleMeasure {φ : AddCircle (1 : ℝ) | M < u φ} :=
    hopen.measure_pos PolydiscHardyCore.unitCircleMeasure ⟨θ, hlt⟩
  have hae : ∀ᵐ φ ∂PolydiscHardyCore.unitCircleMeasure, u φ ≤ M := ae_le_eLpNormEssSup
  have hzero : PolydiscHardyCore.unitCircleMeasure {φ : AddCircle (1 : ℝ) | M < u φ} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2; ext φ; simp [not_le]
  exact hpos.ne' hzero

/-- Supremum formula for `radialSliceELpNorm ⊤ g r` when `g` is continuous on `ball 0 1`. -/
theorem radialSliceELpNorm_top_eq_iSup {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialSliceELpNorm ⊤ g r =
      ⨆ θ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ :=
  le_antisymm (radialSliceELpNorm_top_le_of_forall hg hr0 hr1 fun θ ↦ le_iSup (fun φ ↦
    ‖g ((r : ℂ) * PolydiscHardyCore.circleChar φ)‖ₑ) θ)
    (iSup_le (enorm_le_radialSliceELpNorm_top hg hr0 hr1))

/-- Characterization of `radialSliceELpNorm ⊤ g r ≤ C` for continuous `g` on `ball 0 1`. -/
theorem radialSliceELpNorm_top_le_iff {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {C : ℝ≥0∞} :
    radialSliceELpNorm ⊤ g r ≤ C ↔
      ∀ θ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤ C :=
  ⟨fun h θ ↦ (enorm_le_radialSliceELpNorm_top hg hr0 hr1 θ).trans h,
    radialSliceELpNorm_top_le_of_forall hg hr0 hr1⟩

/-- Finiteness of `radialSliceELpNorm p g r` for `g` continuous on `ball 0 1` and `0 ≤ r < 1`. -/
theorem radialSliceELpNorm_lt_top (p : ℝ≥0∞) {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : radialSliceELpNorm p g r < ⊤ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_radialSlice hg hr0 hr1).continuousOn
  have htop : radialSliceELpNorm ⊤ g r ≤ ENNReal.ofReal (max M 0) :=
    radialSliceELpNorm_top_le_of_forall hg hr0 hr1 fun θ ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hM θ (mem_univ _)).trans (le_max_left _ _))
  exact (radialSliceELpNorm_le_of_le le_top g r).trans_lt (htop.trans_lt ENNReal.ofReal_lt_top)

/-- Every unit complex number `u` (`‖u‖ = 1`) equals `PolydiscHardyCore.circleChar θ` for some
`θ : AddCircle (1 : ℝ)`. -/
theorem exists_circleChar_eq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar θ = u := by
  refine ⟨((Complex.arg u / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [PolydiscHardyCore.circleChar_coe_real,
    show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg u : ℂ) * Complex.I by
      push_cast; field_simp [Real.pi_ne_zero]]
  simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- Maximum modulus bound on `closedBall 0 r` by `radialSliceELpNorm ⊤ g r` for holomorphic `g`. -/
theorem enorm_le_radialSliceELpNorm_top_of_mem_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖g z‖ₑ ≤ radialSliceELpNorm ⊤ g r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hz0 : z = 0 := by simpa using hz
    subst hz0
    simpa using enorm_le_radialSliceELpNorm_top hg.continuousOn le_rfl hr1 0
  have hfin := radialSliceELpNorm_lt_top ⊤ hg.continuousOn hr0 hr1
  set M := (radialSliceELpNorm ⊤ g r).toReal
  have hM_eq : ENNReal.ofReal M = radialSliceELpNorm ⊤ g r := ENNReal.ofReal_toReal hfin.ne
  have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    (hg.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖g w‖ ≤ M := fun w hw ↦ by
    rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hw
    have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    obtain ⟨θ, hθ⟩ := exists_circleChar_eq_of_norm_eq_one (u := (r : ℂ)⁻¹ * w) <| by
      rw [norm_mul, norm_inv, Complex.norm_of_nonneg hr0, hwn, inv_mul_cancel₀ hr_pos.ne']
    have hw_eq : w = (r : ℂ) * PolydiscHardyCore.circleChar θ := by
      rw [hθ, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
    rw [hw_eq]
    have hle := enorm_le_radialSliceELpNorm_top hg.continuousOn hr0 hr1 θ
    rw [← hM_eq, ← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hle_M := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront
    (z := z) (closure_ball (0 : ℂ) hr_pos.ne' ▸ hz)
  rw [← hM_eq, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle_M

/-- Radial monotonicity of `radialSliceELpNorm p g r` for `r ∈ [0, 1)` when `g` is holomorphic
on `Metric.ball (0 : ℂ) 1`. Holds for all `p : ℝ≥0∞`. -/
theorem radialSliceELpNorm_mono (p : ℝ≥0∞) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    radialSliceELpNorm p g r₁ ≤ radialSliceELpNorm p g r₂ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [radialSliceELpNorm_zero_exp
        (continuous_radialSlice hg.continuousOn hr₁ (hr₁₂.trans_lt hr₂)).aestronglyMeasurable,
      radialSliceELpNorm_zero_exp
        (continuous_radialSlice hg.continuousOn (hr₁.trans hr₁₂) hr₂).aestronglyMeasurable]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine radialSliceELpNorm_top_le_of_forall hg.continuousOn hr₁ (hr₁₂.trans_lt hr₂) fun θ ↦ ?_
    refine enorm_le_radialSliceELpNorm_top_of_mem_closedBall hg (hr₁.trans hr₁₂) hr₂ ?_
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr₁₂
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [radialSliceELpNorm_eq_ofReal_radialMean hp0 hp_top hg.continuousOn hr₁ (hr₁₂.trans_lt hr₂),
      radialSliceELpNorm_eq_ofReal_radialMean hp0 hp_top hg.continuousOn (hr₁.trans hr₁₂) hr₂]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg _ _ _)
      (PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hg hp_pos hr₁ hr₁₂ hr₂)
      (by positivity))

/-- Triangle inequality for `radialSliceELpNorm p` when `1 ≤ p`. -/
theorem radialSliceELpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (g₁ g₂ : ℂ → ℂ) (r : ℝ) :
    radialSliceELpNorm p (fun z ↦ g₁ z + g₂ z) r ≤
      radialSliceELpNorm p g₁ r + radialSliceELpNorm p g₂ r :=
  eLpNorm_add_le hp

/-- Homogeneity of `radialSliceELpNorm p` under complex scalar multiplication. -/
theorem radialSliceELpNorm_const_mul (p : ℝ≥0∞) (c : ℂ) (g : ℂ → ℂ) (r : ℝ) :
    radialSliceELpNorm p (fun z ↦ c * g z) r = ‖c‖ₑ * radialSliceELpNorm p g r := by
  have hfun : (fun θ : AddCircle (1 : ℝ) ↦ c * g ((r : ℂ) * PolydiscHardyCore.circleChar θ)) =
      c • fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
    funext fun _ ↦ rfl
  rw [radialSliceELpNorm_def, hfun, eLpNorm_const_smul, radialSliceELpNorm_def]

end RadialSlice

/-! ### Section 2: The $\mathcal{B}^0_{p,q}$ Seminorm and Boundedness Predicate -/

section BesovSeminorm

/-- The $\mathcal{B}^0_{p,q}(\mathbb{D})$ extended seminorm (`ℝ≥0∞`-valued) of `f : ℂ → ℂ`. -/
def analyticBesovESeminorm (p q : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if q = ⊤ then
    ⨆ r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1},
      ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv f) r.val
  else
    (∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal) ^ (1 / q.toReal)

/-- Definitional unfolding of `Complex.analyticBesovESeminorm`. -/
theorem analyticBesovESeminorm_def (p q : ℝ≥0∞) (f : ℂ → ℂ) :
    analyticBesovESeminorm p q f =
      if q = ⊤ then
        ⨆ r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1},
          ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv f) r.val
      else
        (∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal) ^ (1 / q.toReal) :=
  rfl

/-- Formula for `analyticBesovESeminorm p ⊤ f`. -/
theorem analyticBesovESeminorm_top (p : ℝ≥0∞) (f : ℂ → ℂ) :
    analyticBesovESeminorm p ⊤ f =
      ⨆ r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1},
        ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv f) r.val := by
  simp [analyticBesovESeminorm_def]

/-- Formula for `analyticBesovESeminorm p q f` when `q ≠ ⊤`. -/
theorem analyticBesovESeminorm_of_ne_top (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ⊤) (f : ℂ → ℂ) :
    analyticBesovESeminorm p q f =
      (∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal) ^ (1 / q.toReal) := by
  simp [analyticBesovESeminorm_def, hq]

private lemma deriv_eqOn_of_eqOn_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1)) :
    EqOn (deriv f) (deriv g) (ball (0 : ℂ) 1) := fun _ hz ↦
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ heq hw⟩)

/-- Congruence of `analyticBesovESeminorm` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticBesovESeminorm_congr (p q : ℝ≥0∞) {f g : ℂ → ℂ}
    (heq : EqOn f g (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q f = analyticBesovESeminorm p q g := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      radialSliceELpNorm p (deriv f) r = radialSliceELpNorm p (deriv g) r := fun r hr ↦
    radialSliceELpNorm_congr_ball p (deriv_eqOn_of_eqOn_ball heq) hr.1.le hr.2
  by_cases hq : q = ⊤
  · subst hq; simp only [analyticBesovESeminorm_top]
    congr 1; funext r; rw [hd r.val r.property]
  · simp only [analyticBesovESeminorm_of_ne_top p hq]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioo (fun ρ hρ ↦ by rw [hd ρ hρ])

@[simp]
theorem analyticBesovESeminorm_zero_fun (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    analyticBesovESeminorm p q (fun _ : ℂ ↦ (0 : ℂ)) = 0 := by
  have h0 : ∀ r : ℝ, radialSliceELpNorm p (deriv (fun _ : ℂ ↦ (0 : ℂ))) r = 0 := fun r ↦ by
    rw [show deriv (fun _ : ℂ ↦ (0 : ℂ)) = 0 from funext fun _ ↦ deriv_const _ 0,
      radialSliceELpNorm_def]
    simp
  by_cases hq : q = ⊤
  · subst hq
    simp only [analyticBesovESeminorm_top]
    exact le_antisymm (iSup_le fun r ↦ by rw [h0 r.val, mul_zero]) zero_le
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    simp only [analyticBesovESeminorm_of_ne_top p hq]
    have hzero : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv fun _ : ℂ ↦ (0 : ℂ)) ρ) ^ q.toReal = 0 := fun ρ _ ↦ by
      rw [h0 ρ, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)]

private lemma monotone_extend_radialSliceELpNorm (p : ℝ≥0∞) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    Monotone (fun r : ℝ ↦ if r < 0 then 0 else if r < 1 then radialSliceELpNorm p g r else ⊤) := by
  intro a b hab
  dsimp only
  by_cases ha0 : a < 0 <;> by_cases hb0 : b < 0 <;>
    by_cases ha1 : a < 1 <;> by_cases hb1 : b < 1 <;>
    simp only [ha0, hb0, ha1, hb1, ↓reduceIte]
  all_goals first
    | exact le_rfl
    | exact zero_le
    | exact le_top
    | linarith
    | exact radialSliceELpNorm_mono p hg (not_lt.mp ha0) hab hb1

/-- Measurability of `ρ ↦ radialSliceELpNorm p g ρ` on `Ioo 0 1` for holomorphic `g` on `ball 0 1`.
-/
theorem aemeasurable_radialSliceELpNorm (p : ℝ≥0∞) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    AEMeasurable (fun ρ : ℝ ↦ radialSliceELpNorm p g ρ) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ((monotone_extend_radialSliceELpNorm p hg).measurable.aemeasurable).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_
  dsimp only
  simp [not_lt.mpr hρ.1.le, hρ.2]

private lemma aemeasurable_besov_term (p q : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    AEMeasurable (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) *
      radialSliceELpNorm p (deriv f) ρ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
    (aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball))

private lemma besov_integrand_eq (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    (g : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) * (radialSliceELpNorm p g ρ) ^ q.toReal =
      (ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) *
        radialSliceELpNorm p g ρ) ^ q.toReal := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1ρ _) hq_pos.le,
    ← Real.rpow_mul h1ρ, div_mul_cancel₀ _ hq_pos.ne']

/-- Real-integral representation of `analyticBesovESeminorm p q f` when `1 ≤ q`, `q ≠ ⊤`, `f` is
holomorphic on `ball 0 1`, and `analyticBesovESeminorm p q f < ⊤`. -/
theorem analyticBesovESeminorm_eq_ofReal_integral {p q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : analyticBesovESeminorm p q f < ⊤) :
    IntegrableOn (fun ρ : ℝ ↦
        (1 - ρ) ^ (q.toReal - 1) * (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal)
        (Ioo (0 : ℝ) 1) volume ∧
      analyticBesovESeminorm p q f =
        ENNReal.ofReal ((∫ ρ in Ioo (0 : ℝ) 1,
          (1 - ρ) ^ (q.toReal - 1) *
            (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal) ^ (1 / q.toReal)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [analyticBesovESeminorm_of_ne_top p hq_top] at hfin ⊢
  have hlint_lt : ∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_pos)] at hfin
    exact lt_irrefl ⊤ hfin
  have h_ae_eq : (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1) *
        (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only
    have hslice_lt : radialSliceELpNorm p (deriv f) ρ < ⊤ :=
      radialSliceELpNorm_lt_top p (hf.deriv isOpen_ball).continuousOn hρ.1.le hρ.2
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hslice_lt.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _)]
  have hmeas_real : AEStronglyMeasurable (fun ρ : ℝ ↦
      (1 - ρ) ^ (q.toReal - 1) * (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hae_slice : AEMeasurable (fun ρ : ℝ ↦ (radialSliceELpNorm p (deriv f) ρ).toReal)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ENNReal.measurable_toReal.comp_aemeasurable
        (aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball))
    exact (((((measurable_const.sub measurable_id).pow_const _).aemeasurable).mul
      (hae_slice.pow_const q.toReal))).aestronglyMeasurable
  have hint_real : IntegrableOn (fun ρ : ℝ ↦
      (1 - ρ) ^ (q.toReal - 1) * (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal)
      (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hmeas_real, ?_⟩
    rw [HasFiniteIntegral]
    have h_enorm : (fun ρ : ℝ ↦ ‖(1 - ρ) ^ (q.toReal - 1) *
        (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal‖ₑ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun ρ ↦ ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_eq] with ρ hρ heq
      have hnn : 0 ≤ (1 - ρ) ^ (q.toReal - 1) *
          (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      rw [Real.eNorm_eq_ofReal hnn, ← heq]
    rw [lintegral_congr_ae h_enorm]
    exact hlint_lt
  refine ⟨hint_real, ?_⟩
  have hnn : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ (1 - ρ) ^ (q.toReal - 1) * (radialSliceELpNorm p (deriv f) ρ).toReal ^ q.toReal :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [lintegral_congr_ae h_ae_eq, ← ofReal_integral_eq_lintegral_ofReal hint_real hnn,
    ← ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (by positivity)]

/-- Homogeneity of `analyticBesovESeminorm` under complex scalar multiplication. -/
theorem analyticBesovESeminorm_const_mul (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) (c : ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q (fun z ↦ c * f z) = ‖c‖ₑ * analyticBesovESeminorm p q f := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      radialSliceELpNorm p (deriv (fun z ↦ c * f z)) r =
        ‖c‖ₑ * radialSliceELpNorm p (deriv f) r := fun r hr ↦ by
    have heq : EqOn (deriv (fun z ↦ c * f z)) (fun z ↦ c * deriv f z) (ball (0 : ℂ) 1) :=
      fun z hz ↦ deriv_const_mul c (hf.differentiableAt (isOpen_ball.mem_nhds hz))
    rw [radialSliceELpNorm_congr_ball p heq hr.1.le hr.2, radialSliceELpNorm_const_mul]
  by_cases hq_top : q = ⊤
  · subst hq_top; simp only [analyticBesovESeminorm_top]
    rw [ENNReal.mul_iSup]
    congr 1; funext r
    rw [hd r.val r.property, mul_left_comm]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    simp only [analyticBesovESeminorm_of_ne_top p hq_top]
    have hcongr : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv (fun z ↦ c * f z)) ρ) ^ q.toReal =
        ‖c‖ₑ ^ q.toReal * ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal := by
      have hae : (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv (fun z ↦ c * f z)) ρ) ^ q.toReal) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)]
          fun ρ : ℝ ↦ ‖c‖ₑ ^ q.toReal * (ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
          dsimp only; rw [hd ρ hρ, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]; ring
      have hm : AEMeasurable (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          radialSliceELpNorm p (deriv f) ρ ^ q.toReal) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
          ((aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball)).pow_const _)
      exact (lintegral_congr_ae hae).trans (lintegral_const_mul'' (‖c‖ₑ ^ q.toReal) hm)
    rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Triangle inequality for `analyticBesovESeminorm p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem analyticBesovESeminorm_add_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q (fun z ↦ f z + g z) ≤
      analyticBesovESeminorm p q f + analyticBesovESeminorm p q g := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      radialSliceELpNorm p (deriv (fun z ↦ f z + g z)) r ≤
        radialSliceELpNorm p (deriv f) r + radialSliceELpNorm p (deriv g) r := fun r hr ↦ by
    have heq : EqOn (deriv (fun z ↦ f z + g z)) (fun z ↦ deriv f z + deriv g z)
        (ball (0 : ℂ) 1) := fun z hz ↦
      deriv_fun_add (hf.differentiableAt (isOpen_ball.mem_nhds hz))
        (hg.differentiableAt (isOpen_ball.mem_nhds hz))
    rw [radialSliceELpNorm_congr_ball p heq hr.1.le hr.2]
    exact radialSliceELpNorm_add_le hp (deriv f) (deriv g) r
  by_cases hq_top : q = ⊤
  · subst hq_top; simp only [analyticBesovESeminorm_top]
    refine iSup_le fun r ↦ ?_
    calc ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv (fun z ↦ f z + g z)) r.val
        ≤ ENNReal.ofReal (1 - r.val) *
            (radialSliceELpNorm p (deriv f) r.val + radialSliceELpNorm p (deriv g) r.val) :=
          mul_le_mul_of_nonneg_left (hd r.val r.property) zero_le
      _ = ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv f) r.val +
            ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv g) r.val := mul_add _ _ _
      _ ≤ (⨆ s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1},
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv f) s.val) +
            ⨆ s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1},
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val :=
          add_le_add (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv f) s.val) r)
            (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
              ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val) r)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hq_ge : 1 ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top hq
    simp only [analyticBesovESeminorm_of_ne_top p hq_top]
    let F : ℝ → ℝ≥0∞ := fun ρ ↦
      ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) * radialSliceELpNorm p (deriv f) ρ
    let G : ℝ → ℝ≥0∞ := fun ρ ↦
      ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) * radialSliceELpNorm p (deriv g) ρ
    have hmink := ENNReal.lintegral_Lp_add_le
      (aemeasurable_besov_term p q hf) (aemeasurable_besov_term p q hg) hq_ge
    have hcongr_fg : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv (fun z ↦ f z + g z)) ρ) ^ q.toReal ≤
        ∫⁻ ρ in Ioo (0 : ℝ) 1, (F + G) ρ ^ q.toReal := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun ρ hρ ↦ ?_)
      rw [besov_integrand_eq p hq0 hq_top _ hρ]
      refine ENNReal.rpow_le_rpow ?_ hq_pos.le
      dsimp only [Pi.add_apply, F, G]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hd ρ hρ) zero_le
    refine (ENNReal.rpow_le_rpow hcongr_fg (by positivity)).trans (hmink.trans ?_)
    refine add_le_add (ENNReal.rpow_le_rpow ?_ (by positivity))
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    · exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦
        (besov_integrand_eq p hq0 hq_top _ hρ).symm)
    · exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦
        (besov_integrand_eq p hq0 hq_top _ hρ).symm)

/-- Monotonicity of `analyticBesovESeminorm` in the first exponent `p₁ ≤ p₂`. -/
theorem analyticBesovESeminorm_le_of_le_left {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (q : ℝ≥0∞)
    (f : ℂ → ℂ) : analyticBesovESeminorm p₁ q f ≤ analyticBesovESeminorm p₂ q f := by
  by_cases hq : q = ⊤
  · subst hq; simp only [analyticBesovESeminorm_top]
    exact iSup_mono fun r ↦
      mul_le_mul_of_nonneg_left (radialSliceELpNorm_le_of_le hp _ _) zero_le
  · simp only [analyticBesovESeminorm_of_ne_top _ hq]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall
      fun ρ _ ↦ mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (radialSliceELpNorm_le_of_le hp _ _)
        ENNReal.toReal_nonneg) zero_le)) (by positivity)

/-- Explicit value of `∫⁻ ρ in Ioo a 1, ENNReal.ofReal ((1 - ρ) ^ (q₀ - 1))` for `0 < q₀` and
`a ≤ 1`. -/
theorem lintegral_one_sub_rpow_Ioo {q₀ : ℝ} (hq₀ : 0 < q₀) {a : ℝ} (ha : a ≤ 1) :
    ∫⁻ ρ in Ioo a 1, ENNReal.ofReal ((1 - ρ) ^ (q₀ - 1)) =
      ENNReal.ofReal ((1 - a) ^ q₀ / q₀) := by
  have hint_eq : ∫ ρ in a..1, (1 - ρ) ^ (q₀ - 1) = (1 - a) ^ q₀ / q₀ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (q₀ - 1)) (1 : ℝ) (a := a) (b := 1)
    rw [sub_self] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show q₀ - 1 + 1 = q₀ by ring]
  have hint_on : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) ^ (q₀ - 1)) (Ioo a 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - a)
      (r := q₀ - 1) (by linarith)).comp_sub_left (1 : ℝ)).symm
    simpa [sub_sub_cancel] using h1
  rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo] at hint_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ioo
    fun ρ hρ ↦ Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _), hint_eq]

private lemma iSup_Ioo_bound_of_analyticBesovESeminorm {p q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - r) * radialSliceELpNorm p (deriv f) r ≤
      ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * analyticBesovESeminorm p q f := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hwt_eval := lintegral_one_sub_rpow_Ioo hq_pos hr.2.le
  have hslice_lt : radialSliceELpNorm p (deriv f) r < ⊤ :=
    radialSliceELpNorm_lt_top p (hf.deriv isOpen_ball).continuousOn hr.1.le hr.2
  have hpow_ne_top : (radialSliceELpNorm p (deriv f) r) ^ q.toReal ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hslice_lt.ne).ne
  have hmono_int : ENNReal.ofReal ((1 - r) ^ q.toReal / q.toReal) *
      (radialSliceELpNorm p (deriv f) r) ^ q.toReal ≤
      ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal := by
    rw [← hwt_eval, ← lintegral_mul_const' _ _ hpow_ne_top]
    refine le_trans (setLIntegral_mono_ae' measurableSet_Ioo
      (Eventually.of_forall fun ρ hρ ↦ mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (radialSliceELpNorm_mono p (hf.deriv isOpen_ball) hr.1.le hρ.1.le
          hρ.2) hq_pos.le) zero_le)) ?_
    exact lintegral_mono_set (Ioo_subset_Ioo_left hr.1.le)
  have hrpow_le := ENNReal.rpow_le_rpow hmono_int (by positivity : 0 ≤ 1 / q.toReal)
  have hdiv_nn : 0 ≤ (1 - r) ^ q.toReal / q.toReal :=
    div_nonneg (Real.rpow_nonneg h1r_pos.le _) hq_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hdiv_nn (by positivity),
    Real.div_rpow (Real.rpow_nonneg h1r_pos.le _) hq_pos.le,
    ← Real.rpow_mul h1r_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    ← analyticBesovESeminorm_of_ne_top p hq_top] at hrpow_le
  have hmul := mul_le_mul_of_nonneg_left hrpow_le
    (zero_le (a := ENNReal.ofReal (q.toReal ^ (1 / q.toReal))))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _),
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hq_pos _).ne'] at hmul

/-- Covariant embedding in the second exponent `q₁ ≤ q₂`: for `1 ≤ q₁ ≤ q₂` and holomorphic `f`
on `ball 0 1`, `analyticBesovESeminorm p q₂ f ≤ ENNReal.ofReal (Real.exp 1) *
analyticBesovESeminorm p q₁ f`. -/
theorem analyticBesovESeminorm_le_of_le_right (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁)
    (hq₁₂ : q₁ ≤ q₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q₂ f ≤
      ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p q₁ f := by
  by_cases hq₁_top : q₁ = ⊤
  · have hq₂_top : q₂ = ⊤ := top_unique (hq₁_top ▸ hq₁₂)
    subst hq₁_top; subst hq₂_top
    calc analyticBesovESeminorm p ⊤ f = 1 * analyticBesovESeminorm p ⊤ f := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p ⊤ f :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
            (by linarith [Real.add_one_le_exp (1 : ℝ)])) zero_le
  have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq₁).ne' hq₁_top
  have hq₁_exp : q₁.toReal ^ (1 / q₁.toReal) ≤ Real.exp 1 := by
    have hle : q₁.toReal ≤ Real.exp q₁.toReal := by linarith [Real.add_one_le_exp q₁.toReal]
    calc q₁.toReal ^ (1 / q₁.toReal)
        ≤ (Real.exp q₁.toReal) ^ (1 / q₁.toReal) :=
          Real.rpow_le_rpow hq₁_pos.le hle (by positivity)
      _ = Real.exp 1 := by rw [← Real.exp_mul, mul_one_div_cancel hq₁_pos.ne']
  have htop_le : analyticBesovESeminorm p ⊤ f ≤
      ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p q₁ f := by
    rw [analyticBesovESeminorm_top]
    refine iSup_le fun r ↦
        (iSup_Ioo_bound_of_analyticBesovESeminorm hq₁ hq₁_top hf r.property).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hq₁_exp) zero_le
  by_cases hq₂_top : q₂ = ⊤
  · subst hq₂_top; exact htop_le
  have hq₁₂_real : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hq₁₂
  have hq₂_pos : 0 < q₂.toReal := lt_of_lt_of_le hq₁_pos hq₁₂_real
  have hq_diff : 0 ≤ q₂.toReal - q₁.toReal := sub_nonneg.mpr hq₁₂_real
  rw [analyticBesovESeminorm_of_ne_top p hq₂_top]
  set M := analyticBesovESeminorm p q₁ f
  have hpt : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - 1)) * (radialSliceELpNorm p (deriv f) ρ) ^ q₂.toReal ≤
        (ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal) *
          (ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
            (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal) := fun ρ hρ ↦ by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hbound : ENNReal.ofReal (1 - ρ) * radialSliceELpNorm p (deriv f) ρ ≤
        ENNReal.ofReal (Real.exp 1) * M := by
      refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv f) s.val) ⟨ρ, hρ⟩).trans ?_
      rwa [← analyticBesovESeminorm_top]
    have hbound_pow := ENNReal.rpow_le_rpow hbound hq_diff
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_diff,
      ENNReal.ofReal_rpow_of_nonneg h1ρ.le hq_diff] at hbound_pow
    have hw_eq : ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - 1)) =
        ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - q₁.toReal)) *
          ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ.le _), ← Real.rpow_add h1ρ]
      congr 2; ring
    have hs_eq : (radialSliceELpNorm p (deriv f) ρ) ^ q₂.toReal =
        (radialSliceELpNorm p (deriv f) ρ) ^ (q₂.toReal - q₁.toReal) *
          (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq_diff hq₁_pos.le]
      congr 1; ring
    rw [hw_eq, hs_eq]
    calc ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - q₁.toReal)) *
            ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
            ((radialSliceELpNorm p (deriv f) ρ) ^ (q₂.toReal - q₁.toReal) *
              (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal)
        = (ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - q₁.toReal)) *
            (radialSliceELpNorm p (deriv f) ρ) ^ (q₂.toReal - q₁.toReal)) *
            (ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
              (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal) := by ring
      _ ≤ (ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal) *
            (ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
              (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal) :=
          mul_le_mul_of_nonneg_right hbound_pow zero_le
  have hint_le : ∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ) ^ (q₂.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q₂.toReal ≤
      (ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal) * M ^ q₁.toReal := by
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)).trans ?_
    have hm : AEMeasurable (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
        (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
        ((aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball)).pow_const _)
    rw [lintegral_const_mul'' ((ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal)) hm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hM_pow : M ^ q₁.toReal = ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q₁.toReal - 1)) *
          (radialSliceELpNorm p (deriv f) ρ) ^ q₁.toReal := by
      dsimp only [M]
      rw [analyticBesovESeminorm_of_ne_top p hq₁_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one]
    exact hM_pow.ge
  refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans ?_
  by_cases hM0 : M = 0
  · simp [hM0, ENNReal.zero_rpow_of_pos, hq₁_pos, hq₂_pos]
  by_cases hM_top : M = ⊤
  · have hexp_ne : ENNReal.ofReal (Real.exp 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos 1)).ne'
    simp [hM_top, hexp_ne]
  have hexp1 : 1 ≤ ENNReal.ofReal (Real.exp 1) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc ((ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal) * M ^ q₁.toReal) ^
        (1 / q₂.toReal)
      ≤ ((ENNReal.ofReal (Real.exp 1) * M) ^ (q₂.toReal - q₁.toReal) *
          (ENNReal.ofReal (Real.exp 1) * M) ^ q₁.toReal) ^ (1 / q₂.toReal) :=
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
          (le_mul_of_one_le_left zero_le hexp1) hq₁_pos.le) zero_le) (by positivity)
    _ = ((ENNReal.ofReal (Real.exp 1) * M) ^ q₂.toReal) ^ (1 / q₂.toReal) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hq_diff hq₁_pos.le,
          show q₂.toReal - q₁.toReal + q₁.toReal = q₂.toReal by ring]
    _ = ENNReal.ofReal (Real.exp 1) * M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₂_pos.ne', ENNReal.rpow_one]

/-- Membership predicate for the zero-smoothness analytic Besov space
$\mathcal{B}^0_{p,q}(\mathbb{D})$. -/
def SatisfiesAnalyticBesovBound (p q : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  analyticBesovESeminorm p q f < ⊤

/-- Definitional unfolding of `Complex.SatisfiesAnalyticBesovBound`. -/
theorem satisfiesAnalyticBesovBound_def (p q : ℝ≥0∞) (f : ℂ → ℂ) :
    SatisfiesAnalyticBesovBound p q f ↔ analyticBesovESeminorm p q f < ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAnalyticBesovBound_iff (p q : ℝ≥0∞) (f : ℂ → ℂ) :
    SatisfiesAnalyticBesovBound p q f ↔ analyticBesovESeminorm p q f < ⊤ :=
  Iff.rfl

/-- Congruence of `SatisfiesAnalyticBesovBound` for functions agreeing on
`Metric.ball (0 : ℂ) 1`. -/
theorem SatisfiesAnalyticBesovBound.congr {p q : ℝ≥0∞} {f g : ℂ → ℂ}
    (hf : SatisfiesAnalyticBesovBound p q f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    SatisfiesAnalyticBesovBound p q g := by
  rwa [satisfiesAnalyticBesovBound_def, ← analyticBesovESeminorm_congr p q heq]

/-- Any function holomorphic on a strictly larger open disc `Metric.ball (0 : ℂ) R` (`1 < R`)
satisfies `SatisfiesAnalyticBesovBound p q` for all `p : ℝ≥0∞` and `0 < q`. -/
theorem satisfiesAnalyticBesovBound_of_differentiableOn_ball (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : 0 < q)
    {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    SatisfiesAnalyticBesovBound p q f := by
  have hd_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) 1) :=
    (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hd_cont
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hslice_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      radialSliceELpNorm p (deriv f) r ≤ ENNReal.ofReal M := fun r hr ↦ by
    refine (radialSliceELpNorm_le_of_le le_top (deriv f) r).trans ?_
    refine radialSliceELpNorm_top_le_of_forall
      (hd_cont.mono ball_subset_closedBall) hr.1.le hr.2 fun θ ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hM₀ _ ?_).trans (le_max_left _ _))
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr.2.le
  rw [satisfiesAnalyticBesovBound_def]
  by_cases hq_top : q = ⊤
  · subst hq_top; rw [analyticBesovESeminorm_top]
    refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal M) fun r ↦ ?_) ENNReal.ofReal_lt_top
    calc ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv f) r.val
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal M :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith [r.property.1]))
              (hslice_le r.val r.property)
            zero_le zero_le
      _ = ENNReal.ofReal M := by rw [ENNReal.ofReal_one, one_mul]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
    rw [analyticBesovESeminorm_of_ne_top p hq_top]
    have hwt_eval := lintegral_one_sub_rpow_Ioo hq_pos zero_le_one
    rw [sub_zero, Real.one_rpow] at hwt_eval
    have hlint_le : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv f) ρ) ^ q.toReal ≤
        ENNReal.ofReal (1 / q.toReal) * (ENNReal.ofReal M) ^ q.toReal := by
      rw [← hwt_eval, ← lintegral_mul_const' _ _
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top).ne]
      exact setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun ρ hρ ↦
        mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hslice_le ρ hρ) hq_pos.le) zero_le)
    exact (ENNReal.rpow_le_rpow hlint_le (by positivity)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top).ne))

/-- If `f` is holomorphic on `ball 0 1` and `analyticBesovESeminorm p q f = 0` for some
`1 ≤ p, q ≤ ∞`, then `deriv f z = 0` everywhere on `ball 0 1`. -/
theorem deriv_eq_zero_of_analyticBesovESeminorm_eq_zero {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : analyticBesovESeminorm p q f = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z = 0 := by
  have h1top : analyticBesovESeminorm 1 ⊤ f = 0 := by
    refine le_antisymm ?_ zero_le
    calc analyticBesovESeminorm 1 ⊤ f
        ≤ ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm 1 q f :=
          analyticBesovESeminorm_le_of_le_right 1 hq le_top hf
      _ ≤ ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p q f :=
          mul_le_mul_of_nonneg_left (analyticBesovESeminorm_le_of_le_left hp q f) zero_le
      _ = 0 := by rw [h0, mul_zero]
  let r : ℝ := (1 + ‖z‖) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hslice_le : ENNReal.ofReal (1 - r) * radialSliceELpNorm 1 (deriv f) r ≤ 0 := by
    rw [← h1top, analyticBesovESeminorm_top]
    exact le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
      ENNReal.ofReal (1 - s.val) * radialSliceELpNorm 1 (deriv f) s.val) ⟨r, ⟨hr0, hr1⟩⟩
  have hslice_zero : radialSliceELpNorm 1 (deriv f) r = 0 := by
    rcases mul_eq_zero.mp (le_antisymm hslice_le zero_le) with hne | hs
    · exact absurd hne (ENNReal.ofReal_pos.mpr h1r).ne'
    · exact hs
  have hderiv_cont : ContinuousOn (deriv f) (ball (0 : ℂ) 1) :=
    (hf.deriv isOpen_ball).continuousOn
  have hc := continuous_radialSlice hderiv_cont hr0.le hr1
  have hae : (fun θ : AddCircle (1 : ℝ) ↦ deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure] 0 := by
    rw [radialSliceELpNorm_def] at hslice_zero
    exact (eLpNorm_eq_zero_iff (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)).mp hslice_zero
  have h_all : ∀ θ : AddCircle (1 : ℝ),
      deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ) = 0 := fun θ ↦ by
    have _ := isOpenPosMeasure_unitCircleMeasure
    by_contra hne
    have hopen : IsOpen {φ : AddCircle (1 : ℝ) |
        deriv f ((r : ℂ) * PolydiscHardyCore.circleChar φ) ≠ 0} :=
      isOpen_ne.preimage hc
    have hpos : 0 < PolydiscHardyCore.unitCircleMeasure {φ : AddCircle (1 : ℝ) |
        deriv f ((r : ℂ) * PolydiscHardyCore.circleChar φ) ≠ 0} :=
      hopen.measure_pos PolydiscHardyCore.unitCircleMeasure ⟨θ, hne⟩
    have hzero : PolydiscHardyCore.unitCircleMeasure {φ : AddCircle (1 : ℝ) |
        deriv f ((r : ℂ) * PolydiscHardyCore.circleChar φ) ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      simpa using hae
    exact hpos.ne' hzero
  have htop_zero : radialSliceELpNorm ⊤ (deriv f) r = 0 :=
    le_antisymm (radialSliceELpNorm_top_le_of_forall hderiv_cont hr0.le hr1 fun θ ↦ by
      simp [h_all θ]) zero_le
  have hen : ‖deriv f z‖ₑ ≤ 0 := by
    rw [← htop_zero]
    exact enorm_le_radialSliceELpNorm_top_of_mem_closedBall (hf.deriv isOpen_ball) hr0.le hr1
      (mem_closedBall_zero_iff.mpr hzr)
  exact norm_eq_zero.mp (by simpa [eNorm] using hen)

private lemma radialSliceELpNorm_deriv_radDil {p : ℝ≥0∞} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    radialSliceELpNorm p (deriv fun w ↦ g ((r : ℂ) * w)) ρ =
      ENNReal.ofReal r * radialSliceELpNorm p (deriv g) (r * ρ) := by
  have hdeq : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (fun u ↦ g ((r : ℂ) * u)) w = (r : ℂ) * deriv g ((r : ℂ) * w) := fun w hw ↦ by
    have hw_mem : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
      nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
    have hcomp := hdg.comp w ((hasDerivAt_id w).const_mul (r : ℂ))
    simpa [Function.comp_def, mul_comm] using hcomp.deriv
  rw [radialSliceELpNorm_congr_ball p hdeq hρ0 hρ1,
    radialSliceELpNorm_const_mul p (r : ℂ) (fun w ↦ deriv g ((r : ℂ) * w)) ρ,
    ← ofReal_norm, Complex.norm_of_nonneg hr0]
  simp only [radialSliceELpNorm_def, Complex.ofReal_mul, mul_assoc]

private lemma lintegral_comp_mul_Ioo (f : ℝ → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) :
    ENNReal.ofReal r * ∫⁻ ρ in Ioo (0 : ℝ) 1, f (r * ρ) = ∫⁻ s in Ioo (0 : ℝ) r, f s := by
  have hmap : Measure.map (fun ρ : ℝ ↦ r * ρ) (ENNReal.ofReal r • volume) = volume := by
    have hsm : (fun ρ : ℝ ↦ r * ρ) = (r • ·) := funext fun ρ ↦ rfl
    rw [hsm, Measure.map_smul, Measure.map_addHaar_smul volume hr0.ne', smul_smul]
    · have heq : ENNReal.ofReal r * ENNReal.ofReal |((r ^ Module.finrank ℝ ℝ)⁻¹)| = 1 := by
        rw [Module.finrank_self ℝ, pow_one, abs_inv, abs_of_pos hr0,
          ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
      rw [heq, one_smul]
    · exact (continuous_const_smul r).measurable.aemeasurable
  have hemb : MeasurableEmbedding (fun ρ : ℝ ↦ r * ρ) :=
    (Homeomorph.mulLeft₀ r hr0.ne').measurableEmbedding
  have him : (fun ρ : ℝ ↦ r * ρ) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) r := by
    ext s; constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨mul_pos hr0 hρ.1, by nlinarith [hρ.2]⟩
    · intro hs
      refine ⟨s / r, ⟨div_pos hs.1 hr0, (div_lt_one hr0).mpr hs.2⟩, ?_⟩
      field_simp [hr0.ne']
  have hmp : MeasurePreserving (fun ρ : ℝ ↦ r * ρ) (ENNReal.ofReal r • volume) volume :=
    ⟨hemb.measurable, hmap⟩
  have hcomp := hmp.setLIntegral_comp_emb hemb f (Ioo (0 : ℝ) 1)
  rw [him] at hcomp
  rw [← hcomp, Measure.restrict_smul, lintegral_smul_measure]
  rfl

/-- Contractive radial-dilation bound for `analyticBesovESeminorm p q` (`1 ≤ q ≤ ∞`, `0 ≤ r < 1`).
-/
theorem analyticBesovESeminorm_radDil_le (p : ℝ≥0∞) {q : ℝ≥0∞} (hq1 : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q (fun w ↦ g ((r : ℂ) * w)) ≤ analyticBesovESeminorm p q g := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hconst : EqOn (fun w ↦ g (((0 : ℝ) : ℂ) * w)) (fun _ ↦ g 0) (ball (0 : ℂ) 1) := by
      intro w _; simp
    rw [analyticBesovESeminorm_congr p q hconst]
    have h0 : ∀ s : ℝ, radialSliceELpNorm p (deriv (fun _ : ℂ ↦ g 0)) s = 0 := fun s ↦ by
      rw [show deriv (fun _ : ℂ ↦ g 0) = 0 from funext fun _ ↦ deriv_const _ _,
        radialSliceELpNorm_def]
      simp
    by_cases hq : q = ⊤
    · subst hq; rw [analyticBesovESeminorm_top]
      exact (iSup_le fun ρ ↦ by rw [h0 ρ.val, mul_zero]).trans zero_le
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
      rw [analyticBesovESeminorm_of_ne_top p hq]
      have hz : ∀ ρ ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv (fun _ : ℂ ↦ g 0)) ρ) ^ q.toReal = 0 := fun ρ _ ↦ by
        rw [h0 ρ, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hz, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)]
      exact zero_le
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  by_cases hq : q = ⊤
  · subst hq
    rw [analyticBesovESeminorm_top, analyticBesovESeminorm_top]
    refine iSup_le fun ρ ↦ ?_
    rw [radialSliceELpNorm_deriv_radDil hg hr0 hr1 ρ.property.1.le ρ.property.2]
    have hmul_mem : r * ρ.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hr_pos ρ.property.1, by nlinarith [ρ.property.2]⟩
    have hwt : ENNReal.ofReal (1 - ρ.val) * ENNReal.ofReal r ≤ ENNReal.ofReal (1 - r * ρ.val) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ρ.property.2.le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ρ.property.1, ρ.property.2])
    calc ENNReal.ofReal (1 -
        ρ.val) * (ENNReal.ofReal r * radialSliceELpNorm p (deriv g) (r * ρ.val))
        = (ENNReal.ofReal (1 - ρ.val) * ENNReal.ofReal r) *
            radialSliceELpNorm p (deriv g) (r * ρ.val) := by ring
      _ ≤ ENNReal.ofReal (1 - r * ρ.val) * radialSliceELpNorm p (deriv g) (r * ρ.val) :=
          mul_le_mul_of_nonneg_right hwt zero_le
      _ ≤ ⨆ s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1},
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val :=
          le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val) ⟨r * ρ.val, hmul_mem⟩
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
    rw [analyticBesovESeminorm_of_ne_top p hq, analyticBesovESeminorm_of_ne_top p hq]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hrewrite : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv fun w ↦ g ((r : ℂ) * w)) ρ) ^ q.toReal =
          ENNReal.ofReal r * (ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := fun ρ hρ ↦ by
      rw [radialSliceELpNorm_deriv_radDil hg hr0 hr1 hρ.1.le hρ.2,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hr0 hq_pos.le]
      have hr_pow : ENNReal.ofReal (r ^ q.toReal) =
          ENNReal.ofReal r * ENNReal.ofReal (r ^ (q.toReal - 1)) := by
        rw [← ENNReal.ofReal_mul hr0,
          ← Real.rpow_one_add' hr0 (by linarith : 1 + (q.toReal - 1) ≠ 0)]
        congr 2; ring
      have h1_pow : ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          ENNReal.ofReal (r ^ (q.toReal - 1)) = ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _),
          ← Real.mul_rpow (sub_nonneg.mpr hρ.2.le) hr0]
        congr 2; ring
      calc ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (ENNReal.ofReal (r ^ q.toReal) * (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal)
          = ENNReal.ofReal r * ((ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
              ENNReal.ofReal (r ^ (q.toReal - 1))) *
              (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := by
            rw [hr_pow]; ring
        _ = ENNReal.ofReal r * (ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) *
              (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := by rw [h1_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrewrite,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_mul_Ioo
        (fun s : ℝ ↦ ENNReal.ofReal ((r - s) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv g) s) ^ q.toReal) hr_pos]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right hr1.le))
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith) (sub_nonneg.mpr hq_ge)

/-- Integral evaluation `∫ t in 0..r, (1 - t)⁻¹ = -Real.log (1 - r)` for `0 ≤ r < 1`. -/
theorem integral_one_sub_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, (1 - t)⁻¹ = -Real.log (1 - r) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - t)⁻¹ t := fun t ht ↦ by
    rw [uIcc_of_le hr0] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hr1]
    refine ((((hasDerivAt_id t).const_sub 1).log h1t).neg).congr_deriv ?_
    simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hr0]
    exact ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ by linarith [ht.2.trans_lt hr1]))]
  simp

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    have hw1 := mem_ball_zero_iff.mp hw
    rw [← h, norm_one] at hw1
    exact lt_irrefl 1 hw1

/-- Exact Poisson slice identity: `DiskHardySpace.radialMean 1 (fun w ↦ ((1 - w) ^ 2)⁻¹) r =
(1 - r ^ 2)⁻¹` for `0 ≤ r < 1`. -/
theorem radialMean_one_inv_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean 1 (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) r = (1 - r ^ 2)⁻¹ := by
  have hne : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := fun _ hw ↦ one_sub_ne_zero_of_mem_ball hw
  have hd_cayley : DifferentiableOn ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) (ball (0 : ℂ) 1) :=
    (differentiableOn_const 1 |>.add differentiableOn_id).div
      (differentiableOn_const 1 |>.sub differentiableOn_id) hne
  have hca : Real.circleAverage (fun w : ℂ ↦ (1 + w) / (1 - w)) 0 r = 1 := by
    have hdiff_cl : DiffContOnCl ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) (ball (0 : ℂ) |r|) := by
      rw [abs_of_nonneg hr0]
      exact (hd_cayley.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl
    simpa using hdiff_cl.circleAverage
  have hre_ca : Real.circleAverage (fun w : ℂ ↦ ((1 + w) / (1 - w)).re) 0 r = 1 := by
    have hint : IntervalIntegrable (fun θ : ℝ ↦ (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ))
        volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable
        (hd_cayley.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1).continuousOn
    have hcomm : Complex.reCLM (Real.circleAverage (fun w : ℂ ↦ (1 + w) / (1 - w)) 0 r) =
        Real.circleAverage (fun w : ℂ ↦ ((1 + w) / (1 - w)).re) 0 r := by
      rw [Real.circleAverage_def, Real.circleAverage_def, map_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [← hcomm, hca]; simp
  have h1r2 : (1 : ℝ) - r ^ 2 ≠ 0 := by nlinarith
  have hpt : ∀ θ : ℝ, ‖((1 - circleMap 0 r θ) ^ 2)⁻¹‖ =
      (1 - r ^ 2)⁻¹ * ((1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).re := fun θ ↦ by
    set w := circleMap 0 r θ
    have hwn : ‖w‖ = r := by simp [w, norm_circleMap_zero, abs_of_nonneg hr0]
    have hsq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hwn, ← sq, ← sq] at h
      exact h
    have hre : ((1 + w) / (1 - w)).re = (1 - r ^ 2) / ‖1 - w‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.sub_re, Complex.sub_im, zero_sub, mul_neg]
      rw [← hsq]; ring
    rw [norm_inv, norm_pow, hre, ← mul_div_assoc, inv_mul_cancel₀ h1r2, one_div]
  have hmean : DiskHardySpace.radialMean 1 (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) r =
      (1 - r ^ 2)⁻¹ * Real.circleAverage (fun w : ℂ ↦ ((1 + w) / (1 - w)).re) 0 r := by
    rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
    have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2)⁻¹‖ ^ (1 : ℝ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - r ^ 2)⁻¹ * ((1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).re := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.rpow_one, ← hpt θ]
      simp [circleMap, mul_comm]
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [hmean, hre_ca, mul_one]

private lemma deriv_inv_one_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun w : ℂ ↦ (1 - w)⁻¹) z = ((1 - z) ^ 2)⁻¹ := by
  refine (((hasDerivAt_id z).const_sub 1).inv (one_sub_ne_zero_of_mem_ball hz)).deriv.trans ?_
  simp only [id_eq]; ring

/-- Positive witness: `z ↦ (1 - z)⁻¹` belongs to $\mathcal{B}^0_{1,\infty}(\mathbb{D})$. -/
theorem satisfiesAnalyticBesovBound_inv_one_sub_one_top :
    SatisfiesAnalyticBesovBound 1 ⊤ (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rw [satisfiesAnalyticBesovBound_def, analyticBesovESeminorm_top]
  refine (iSup_le (a := (1 : ℝ≥0∞)) fun r ↦ ?_).trans_lt ENNReal.one_lt_top
  have hcont : ContinuousOn (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) (ball (0 : ℂ) 1) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun _ hw ↦
      pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hw)
  rw [radialSliceELpNorm_congr_ball 1
      (fun _ hw ↦ deriv_inv_one_sub hw) r.property.1.le r.property.2,
    radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top hcont r.property.1.le
        r.property.2,
    ENNReal.toReal_one, one_div_one, Real.rpow_one, radialMean_one_inv_one_sub_sq r.property.1.le
        r.property.2,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr r.property.2.le), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1r : (1 - r.val) * (1 - r.val ^ 2)⁻¹ = (1 + r.val)⁻¹ := by
    have hne : 1 - r.val ≠ 0 := by linarith [r.property.2]
    rw [show 1 - r.val ^ 2 = (1 - r.val) * (1 + r.val) by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  rw [h1r, inv_le_one_iff₀]; right; linarith [r.property.1]

private lemma norm_exp_ofReal_mul_I_sub_one_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ θ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.I * Complex.exp ((t : ℂ) * Complex.I))
      (uIcc 0 θ) :=
    (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).continuousOn
  have hftc : ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℂ ↦ Complex.exp (s * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp).congr_deriv (by simp)
      simpa [mul_comm] using hd.comp_ofReal) hcont.intervalIntegrable]
    simp [mul_comm]
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm hθ).trans_eq ?_
  simp [Complex.norm_exp_ofReal_mul_I]

private lemma radialMean_lower_bound_arc {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {q r c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hr0 : 0 < r) (hr1 : r < 1)
    (hpt : ∀ θ ∈ Icc (0 : ℝ) ((1 - r) / 2),
      c ≤ ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :
    ((1 - r) / (4 * Real.pi)) * c ^ q ≤ DiskHardySpace.radialMean q g r := by
  set δ : ℝ := (1 - r) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ2pi : δ ≤ 2 * Real.pi := by dsimp [δ]; linarith [Real.two_le_pi]
  have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  have hc_cont : Continuous (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q) :=
    ((hg.comp_continuous hmap fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1).norm).rpow_const fun _ ↦ Or.inr hq
  rw [DiskHardySpace.radialMean_eq_intervalIntegral]
  have hexp : ∀ θ : ℝ,
      Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [mul_comm]
  simp_rw [hexp]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hc_cont.intervalIntegrable (μ := volume) 0 δ)
    (hc_cont.intervalIntegrable (μ := volume) δ (2 * Real.pi))).symm
  have hrest_nn : 0 ≤ ∫ θ in δ..(2 * Real.pi),
      ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q :=
    intervalIntegral.integral_nonneg hδ2pi fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have harc : δ * c ^ q ≤ ∫ θ in (0 : ℝ)..δ,
      ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q :=
    (show δ * c ^ q = ∫ _ in (0 : ℝ)..δ, c ^ q by simp).trans_le <|
      intervalIntegral.integral_mono_on hδ0.le intervalIntegrable_const
        (hc_cont.intervalIntegrable 0 δ) fun θ hθ ↦ Real.rpow_le_rpow hc (hpt θ hθ) hq
  have hfull : δ * c ^ q ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q := by
    rw [hsplit]; linarith
  calc ((1 - r) / (4 * Real.pi)) * c ^ q
      = (2 * Real.pi)⁻¹ * (δ * c ^ q) := by dsimp [δ]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q :=
        mul_le_mul_of_nonneg_left hfull (by positivity)

private lemma norm_one_sub_mul_exp_le {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (1 - r) / 2) :
    ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 * (1 - r) := by
  have heq : 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (1 - (r : ℂ)) + (r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
  rw [heq]
  have h1r_norm : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (sub_nonneg.mpr hr1)]
  calc ‖(1 - (r : ℂ)) + (r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ ‖(1 - (r : ℂ))‖ + ‖(r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = (1 - r) + r * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
        rw [h1r_norm, norm_mul, Complex.norm_of_nonneg hr0, norm_sub_rev]
    _ ≤ (1 - r) + 1 * θ := add_le_add le_rfl
        (mul_le_mul hr1 (norm_exp_ofReal_mul_I_sub_one_le hθ0) (norm_nonneg _) zero_le_one)
    _ ≤ 2 * (1 - r) := by linarith

private lemma norm_one_sub_mul_exp_pos {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ ?_)
  have heq := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0.symm))
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one] at heq
  linarith

private lemma analyticBesovESeminorm_top_inv_one_sub_eq_top {p : ℝ≥0∞} (hp1 : 1 < p) :
    analyticBesovESeminorm p ⊤ (fun z : ℂ ↦ (1 - z)⁻¹) = ⊤ := by
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    (differentiableOn_const 1 |>.sub differentiableOn_id).inv fun _ hw ↦
      one_sub_ne_zero_of_mem_ball hw
  have hcont : ContinuousOn (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) (ball (0 : ℂ) 1) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun _ hw ↦
      pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hw)
  rw [analyticBesovESeminorm_top, iSup_eq_top]
  intro B hB
  by_cases hp_top : p = ⊤
  · subst hp_top
    let r : ℝ := max (1 / 2) (1 - (2 * (B.toReal + 1))⁻¹)
    have hr0 : 0 < r := lt_max_of_lt_left (by norm_num)
    have hr1 : r < 1 := max_lt (by norm_num) (sub_lt_self _ (by positivity))
    refine ⟨⟨r, ⟨hr0, hr1⟩⟩, ?_⟩
    have hpt := enorm_le_radialSliceELpNorm_top (hf_diff.deriv isOpen_ball).continuousOn
      hr0.le hr1 0
    rw [show (r : ℂ) * PolydiscHardyCore.circleChar 0 = (r : ℂ) by
        simp [PolydiscHardyCore.circleChar_zero],
      deriv_inv_one_sub (mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr1)),
      ← ofReal_norm, norm_inv, norm_pow,
      show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)] at hpt
    have hval : (1 - r) * ((1 - r) ^ 2)⁻¹ = (1 - r)⁻¹ := by
      have hne_r : 1 - r ≠ 0 := by linarith
      field_simp
    have h1r_le : 1 - r ≤ (2 * (B.toReal + 1))⁻¹ := by
      dsimp [r]; linarith [le_max_right (1 / 2 : ℝ) (1 - (2 * (B.toReal + 1))⁻¹)]
    refine lt_of_lt_of_le ?_ ((ENNReal.ofReal_le_ofReal hval.ge).trans
      (by rw [ENNReal.ofReal_mul (sub_nonneg.mpr hr1.le)]
          exact mul_le_mul_of_nonneg_left hpt zero_le))
    rw [← ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    calc B.toReal < 2 * (B.toReal + 1) := by linarith [ENNReal.toReal_nonneg (a := B)]
      _ = ((2 * (B.toReal + 1))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (1 - r)⁻¹ := inv_anti₀ (sub_pos.mpr hr1) h1r_le
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    have hp_pos : 0 < p.toReal := lt_trans zero_lt_one hp_gt
    let α : ℝ := 1 - 1 / p.toReal
    have hα : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one hp_pos]; exact hp_gt
    let C₀ : ℝ := (4 * Real.pi) ^ (-(1 / p.toReal)) / 4
    have hC₀ : 0 < C₀ := by positivity
    let M : ℝ := (B.toReal + 1) / C₀
    have hM : 0 < M := by positivity
    let r : ℝ := 1 - min (1 / 2) (M ^ (-(1 / α)))
    have h1r_pos : 0 < 1 - r := by
      dsimp [r]; rw [sub_sub_cancel]; exact lt_min (by norm_num) (Real.rpow_pos_of_pos hM _)
    have hr0 : 0 < r := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (M ^ (-(1 / α)))]
    have hr1 : r < 1 := sub_pos.mp h1r_pos
    refine ⟨⟨r, ⟨hr0, hr1⟩⟩, ?_⟩
    have hpt : ∀ θ ∈ Icc (0 : ℝ) ((1 - r) / 2),
        (4 * (1 - r) ^ 2)⁻¹ ≤ ‖((1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)⁻¹‖ :=
      fun θ hθ ↦ by
        have hle := norm_one_sub_mul_exp_le hr0.le hr1.le hθ.1 hθ.2
        rw [norm_inv, norm_pow]
        exact inv_anti₀ (sq_pos_of_pos (norm_one_sub_mul_exp_pos hr0.le hr1))
          (by nlinarith [norm_nonneg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))])
    have hmean := Real.rpow_le_rpow (by positivity)
      (radialMean_lower_bound_arc hcont hp_pos.le (by positivity) hr0 hr1 hpt)
      (by positivity : 0 ≤ 1 / p.toReal)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hmean
    have hrhs_ge : C₀ * (1 - r) ^ (-α) ≤
        (1 - r) * (DiskHardySpace.radialMean p.toReal
          (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) r) ^ (1 / p.toReal) := by
      have hfac : (1 - r) * (((1 - r) / (4 * Real.pi)) ^ (1 / p.toReal) *
            (4 * (1 - r) ^ 2)⁻¹) = C₀ * (1 - r) ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow h1r_pos.le (by positivity),
          ← Real.rpow_neg_one (4 * Real.pi), ← Real.rpow_mul (by positivity),
          show (4 * (1 - r) ^ 2)⁻¹ = (4 : ℝ)⁻¹ * ((1 - r) ^ 2)⁻¹ by ring,
          show (1 - r) * (((1 - r) ^ (1 / p.toReal) * (4 * Real.pi) ^ (-1 * (1 / p.toReal))) *
            ((4 : ℝ)⁻¹ * ((1 - r) ^ 2)⁻¹)) =
            ((4 * Real.pi) ^ (-(1 / p.toReal)) / 4) *
              ((1 - r) ^ (1 / p.toReal) * ((1 - r) * ((1 - r) ^ 2)⁻¹)) by ring_nf,
          show (1 - r) * ((1 - r) ^ 2)⁻¹ = (1 - r) ^ (-1 : ℝ) by
            rw [Real.rpow_neg_one]; field_simp [h1r_pos.ne'],
          ← Real.rpow_add h1r_pos]
        simp only [C₀, α]; congr 2; ring
      exact hfac.symm.trans_le (mul_le_mul_of_nonneg_left hmean h1r_pos.le)
    have hB_lt : B < ENNReal.ofReal (C₀ * (1 - r) ^ (-α)) := by
      rw [← ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have h1r_le : 1 - r ≤ M ^ (-(1 / α)) := by
        dsimp [r]; linarith [min_le_right (1 / 2 : ℝ) (M ^ (-(1 / α)))]
      have hM_le : M ≤ (1 - r) ^ (-α) := by
        have := Real.rpow_le_rpow_of_nonpos h1r_pos h1r_le (neg_nonpos.mpr hα.le)
        rwa [← Real.rpow_mul hM.le, neg_mul_neg, one_div_mul_cancel hα.ne',
          Real.rpow_one] at this
      have hC0M : B.toReal + 1 = C₀ * M := by dsimp [M]; field_simp [hC₀.ne']
      nlinarith [mul_le_mul_of_nonneg_left hM_le hC₀.le]
    refine hB_lt.trans_le ?_
    rw [radialSliceELpNorm_congr_ball p (fun _ hw ↦ deriv_inv_one_sub hw) hr0.le hr1,
      radialSliceELpNorm_eq_ofReal_radialMean hp0 hp_top hcont hr0.le hr1,
      ← ENNReal.ofReal_mul h1r_pos.le]
    exact ENNReal.ofReal_le_ofReal hrhs_ge

/-- Negative witness: `z ↦ (1 - z)⁻¹` fails `SatisfiesAnalyticBesovBound p q` whenever
`1 ≤ p, q ≤ ∞` and `(p, q) ≠ (1, ∞)`. -/
theorem not_satisfiesAnalyticBesovBound_inv_one_sub {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hne : 1 < p ∨ q ≠ ⊤) : ¬ SatisfiesAnalyticBesovBound p q (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rw [satisfiesAnalyticBesovBound_def, not_lt, top_le_iff]
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    (differentiableOn_const 1 |>.sub differentiableOn_id).inv fun _ hw ↦
      one_sub_ne_zero_of_mem_ball hw
  have hcont : ContinuousOn (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) (ball (0 : ℂ) 1) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun _ hw ↦
      pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hw)
  rcases hne with hp1 | hq_top
  · have htop := analyticBesovESeminorm_top_inv_one_sub_eq_top hp1
    have hle := analyticBesovESeminorm_le_of_le_right p hq le_top hf_diff
    rw [htop, top_le_iff] at hle
    exact (ENNReal.mul_eq_top.mp hle).elim (·.2) (fun h ↦ absurd h.1 ENNReal.ofReal_ne_top)
  · have h1p := analyticBesovESeminorm_le_of_le_left hp q (fun z : ℂ ↦ (1 - z)⁻¹)
    suffices h1q : analyticBesovESeminorm 1 q (fun z : ℂ ↦ (1 - z)⁻¹) = ⊤ by
      rwa [h1q, top_le_iff] at h1p
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [analyticBesovESeminorm_of_ne_top 1 hq_top, ENNReal.rpow_eq_top_iff]
    right
    refine ⟨eq_top_iff.mpr (le_of_forall_lt fun B hB ↦ ?_), by positivity⟩
    let R : ℝ := 1 - Real.exp (-(2 ^ q.toReal * (B.toReal + 1)))
    have hR0 : 0 ≤ R := by
      dsimp [R]; rw [sub_nonneg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (by linarith [ENNReal.toReal_nonneg (a := B)])))
    have hR1 : R < 1 := by dsimp [R]; linarith [Real.exp_pos (-(2 ^ q.toReal * (B.toReal + 1)))]
    have hpt : ∀ ρ ∈ Ioo (0 : ℝ) R,
        ENNReal.ofReal (2 ^ (-q.toReal) * (1 - ρ)⁻¹) ≤
          ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm 1 (deriv (fun z : ℂ ↦ (1 - z)⁻¹)) ρ) ^ q.toReal := fun ρ hρ ↦ by
      have hρ1 : ρ < 1 := hρ.2.trans hR1
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      have h1pρ : 0 < 1 + ρ := by linarith [hρ.1]
      have hsq_nn : 0 ≤ (1 - ρ ^ 2)⁻¹ := inv_nonneg.mpr (by nlinarith [hρ.1])
      rw [radialSliceELpNorm_congr_ball 1 (fun _ hw ↦ deriv_inv_one_sub hw) hρ.1.le hρ1,
        radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top hcont hρ.1.le hρ1,
        ENNReal.toReal_one, one_div_one, Real.rpow_one,
        radialMean_one_inv_one_sub_sq hρ.1.le hρ1,
        ENNReal.ofReal_rpow_of_nonneg hsq_nn hq_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac : (1 - ρ ^ 2)⁻¹ = (1 - ρ)⁻¹ * (1 + ρ)⁻¹ := by
        rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring, mul_inv]
      rw [hfac, Real.mul_rpow (inv_nonneg.mpr h1ρ.le) (inv_nonneg.mpr h1pρ.le),
        ← Real.rpow_neg_one (1 - ρ), ← Real.rpow_mul h1ρ.le,
        ← Real.rpow_neg_one (1 + ρ), ← Real.rpow_mul h1pρ.le]
      have hpow1 : (1 - ρ) ^ (q.toReal - 1) * (1 - ρ) ^ (-1 * q.toReal) = (1 - ρ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add h1ρ, show q.toReal - 1 + -1 * q.toReal = -1 by ring]
      have h2_le : (2 : ℝ) ^ (-q.toReal) ≤ (1 + ρ) ^ (-1 * q.toReal) := by
        rw [neg_one_mul]
        exact Real.rpow_le_rpow_of_nonpos h1pρ (by linarith [hρ.2, hR1]) (neg_nonpos.mpr hq_pos.le)
      calc 2 ^ (-q.toReal) * (1 - ρ) ^ (-1 : ℝ)
          = (1 - ρ) ^ (-1 : ℝ) * 2 ^ (-q.toReal) := mul_comm _ _
        _ ≤ (1 - ρ) ^ (-1 : ℝ) * (1 + ρ) ^ (-1 * q.toReal) :=
            mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg h1ρ.le _)
        _ = (1 - ρ) ^ (q.toReal - 1) *
              ((1 - ρ) ^ (-1 * q.toReal) * (1 + ρ) ^ (-1 * q.toReal)) := by rw [← hpow1]; ring
    have hint_sub : ∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal (2 ^ (-q.toReal) * (1 - ρ)⁻¹) =
        ENNReal.ofReal (2 ^ (-q.toReal) * (-Real.log (1 - R))) := by
      have hintR : IntegrableOn (fun ρ : ℝ ↦ 2 ^ (-q.toReal) * (1 - ρ)⁻¹) (Ioo 0 R) volume :=
        (ContinuousOn.integrableOn_Icc (continuousOn_const.mul ((continuousOn_const.sub
          continuousOn_id).inv₀ fun ρ hρ ↦ sub_ne_zero.mpr (hρ.2.trans_lt hR1).ne'))).mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hintR (ae_restrict_of_forall_mem measurableSet_Ioo
            fun ρ hρ ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith [hρ.2.trans hR1]))),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0,
        intervalIntegral.integral_const_mul, integral_one_sub_inv hR0 hR1]
    have hlog_ge : B < ENNReal.ofReal (2 ^ (-q.toReal) * (-Real.log (1 - R))) := by
      have hlog : -Real.log (1 - R) = 2 ^ q.toReal * (B.toReal + 1) := by dsimp [R]; simp
      rw [hlog, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, one_mul]
      nth_rw 1 [← ENNReal.ofReal_toReal hB.ne]
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    exact hlog_ge.trans_le (hint_sub ▸ (setLIntegral_mono_ae' measurableSet_Ioo
      (Eventually.of_forall hpt)).trans (lintegral_mono_set (Ioo_subset_Ioo_right hR1.le)))

private lemma deriv_inv_one_sub_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) z = 2 * ((1 - z) ^ 3)⁻¹ := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hd : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (2 * (1 - z) * (-1)) z := by
    simpa [mul_comm] using (((hasDerivAt_id z).const_sub 1).fun_pow 2).congr_deriv (by
      simp only [id_eq]; ring)
  refine (hd.inv (pow_ne_zero 2 h1z)).deriv.trans ?_
  field_simp [h1z]

/-- Negative witness: `z ↦ ((1 - z) ^ 2)⁻¹` fails `SatisfiesAnalyticBesovBound p q` for all
`1 ≤ p, q ≤ ∞`. -/
theorem not_satisfiesAnalyticBesovBound_inv_one_sub_sq {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ SatisfiesAnalyticBesovBound p q (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) := by
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1 |>.sub differentiableOn_id).pow 2).inv fun _ hw ↦
      pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hw)
  suffices h1top : analyticBesovESeminorm 1 ⊤ (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) = ⊤ by
    rw [satisfiesAnalyticBesovBound_def, not_lt, top_le_iff]
    have hle := (analyticBesovESeminorm_le_of_le_right 1 hq le_top hf_diff).trans
      (mul_le_mul_of_nonneg_left (analyticBesovESeminorm_le_of_le_left hp q _) zero_le)
    rw [h1top, top_le_iff] at hle
    exact (ENNReal.mul_eq_top.mp hle).elim (·.2) (fun h ↦ absurd h.1 ENNReal.ofReal_ne_top)
  rw [analyticBesovESeminorm_top, iSup_eq_top]
  intro B hB
  have hcont : ContinuousOn (fun w : ℂ ↦ 2 * ((1 - w) ^ 3)⁻¹) (ball (0 : ℂ) 1) :=
    continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow 3).inv₀ fun _ hw ↦
      pow_ne_zero 3 (one_sub_ne_zero_of_mem_ball hw))
  let C₁ : ℝ := (16 * Real.pi)⁻¹
  have hC₁ : 0 < C₁ := by positivity
  let r : ℝ := max (1 / 2) (1 - C₁ / (B.toReal + 1))
  have hr0 : 0 < r := lt_max_of_lt_left (by norm_num)
  have hr1 : r < 1 := max_lt (by norm_num) (sub_lt_self _ (by positivity))
  refine ⟨⟨r, ⟨hr0, hr1⟩⟩, ?_⟩
  dsimp only
  have hpt : ∀ θ ∈ Icc (0 : ℝ) ((1 - r) / 2),
      (4 * (1 - r) ^ 3)⁻¹ ≤ ‖2 * ((1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3)⁻¹‖ :=
    fun θ hθ ↦ by
      have hpos := norm_one_sub_mul_exp_pos (θ := θ) hr0.le hr1
      have hcub := pow_le_pow_left₀ hpos.le (norm_one_sub_mul_exp_le hr0.le hr1.le hθ.1 hθ.2) 3
      rw [norm_mul, Complex.norm_ofNat, norm_inv, norm_pow]
      calc (4 * (1 - r) ^ 3)⁻¹ = 2 * ((2 * (1 - r)) ^ 3)⁻¹ := by
            field_simp [sub_ne_zero.mpr hr1.ne']; ring
        _ ≤ 2 * (‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos 3) hcub) (by norm_num)
  have hmean := radialMean_lower_bound_arc hcont zero_le_one (by positivity) hr0 hr1 hpt
  rw [Real.rpow_one] at hmean
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hge_real : C₁ * (1 - r)⁻¹ ≤
      (1 - r) * DiskHardySpace.radialMean 1 (fun w : ℂ ↦ 2 * ((1 - w) ^ 3)⁻¹) r :=
    calc C₁ * (1 - r)⁻¹
        = (1 - r) * (((1 - r) / (4 * Real.pi)) * (4 * (1 - r) ^ 3)⁻¹) := by
          dsimp [C₁]; field_simp [h1r_pos.ne', Real.pi_ne_zero]; ring
      _ ≤ (1 - r) * DiskHardySpace.radialMean 1 (fun w : ℂ ↦ 2 * ((1 - w) ^ 3)⁻¹) r :=
          mul_le_mul_of_nonneg_left hmean h1r_pos.le
  rw [radialSliceELpNorm_congr_ball 1 (fun _ hw ↦ deriv_inv_one_sub_sq hw) hr0.le hr1,
    radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top hcont hr0.le hr1,
    ENNReal.toReal_one, one_div_one, Real.rpow_one, ← ENNReal.ofReal_mul h1r_pos.le]
  refine lt_of_lt_of_le ?_ (ENNReal.ofReal_le_ofReal hge_real)
  rw [← ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have h1r_le : 1 - r ≤ C₁ / (B.toReal + 1) := by
    dsimp [r]; linarith [le_max_right (1 / 2 : ℝ) (1 - C₁ / (B.toReal + 1))]
  have hdiv : B.toReal + 1 ≤ C₁ * (1 - r)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h1r_pos]
    calc (B.toReal + 1) * (1 - r) ≤ (B.toReal + 1) * (C₁ / (B.toReal + 1)) :=
          mul_le_mul_of_nonneg_left h1r_le (by positivity)
      _ = C₁ := mul_div_cancel₀ _ (by positivity)
  linarith

end BesovSeminorm

end Complex
