/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.BergmanParseval
public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.Complex.WeightedBanach.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Pointwise Bergman Multipliers, Zhao's Criterion, and Dilation Contraction

This module develops pointwise Bergman multiplier spaces $M_{\alpha,\beta}$ between normalized
weighted Bergman spaces `Complex.NormalizedWeightedBergmanSpace 2 α` and
`Complex.NormalizedWeightedBergmanSpace 2 β`:

1. **Multiplier predicate, operator, and norm**: `Complex.IsBergmanMultiplier`,
   `Complex.bergmanMultiplierOp`, `Complex.bergmanMultiplierNorm`, and monotonicity properties.
2. **Zhao's growth-space characterization**: `Complex.isBergmanMultiplier_iff_mem_diskGrowthSpace`.
3. **Radial dilation contraction**: `Complex.isBergmanMultiplier_comp_const_mul` and
   `Complex.bergmanMultiplierNorm_comp_const_mul_le`.
4. **Non-vacuity witnesses**: constant and coordinate multipliers.

## Main declarations

* `Complex.IsBergmanMultiplier`, `Complex.isBergmanMultiplier_def`,
  `Complex.IsBergmanMultiplier.differentiableOn`, `Complex.bergmanMultiplierOp`,
  `Complex.bergmanMultiplierOp_apply_of_mem`, `Complex.bergmanMultiplierOp_apply_of_notMem`,
  `Complex.bergmanMultiplierNorm_def`, `Complex.bergmanMultiplierNorm_nonneg`,
  `Complex.bergmanMultiplierNorm_le_of_forall`, `Complex.le_bergmanMultiplierNorm_of_ne_zero`,
  `Complex.lintegral_mul_le_bergmanMultiplierNorm`, `Complex.bergmanMultiplierOp_norm_le`,
  `Complex.IsBergmanMultiplier.congr`, `Complex.bergmanMultiplierNorm_congr`,
  `Complex.IsBergmanMultiplier.mono_le`, `Complex.bergmanMultiplierNorm_le_of_norm_le`,
  `Complex.IsBergmanMultiplier.mono_beta`, `Complex.isBergmanMultiplier_iff_mem_diskGrowthSpace`.
* `Complex.isBergmanMultiplier_comp_const_mul`, `Complex.bergmanMultiplierNorm_comp_const_mul_le`.
* `Complex.isBergmanMultiplier_const`, `Complex.bergmanMultiplierNorm_const_le`,
  `Complex.bergmanMultiplierNorm_const`, `Complex.bergmanMultiplierNorm_const_self`,
  `Complex.isBergmanMultiplier_id`, `Complex.bergmanMultiplierNorm_id_le`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

private lemma one_sub_norm_sq_pos_bm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (_root_.norm_nonneg z) 2]

private lemma ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [normalizedWeightedDiskAreaMeasure_def,
    ae_withDensity_iff (measurable_normalizedWeightedDiskAreaDensity α)]
  exact Eventually.of_forall fun z hz ↦ by
    by_contra hnot; exact hz (normalizedWeightedDiskAreaDensity_of_notMem α hnot)

private lemma measurable_ball_indicator_enorm_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2)) := by
  classical
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) (ball (0 : ℂ) 1) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((continuous_norm.comp_continuousOn hf).pow 2) (Set.mapsTo_univ _ _)
  have heq : (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2) =
      (ball (0 : ℂ) 1).piecewise (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) 0 := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, indicator_of_mem, piecewise_eq_of_mem, enorm_sq_eq_ofReal_norm_sq]
    · simp [hz]
  rw [heq]; exact hc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma mkOfDiff_apply_of_mem {p α : ℝ} {f : ℂ → ℂ}
    {hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)}
    {hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤}
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f hf hl z = f z :=
  NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α f hf hl hz

private lemma mkOfDiff_apply_of_notMem {p α : ℝ} {f : ℂ → ℂ}
    {hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)}
    {hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤}
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f hf hl z = 0 :=
  NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem p α f hf hl hz

/-! ### Section 3: Pointwise Bergman Multipliers $M_{\alpha,\beta}$ and Zhao's Criterion -/

section BergmanMultipliers

/-- Pointwise multiplier predicate `IsBergmanMultiplier α β g`: `g` is holomorphic on
`Metric.ball (0 : ℂ) 1` and multiplication by `g` maps `NormalizedWeightedBergmanSpace 2 α`
boundedly into `NormalizedWeightedBergmanSpace 2 β`. -/
def IsBergmanMultiplier (α β : ℝ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : NormalizedWeightedBergmanSpace 2 α,
      ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
        ENNReal.ofReal ((C * ‖φ‖) ^ 2)

/-- Definitional characterization of `Complex.IsBergmanMultiplier`. -/
theorem isBergmanMultiplier_def (α β : ℝ) (g : ℂ → ℂ) :
    IsBergmanMultiplier α β g ↔
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : NormalizedWeightedBergmanSpace 2 α,
          ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
            ENNReal.ofReal ((C * ‖φ‖) ^ 2) := by rw [IsBergmanMultiplier]

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` extracted from `IsBergmanMultiplier`. -/
theorem IsBergmanMultiplier.differentiableOn {α β : ℝ} {g : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g) : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg.1

private lemma mul_lintegral_lt_top {α β : ℝ} {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g)
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow 2 (g z * φ z)
      ∂normalizedWeightedDiskAreaMeasure β < ⊤ := by
  rcases hg.2 with ⟨C, _, hC⟩
  simp_rw [guardedEnormRpow_of_pos zero_lt_two, ENNReal.rpow_two]
  exact ((lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _)).trans_lt
    ((hC φ).trans_lt ENNReal.ofReal_lt_top)

/-- Multiplication operator `φ ↦ g * φ` from `NormalizedWeightedBergmanSpace 2 α` into
`NormalizedWeightedBergmanSpace 2 β` induced by `hg : IsBergmanMultiplier α β g`. -/
def bergmanMultiplierOp {α β : ℝ} {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g) :
    NormalizedWeightedBergmanSpace 2 α →ₗ[ℂ] NormalizedWeightedBergmanSpace 2 β where
  toFun φ :=
    NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 β (fun z ↦ g z * φ z)
      (hg.differentiableOn.mul φ.differentiableOn) (mul_lintegral_lt_top hg φ)
  map_add' φ ψ := by
    ext z hz
    simp only [mkOfDiff_apply_of_mem hz, NormalizedWeightedBergmanSpace.add_apply, mul_add]
  map_smul' c φ := by
    ext z hz
    rw [mkOfDiff_apply_of_mem hz, NormalizedWeightedBergmanSpace.smul_apply, RingHom.id_apply,
      NormalizedWeightedBergmanSpace.smul_apply, mkOfDiff_apply_of_mem hz]; ring

/-- Evaluation of `Complex.bergmanMultiplierOp` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem bergmanMultiplierOp_apply_of_mem {α β : ℝ} {g : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g) (φ : NormalizedWeightedBergmanSpace 2 α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanMultiplierOp hg φ z = g z * φ z := by
  rw [bergmanMultiplierOp, LinearMap.coe_mk, AddHom.coe_mk]; exact mkOfDiff_apply_of_mem hz

/-- Vanishing of `Complex.bergmanMultiplierOp` outside `Metric.ball (0 : ℂ) 1`. -/
theorem bergmanMultiplierOp_apply_of_notMem {α β : ℝ} {g : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g) (φ : NormalizedWeightedBergmanSpace 2 α)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanMultiplierOp hg φ z = 0 := by
  rw [bergmanMultiplierOp, LinearMap.coe_mk, AddHom.coe_mk]; exact mkOfDiff_apply_of_notMem hz

/-- Operator norm of multiplication by `g` from `NormalizedWeightedBergmanSpace 2 α` to
`NormalizedWeightedBergmanSpace 2 β`. -/
def bergmanMultiplierNorm (α β : ℝ) (g : ℂ → ℂ) : ℝ :=
  ⨆ φ : {φ : NormalizedWeightedBergmanSpace 2 α // φ ≠ 0},
    (∫⁻ z, ‖g z * φ.val z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β).toReal ^ (1 / 2 : ℝ) /
      ‖φ.val‖

/-- Definitional formula for `Complex.bergmanMultiplierNorm`. -/
theorem bergmanMultiplierNorm_def (α β : ℝ) (g : ℂ → ℂ) :
    bergmanMultiplierNorm α β g =
      ⨆ φ : {φ : NormalizedWeightedBergmanSpace 2 α // φ ≠ 0},
        (∫⁻ z, ‖g z * φ.val z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β).toReal ^ (1 / 2 : ℝ) /
          ‖φ.val‖ := by rw [bergmanMultiplierNorm]

/-- Nonnegativity of `Complex.bergmanMultiplierNorm`. -/
theorem bergmanMultiplierNorm_nonneg (α β : ℝ) (g : ℂ → ℂ) :
    0 ≤ bergmanMultiplierNorm α β g := by
  rw [bergmanMultiplierNorm_def]
  exact Real.iSup_nonneg fun φ ↦
    div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (NormalizedWeightedBergmanSpace.norm_nonneg φ.val)

private lemma mul_norm_ratio_le_of_bound {α β : ℝ} {g : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfor : ∀ φ : NormalizedWeightedBergmanSpace 2 α,
      ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
        ENNReal.ofReal ((C * ‖φ‖) ^ 2))
    (φ : {φ : NormalizedWeightedBergmanSpace 2 α // φ ≠ 0}) :
    (∫⁻ z, ‖g z * φ.val z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β).toReal ^ (1 / 2 : ℝ) /
        ‖φ.val‖ ≤ C := by
  rcases eq_or_lt_of_le (NormalizedWeightedBergmanSpace.norm_nonneg φ.val) with h0 | hpos
  · rw [← h0, div_zero]; exact hC
  · rw [div_le_iff₀ hpos]
    have hint := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfor φ.val)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hint
    calc (∫⁻ z, ‖g z * φ.val z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β).toReal ^ (1 / 2 : ℝ)
        ≤ ((C * ‖φ.val‖) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hint (by norm_num)
      _ = C * ‖φ.val‖ := by
          rw [← Real.rpow_natCast (C * ‖φ.val‖) 2, ← Real.rpow_mul (mul_nonneg hC hpos.le)]
          norm_num

/-- Upper bound on `Complex.bergmanMultiplierNorm α β g` from any uniform $L^2$ multiplier bound. -/
theorem bergmanMultiplierNorm_le_of_forall {α β : ℝ} {g : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfor : ∀ φ : NormalizedWeightedBergmanSpace 2 α,
      ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
        ENNReal.ofReal ((C * ‖φ‖) ^ 2)) :
    bergmanMultiplierNorm α β g ≤ C := by
  rw [bergmanMultiplierNorm_def]; exact Real.iSup_le (mul_norm_ratio_le_of_bound hC hfor) hC

/-- Lower bound on `Complex.bergmanMultiplierNorm α β g` from any nonzero test function. -/
theorem le_bergmanMultiplierNorm_of_ne_zero {α β : ℝ} {g : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g) {φ : NormalizedWeightedBergmanSpace 2 α} (hφ : φ ≠ 0) :
    (∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β).toReal ^ (1 / 2 : ℝ) / ‖φ‖ ≤
      bergmanMultiplierNorm α β g := by
  rcases hg.2 with ⟨C, hC, hfor⟩; rw [bergmanMultiplierNorm_def]
  exact le_ciSup ⟨C, Set.forall_mem_range.mpr fun ψ ↦ mul_norm_ratio_le_of_bound hC hfor ψ⟩ ⟨φ, hφ⟩

/-- Every multiplier satisfies `∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂dA_β ≤ ENNReal.ofReal ((‖g‖_M * ‖φ‖)^2)`. -/
theorem lintegral_mul_le_bergmanMultiplierNorm {α β : ℝ} {g : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g) (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2) := by
  by_cases hφ : φ = 0
  · subst hφ; simp [NormalizedWeightedBergmanSpace.zero_apply]
  · have hle := le_bergmanMultiplierNorm_of_ne_zero hg hφ
    rcases eq_or_lt_of_le (NormalizedWeightedBergmanSpace.norm_nonneg φ) with h0 | hpos
    · rcases hg.2 with ⟨C, _, hfor⟩
      have h0_int := hfor φ
      rw [← h0, mul_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h0_int ⊢
      exact h0_int
    · rw [div_le_iff₀ hpos] at hle
      have hfin : ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≠ ⊤ := by
        rcases hg.2 with ⟨C, _, hfor⟩; exact ((hfor φ).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg ENNReal.toReal_nonneg _) hle 2
      rwa [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq

/-- Operator-norm inequality for `Complex.bergmanMultiplierOp`. -/
theorem bergmanMultiplierOp_norm_le {α β : ℝ} {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g)
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ‖bergmanMultiplierOp hg φ‖ ≤ bergmanMultiplierNorm α β g * ‖φ‖ := by
  have hsq : ‖bergmanMultiplierOp hg φ‖ ^ 2 ≤ (bergmanMultiplierNorm α β g * ‖φ‖) ^ 2 := by
    have hpow := NormalizedWeightedBergmanSpace.norm_rpow_eq_lintegral zero_lt_two
      (bergmanMultiplierOp hg φ)
    simp only [Real.rpow_two, ENNReal.rpow_two] at hpow
    have hint_eq :
        (∫⁻ z, ‖bergmanMultiplierOp hg φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
        ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β :=
      lintegral_congr fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · rw [bergmanMultiplierOp_apply_of_mem hg φ hz]
        · rw [bergmanMultiplierOp_apply_of_notMem hg φ hz, φ.eq_zero_of_notMem hz, mul_zero]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_mul_le_bergmanMultiplierNorm hg φ)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ← hint_eq, ← hpow] at hr
  exact le_of_sq_le_sq hsq (mul_nonneg (bergmanMultiplierNorm_nonneg α β g)
    (NormalizedWeightedBergmanSpace.norm_nonneg φ))

/-- Congruence of `IsBergmanMultiplier` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBergmanMultiplier.congr {α β : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hg : IsBergmanMultiplier α β g₁) (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) :
    IsBergmanMultiplier α β g₂ := by
  rcases hg.2 with ⟨C, hC, hfor⟩
  refine ⟨hg.1.congr heq.symm, C, hC, fun φ ↦ ?_⟩
  have hcongr : (∫⁻ z, ‖g₂ z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ z, ‖g₁ z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β :=
    lintegral_congr fun z ↦ by
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · rw [heq hz]
      · simp [φ.eq_zero_of_notMem hz]
  exact hcongr ▸ hfor φ

/-- Congruence of `Complex.bergmanMultiplierNorm` for functions agreeing on
`Metric.ball (0 : ℂ) 1`. -/
theorem bergmanMultiplierNorm_congr {α β : ℝ} {g₁ g₂ : ℂ → ℂ}
    (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) :
    bergmanMultiplierNorm α β g₁ = bergmanMultiplierNorm α β g₂ := by
  simp only [bergmanMultiplierNorm_def]; congr 1; ext φ; congr 3
  exact lintegral_congr fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [heq hz]
    · simp [φ.val.eq_zero_of_notMem hz]

private lemma lintegral_mul_le_of_norm_le (β : ℝ) {g₁ g₂ : ℂ → ℂ}
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ ‖g₂ z‖) {α : ℝ}
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖g₁ z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
      ∫⁻ z, ‖g₂ z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β := by
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [eNorm_mul]; gcongr
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hdom z hz)
  · simp [φ.eq_zero_of_notMem hz]

/-- Pointwise modulus domination on `Metric.ball (0 : ℂ) 1` preserves `IsBergmanMultiplier`. -/
theorem IsBergmanMultiplier.mono_le {α β : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1)) (hg₂ : IsBergmanMultiplier α β g₂)
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ ‖g₂ z‖) :
    IsBergmanMultiplier α β g₁ := by
  rcases hg₂.2 with ⟨C, hC, hfor⟩
  exact ⟨hg₁, C, hC, fun φ ↦ (lintegral_mul_le_of_norm_le β hdom φ).trans (hfor φ)⟩

/-- Pointwise modulus domination on `Metric.ball (0 : ℂ) 1` gives monotonicity of
`Complex.bergmanMultiplierNorm`: `bergmanMultiplierNorm α β g₁ ≤ bergmanMultiplierNorm α β g₂`. -/
theorem bergmanMultiplierNorm_le_of_norm_le {α β : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hg₂ : IsBergmanMultiplier α β g₂) (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ ‖g₂ z‖) :
    bergmanMultiplierNorm α β g₁ ≤ bergmanMultiplierNorm α β g₂ :=
  bergmanMultiplierNorm_le_of_forall (bergmanMultiplierNorm_nonneg α β g₂) fun φ ↦
    (lintegral_mul_le_of_norm_le β hdom φ).trans (lintegral_mul_le_bergmanMultiplierNorm hg₂ φ)

/-- Weight monotonicity in the target exponent `β₁ ≤ β₂` for `IsBergmanMultiplier`. -/
theorem IsBergmanMultiplier.mono_beta {α β₁ β₂ : ℝ} (hβ₁ : -1 < β₁) (hβ : β₁ ≤ β₂)
    {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β₁ g) :
    IsBergmanMultiplier α β₂ g := by
  rcases hg.2 with ⟨C, hC, hfor⟩
  exact ⟨hg.1, C, hC, fun φ ↦ (lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_mono hβ₁ hβ
    (hg.1.mul φ.differentiableOn)).trans (hfor φ)⟩

/-- **Zhao's multiplier characterization**: for `-1 < α`, `-1 < β`, and a holomorphic `g` on
`Metric.ball (0 : ℂ) 1`, `IsBergmanMultiplier α β g` iff `g` belongs to
`Complex.DiskGrowthSpace ((β - α) / 2)`. -/
theorem isBergmanMultiplier_iff_mem_diskGrowthSpace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    IsBergmanMultiplier α β g ↔
      ∃ G : DiskGrowthSpace ((β - α) / 2), ∀ z ∈ ball (0 : ℂ) 1, G z = g z := by
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  constructor
  · intro hgM
    let M : ℝ := (16 * (4 : ℝ) ^ |β| / (β + 1)) ^ (1 / 2 : ℝ) * bergmanMultiplierNorm α β g
    refine ⟨DiskWeightedBanachSpace.mkOfDifferentiableOn
        (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ ((β - α) / 2)) g hg (C := M) ?_, fun z hz ↦ ?_⟩
    · intro a ha
      have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_bm ha
      let φ := NormalizedWeightedBergmanSpace.kernelMoebiusPow zero_lt_two hα 0 ha
      let ψ := bergmanMultiplierOp hgM φ
      have hψ_le : ‖ψ‖ ≤ bergmanMultiplierNorm α β g :=
        (bergmanMultiplierOp_norm_le hgM φ).trans (mul_le_of_le_one_right
          (bergmanMultiplierNorm_nonneg α β g)
          (NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le zero_lt_two hα 0 ha))
      have hev : ‖ψ a‖ ≤ M * (1 - ‖a‖ ^ 2) ^ (-((β + 2) / 2)) :=
        (NormalizedWeightedBergmanSpace.norm_eval_le zero_lt_two hβ ψ ha).trans
          (by dsimp only [M]; gcongr)
      have hφa : ‖φ a‖ = (1 - ‖a‖ ^ 2) ^ (-((α + 2) / 2)) := by
        dsimp only [φ]
        rw [NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem zero_lt_two hα 0 ha ha,
          diskKernelMoebiusPow_def, pow_zero, mul_one, diskKernelPower_self _ ha,
          Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le _)]
      rw [bergmanMultiplierOp_apply_of_mem hgM φ ha, norm_mul, hφa] at hev
      have hmul := mul_le_mul_of_nonneg_right hev (Real.rpow_nonneg h1a.le ((β + 2) / 2))
      have hL : ‖g a‖ * (1 - ‖a‖ ^ 2) ^ (-((α + 2) / 2)) * (1 - ‖a‖ ^ 2) ^ ((β + 2) / 2) =
          (1 - ‖a‖ ^ 2) ^ ((β - α) / 2) * ‖g a‖ := by
        rw [mul_assoc, ← Real.rpow_add h1a, mul_comm ‖g a‖]; congr 2; ring
      have hR : M * (1 - ‖a‖ ^ 2) ^ (-((β + 2) / 2)) * (1 - ‖a‖ ^ 2) ^ ((β + 2) / 2) = M := by
        rw [mul_assoc, ← Real.rpow_add h1a, neg_add_cancel, Real.rpow_zero, mul_one]
      rwa [hL, hR] at hmul
    · exact DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
  · rintro ⟨G, hG⟩
    let C : ℝ := Real.sqrt ((β + 1) / (α + 1)) * ‖G‖
    refine ⟨hg, C, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg G), fun φ ↦ ?_⟩
    have hC_sq : C ^ 2 = ((β + 1) / (α + 1)) * ‖G‖ ^ 2 := by
      dsimp only [C]; rw [mul_pow, Real.sq_sqrt (div_pos hβ1 hα1).le]
    let F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ‖g z * φ z‖ₑ ^ 2)
    have hF_meas : Measurable F :=
      measurable_ball_indicator_enorm_sq (hg.continuousOn.mul φ.continuousOn)
    have hae_F : (∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
        ∫⁻ z, F z ∂normalizedWeightedDiskAreaMeasure β :=
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun _ hz ↦ by
        simp [F, hz])
    rw [hae_F, normalizedWeightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_normalizedWeightedDiskAreaDensity β) hF_meas]
    have hpt : ∀ z : ℂ, normalizedWeightedDiskAreaDensity β z * F z ≤
        ENNReal.ofReal (C ^ 2) * (normalizedWeightedDiskAreaDensity α z * ‖φ z‖ₑ ^ 2) := by
      intro z; by_cases hz : z ∈ ball (0 : ℂ) 1
      · have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_bm hz
        have hG_sq : (1 - ‖z‖ ^ 2) ^ (β - α) * ‖g z‖ ^ 2 ≤ ‖G‖ ^ 2 := by
          have hmul := G.mul_norm_apply_le_norm hz; rw [hG z hz] at hmul
          have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg h1z.le _)
            (_root_.norm_nonneg _)) hmul 2
          rwa [mul_pow, ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ _), ← Real.rpow_mul h1z.le,
            show (β - α) / 2 * (2 : ℕ) = β - α by norm_num] at hsq
        have hrel : ((β + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ β) * ‖g z‖ ^ 2 ≤
            C ^ 2 * ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α) := by
          have hpow : (1 - ‖z‖ ^ 2) ^ β = (1 - ‖z‖ ^ 2) ^ (β - α) * (1 - ‖z‖ ^ 2) ^ α := by
            rw [← Real.rpow_add h1z]; congr 1; ring
          have hfac : ((β + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ β) * ‖g z‖ ^ 2 =
              (((β + 1) / (α + 1)) * ((1 - ‖z‖ ^ 2) ^ (β - α) * ‖g z‖ ^ 2)) *
                ((α + 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ α) := by
            rw [hpow]; field_simp [hα1.ne', Real.pi_ne_zero]
          rw [hfac, hC_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hG_sq (div_pos hβ1 hα1).le) (by positivity)
        have hF_eq : F z = ENNReal.ofReal (‖g z‖ ^ 2) * ‖φ z‖ₑ ^ 2 := by
          simp only [F, indicator_of_mem hz, eNorm_mul, mul_pow, enorm_sq_eq_ofReal_norm_sq]
        rw [normalizedWeightedDiskAreaDensity_of_mem β hz,
          normalizedWeightedDiskAreaDensity_of_mem α hz, hF_eq, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg C)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrel) zero_le
      · rw [normalizedWeightedDiskAreaDensity_of_notMem β hz, zero_mul]; exact zero_le
    calc ∫⁻ z, normalizedWeightedDiskAreaDensity β z * F z
        ≤ ∫⁻ z, ENNReal.ofReal (C ^ 2) * (normalizedWeightedDiskAreaDensity α z * ‖φ z‖ₑ ^ 2) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (C ^ 2) *
            ∫⁻ z, normalizedWeightedDiskAreaDensity α z * ‖φ z‖ₑ ^ 2 :=
          lintegral_const_mul _ ((measurable_normalizedWeightedDiskAreaDensity α).mul
            (φ.measurable.eNorm.pow_const 2))
      _ = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (‖φ‖ ^ 2) := by
          have hl := NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow
            zero_lt_two φ
          simp only [ENNReal.rpow_two, Real.rpow_two] at hl
          rw [← hl, normalizedWeightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul _
            (measurable_normalizedWeightedDiskAreaDensity α) (φ.measurable.eNorm.pow_const 2)]
          rfl
      _ = ENNReal.ofReal ((C * ‖φ‖) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]

end BergmanMultipliers

/-! ### Section 4: Radial Dilation Contraction on Multipliers -/

section DilationContraction

private lemma circleChar_eq_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ θ : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar θ = ζ := by
  refine ⟨((Complex.arg ζ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [PolydiscHardyCore.circleChar_coe_real]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg ζ : ℂ) * Complex.I by push_cast; field_simp [hpi]]
  simpa [hζ] using Complex.norm_mul_exp_arg_mul_I ζ

private lemma lintegral_comp_unit_mul_normalizedWeightedDiskAreaMeasure {α : ℝ} (hα : -1 < α)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (ζ * z) ∂normalizedWeightedDiskAreaMeasure α =
      ∫⁻ z, F z ∂normalizedWeightedDiskAreaMeasure α := by
  obtain ⟨θ₀, rfl⟩ := circleChar_eq_of_norm_eq_one hζ
  have hF_rot : Measurable (fun z : ℂ ↦ F (PolydiscHardyCore.circleChar θ₀ * z)) :=
    hF.comp (measurable_const.mul measurable_id)
  rw [lintegral_normalizedWeightedDiskAreaMeasure hα hF_rot,
    lintegral_normalizedWeightedDiskAreaMeasure hα hF]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  congr 1
  have hcongr : (fun ψ : AddCircle (1 : ℝ) ↦
      F (PolydiscHardyCore.circleChar θ₀ * ((r : ℂ) * PolydiscHardyCore.circleChar ψ))) =
      fun ψ : AddCircle (1 : ℝ) ↦ F ((r : ℂ) * PolydiscHardyCore.circleChar (θ₀ + ψ)) := by
    ext ψ; rw [PolydiscHardyCore.circleChar_add]; congr 1; ring
  rw [hcongr, PolydiscHardyCore.unitCircleMeasure_def]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact MeasureTheory.lintegral_add_left_eq_self
    (fun ψ ↦ F ((r : ℂ) * PolydiscHardyCore.circleChar ψ)) θ₀

private def rotateBergman {α : ℝ} (hα : -1 < α) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (φ : NormalizedWeightedBergmanSpace 2 α) : NormalizedWeightedBergmanSpace 2 α :=
  NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α (fun w ↦ φ (ζ⁻¹ * w))
    (φ.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hζ, inv_one, one_mul]
      exact mem_ball_zero_iff.mp hw)
    (by
      simp_rw [guardedEnormRpow_of_pos zero_lt_two]
      have hsub : (∫⁻ w in ball (0 : ℂ) 1, ‖φ (ζ⁻¹ * w)‖ₑ ^ (2 : ℝ)
            ∂normalizedWeightedDiskAreaMeasure α) ≤
          ∫⁻ w, ‖φ (ζ⁻¹ * w)‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α :=
        (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _)
      rw [lintegral_comp_unit_mul_normalizedWeightedDiskAreaMeasure hα
        (by rw [norm_inv, hζ, inv_one]) (φ.measurable.eNorm.pow_const 2)] at hsub
      have hlt := φ.lintegral_lt_top; simp_rw [guardedEnormRpow_of_pos zero_lt_two] at hlt
      exact hsub.trans_lt hlt)

private lemma norm_rotateBergman {α : ℝ} (hα : -1 < α) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (φ : NormalizedWeightedBergmanSpace 2 α) : ‖rotateBergman hα hζ φ‖ = ‖φ‖ := by
  rw [NormalizedWeightedBergmanSpace.norm_def zero_lt_two,
    NormalizedWeightedBergmanSpace.norm_def zero_lt_two]
  congr 1
  have heq_in :
      (∫⁻ w, ‖rotateBergman hα hζ φ w‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α) =
      ∫⁻ w, ‖φ (ζ⁻¹ * w)‖ₑ ^ (2 : ℝ) ∂normalizedWeightedDiskAreaMeasure α :=
    lintegral_congr fun w ↦ by
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · dsimp only [rotateBergman]; rw [mkOfDiff_apply_of_mem hw]
      · have hzw : ζ⁻¹ * w ∉ ball (0 : ℂ) 1 := by
          rwa [mem_ball_zero_iff, norm_mul, norm_inv, hζ, inv_one, one_mul, ← mem_ball_zero_iff]
        rw [(rotateBergman hα hζ φ).eq_zero_of_notMem hw, φ.eq_zero_of_notMem hzw]
  rw [heq_in, lintegral_comp_unit_mul_normalizedWeightedDiskAreaMeasure hα
    (by rw [norm_inv, hζ, inv_one]) (φ.measurable.eNorm.pow_const 2)]

private lemma lintegral_comp_const_mul_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖g (a * z) * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let u : ℂ := if a = 0 then (1 : ℂ) else a / (‖a‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases ha0 : a = 0
    · simp [u, ha0]
    · simp only [u, ha0, ↓reduceIte, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr ha0)
  have hau : (‖a‖ : ℂ) * u = a := by
    by_cases ha0 : a = 0
    · simp [u, ha0]
    · simp only [u, ha0, ↓reduceIte]
      exact mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))
  have hpt_z : ∀ z ∈ ball (0 : ℂ) 1, ‖g (a * z) * φ z‖ₑ ^ 2 ≤ ∫⁻ ψ : AddCircle (1 : ℝ),
      ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ) *
        ‖g (PolydiscHardyCore.circleChar ψ * u * z) * φ z‖ ^ 2)
      ∂PolydiscHardyCore.unitCircleMeasure := by
    intro z hz
    let Rz : ℝ := if z = 0 then 2 else ‖z‖⁻¹
    have hRz : 1 < Rz := by
      by_cases hz0 : z = 0
      · simp [Rz, hz0]
      · simp only [Rz, hz0, ↓reduceIte]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr (mem_ball_zero_iff.mp hz)
    let Fz : ℂ → ℂ := fun w ↦ g (w * (u * z))
    have hFz_diff : DifferentiableOn ℂ Fz (ball (0 : ℂ) Rz) :=
      hg.1.comp (differentiableOn_id.mul (differentiableOn_const _)) fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_mul, hu_norm, one_mul]
        by_cases hz0 : z = 0
        · simp [hz0]
        · have hw' : ‖w‖ < ‖z‖⁻¹ := by simpa [Rz, hz0] using mem_ball_zero_iff.mp hw
          calc ‖w‖ * ‖z‖ < ‖z‖⁻¹ * ‖z‖ := mul_lt_mul_of_pos_right hw' (norm_pos_iff.mpr hz0)
            _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)
    have hpois := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      hRz hFz_diff zero_lt_two (norm_nonneg a) ha_lt (0 : AddCircle (1 : ℝ))
    simp only [Real.rpow_two] at hpois
    rw [show Fz ((‖a‖ : ℂ) * PolydiscHardyCore.circleChar 0) = g (a * z) by
      dsimp only [Fz]; rw [PolydiscHardyCore.circleChar_zero, mul_one, ← mul_assoc, hau]] at hpois
    have hreal_sq : ‖g (a * z) * φ z‖ ^ 2 ≤ ∫ ψ : AddCircle (1 : ℝ),
        PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ) *
          ‖g (PolydiscHardyCore.circleChar ψ * u * z) * φ z‖ ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure := by
      rw [norm_mul, mul_pow]
      refine (mul_le_mul_of_nonneg_right hpois (sq_nonneg _)).trans_eq ?_
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
      dsimp only [Fz]; rw [← mul_assoc (PolydiscHardyCore.circleChar ψ), norm_mul, mul_pow]; ring
    have hcont_ψ : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ) *
          ‖g (PolydiscHardyCore.circleChar ψ * u * z) * φ z‖ ^ 2) :=
      ((PolydiscHardyCore.continuous_poissonKernel (norm_nonneg a) ha_lt).comp
        (continuous_const.sub continuous_id)).mul ((Continuous.norm
          ((hg.1.continuousOn.comp_continuous
            (((PolydiscHardyCore.continuous_circleChar).mul continuous_const).mul continuous_const)
            fun ψ ↦ by
              dsimp only [Pi.mul_apply]; rw [mem_ball_zero_iff, norm_mul, norm_mul,
                PolydiscHardyCore.norm_circleChar, hu_norm, one_mul, one_mul]
              exact mem_ball_zero_iff.mp hz).mul continuous_const)).pow 2)
    have hofReal_le := ENNReal.ofReal_le_ofReal hreal_sq
    rw [ofReal_integral_eq_lintegral_ofReal (μ := PolydiscHardyCore.unitCircleMeasure)
        (hcont_ψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ mul_nonneg (PolydiscHardyCore.poissonKernel_nonneg
          (norm_nonneg a) ha_lt _) (sq_nonneg _))] at hofReal_le
    simpa only [enorm_sq_eq_ofReal_norm_sq] using hofReal_le
  let F_raw : ℂ × AddCircle (1 : ℝ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - p.2) *
      ‖g (PolydiscHardyCore.circleChar p.2 * u * p.1) * φ p.1‖ ^ 2)
  let F_prod : ℂ × AddCircle (1 : ℝ) → ℝ≥0∞ :=
    by classical exact (ball (0 : ℂ) 1 ×ˢ univ).piecewise F_raw 0
  have hF_prod_meas : Measurable F_prod := by
    classical
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
      (isOpen_ball.prod isOpen_univ).measurableSet
    have hP_cont : Continuous (fun p : ℂ × AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.poissonKernel ‖a‖ (0 - p.2)) :=
      ((PolydiscHardyCore.continuous_poissonKernel (norm_nonneg a) ha_lt).comp
        (continuous_const.sub continuous_id)).comp continuous_snd
    have hg_cont : ContinuousOn (fun p : ℂ × AddCircle (1 : ℝ) ↦
        g (PolydiscHardyCore.circleChar p.2 * u * p.1)) (ball (0 : ℂ) 1 ×ˢ univ) :=
      hg.1.continuousOn.comp
        (((PolydiscHardyCore.continuous_circleChar.comp continuous_snd).mul
          continuous_const).continuousOn.mul continuous_fst.continuousOn) fun p hp ↦ by
          rw [mem_ball_zero_iff, norm_mul, norm_mul,
            PolydiscHardyCore.norm_circleChar, hu_norm, one_mul, one_mul]
          exact mem_ball_zero_iff.mp hp.1
    exact ENNReal.continuous_ofReal.continuousOn.comp (hP_cont.continuousOn.mul
      ((continuous_norm.comp_continuousOn (hg_cont.mul (φ.continuousOn.comp
        continuous_fst.continuousOn fun _ hp ↦ hp.1))).pow 2)) (Set.mapsTo_univ _ _)
  have hae_le : (∫⁻ z, ‖g (a * z) * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) ≤
      ∫⁻ z, (∫⁻ ψ : AddCircle (1 : ℝ), F_prod (z, ψ) ∂PolydiscHardyCore.unitCircleMeasure)
        ∂normalizedWeightedDiskAreaMeasure β := by
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · refine (hpt_z z hz).trans_eq (lintegral_congr fun ψ ↦ ?_)
      classical simp [F_prod, F_raw, hz]
    · simp [φ.eq_zero_of_notMem hz]
  have hswap :
      (∫⁻ z, (∫⁻ ψ : AddCircle (1 : ℝ), F_prod (z, ψ) ∂PolydiscHardyCore.unitCircleMeasure)
        ∂normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ ψ : AddCircle (1 : ℝ), (∫⁻ z, F_prod (z, ψ) ∂normalizedWeightedDiskAreaMeasure β)
        ∂PolydiscHardyCore.unitCircleMeasure := by
    have : Fact (-1 < β) := ⟨hβ⟩
    exact MeasureTheory.lintegral_lintegral_swap hF_prod_meas.aemeasurable
  have hrot_bound : ∀ ψ : AddCircle (1 : ℝ),
      (∫⁻ z, F_prod (z, ψ) ∂normalizedWeightedDiskAreaMeasure β) ≤
      ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ)) *
        ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2) := by
    intro ψ; set ζ : ℂ := PolydiscHardyCore.circleChar ψ * u
    have hζ : ‖ζ‖ = 1 := by rw [norm_mul, PolydiscHardyCore.norm_circleChar, hu_norm, one_mul]
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    let φ_rot := rotateBergman hα hζ φ
    let K_ζ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ‖g (ζ * z) * φ z‖ₑ ^ 2)
    have hK_meas : Measurable K_ζ := measurable_ball_indicator_enorm_sq
      ((hg.1.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
        dsimp only [Pi.mul_apply]; rwa [mem_ball_zero_iff, norm_mul, hζ, one_mul,
          ← mem_ball_zero_iff]).mul φ.continuousOn)
    have hsplit : (∫⁻ z, F_prod (z, ψ) ∂normalizedWeightedDiskAreaMeasure β) =
        ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ)) *
          ∫⁻ z, K_ζ z ∂normalizedWeightedDiskAreaMeasure β := by
      have heq_z : (fun z : ℂ ↦ F_prod (z, ψ)) =
          fun z : ℂ ↦ ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ)) * K_ζ z := by
        ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
        · classical
          simp only [F_prod, F_raw, K_ζ, hz, ζ, Set.mem_prod, Set.mem_univ, and_true,
            Set.piecewise_eq_of_mem, indicator_of_mem, enorm_sq_eq_ofReal_norm_sq,
            ENNReal.ofReal_mul (PolydiscHardyCore.poissonKernel_nonneg (norm_nonneg a) ha_lt _)]
        · classical simp [F_prod, K_ζ, hz]
      rw [heq_z, lintegral_const_mul _ hK_meas]
    let H : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w * φ_rot w‖ₑ ^ 2)
    have hH_meas : Measurable H :=
      measurable_ball_indicator_enorm_sq (hg.1.continuousOn.mul φ_rot.continuousOn)
    have hK_eq_H : (∫⁻ z, K_ζ z ∂normalizedWeightedDiskAreaMeasure β) =
        ∫⁻ w, ‖g w * φ_rot w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β := by
      have h1 : (∫⁻ z, K_ζ z ∂normalizedWeightedDiskAreaMeasure β) =
          ∫⁻ z, H (ζ * z) ∂normalizedWeightedDiskAreaMeasure β :=
        lintegral_congr fun z ↦ by
          by_cases hz : z ∈ ball (0 : ℂ) 1
          · have hζz : ζ * z ∈ ball (0 : ℂ) 1 := by
              rwa [mem_ball_zero_iff, norm_mul, hζ, one_mul, ← mem_ball_zero_iff]
            simp [K_ζ, H, hz, hζz, φ_rot, rotateBergman, mkOfDiff_apply_of_mem hζz,
              inv_mul_cancel_left₀ hζ0]
          · have hζz : ζ * z ∉ ball (0 : ℂ) 1 := by
              rwa [mem_ball_zero_iff, norm_mul, hζ, one_mul, ← mem_ball_zero_iff]
            simp [K_ζ, H, hz, hζz]
      have h2 : (∫⁻ w, ‖g w * φ_rot w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
          ∫⁻ w, H w ∂normalizedWeightedDiskAreaMeasure β :=
        lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun _ hw ↦ by
          simp [H, hw])
      rw [h1, h2, lintegral_comp_unit_mul_normalizedWeightedDiskAreaMeasure hβ hζ hH_meas]
    rw [hsplit, hK_eq_H]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hmul := lintegral_mul_le_bergmanMultiplierNorm hg φ_rot
    dsimp only [φ_rot] at hmul; rwa [norm_rotateBergman hα hζ φ] at hmul
  refine hae_le.trans (hswap.trans_le ?_)
  calc ∫⁻ ψ : AddCircle (1 : ℝ), (∫⁻ z, F_prod (z, ψ) ∂normalizedWeightedDiskAreaMeasure β)
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫⁻ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ)) *
            ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2)
          ∂PolydiscHardyCore.unitCircleMeasure := lintegral_mono hrot_bound
    _ = (∫⁻ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ))
          ∂PolydiscHardyCore.unitCircleMeasure) *
          ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2) :=
        lintegral_mul_const _ (ENNReal.continuous_ofReal.measurable.comp
          ((PolydiscHardyCore.continuous_poissonKernel (norm_nonneg a) ha_lt).comp
            (continuous_const.sub continuous_id)).measurable)
    _ = ENNReal.ofReal ((bergmanMultiplierNorm α β g * ‖φ‖) ^ 2) := by
        have hint_p : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
            PolydiscHardyCore.poissonKernel ‖a‖ (0 - ψ)) PolydiscHardyCore.unitCircleMeasure :=
          ((PolydiscHardyCore.continuous_poissonKernel (norm_nonneg a) ha_lt).comp
            (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall fun ψ ↦
            PolydiscHardyCore.poissonKernel_nonneg (norm_nonneg a) ha_lt _),
          PolydiscHardyCore.integral_poissonKernel_sub (norm_nonneg a) ha_lt 0,
          ENNReal.ofReal_one, one_mul]

/-- Contraction under radial/disc dilations `z ↦ g (a * z)` (`a ∈ Metric.ball (0 : ℂ) 1`):
`IsBergmanMultiplier α β (fun z ↦ g (a * z))`. -/
theorem isBergmanMultiplier_comp_const_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IsBergmanMultiplier α β (fun z ↦ g (a * z)) :=
  ⟨hg.1.comp ((differentiableOn_const a).mul differentiableOn_id) fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp ha, mem_ball_zero_iff.mp hz],
   bergmanMultiplierNorm α β g, bergmanMultiplierNorm_nonneg α β g,
   lintegral_comp_const_mul_le hα hβ hg ha⟩

/-- Radial dilation contraction for multiplier norms (`a ∈ Metric.ball (0 : ℂ) 1`):
`bergmanMultiplierNorm α β (fun z ↦ g (a * z)) ≤ bergmanMultiplierNorm α β g`. -/
theorem bergmanMultiplierNorm_comp_const_mul_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : IsBergmanMultiplier α β g) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    bergmanMultiplierNorm α β (fun z ↦ g (a * z)) ≤ bergmanMultiplierNorm α β g :=
  bergmanMultiplierNorm_le_of_forall (bergmanMultiplierNorm_nonneg α β g)
    (lintegral_comp_const_mul_le hα hβ hg ha)

end DilationContraction

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma lintegral_const_mul_le {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (c : ℂ)
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖c * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal ((‖c‖ * ‖φ‖) ^ 2) := by
  calc ∫⁻ z, ‖c * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β
      = ‖c‖ₑ ^ 2 * ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β := by
        simp_rw [eNorm_mul, mul_pow]
        exact lintegral_const_mul _ (φ.measurable.eNorm.pow_const 2)
    _ ≤ ‖c‖ₑ ^ 2 * ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α :=
        mul_le_mul_of_nonneg_left
          (lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_mono hα hαβ φ.differentiableOn)
          zero_le
    _ = ENNReal.ofReal ((‖c‖ * ‖φ‖) ^ 2) := by
        have hl := NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow
          zero_lt_two φ
        simp only [ENNReal.rpow_two, Real.rpow_two] at hl
        rw [hl, enorm_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

/-- Every constant function `fun _ ↦ c` is a Bergman multiplier from
`NormalizedWeightedBergmanSpace 2 α` into `NormalizedWeightedBergmanSpace 2 β` whenever
`-1 < α ≤ β`. -/
theorem isBergmanMultiplier_const {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (c : ℂ) :
    IsBergmanMultiplier α β (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c, ‖c‖, norm_nonneg c, lintegral_const_mul_le hα hαβ c⟩

/-- Upper bound `bergmanMultiplierNorm α β (fun _ ↦ c) ≤ ‖c‖` for `-1 < α ≤ β`. -/
theorem bergmanMultiplierNorm_const_le {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (c : ℂ) :
    bergmanMultiplierNorm α β (fun _ : ℂ ↦ c) ≤ ‖c‖ :=
  bergmanMultiplierNorm_le_of_forall (norm_nonneg c) (lintegral_const_mul_le hα hαβ c)

/-- Exact multiplier norm `bergmanMultiplierNorm α β (fun _ ↦ c) = ‖c‖` for `-1 < α ≤ β`. -/
theorem bergmanMultiplierNorm_const {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (c : ℂ) :
    bergmanMultiplierNorm α β (fun _ ↦ c) = ‖c‖ := by
  refine le_antisymm (bergmanMultiplierNorm_const_le hα hαβ c) ?_
  have : Fact (-1 < α) := ⟨hα⟩
  have hβ : -1 < β := lt_of_lt_of_le hα hαβ
  have : Fact (-1 < β) := ⟨hβ⟩
  let φ₀ := NormalizedWeightedBergmanSpace.monomial 2 α hα 0
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    have hsq := NormalizedWeightedBergmanSpace.norm_sq_monomial hα 0
    have h0 : bergmanMonomialNormSq α 0 = 1 := by
      rw [bergmanMonomialNormSq_def, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
        one_mul, div_self (Real.Gamma_pos_of_pos (by linarith)).ne']
    rw [h0] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [NormalizedWeightedBergmanSpace.norm_nonneg φ₀])
  have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ by
    have : ‖φ₀‖ = 0 := h ▸ NormalizedWeightedBergmanSpace.norm_zero; linarith
  have hle := le_bergmanMultiplierNorm_of_ne_zero (isBergmanMultiplier_const hα hαβ c) hφ₀_ne
  have hint : ∫⁻ z, ‖c * φ₀ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β =
      ENNReal.ofReal (‖c‖ ^ 2) := by
    have hae : (∫⁻ z, ‖c * φ₀ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
        ∫⁻ _ : ℂ, ENNReal.ofReal (‖c‖ ^ 2) ∂normalizedWeightedDiskAreaMeasure β :=
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun z hz ↦ by
        simp only [φ₀, NormalizedWeightedBergmanSpace.monomial_apply_of_mem _ _ _ _ hz,
          pow_zero, mul_one, enorm_sq_eq_ofReal_norm_sq])
    rw [hae, lintegral_const, measure_univ, mul_one]
  rw [hint, ENNReal.toReal_ofReal (sq_nonneg _), ← Real.rpow_natCast ‖c‖ 2,
    ← Real.rpow_mul (_root_.norm_nonneg c), show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one, hφ₀_norm, div_one] at hle
  exact hle

/-- Exact multiplier norm `bergmanMultiplierNorm α α (fun _ ↦ c) = ‖c‖` for `-1 < α`. -/
theorem bergmanMultiplierNorm_const_self {α : ℝ} (hα : -1 < α) (c : ℂ) :
    bergmanMultiplierNorm α α (fun _ : ℂ ↦ c) = ‖c‖ :=
  bergmanMultiplierNorm_const hα le_rfl c

/-- The coordinate function `id : ℂ → ℂ` belongs to $M_{\alpha,\beta}$ for `-1 < α ≤ β`. -/
theorem isBergmanMultiplier_id {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) :
    IsBergmanMultiplier α β id :=
  (isBergmanMultiplier_const hα hαβ 1).mono_le differentiableOn_id fun z hz ↦ by
    rw [id_eq, norm_one]; exact (mem_ball_zero_iff.mp hz).le

/-- Upper bound `bergmanMultiplierNorm α β id ≤ 1` for `-1 < α ≤ β`. -/
theorem bergmanMultiplierNorm_id_le {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) :
    bergmanMultiplierNorm α β id ≤ 1 :=
  (bergmanMultiplierNorm_le_of_norm_le (isBergmanMultiplier_const hα hαβ 1)
    fun z hz ↦ by rw [id_eq, norm_one]; exact (mem_ball_zero_iff.mp hz).le).trans
    ((bergmanMultiplierNorm_const_le hα hαβ 1).trans_eq norm_one)

end Witnesses

end Complex
