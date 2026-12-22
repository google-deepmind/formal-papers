/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.AreaMeasure

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Quasi-Banach Structure of Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$

This module constructs the weighted Bergman spaces `Complex.NormalizedWeightedBergmanSpace p α`
($A_\alpha^p(\mathbb{D})$ for $0 < p < \infty$ and $-1 < \alpha$) on `Metric.ball (0 : ℂ) 1`
(extended by `0` outside the disc) together with their `FunLike` / `@[ext]` API,
`mkOfDifferentiableOn`, algebraic operations, quasi-norm `‖f‖`, sharp quasi-triangle inequality,
`UniformSpace`, `Bornology`, `T2Space`, `CompleteSpace`, and interior point and derivative
evaluation bounds (`norm_eval_le`, `exists_norm_eval_le_on_compact`, `norm_iteratedDeriv_le`).

## Main declarations

* `Complex.NormalizedWeightedBergmanSpace`,
  `Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn`,
  `Complex.NormalizedWeightedBergmanSpace.instAddCommGroup`,
  `Complex.NormalizedWeightedBergmanSpace.instModuleComplex`,
  `Complex.NormalizedWeightedBergmanSpace.instUniformSpace`,
  `Complex.NormalizedWeightedBergmanSpace.instBornology`,
  `Complex.NormalizedWeightedBergmanSpace.instT2Space`,
  `Complex.NormalizedWeightedBergmanSpace.instCompleteSpace`,
  `Complex.NormalizedWeightedBergmanSpace.norm_eval_le`,
  `Complex.NormalizedWeightedBergmanSpace.exists_norm_eval_le_on_compact`,
  `Complex.NormalizedWeightedBergmanSpace.norm_iteratedDeriv_le`.

## References

* Aakriti Sharma, Ajay K. Sharma, *Compact and order bounded sum of weighted differentiation
  composition operators*, arXiv:2211.08845 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace Complex

/-! ### Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$: Completeness & Point Evaluation -/

private lemma one_sub_norm_sq_pos_bh {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- The normalized weighted Bergman space $A_\alpha^p(\mathbb{D})$ (`0 < p < ∞`, `-1 < α`) of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (extended by `0` outside the disc) with finite
`L^p(dA_α)` integral `∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α < ⊤`. -/
structure NormalizedWeightedBergmanSpace (p α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Finiteness of the `L^p(dA_α)` integral. -/
  lintegral_lt_top' :
    ∫⁻ z, guardedEnormRpow p (toFun z) ∂normalizedWeightedDiskAreaMeasure α < ⊤

namespace NormalizedWeightedBergmanSpace

section BasicAPI

variable {p α : ℝ}

/-- `FunLike` instance viewing `f : NormalizedWeightedBergmanSpace p α` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (NormalizedWeightedBergmanSpace p α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0)
    (hl : ∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α < ⊤) (z : ℂ) :
    (⟨f, hf, h0, hl⟩ : NormalizedWeightedBergmanSpace p α) z = f z := rfl

/-- Holomorphicity of `f : NormalizedWeightedBergmanSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : NormalizedWeightedBergmanSpace p α) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Continuity of `f : NormalizedWeightedBergmanSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : NormalizedWeightedBergmanSpace p α) :
    ContinuousOn f (ball (0 : ℂ) 1) := f.differentiableOn.continuousOn

/-- Every element of `NormalizedWeightedBergmanSpace p α` vanishes outside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : NormalizedWeightedBergmanSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Finiteness of the `L^p(dA_α)` integral for `f : NormalizedWeightedBergmanSpace p α`. -/
theorem lintegral_lt_top (f : NormalizedWeightedBergmanSpace p α) :
    ∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α < ⊤ := f.lintegral_lt_top'

/-- Measurability of `f : NormalizedWeightedBergmanSpace p α` on `ℂ`. -/
theorem measurable (f : NormalizedWeightedBergmanSpace p α) : Measurable (f : ℂ → ℂ) := by
  classical
  have heq : (f : ℂ → ℂ) = (ball (0 : ℂ) 1).piecewise f 0 := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · simp [hz, f.eq_zero_of_notMem hz]
  rw [heq]
  exact f.continuousOn.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

/-- Two elements of `NormalizedWeightedBergmanSpace p α` coincide iff they agree on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : NormalizedWeightedBergmanSpace p α}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

end BasicAPI

/-- Construct an element of `NormalizedWeightedBergmanSpace p α` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` with finite `L^p(dA_α)` integral. -/
def mkOfDifferentiableOn (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤) :
    NormalizedWeightedBergmanSpace p α where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
  lintegral_lt_top' := by
    have hcongr : (fun z : ℂ ↦ guardedEnormRpow p ((ball (0 : ℂ) 1).indicator f z)) =
        (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ guardedEnormRpow p (f z)) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz]
    rw [hcongr, lintegral_indicator isOpen_ball.measurableSet]
    exact hl

/-- Definitional expansion of `NormalizedWeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤) (z : ℂ) :
    mkOfDifferentiableOn p α f hf hl z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hl z = f z := indicator_of_mem hz f

@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hl : ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hl z = 0 := indicator_of_notMem hz f

section AlgebraicAndNorm

variable {p α : ℝ}

/-- Zero element of `NormalizedWeightedBergmanSpace p α`. -/
instance instZero : Zero (NormalizedWeightedBergmanSpace p α) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, by simp⟩

/-- Pointwise negation on `NormalizedWeightedBergmanSpace p α`. -/
instance instNeg : Neg (NormalizedWeightedBergmanSpace p α) where
  neg f :=
    ⟨-f, f.differentiableOn.neg, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz], by
      simpa [guardedEnormRpow_neg] using f.lintegral_lt_top⟩

private lemma aemeasurable_guardedEnormRpow (f : NormalizedWeightedBergmanSpace p α) :
    AEMeasurable (fun z : ℂ ↦ guardedEnormRpow p (f z)) (normalizedWeightedDiskAreaMeasure α) :=
  (measurable_guardedEnormRpow p f.measurable).aemeasurable

/-- Pointwise addition on `NormalizedWeightedBergmanSpace p α`. -/
instance instAdd : Add (NormalizedWeightedBergmanSpace p α) where
  add f g :=
    ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiableOn.add g.differentiableOn,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz], by
        set K : ℝ≥0∞ := ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1)))
        have hle :
            (∫⁻ z, guardedEnormRpow p (f z + g z) ∂normalizedWeightedDiskAreaMeasure α) ≤
              K * (∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α +
                ∫⁻ z, guardedEnormRpow p (g z) ∂normalizedWeightedDiskAreaMeasure α) := by
          calc (∫⁻ z, guardedEnormRpow p (f z + g z) ∂normalizedWeightedDiskAreaMeasure α)
              ≤ ∫⁻ z, K * (guardedEnormRpow p (f z) + guardedEnormRpow p (g z))
                  ∂normalizedWeightedDiskAreaMeasure α :=
                lintegral_mono fun z ↦ guardedEnormRpow_add_le p (f z) (g z)
            _ = K * ∫⁻ z, (guardedEnormRpow p (f z) + guardedEnormRpow p (g z))
                  ∂normalizedWeightedDiskAreaMeasure α :=
                lintegral_const_mul' K _ ENNReal.ofReal_ne_top
            _ = K * (∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α +
                  ∫⁻ z, guardedEnormRpow p (g z) ∂normalizedWeightedDiskAreaMeasure α) := by
                rw [lintegral_add_left' (aemeasurable_guardedEnormRpow f)]
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨f.lintegral_lt_top, g.lintegral_lt_top⟩))⟩

/-- Complex scalar multiplication on `NormalizedWeightedBergmanSpace p α`. -/
instance instSMulComplex : SMul ℂ (NormalizedWeightedBergmanSpace p α) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz], by
        by_cases hc : c = 0
        · subst hc
          simp
        · have heq : (fun z : ℂ ↦ guardedEnormRpow p ((c • (f : ℂ → ℂ)) z)) =
              fun z : ℂ ↦ ‖c‖ₑ ^ p * guardedEnormRpow p (f z) := by
            ext z; exact guardedEnormRpow_smul p c (f z)
          rw [heq, lintegral_const_mul'' _ (aemeasurable_guardedEnormRpow f)]
          exact ENNReal.mul_lt_top
            (ENNReal.rpow_ne_top_of_ne_zero (eNorm_pos.mpr hc).ne' eNorm_ne_top).lt_top
            f.lintegral_lt_top⟩

/-- Real scalar multiplication on `NormalizedWeightedBergmanSpace p α`. -/
instance instSMulReal : SMul ℝ (NormalizedWeightedBergmanSpace p α) where
  smul r f :=
    ⟨r • (f : ℂ → ℂ),
      by simpa [Complex.real_smul] using f.differentiableOn.const_smul (r : ℂ),
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz], by
        by_cases hr : r = 0
        · subst hr
          simp
        · have heq : (fun z : ℂ ↦ guardedEnormRpow p ((r • (f : ℂ → ℂ)) z)) =
              fun z : ℂ ↦ ‖(r : ℂ)‖ₑ ^ p * guardedEnormRpow p (f z) := by
            ext z
            simp only [Pi.smul_apply, Complex.real_smul]
            exact guardedEnormRpow_smul p (r : ℂ) (f z)
          rw [heq, lintegral_const_mul'' _ (aemeasurable_guardedEnormRpow f)]
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
          exact ENNReal.mul_lt_top
            (ENNReal.rpow_ne_top_of_ne_zero (eNorm_pos.mpr hrc).ne' eNorm_ne_top).lt_top
            f.lintegral_lt_top⟩

@[simp, grind =] theorem zero_apply (z : ℂ) :
    (0 : NormalizedWeightedBergmanSpace p α) z = 0 := rfl

@[simp, grind =] theorem neg_apply (f : NormalizedWeightedBergmanSpace p α) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem add_apply (f g : NormalizedWeightedBergmanSpace p α) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : NormalizedWeightedBergmanSpace p α) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : NormalizedWeightedBergmanSpace p α)
    (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := by change r • f z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `NormalizedWeightedBergmanSpace p α`. -/
instance instAddCommGroup : AddCommGroup (NormalizedWeightedBergmanSpace p α) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub f g :=
    ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiableOn.sub g.differentiableOn,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz], by
        have heq : (fun z : ℂ ↦ guardedEnormRpow p (((f : ℂ → ℂ) - (g : ℂ → ℂ)) z)) =
            fun z : ℂ ↦ guardedEnormRpow p ((f + -g) z) := by
          ext z
          change guardedEnormRpow p (f z - g z) = guardedEnormRpow p (f z + -g z)
          rw [sub_eq_add_neg]
        rw [heq]
        exact (f + -g).lintegral_lt_top⟩
  sub_eq_add_neg f g := DFunLike.ext _ _ fun z ↦ _root_.sub_eq_add_neg (f z) (g z)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp, grind =] theorem sub_apply (f g : NormalizedWeightedBergmanSpace p α) (z : ℂ) :
    (f - g) z = f z - g z := rfl

/-- Complex `Module` structure on `NormalizedWeightedBergmanSpace p α`. -/
instance instModuleComplex : Module ℂ (NormalizedWeightedBergmanSpace p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `NormalizedWeightedBergmanSpace p α`. -/
instance instModuleReal : Module ℝ (NormalizedWeightedBergmanSpace p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → NormalizedWeightedBergmanSpace p α`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (NormalizedWeightedBergmanSpace p α) where
  smul_assoc _ _ _ := by ext z _; simp [mul_assoc]

/-- The canonical $A_\alpha^p(\mathbb{D})$ quasi-norm (norm for `1 ≤ p`) on
`NormalizedWeightedBergmanSpace p α`. -/
noncomputable instance instNorm : Norm (NormalizedWeightedBergmanSpace p α) where
  norm f :=
    if 0 < p then
      (∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α).toReal ^ (1 / p)
    else 0

/-- Definitional formula for the quasi-norm on `NormalizedWeightedBergmanSpace p α` when `0 < p`. -/
theorem norm_def (hp : 0 < p) (f : NormalizedWeightedBergmanSpace p α) :
    ‖f‖ = (∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α).toReal ^ (1 / p) := by
  change (if 0 < p then
    (∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α).toReal ^ (1 / p)
    else 0) = _
  rw [ite_eq_left hp]
  simp_rw [guardedEnormRpow_of_pos hp]

/-- Nonnegativity of the quasi-norm on `NormalizedWeightedBergmanSpace p α`. -/
theorem norm_nonneg (f : NormalizedWeightedBergmanSpace p α) : 0 ≤ ‖f‖ := by
  change 0 ≤ if 0 < p then
    (∫⁻ z, guardedEnormRpow p (f z) ∂normalizedWeightedDiskAreaMeasure α).toReal ^ (1 / p) else 0
  split_ifs
  · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  · exact le_rfl

/-- Exact `p`-th power identity
`‖f‖ ^ p = (∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α).toReal` for `0 < p`. -/
theorem norm_rpow_eq_lintegral (hp : 0 < p) (f : NormalizedWeightedBergmanSpace p α) :
    ‖f‖ ^ p = (∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α).toReal := by
  rw [norm_def hp, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Extended-nonnegative integral identity `∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α =
ENNReal.ofReal (‖f‖ ^ p)` for `0 < p`. -/
theorem lintegral_enorm_rpow_eq_ofReal_norm_rpow (hp : 0 < p)
    (f : NormalizedWeightedBergmanSpace p α) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α = ENNReal.ofReal (‖f‖ ^ p) := by
  rw [norm_rpow_eq_lintegral hp]
  have hlt : ∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α < ⊤ := by
    have h := f.lintegral_lt_top
    simp_rw [guardedEnormRpow_of_pos hp] at h
    exact h
  exact (ENNReal.ofReal_toReal hlt.ne).symm

private lemma norm_rpow_inv_rpow_berg (hp : 0 < p) (f : NormalizedWeightedBergmanSpace p α) :
    (‖f‖ ^ p) ^ (1 / p) = ‖f‖ := by
  rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `NormalizedWeightedBergmanSpace p α` quasi-norm of `0` is `0`. -/
@[simp]
theorem norm_zero : ‖(0 : NormalizedWeightedBergmanSpace p α)‖ = 0 := by
  rcases le_or_gt p 0 with hp | hp
  · change (if 0 < p then _ else 0) = 0
    rw [ite_eq_right (not_lt.mpr hp)]
  · rw [norm_def hp]
    simp [ENNReal.zero_rpow_of_pos hp, Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Absolute homogeneity of `NormalizedWeightedBergmanSpace p α` under complex scalar
multiplication. -/
@[simp]
theorem norm_smul (c : ℂ) (f : NormalizedWeightedBergmanSpace p α) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rcases le_or_gt p 0 with hp | hp
  · have hcf : ‖c • f‖ = 0 := by
      change (if 0 < p then _ else 0) = 0; rw [ite_eq_right (not_lt.mpr hp)]
    have hf : ‖f‖ = 0 := by
      change (if 0 < p then _ else 0) = 0; rw [ite_eq_right (not_lt.mpr hp)]
    rw [hcf, hf, mul_zero]
  · rw [norm_def hp, norm_def hp]
    have heq : (fun z : ℂ ↦ ‖(c • f) z‖ₑ ^ p) = fun z : ℂ ↦ ‖c‖ₑ ^ p * ‖f z‖ₑ ^ p := by
      ext z
      rw [smul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have hmeas : AEMeasurable (fun z : ℂ ↦ ‖f z‖ₑ ^ p) (normalizedWeightedDiskAreaMeasure α) :=
      (f.measurable.eNorm.pow_const p).aemeasurable
    have hc_rpow : (‖c‖ₑ ^ p).toReal = ‖c‖ ^ p := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg c) hp.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (_root_.norm_nonneg c) p)]
    rw [heq, lintegral_const_mul'' _ hmeas, ENNReal.toReal_mul, hc_rpow,
      Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p) ENNReal.toReal_nonneg,
      ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Absolute homogeneity of `NormalizedWeightedBergmanSpace p α` under real scalar
multiplication. -/
@[simp]
theorem norm_real_smul (r : ℝ) (f : NormalizedWeightedBergmanSpace p α) : ‖r • f‖ = ‖r‖ * ‖f‖ := by
  have hr : r • f = (r : ℂ) • f := by ext z _; simp
  rw [hr, norm_smul, Complex.norm_real]

/-- Negation invariance of the `NormalizedWeightedBergmanSpace p α` quasi-norm. -/
@[simp]
theorem norm_neg (f : NormalizedWeightedBergmanSpace p α) : ‖-f‖ = ‖f‖ := by
  have hneg : -f = (-1 : ℂ) • f := by ext z _; simp
  rw [hneg, norm_smul, _root_.norm_neg, norm_one, one_mul]

/-- Symmetry of `‖f - g‖` on `NormalizedWeightedBergmanSpace p α`. -/
theorem norm_sub_rev (f g : NormalizedWeightedBergmanSpace p α) : ‖f - g‖ = ‖g - f‖ := by
  rw [← norm_neg (f - g), neg_sub]

/-- Sharp $p$-subadditivity `‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p` for `0 < p ≤ 1`. -/
theorem norm_add_rpow_le (hp : 0 < p) (hp1 : p ≤ 1)
    (f g : NormalizedWeightedBergmanSpace p α) :
    ‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg (norm_nonneg f) p)
    (Real.rpow_nonneg (norm_nonneg g) p)),
    ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg f) p) (Real.rpow_nonneg (norm_nonneg g) p),
    ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (f + g),
    ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp f,
    ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp g,
    ← lintegral_add_left' (f.measurable.eNorm.pow_const p).aemeasurable]
  refine lintegral_mono fun z ↦ ?_
  have h := guardedEnormRpow_add_le_of_le_one hp hp1 (f z) (g z)
  simpa only [add_apply, guardedEnormRpow_of_pos hp] using h

private lemma real_rpow_add_le_mul_rpow_add_rpow_berg {q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hq

/-- Sharp quasi-triangle inequality `‖f + g‖ ≤ 2 ^ (1 / p - 1) * (‖f‖ + ‖g‖)` for `0 < p ≤ 1`. -/
theorem norm_add_le (hp : 0 < p) (hp1 : p ≤ 1)
    (f g : NormalizedWeightedBergmanSpace p α) :
    ‖f + g‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by
  calc ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow_berg hp _).symm
    _ ≤ (‖f‖ ^ p + ‖g‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (norm_add_rpow_le hp hp1 f g)
          (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / p - 1) * ((‖f‖ ^ p) ^ (1 / p) + (‖g‖ ^ p) ^ (1 / p)) :=
        real_rpow_add_le_mul_rpow_add_rpow_berg (Real.rpow_nonneg (norm_nonneg f) p)
          (Real.rpow_nonneg (norm_nonneg g) p) ((one_le_div hp).mpr hp1)
    _ = (2 : ℝ) ^ (1 / p - 1) * (‖f‖ + ‖g‖) := by
        rw [norm_rpow_inv_rpow_berg hp f, norm_rpow_inv_rpow_berg hp g]

/-- General quasi-triangle inequality valid for all `p : ℝ`. -/
theorem norm_add_le_general (f g : NormalizedWeightedBergmanSpace p α) :
    ‖f + g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f‖ + ‖g‖) := by
  rcases le_or_gt p 0 with hp | hp
  · have hfg : ‖f + g‖ = 0 := by
      change (if 0 < p then _ else 0) = 0; rw [ite_eq_right (not_lt.mpr hp)]
    rw [hfg]
    exact mul_nonneg (le_trans zero_le_two (le_max_left _ _))
      (add_nonneg (norm_nonneg f) (norm_nonneg g))
  · have hsum : 0 ≤ ‖f‖ + ‖g‖ := add_nonneg (norm_nonneg f) (norm_nonneg g)
    rcases le_total p 1 with hp1 | hp1
    · exact (norm_add_le hp hp1 f g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)
    · have hrpow : ‖f + g‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖f‖ + ‖g‖) ^ p := by
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg zero_le_two _
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h2nn (Real.rpow_nonneg hsum p)),
          ENNReal.ofReal_mul h2nn,
          ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (f + g)]
        have hint_le :
            (∫⁻ z, ‖(f + g) z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
                (∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α +
                  ∫⁻ z, ‖g z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) := by
          calc (∫⁻ z, ‖(f + g) z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α)
              ≤ ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖f z‖ₑ ^ p + ‖g z‖ₑ ^ p)
                  ∂normalizedWeightedDiskAreaMeasure α := by
                refine lintegral_mono fun z ↦ ?_
                have h := guardedEnormRpow_add_le_of_one_le hp1 (f z) (g z)
                simpa only [add_apply, guardedEnormRpow_of_pos hp] using h
            _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
                  (∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α +
                    ∫⁻ z, ‖g z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_add_left' (f.measurable.eNorm.pow_const p).aemeasurable]
        rw [lintegral_enorm_rpow_eq_ofReal_norm_rpow hp f,
          lintegral_enorm_rpow_eq_ofReal_norm_rpow hp g,
          ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg f) p)
            (Real.rpow_nonneg (norm_nonneg g) p)] at hint_le
        refine hint_le.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
        exact Real.add_rpow_le_rpow_add (norm_nonneg f) (norm_nonneg g) hp1
      have hbound : ‖f + g‖ ≤ (2 : ℝ) ^ ((p - 1) * (1 / p)) * (‖f‖ + ‖g‖) := by
        calc ‖f + g‖ = (‖f + g‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow_berg hp _).symm
          _ ≤ ((2 : ℝ) ^ (p - 1) * (‖f‖ + ‖g‖) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
          _ = (2 : ℝ) ^ ((p - 1) * (1 / p)) * (‖f‖ + ‖g‖) := by
              rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hsum p),
                ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hsum,
                mul_one_div_cancel hp.ne', Real.rpow_one]
      have h2le : (2 : ℝ) ^ ((p - 1) * (1 / p)) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by rw [mul_one_div, div_le_one hp]; linarith)).trans_eq (Real.rpow_one 2)
      exact hbound.trans (mul_le_mul_of_nonneg_right (h2le.trans (le_max_left _ _)) hsum)

/-- Three-point quasi-triangle inequality on `NormalizedWeightedBergmanSpace p α`. -/
theorem norm_sub_le_general (f g h : NormalizedWeightedBergmanSpace p α) :
    ‖f - h‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f - g‖ + ‖g - h‖) := by
  have hEq : f - h = (f - g) + (g - h) := by abel
  rw [hEq]
  exact norm_add_le_general (f - g) (g - h)

/-- Definiteness of `‖f‖` on `NormalizedWeightedBergmanSpace p α` when `0 < p` and `-1 < α`. -/
theorem norm_eq_zero (hp : 0 < p) (hα : -1 < α)
    {f : NormalizedWeightedBergmanSpace p α} :
    ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ by subst h; exact norm_zero⟩
  have hpow : ‖f‖ ^ p = 0 := by rw [hf, Real.zero_rpow hp.ne']
  have hint0 : ∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α = 0 := by
    rw [lintegral_enorm_rpow_eq_ofReal_norm_rpow hp f, hpow, ENNReal.ofReal_zero]
  rw [normalizedWeightedDiskAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_normalizedWeightedDiskAreaDensity α)
      (f.measurable.eNorm.pow_const p),
    lintegral_eq_zero_iff ((measurable_normalizedWeightedDiskAreaDensity α).mul
      (f.measurable.eNorm.pow_const p))] at hint0
  ext z₀ hz₀
  rw [zero_apply]
  by_contra hfz0
  have hcont_at : ContinuousAt f z₀ :=
    f.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  obtain ⟨δ₂, hδ₂, hne_zero⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_at.eventually_ne hfz0)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hpos_vol : 0 < volume (ball z₀ δ) := Metric.measure_ball_pos volume z₀ hδ
  have hae_compl : volume {z : ℂ | normalizedWeightedDiskAreaDensity α z * ‖f z‖ₑ ^ p ≠ 0} = 0 :=
    ae_iff.mp hint0
  have hsub_zero : ball z₀ δ ⊆
      {z : ℂ | normalizedWeightedDiskAreaDensity α z * ‖f z‖ₑ ^ p ≠ 0} := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 :=
      hball_sub (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))
    have hfz_ne : f z ≠ 0 :=
      hne_zero (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
    have hα1 : 0 < α + 1 := by linarith
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_bh hz_ball
    have hdens_pos : 0 < normalizedWeightedDiskAreaDensity α z := by
      rw [normalizedWeightedDiskAreaDensity_of_mem α hz_ball]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hfz_pos : 0 < ‖f z‖ₑ ^ p := ENNReal.rpow_pos_of_nonneg (eNorm_pos.mpr hfz_ne) hp.le
    exact (ENNReal.mul_pos hdens_pos.ne' hfz_pos.ne').ne'
  exact hpos_vol.ne' (measure_mono_null hsub_zero hae_compl)

end AlgebraicAndNorm

/-! ### Uniform, Topological, and Bornological Structure of $A_\alpha^p(\mathbb{D})$ -/

section UniformAndBornology

variable {p α : ℝ}

private lemma quasiConst_pos_berg (q : ℝ) : 0 < max 2 ((2 : ℝ) ^ (1 / q - 1)) :=
  lt_of_lt_of_le zero_lt_two (le_max_left _ _)

private lemma norm_add_lt_of_lt_half_berg {a : ℝ} {f g : NormalizedWeightedBergmanSpace p α}
    (hf : ‖f‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))))
    (hg : ‖g‖ < a / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))) :
    ‖f + g‖ < a := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 < K := quasiConst_pos_berg p
  calc ‖f + g‖ ≤ K * (‖f‖ + ‖g‖) := norm_add_le_general f g
    _ < K * (a / (2 * K) + a / (2 * K)) := mul_lt_mul_of_pos_left (add_lt_add hf hg) hK
    _ = a := by field_simp [hK.ne']; ring

private lemma uniformityFilter_hasBasis_berg :
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
        Filter.principal
          {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
            ‖x.1 - x.2‖ < ε}).HasBasis
      (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
        ‖x.1 - x.2‖ < ε}) := by
  have h :
      (⨅ ε ∈ Set.Ioi (0 : ℝ),
          Filter.principal
            {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
              ‖x.1 - x.2‖ < ε}).HasBasis
        (fun ε : ℝ ↦ ε ∈ Set.Ioi (0 : ℝ))
        (fun ε ↦ {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
          ‖x.1 - x.2‖ < ε}) :=
    Filter.hasBasis_biInf_principal
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, Set.mem_Ioi.mpr (lt_min hε₁ hε₂),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_left _ _),
        fun _ hx ↦ lt_of_lt_of_le (show ‖_ - _‖ < min ε₁ ε₂ from hx) (min_le_right _ _)⟩)
      ⟨(1 : ℝ), Set.mem_Ioi.mpr zero_lt_one⟩
  simpa only [Set.mem_Ioi] using h

/-- The canonical quasi-norm uniformity on `NormalizedWeightedBergmanSpace p α`. -/
noncomputable instance instUniformSpace : UniformSpace (NormalizedWeightedBergmanSpace p α) :=
  UniformSpace.ofCore <| UniformSpace.Core.mk'
    (⨅ ε ∈ Set.Ioi (0 : ℝ),
      Filter.principal
        {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
          ‖x.1 - x.2‖ < ε})
    (fun _ hs f ↦ by
      rcases (uniformityFilter_hasBasis_berg (p := p) (α := α)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      exact hsub (by simpa [sub_self] using hε))
    (fun _ hs ↦ by
      rcases (uniformityFilter_hasBasis_berg (p := p) (α := α)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      refine (uniformityFilter_hasBasis_berg (p := p) (α := α)).mem_iff.mpr
        ⟨ε, hε, fun x hx ↦ hsub ?_⟩
      change ‖x.2 - x.1‖ < ε
      rwa [norm_sub_rev])
    (fun _ hs ↦ by
      rcases (uniformityFilter_hasBasis_berg (p := p) (α := α)).mem_iff.mp hs with ⟨ε, hε, hsub⟩
      set δ : ℝ := ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
      refine ⟨{x | ‖x.1 - x.2‖ < δ},
        (uniformityFilter_hasBasis_berg (p := p) (α := α)).mem_iff.mpr
          ⟨δ, div_pos hε (mul_pos zero_lt_two (quasiConst_pos_berg p)), subset_rfl⟩, ?_⟩
      rintro ⟨f, h⟩ ⟨g, hfg, hgh⟩
      refine hsub ?_
      change ‖f - h‖ < ε
      have hEq : f - h = (f - g) + (g - h) := by abel
      rw [hEq]
      exact norm_add_lt_of_lt_half_berg hfg hgh)

/-- The uniformity of `NormalizedWeightedBergmanSpace p α` has the open quasi-norm ball entourages
`{(f, g) | ‖f - g‖ < ε}` (`ε > 0`) as a filter basis. -/
theorem uniformity_hasBasis :
    (𝓤 (NormalizedWeightedBergmanSpace p α)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
        ‖x.1 - x.2‖ < ε}) :=
  uniformityFilter_hasBasis_berg

/-- The neighborhood filter at `f : NormalizedWeightedBergmanSpace p α` has the open quasi-norm
balls `{g | ‖f - g‖ < ε}` (`ε > 0`) as a filter basis. -/
theorem nhds_hasBasis (f : NormalizedWeightedBergmanSpace p α) :
    (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {g : NormalizedWeightedBergmanSpace p α | ‖f - g‖ < ε}) := by
  rw [nhds_eq_comap_uniformity]
  exact uniformity_hasBasis.comap (Prod.mk f)

/-- `NormalizedWeightedBergmanSpace p α` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (NormalizedWeightedBergmanSpace p α) where
  uniformContinuous_sub := by
    rw [UniformContinuous, uniformity_prod_eq_prod, Filter.tendsto_map'_iff,
      Filter.HasBasis.tendsto_iff (uniformity_hasBasis.prod_self) uniformity_hasBasis]
    intro ε hε
    refine ⟨ε / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))),
      div_pos hε (mul_pos zero_lt_two (quasiConst_pos_berg p)), ?_⟩
    rintro ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩ ⟨hf, hg⟩
    change ‖(f₁ - g₁) - (f₂ - g₂)‖ < ε
    have hEq : (f₁ - g₁) - (f₂ - g₂) = (f₁ - f₂) + -(g₁ - g₂) := by abel
    rw [hEq]
    exact norm_add_lt_of_lt_half_berg hf (by rw [norm_neg]; exact hg)

/-- Addition on `NormalizedWeightedBergmanSpace p α` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (NormalizedWeightedBergmanSpace p α) :=
  ⟨uniformContinuous_add.continuous⟩

/-- Complex scalar multiplication on `NormalizedWeightedBergmanSpace p α` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (NormalizedWeightedBergmanSpace p α) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, f₀⟩
    rw [ContinuousAt, nhds_prod_eq, Filter.HasBasis.tendsto_iff
      (Metric.nhds_basis_ball.prod (nhds_hasBasis f₀)) (nhds_hasBasis (c₀ • f₀))]
    intro ε hε
    set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    have hK : 0 < K := quasiConst_pos_berg p
    have hf0 : 0 < ‖f₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f₀) zero_lt_one
    have hc0 : 0 < 1 + ‖c₀‖ := add_pos_of_pos_of_nonneg zero_lt_one (_root_.norm_nonneg c₀)
    set δ₁ : ℝ := min 1 (ε / (2 * K * (‖f₀‖ + 1)))
    set δ₂ : ℝ := ε / (2 * K * (1 + ‖c₀‖))
    refine ⟨(δ₁, δ₂), ⟨lt_min zero_lt_one (div_pos hε (mul_pos (mul_pos zero_lt_two hK) hf0)),
      div_pos hε (mul_pos (mul_pos zero_lt_two hK) hc0)⟩, ?_⟩
    rintro ⟨c, f⟩ ⟨hc, hf⟩
    have hc_dist : ‖c - c₀‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have hc_bound : ‖c‖ < 1 + ‖c₀‖ := by
      have htri : ‖c‖ ≤ ‖c - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using _root_.norm_add_le (c - c₀) c₀
      linarith [lt_of_lt_of_le hc_dist (min_le_left _ _)]
    have h1 : ‖(c₀ - c) • f₀‖ < ε / (2 * K) := by
      rw [norm_smul, _root_.norm_sub_rev c₀ c]
      calc ‖c - c₀‖ * ‖f₀‖ ≤ ‖c - c₀‖ * (‖f₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (_root_.norm_nonneg _)
        _ < (ε / (2 * K * (‖f₀‖ + 1))) * (‖f₀‖ + 1) :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le hc_dist (min_le_right _ _)) hf0
        _ = ε / (2 * K) := by field_simp [hK.ne', hf0.ne']
    have h2 : ‖c • (f₀ - f)‖ < ε / (2 * K) := by
      rw [norm_smul]
      calc ‖c‖ * ‖f₀ - f‖ ≤ (1 + ‖c₀‖) * ‖f₀ - f‖ :=
            mul_le_mul_of_nonneg_right hc_bound.le (norm_nonneg _)
        _ < (1 + ‖c₀‖) * δ₂ := mul_lt_mul_of_pos_left hf hc0
        _ = ε / (2 * K) := by dsimp [δ₂]; field_simp [hK.ne', hc0.ne']
    change ‖c₀ • f₀ - c • f‖ < ε
    have hsplit : c₀ • f₀ - c • f = (c₀ - c) • f₀ + c • (f₀ - f) := by
      ext z _
      change c₀ * f₀ z - c * f z = (c₀ - c) * f₀ z + c * (f₀ z - f z)
      ring
    rw [hsplit]
    exact norm_add_lt_of_lt_half_berg h1 h2

/-- Real scalar multiplication on `NormalizedWeightedBergmanSpace p α` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (NormalizedWeightedBergmanSpace p α) where
  continuous_smul := by
    have hcomp :
        (fun x : ℝ × NormalizedWeightedBergmanSpace p α ↦ x.1 • x.2) =
          (fun y : ℂ × NormalizedWeightedBergmanSpace p α ↦ y.1 • y.2) ∘
            (fun x : ℝ × NormalizedWeightedBergmanSpace p α ↦ ((x.1 : ℂ), x.2)) := by
      ext ⟨r, f⟩ z; rfl
    rw [hcomp]
    exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      continuous_snd)

private lemma norm_sub_le_of_chain_berg {C₁ C₂ : ℝ}
    {f f₁ f₂ g : NormalizedWeightedBergmanSpace p α}
    (h1 : ‖f - f₁‖ ≤ C₁) (h2 : ‖f₂ - g‖ ≤ C₂) :
    ‖f - g‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) *
      (C₁ + max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f₁ - f₂‖ + C₂)) := by
  set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hK : 0 ≤ K := (quasiConst_pos_berg p).le
  calc ‖f - g‖ ≤ K * (‖f - f₁‖ + ‖f₁ - g‖) := norm_sub_le_general f f₁ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + ‖f₂ - g‖)) := by gcongr; exact norm_sub_le_general f₁ f₂ g
    _ ≤ K * (C₁ + K * (‖f₁ - f₂‖ + C₂)) := by gcongr

/-- The canonical quasi-norm bornology on `NormalizedWeightedBergmanSpace p α`. -/
noncomputable instance instBornology : Bornology (NormalizedWeightedBergmanSpace p α) :=
  Bornology.ofBounded
    {s : Set (NormalizedWeightedBergmanSpace p α) | ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C}
    ⟨0, by simp⟩
    (fun _ ⟨C, hC⟩ _ hsub ↦ ⟨C, fun f hf g hg ↦ hC f (hsub hf) g (hsub hg)⟩)
    (fun s₁ ⟨C₁, hC₁⟩ s₂ ⟨C₂, hC₂⟩ ↦ by
      rcases s₁.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
      · exact ⟨C₂, by simpa using hC₂⟩
      rcases s₂.eq_empty_or_nonempty with rfl | ⟨f₂, hf₂⟩
      · exact ⟨C₁, by simpa using hC₁⟩
      set K : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
      refine ⟨max (max C₁ C₂) (K * (C₁ + K * (‖f₁ - f₂‖ + C₂))), fun f hf g hg ↦ ?_⟩
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact (hC₁ f hf g hg).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (norm_sub_le_of_chain_berg (hC₁ f hf f₁ hf₁) (hC₂ f₂ hf₂ g hg)).trans
          (le_max_right _ _)
      · rw [norm_sub_rev]
        exact (norm_sub_le_of_chain_berg (hC₁ g hg f₁ hf₁) (hC₂ f₂ hf₂ f hf)).trans
          (le_max_right _ _)
      · exact (hC₂ f hf g hg).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun _ ↦ ⟨0, fun g hg h hh ↦ by
      rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh, sub_self, norm_zero]⟩)

/-- Characterization of bornologically bounded subsets of `NormalizedWeightedBergmanSpace p α`. -/
theorem isBounded_iff {s : Set (NormalizedWeightedBergmanSpace p α)} :
    Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ f ∈ s, ∀ g ∈ s, ‖f - g‖ ≤ C := by
  simp [Bornology.isBounded_def]

/-- Bounded subsets of `NormalizedWeightedBergmanSpace p α` have uniformly bounded quasi-norms. -/
theorem exists_norm_le_of_isBounded {s : Set (NormalizedWeightedBergmanSpace p α)}
    (hs : Bornology.IsBounded s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ s, ‖f‖ ≤ M := by
  rcases isBounded_iff.mp hs with ⟨C, hC⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · refine ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)) * (max C 0 + ‖f₀‖),
        mul_nonneg (quasiConst_pos_berg p).le (add_nonneg (le_max_right _ _) (norm_nonneg f₀)),
        fun f hf ↦ ?_⟩
    have htri : ‖f‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖f - f₀‖ + ‖f₀‖) := by
      simpa using norm_sub_le_general f f₀ 0
    refine htri.trans ?_
    gcongr
    exact (hC f hf f₀ hf₀).trans (le_max_left _ _)

end UniformAndBornology

/-! ### Point Evaluation, Derivative Estimates, and Completeness of $A_\alpha^p(\mathbb{D})$ -/

section PointwiseAndCompleteness

/-- Pointwise interior evaluation bound in `NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`):
`‖f z‖ ≤ (16 * 4 ^ |α| / (α + 1)) ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p))`. -/
theorem norm_eval_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤
      (16 * (4 : ℝ) ^ |α| / (α + 1)) ^ (1 / p) * ‖f‖ *
        (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_bh hz
  set R : ℝ := (1 - ‖z‖) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hball_sub : ball z R ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using _root_.norm_add_le (w - z) z
    have hwR : ‖w - z‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    dsimp only [R] at hwR
    linarith
  have hmean_s : ∀ s : ℝ, 0 < s → s < R →
      ‖f z‖ ^ p ≤
        ∫ ψ : AddCircle (1 : ℝ),
          ‖f (z + (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure := by
    intro s hs0 hsR
    let F : ℂ → ℂ := fun u ↦ f (z + (s : ℂ) * u)
    have hF : DifferentiableOn ℂ F (ball (0 : ℂ) 2) := by
      refine f.differentiableOn.comp
        ((differentiable_const z).add ((differentiable_const (s : ℂ)).mul
          differentiable_id)).differentiableOn fun u hu ↦ ?_
      rw [mem_ball_zero_iff] at hu ⊢
      have htri : ‖z + (s : ℂ) * u‖ ≤ ‖z‖ + ‖(s : ℂ) * u‖ := _root_.norm_add_le _ _
      have hsu : ‖(s : ℂ) * u‖ < 2 * R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        calc s * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right hsR.le (_root_.norm_nonneg u)
          _ < R * 2 := mul_lt_mul_of_pos_left hu hR
          _ = 2 * R := mul_comm R 2
      dsimp only [R] at hsu
      linarith
    have hsub := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
      one_lt_two hF hp le_rfl zero_lt_one (0 : AddCircle (1 : ℝ))
    have hF0 : F ((0 : ℝ) * PolydiscHardyCore.circleChar 0) = f z := by
      simp [F]
    have hP0 : ∀ ψ : AddCircle (1 : ℝ),
        PolydiscHardyCore.poissonKernel 0 (0 - ψ) = 1 := fun ψ ↦ by
      simp [PolydiscHardyCore.poissonKernel_def]
    simp_rw [hF0, hP0, one_mul] at hsub
    exact hsub
  have henorm_s : ∀ s : ℝ, 0 < s → s < R →
      ENNReal.ofReal (2 * Real.pi) * ‖f z‖ₑ ^ p ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖f (z + Complex.polarCoord.symm (s, θ))‖ₑ ^ p := by
    intro s hs0 hsR
    have hle := ENNReal.ofReal_le_ofReal (hmean_s s hs0 hsR)
    have hc : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖f (z + (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p) := by
      refine ((f.continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul PolydiscHardyCore.continuous_circleChar))
        fun ψ ↦ hball_sub ?_).norm).rpow_const fun _ ↦ Or.inr hp.le
      change z + (s : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball z R
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, PolydiscHardyCore.norm_circleChar, mul_one]
      exact hsR
    have hint : Integrable _ PolydiscHardyCore.unitCircleMeasure :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)] at hle
    have hcongr :
        (∫⁻ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (‖f (z + (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ p)
            ∂PolydiscHardyCore.unitCircleMeasure) =
        ∫⁻ ψ : AddCircle (1 : ℝ),
          ‖f (z + (s : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure := by
      congr 1; ext ψ
      rw [← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
    rw [hcongr] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ENNReal.ofReal (2 * Real.pi))
    rw [← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg (f z)) hp.le, ofReal_norm] at hmul
    refine hmul.trans_eq ?_
    rw [← setLIntegral_Ioo_neg_pi_pi_eq_unitCircle]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [polarCoord_symm_eq_mul_circleChar]
  have hball_area :
      ENNReal.ofReal (Real.pi * R ^ 2) * ‖f z‖ₑ ^ p ≤
        ∫⁻ w in ball z R, ‖f w‖ₑ ^ p := by
    have htrans : (∫⁻ w in ball z R, ‖f w‖ₑ ^ p) =
        ∫⁻ u in ball (0 : ℂ) R, ‖f (z + u)‖ₑ ^ p := by
      have hind_eq : ∀ u : ℂ,
          (ball z R).indicator (fun w : ℂ ↦ ‖f w‖ₑ ^ p) (z + u) =
            (ball (0 : ℂ) R).indicator (fun v : ℂ ↦ ‖f (z + v)‖ₑ ^ p) u := fun u ↦ by
        by_cases hu : u ∈ ball (0 : ℂ) R
        · have hzu : z + u ∈ ball z R := by simpa [mem_ball, dist_eq_norm] using hu
          rw [indicator_of_mem hu, indicator_of_mem hzu]
        · have hzu : z + u ∉ ball z R := by simpa [mem_ball, dist_eq_norm] using hu
          rw [indicator_of_notMem hu, indicator_of_notMem hzu]
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      have hmeas_ind : Measurable ((ball z R).indicator (fun w : ℂ ↦ ‖f w‖ₑ ^ p)) :=
        (f.measurable.eNorm.pow_const p).indicator measurableSet_ball
      have hcomp := (measurePreserving_add_left (volume : Measure ℂ) z).lintegral_comp hmeas_ind
      rw [← hcomp]
      exact lintegral_congr hind_eq
    rw [htrans, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
    change ENNReal.ofReal (Real.pi * R ^ 2) * ‖f z‖ₑ ^ p ≤
      ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal q.1 •
          (ball (0 : ℂ) R).indicator (fun v : ℂ ↦ ‖f (z + v)‖ₑ ^ p)
            (Complex.polarCoord.symm q)
    have hsplit_u :
        (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal q.1 •
            (ball (0 : ℂ) R).indicator (fun v : ℂ ↦ ‖f (z + v)‖ₑ ^ p)
              (Complex.polarCoord.symm q)) =
        ∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal q.1 * ‖f (z + Complex.polarCoord.symm q)‖ₑ ^ p := by
      rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine lintegral_congr fun ⟨s, θ⟩ ↦ ?_
      by_cases hst : (s, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [indicator_of_mem hst]
        rcases hst with ⟨hs0 : 0 < s, hθ⟩
        have hnorm : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
          rw [norm_polarCoord_symm, abs_of_pos hs0]
        rcases lt_or_ge s R with hsR | hsR
        · have hmem1 : (s, θ) ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hs0, hsR⟩, hθ⟩
          have hmem2 : Complex.polarCoord.symm (s, θ) ∈ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm]; exact hsR
          rw [indicator_of_mem hmem1, indicator_of_mem hmem2, smul_eq_mul]
        · have hnot1 : (s, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi :=
            fun h ↦ not_le_of_gt h.1.2 hsR
          have hnot2 : Complex.polarCoord.symm (s, θ) ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm]; exact not_lt_of_ge hsR
          rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2, smul_zero]
      · have hnot1 : (s, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi :=
          fun h ↦ hst ⟨h.1.1, h.2⟩
        rw [indicator_of_notMem hst, indicator_of_notMem hnot1]
    rw [hsplit_u]
    have hcont_pc : Continuous (fun q : ℝ × ℝ ↦ Complex.polarCoord.symm q) := by
      simp_rw [Complex.polarCoord_symm_apply]
      exact Complex.continuous_ofReal.comp continuous_fst |>.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
            continuous_const))
    have hmeas_q : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal q.1 * ‖f (z + Complex.polarCoord.symm q)‖ₑ ^ p) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
        ((f.measurable.comp (measurable_const.add hcont_pc.measurable)).eNorm.pow_const p)
    change _ ≤ ∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal q.1 * ‖f (z + Complex.polarCoord.symm q)‖ₑ ^ p ∂(volume.prod volume)
    rw [MeasureTheory.setLIntegral_prod _ hmeas_q.aemeasurable]
    have hradial_int :
        ENNReal.ofReal (Real.pi * R ^ 2) * ‖f z‖ₑ ^ p =
          ∫⁻ s in Ioo (0 : ℝ) R,
            ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi) * ‖f z‖ₑ ^ p) := by
      have hcongr_s :
          (fun s : ℝ ↦ ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi) * ‖f z‖ₑ ^ p)) =
            fun s : ℝ ↦ ENNReal.ofReal (2 * Real.pi * s) * ‖f z‖ₑ ^ p := by
        ext s
        by_cases hs0 : 0 ≤ s
        · rw [← mul_assoc, ← ENNReal.ofReal_mul hs0, mul_comm s (2 * Real.pi)]
        · have hs_lt : s < 0 := lt_of_not_ge hs0
          have h2pi_s : 2 * Real.pi * s ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hs_lt.le
          rw [ENNReal.ofReal_of_nonpos hs_lt.le, ENNReal.ofReal_of_nonpos h2pi_s, zero_mul,
            zero_mul]
      have hmul_c :
          (∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi * s) * ‖f z‖ₑ ^ p) =
            (∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi * s)) * ‖f z‖ₑ ^ p :=
        lintegral_mul_const _ (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id))
      rw [hcongr_s, hmul_c]
      congr 1
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ 2 * Real.pi * s) volume 0 R :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 R
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.pi * s ^ 2)
        (fun s _ ↦ by
          have h := (hasDerivAt_pow 2 s).const_mul Real.pi
          convert h using 1; ring)
        hint_s
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
        at hftc
      have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          mul_nonneg (by positivity) hs.1.le)
      rw [← intervalIntegral.integral_of_le hR.le, hftc] at hofReal
      rw [hofReal, setLIntegral_congr Ioo_ae_eq_Ioc]
    rw [hradial_int]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    dsimp only
    have hmeas_θ : Measurable (fun θ : ℝ ↦ ‖f (z + Complex.polarCoord.symm (s, θ))‖ₑ ^ p) :=
      (f.measurable.comp (measurable_const.add
        (hcont_pc.comp (continuous_const.prodMk continuous_id)).measurable)).eNorm.pow_const p
    rw [lintegral_const_mul _ hmeas_θ]
    exact mul_le_mul_of_nonneg_left (henorm_s s hs.1 hs.2) zero_le
  set M₀ : ℝ := |α|
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg α
  have hdens_ge : ∀ w ∈ ball z R,
      ENNReal.ofReal (((α + 1) / Real.pi) * (4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α) ≤
        normalizedWeightedDiskAreaDensity α w := by
    intro w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hball_sub hw
    rw [normalizedWeightedDiskAreaDensity_of_mem α hw_ball]
    refine ENNReal.ofReal_le_ofReal ?_
    have hwR : ‖w - z‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    have hwnorm_upper : ‖w‖ ≤ (1 + ‖z‖) / 2 := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := _root_.norm_add_le _ _
        _ ≤ R + ‖z‖ := add_le_add hwR.le le_rfl
        _ = (1 + ‖z‖) / 2 := by dsimp only [R]; ring
    have hwnorm_lower : ‖z‖ - R ≤ ‖w‖ := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa [sub_add_cancel] using _root_.norm_add_le (z - w) w
      rw [_root_.norm_sub_rev] at htri
      linarith
    have h1w_ge : (1 - ‖z‖ ^ 2) / 4 ≤ 1 - ‖w‖ ^ 2 := by
      have h1 : (1 - ‖z‖) / 2 ≤ 1 - ‖w‖ := by linarith
      have h2 : (1 + ‖z‖) / 2 ≤ 1 + ‖w‖ := by linarith [_root_.norm_nonneg w]
      calc (1 - ‖z‖ ^ 2) / 4 = ((1 - ‖z‖) / 2) * ((1 + ‖z‖) / 2) := by ring
        _ ≤ (1 - ‖w‖) * (1 + ‖w‖) :=
            mul_le_mul h1 h2 (by linarith [_root_.norm_nonneg z]) (by linarith)
        _ = 1 - ‖w‖ ^ 2 := by ring
    have h1w_le : 1 - ‖w‖ ^ 2 ≤ 4 * (1 - ‖z‖ ^ 2) := by
      have h1 : 1 - ‖w‖ ≤ 2 * (1 - ‖z‖) := by
        dsimp only [R] at hwnorm_lower
        linarith
      have h2 : 1 + ‖w‖ ≤ 2 * (1 + ‖z‖) := by
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
        linarith [_root_.norm_nonneg z]
      calc 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
        _ ≤ (2 * (1 - ‖z‖)) * (2 * (1 + ‖z‖)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 4 * (1 - ‖z‖ ^ 2) := by ring
    have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_bh hw_ball
    have hrpow_w : (4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α ≤ (1 - ‖w‖ ^ 2) ^ α := by
      rcases le_or_gt 0 α with hα0 | hα0
      · have hM₀_eq : M₀ = α := abs_of_nonneg hα0
        rw [hM₀_eq]
        have hdiv : ((1 - ‖z‖ ^ 2) / 4) ^ α = (4 : ℝ) ^ (-α) * (1 - ‖z‖ ^ 2) ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow h1z2.le (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
        rw [← hdiv]
        exact Real.rpow_le_rpow (by positivity) h1w_ge hα0
      · have hM₀_eq : M₀ = -α := abs_of_neg hα0
        rw [hM₀_eq, neg_neg]
        have hmul_eq : (4 * (1 - ‖z‖ ^ 2)) ^ α = (4 : ℝ) ^ α * (1 - ‖z‖ ^ 2) ^ α :=
          Real.mul_rpow (by positivity) h1z2.le
        rw [← hmul_eq]
        exact Real.rpow_le_rpow_of_nonpos h1w_pos h1w_le hα0.le
    calc ((α + 1) / Real.pi) * (4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α
        = ((α + 1) / Real.pi) * ((4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α) := by ring
      _ ≤ ((α + 1) / Real.pi) * (1 - ‖w‖ ^ 2) ^ α :=
          mul_le_mul_of_nonneg_left hrpow_w (by positivity)
  set c_dens : ℝ := ((α + 1) / Real.pi) * (4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α
  have hc_dens_nn : 0 ≤ c_dens := by dsimp only [c_dens]; positivity
  have harea_berg :
      ENNReal.ofReal c_dens * (∫⁻ w in ball z R, ‖f w‖ₑ ^ p) ≤ ENNReal.ofReal (‖f‖ ^ p) := by
    rw [← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp f, normalizedWeightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_normalizedWeightedDiskAreaDensity α)
        (f.measurable.eNorm.pow_const p)]
    have hsub1 : ENNReal.ofReal c_dens * (∫⁻ w in ball z R, ‖f w‖ₑ ^ p) ≤
        ∫⁻ w in ball z R, normalizedWeightedDiskAreaDensity α w * ‖f w‖ₑ ^ p := by
      rw [← lintegral_const_mul _ (f.measurable.eNorm.pow_const p)]
      exact setLIntegral_mono' measurableSet_ball fun w hw ↦
        mul_le_mul_of_nonneg_right (hdens_ge w hw) zero_le
    have hsub2 : (∫⁻ w in ball z R, normalizedWeightedDiskAreaDensity α w * ‖f w‖ₑ ^ p) ≤
        ∫⁻ w in univ, normalizedWeightedDiskAreaDensity α w * ‖f w‖ₑ ^ p :=
      lintegral_mono_set (subset_univ _)
    exact (hsub1.trans hsub2).trans_eq (setLIntegral_univ _)
  have h1z_le_R : (1 - ‖z‖ ^ 2) ^ 2 ≤ 16 * R ^ 2 := by
    have h1z_prod : 1 - ‖z‖ ^ 2 ≤ 4 * R := by
      have h1_plus : 1 + ‖z‖ ≤ 2 := by linarith
      calc 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
        _ ≤ (1 - ‖z‖) * 2 := mul_le_mul_of_nonneg_left h1_plus (by linarith)
        _ = 4 * R := by dsimp only [R]; ring
    nlinarith
  set K_const : ℝ := 16 * (4 : ℝ) ^ M₀ / (α + 1)
  have hK_pos : 0 < K_const := by dsimp only [K_const]; positivity
  have hmul_ge : (1 - ‖z‖ ^ 2) ^ (α + 2) ≤ K_const * (Real.pi * R ^ 2 * c_dens) := by
    have h4pow : (4 : ℝ) ^ M₀ * (4 : ℝ) ^ (-M₀) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hα0 : α + 1 ≠ 0 := hα1.ne'
    have hsimp_prod : K_const * (Real.pi * R ^ 2 * c_dens) =
        (16 * R ^ 2) * (1 - ‖z‖ ^ 2) ^ α := by
      dsimp only [K_const, c_dens]
      calc (16 * (4 : ℝ) ^ M₀ / (α + 1)) *
            (Real.pi * R ^ 2 * (((α + 1) / Real.pi) * (4 : ℝ) ^ (-M₀) * (1 - ‖z‖ ^ 2) ^ α))
          = (16 * R ^ 2) * ((4 : ℝ) ^ M₀ * (4 : ℝ) ^ (-M₀)) * (1 - ‖z‖ ^ 2) ^ α := by
            field_simp [hpi0, hα0]
        _ = (16 * R ^ 2) * (1 - ‖z‖ ^ 2) ^ α := by rw [h4pow, mul_one]
    rw [hsimp_prod, Real.rpow_add h1z2, Real.rpow_two, mul_comm ((1 - ‖z‖ ^ 2) ^ α)]
    exact mul_le_mul_of_nonneg_right h1z_le_R (Real.rpow_nonneg h1z2.le _)
  have hrpow_bound :
      ‖f z‖ ^ p ≤ K_const * ‖f‖ ^ p * (1 - ‖z‖ ^ 2) ^ (-(α + 2)) := by
    have hcomb : ENNReal.ofReal (Real.pi * R ^ 2 * c_dens) * ‖f z‖ₑ ^ p ≤
        ENNReal.ofReal (‖f‖ ^ p) := by
      rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (Real.pi * R ^ 2)),
        mul_assoc]
      calc ENNReal.ofReal c_dens * (ENNReal.ofReal (Real.pi * R ^ 2) * ‖f z‖ₑ ^ p)
          ≤ ENNReal.ofReal c_dens * (∫⁻ w in ball z R, ‖f w‖ₑ ^ p) :=
            mul_le_mul_of_nonneg_left hball_area zero_le
        _ ≤ ENNReal.ofReal (‖f‖ ^ p) := harea_berg
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg (f z)) hp.le,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg f) p)] at hcomb
    have hmul_le : (1 - ‖z‖ ^ 2) ^ (α + 2) * ‖f z‖ ^ p ≤ K_const * ‖f‖ ^ p := by
      calc (1 - ‖z‖ ^ 2) ^ (α + 2) * ‖f z‖ ^ p
          ≤ (K_const * (Real.pi * R ^ 2 * c_dens)) * ‖f z‖ ^ p :=
            mul_le_mul_of_nonneg_right hmul_ge (Real.rpow_nonneg (_root_.norm_nonneg _) p)
        _ = K_const * ((Real.pi * R ^ 2 * c_dens) * ‖f z‖ ^ p) := by ring
        _ ≤ K_const * ‖f‖ ^ p := mul_le_mul_of_nonneg_left hcomb hK_pos.le
    have h1z_a2 : 0 < (1 - ‖z‖ ^ 2) ^ (α + 2) := Real.rpow_pos_of_pos h1z2 _
    rw [← le_div_iff₀' h1z_a2, div_eq_mul_inv, ← Real.rpow_neg h1z2.le] at hmul_le
    exact hmul_le
  calc ‖f z‖ = (‖f z‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (K_const * ‖f‖ ^ p * (1 - ‖z‖ ^ 2) ^ (-(α + 2))) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) p) hrpow_bound (by positivity)
    _ = (K_const * ‖f‖ ^ p) ^ (1 / p) * ((1 - ‖z‖ ^ 2) ^ (-(α + 2))) ^ (1 / p) :=
        Real.mul_rpow (mul_nonneg hK_pos.le (Real.rpow_nonneg (norm_nonneg f) p))
          (Real.rpow_nonneg h1z2.le (-(α + 2)))
    _ = (K_const ^ (1 / p) * (‖f‖ ^ p) ^ (1 / p)) *
          (1 - ‖z‖ ^ 2) ^ (-(α + 2) * (1 / p)) := by
        rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg (norm_nonneg f) p),
          ← Real.rpow_mul h1z2.le]
    _ = K_const ^ (1 / p) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) := by
        rw [norm_rpow_inv_rpow_berg hp f]
        congr 2
        ring

/-- Uniform interior evaluation bound on any compact subset `K ⊆ Metric.ball (0 : ℂ) 1` for
`NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`). -/
theorem exists_norm_eval_le_on_compact {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : NormalizedWeightedBergmanSpace p α, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · have hα1 : 0 < α + 1 := by linarith
    have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p))) K :=
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (one_sub_norm_sq_pos_bh (hKsub hz)).ne'
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hcont
    set C₀ : ℝ := (16 * (4 : ℝ) ^ |α| / (α + 1)) ^ (1 / p)
    have hC₀_nn : 0 ≤ C₀ :=
      Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_four _))
        hα1.le) _
    refine ⟨C₀ * (1 - ‖z₀‖ ^ 2) ^ (-((α + 2) / p)),
        mul_nonneg hC₀_nn (Real.rpow_nonneg (one_sub_norm_sq_pos_bh (hKsub hz₀)).le _),
        fun f z hz ↦ ?_⟩
    have h1 := norm_eval_le hp hα f (hKsub hz)
    have h2 : (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) ≤ (1 - ‖z₀‖ ^ 2) ^ (-((α + 2) / p)) :=
      hmax hz
    calc ‖f z‖ ≤ C₀ * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((α + 2) / p)) := h1
      _ ≤ C₀ * ‖f‖ * (1 - ‖z₀‖ ^ 2) ^ (-((α + 2) / p)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₀_nn (norm_nonneg f))
      _ = (C₀ * (1 - ‖z₀‖ ^ 2) ^ (-((α + 2) / p))) * ‖f‖ := by ring
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- Derivative point-evaluation bound in `NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`):
`‖iteratedDeriv k f z‖ ≤ k! * 4 ^ (k + (α + 2) / p) * (16 * 4 ^ |α| / (α + 1)) ^ (1 / p) *
  ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(k + (α + 2) / p))`. -/
theorem norm_iteratedDeriv_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace p α) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + (α + 2) / p) *
        (16 * (4 : ℝ) ^ |α| / (α + 1)) ^ (1 / p) * ‖f‖ *
        (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + (α + 2) / p)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hγ : 0 ≤ (α + 2) / p := by positivity
  set C₀ : ℝ := (16 * (4 : ℝ) ^ |α| / (α + 1)) ^ (1 / p)
  have hC₀_nn : 0 ≤ C₀ :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_four _))
      hα1.le) _
  have hM : 0 ≤ C₀ * ‖f‖ := mul_nonneg hC₀_nn (norm_nonneg f)
  have h := norm_iteratedDeriv_le_of_rpow_bound f.differentiableOn hM hγ
    (fun w hw ↦ norm_eval_le hp hα f hw) k hz
  refine h.trans_eq ?_
  ring

/-- `NormalizedWeightedBergmanSpace p α` is Hausdorff (`T2Space`) when `0 < p` and `-1 < α`. -/
instance instT2Space {p α : ℝ} [Fact (0 < p)] [Fact (-1 < α)] :
    T2Space (NormalizedWeightedBergmanSpace p α) := by
  have hp : 0 < p := Fact.out
  have hα : -1 < α := Fact.out
  rw [t2Space_iff_disjoint_nhds]
  intro f g hfg
  have hpos : 0 < ‖f - g‖ :=
    lt_of_le_of_ne (norm_nonneg _)
      (Ne.symm (mt (norm_eq_zero hp hα).mp (sub_ne_zero.mpr hfg)))
  set δ : ℝ := ‖f - g‖ / (2 * max 2 ((2 : ℝ) ^ (1 / p - 1)))
  have hδ : 0 < δ := div_pos hpos (mul_pos zero_lt_two (quasiConst_pos_berg p))
  refine Filter.disjoint_iff.mpr ⟨{h | ‖f - h‖ < δ}, (nhds_hasBasis f).mem_of_mem hδ,
    {h | ‖g - h‖ < δ}, (nhds_hasBasis g).mem_of_mem hδ, Set.disjoint_left.mpr fun h hfh hgh ↦ ?_⟩
  have hEq : f - g = (f - h) + (h - g) := by abel
  have hlt : ‖(f - h) + (h - g)‖ < ‖f - g‖ :=
    norm_add_lt_of_lt_half_berg hfh (by rw [norm_sub_rev]; exact hgh)
  rw [← hEq] at hlt
  exact lt_irrefl _ hlt

private lemma isCountablyGenerated_uniformity_berg {p α : ℝ} :
    (𝓤 (NormalizedWeightedBergmanSpace p α)).IsCountablyGenerated := by
  have hcount : (𝓤 (NormalizedWeightedBergmanSpace p α)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ {x : NormalizedWeightedBergmanSpace p α × NormalizedWeightedBergmanSpace p α |
        ‖x.1 - x.2‖ < ((n : ℝ) + 1)⁻¹}) :=
    uniformity_hasBasis.to_hasBasis
      (fun ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        refine ⟨n, trivial, fun x hx ↦ ?_⟩
        change ‖x.1 - x.2‖ < ε
        exact lt_trans hx (by simpa [one_div] using hn))
      (fun n _ ↦ ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), subset_rfl⟩)
  exact hcount.isCountablyGenerated

/-- Completeness (`CompleteSpace`) of `NormalizedWeightedBergmanSpace p α` for `0 < p` and
`-1 < α`. -/
instance instCompleteSpace {p α : ℝ} [Fact (0 < p)] [Fact (-1 < α)] :
    CompleteSpace (NormalizedWeightedBergmanSpace p α) := by
  have : (𝓤 (NormalizedWeightedBergmanSpace p α)).IsCountablyGenerated :=
    isCountablyGenerated_uniformity_berg
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hp : 0 < p := Fact.out
  have hα : -1 < α := Fact.out
  have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε := by
    intro ε hε
    rw [_root_.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu {x | ‖x.1 - x.2‖ < ε} (uniformity_hasBasis.mem_of_mem hε)
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ u n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact hp hα (K := K) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (u m - u n) z hz
    rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (u m z) (u n z) ≤ C * ‖u m - u n‖ := hbound
      _ ≤ (C + 1) * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator (fun z ↦ limUnder atTop (fun n ↦ u n z))
  have hpoint_ball : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := by
    intro z hz
    dsimp only [g]
    rw [indicator_of_mem hz]
    exact ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hpoint_all : ∀ z : ℂ, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact hpoint_ball z hz
    · dsimp only [g]
      rw [indicator_of_notMem hz]
      have h0 : (fun n : ℕ ↦ u n z) = fun _ ↦ 0 := funext fun n ↦ (u n).eq_zero_of_notMem hz
      rw [h0]
      exact tendsto_const_nhds
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint_ball z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (u n).differentiableOn) isOpen_ball
  obtain ⟨N₀, hN₀⟩ := hu_cauchy 1 zero_lt_one
  set K_q : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  set B₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    (fun k ↦ ‖u k‖)
  set M : ℝ := max (K_q * (1 + ‖u N₀‖)) B₀
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (quasiConst_pos_berg p).le (add_nonneg zero_le_one (norm_nonneg (u N₀)))).trans
      (le_max_left _ _)
  have hu_le_M : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ by
    rcases le_total n N₀ with hn | hn
    · exact (Finset.le_sup' (f := fun k ↦ ‖u k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have htri : ‖u n‖ ≤ K_q * (‖u n - u N₀‖ + ‖u N₀‖) := by
        simpa only [sub_zero] using norm_sub_le_general (u n) (u N₀) 0
      have hlt : ‖u n - u N₀‖ < 1 := hN₀ n hn N₀ le_rfl
      have hle1 : K_q * (‖u n - u N₀‖ + ‖u N₀‖) ≤ K_q * (1 + ‖u N₀‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (quasiConst_pos_berg p).le
      exact (htri.trans hle1).trans (le_max_left _ _)
  have hg_meas_rpow : AEMeasurable (fun z : ℂ ↦ ‖g z‖ₑ ^ p)
      (normalizedWeightedDiskAreaMeasure α) := by
    have hg_meas : Measurable g :=
      measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hpoint_all)
    exact (hg_meas.eNorm.pow_const p).aemeasurable
  have hg_fatou :
      (∫⁻ z, ‖g z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤ ENNReal.ofReal (M ^ p) := by
    have hliminf :
        (fun z : ℂ ↦ ‖g z‖ₑ ^ p) =
          fun z : ℂ ↦ Filter.liminf (fun n : ℕ ↦ ‖u n z‖ₑ ^ p) atTop := by
      ext z
      have h1 : Tendsto (fun n : ℕ ↦ ‖u n z‖ₑ) atTop (𝓝 ‖g z‖ₑ) :=
        (continuous_eNorm.tendsto (g z)).comp (hpoint_all z)
      have ht : Tendsto (fun n : ℕ ↦ ‖u n z‖ₑ ^ p) atTop (𝓝 (‖g z‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto ‖g z‖ₑ).comp h1
      exact ht.liminf_eq.symm
    rw [hliminf]
    refine (MeasureTheory.lintegral_liminf_le' fun n ↦
      ((u n).measurable.eNorm.pow_const p).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
    rw [lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (u n)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hu_le_M n) hp.le)
  let G : NormalizedWeightedBergmanSpace p α :=
    mkOfDifferentiableOn p α g hg_diff (by
      have hsub : (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (g z)
          ∂normalizedWeightedDiskAreaMeasure α) ≤
          ∫⁻ z, ‖g z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α := by
        simp_rw [guardedEnormRpow_of_pos hp]
        exact (lintegral_mono_set (subset_univ (ball (0 : ℂ) 1))).trans_eq (setLIntegral_univ _)
      exact (hsub.trans hg_fatou).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨G, (nhds_hasBasis G).tendsto_right_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu_cauchy (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  change ‖G - u n‖ < ε
  have hlim_sub :
      (fun z : ℂ ↦ ‖(G - u n) z‖ₑ ^ p) =
        fun z : ℂ ↦ Filter.liminf (fun m : ℕ ↦ ‖(u m - u n) z‖ₑ ^ p) atTop := by
    ext z
    have hGz : G z = g z := by
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact mkOfDifferentiableOn_apply_of_mem p α g hg_diff _ hz
      · rw [G.eq_zero_of_notMem hz]
        dsimp only [g]
        rw [indicator_of_notMem hz]
    have hpt : Tendsto (fun m : ℕ ↦ (u m - u n) z) atTop (𝓝 ((G - u n) z)) := by
      change Tendsto (fun m : ℕ ↦ u m z - u n z) atTop (𝓝 (G z - u n z))
      rw [hGz]
      exact (hpoint_all z).sub tendsto_const_nhds
    have h1 : Tendsto (fun m : ℕ ↦ ‖(u m - u n) z‖ₑ) atTop (𝓝 ‖(G - u n) z‖ₑ) :=
      (continuous_eNorm.tendsto _).comp hpt
    have ht : Tendsto (fun m : ℕ ↦ ‖(u m - u n) z‖ₑ ^ p) atTop (𝓝 (‖(G - u n) z‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp h1
    exact ht.liminf_eq.symm
  have hfatou :
      (∫⁻ z, ‖(G - u n) z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤
        Filter.liminf (fun m : ℕ ↦ ∫⁻ z, ‖(u m - u n) z‖ₑ ^ p
          ∂normalizedWeightedDiskAreaMeasure α) atTop := by
    rw [hlim_sub]
    exact MeasureTheory.lintegral_liminf_le' fun m ↦
      ((u m - u n).measurable.eNorm.pow_const p).aemeasurable
  have hliminf_le :
      Filter.liminf (fun m : ℕ ↦ ∫⁻ z, ‖(u m - u n) z‖ₑ ^ p
          ∂normalizedWeightedDiskAreaMeasure α) atTop ≤
        ENNReal.ofReal ((ε / 2) ^ p) := by
    refine liminf_le_of_frequently_le' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩).frequently
    rw [lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (u m - u n)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
      (hN m hm n hn).le hp.le)
  have hle_enn :
      ENNReal.ofReal (‖G - u n‖ ^ p) ≤ ENNReal.ofReal ((ε / 2) ^ p) := by
    rw [← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (G - u n)]
    exact hfatou.trans hliminf_le
  have hrpow_le : ‖G - u n‖ ^ p ≤ (ε / 2) ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (half_pos hε).le p)).mp hle_enn
  have hnorm_le : ‖G - u n‖ ≤ ε / 2 := by
    calc ‖G - u n‖ = (‖G - u n‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow_berg hp _).symm
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow_le (by positivity)
      _ = ε / 2 := by
          rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp.ne', Real.rpow_one]
  linarith

end PointwiseAndCompleteness

end NormalizedWeightedBergmanSpace

end Complex
