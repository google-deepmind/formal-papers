/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted Banach Spaces $H_\nu^\infty(\mathbb{D})$ and Growth Spaces $A^{-\alpha}(\mathbb{D})$

This module constructs the weighted Banach spaces `Complex.DiskWeightedBanachSpace ν` of
holomorphic functions on the open unit disc `Metric.ball (0 : ℂ) 1` (extended by `0` outside the
disc) with finite weighted supremum norm $\|f\|_\nu^\infty = \sup_{z \in \mathbb{D}} \nu(z)|f(z)|$,
together with the growth spaces `Complex.DiskGrowthSpace α` ($A^{-\alpha}(\mathbb{D})$,
$\nu(z) = (1 - |z|^2)^\alpha$, $\alpha \ge 0$), the bounded holomorphic space
`Complex.DiskHInftySpace` ($H^\infty(\mathbb{D})$, $\nu = 1$) isometrically identified with
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, two-sided monomial norm asymptotics, and Cauchy
derivative point-evaluation bounds on weighted holomorphic spaces.

## Main declarations

* `Complex.IsDiskWeight`, `Complex.isDiskWeight_one`,
  `Complex.isDiskWeight_one_sub_norm_sq_rpow`:
  continuous strictly positive weights on `Metric.ball (0 : ℂ) 1`.
* `Complex.DiskWeightedBanachSpace`,
  `Complex.DiskWeightedBanachSpace.mkOfDifferentiableOn`,
  `Complex.DiskWeightedBanachSpace.instNormedAddCommGroup`,
  `Complex.DiskWeightedBanachSpace.instNormedSpaceComplex`,
  `Complex.DiskWeightedBanachSpace.instCompleteSpace`,
  `Complex.DiskWeightedBanachSpace.norm_eval_le`,
  `Complex.DiskWeightedBanachSpace.exists_norm_eval_le_on_compact`:
  Banach space structure and interior point-evaluation bounds for $H_\nu^\infty(\mathbb{D})$.
* `Complex.DiskHInftySpace`, `Complex.DiskHInftySpace.monomial`,
  `Complex.DiskHInftySpace.norm_monomial`, `Complex.diskHInftyEquivHInftyBanachAlg`:
  $H^\infty(\mathbb{D})$ as a weighted Banach space, unit-norm monomials, and isometric
  isomorphism onto `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`.
* `Complex.DiskGrowthSpace`, `Complex.DiskGrowthSpace.monomial`,
  `Complex.DiskGrowthSpace.le_norm_monomial`, `Complex.DiskGrowthSpace.norm_monomial_le`,
  `Complex.DiskGrowthSpace.le_norm_monomial_of_pos`,
  `Complex.DiskGrowthSpace.norm_monomial_le_of_pos`:
  growth spaces $A^{-\alpha}(\mathbb{D})$ and two-sided monomial norm bounds
  $\|z^m\|_{A^{-\alpha}} \asymp (m + 1)^{-\alpha}$.
* `Complex.norm_iteratedDeriv_le_of_rpow_bound`,
  `Complex.DiskHInftySpace.norm_iteratedDeriv_le`,
  `Complex.DiskGrowthSpace.norm_iteratedDeriv_le`:
  Cauchy derivative evaluation bounds
  $|f^{(k)}(z)| \le k!\, 4^{k+\gamma} M (1 - |z|^2)^{-(k+\gamma)}$.

## References

* Aakriti Sharma, Ajay K. Sharma, *Compact and order bounded sum of weighted differentiation
  composition operators*, arXiv:2211.08845 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Section 1: Continuous Positive Disc Weights and `DiskWeightedBanachSpace` -/

section DiskWeight

/-- A weight function `ν : ℂ → ℝ` on the open unit disc `Metric.ball (0 : ℂ) 1`: continuous and
strictly positive on `Metric.ball (0 : ℂ) 1`. -/
class IsDiskWeight (ν : ℂ → ℝ) : Prop where
  /-- Continuity of `ν` on `Metric.ball (0 : ℂ) 1`. -/
  continuousOn : ContinuousOn ν (ball (0 : ℂ) 1)
  /-- Strict positivity of `ν` on `Metric.ball (0 : ℂ) 1`. -/
  pos : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → 0 < ν z

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- The constant weight `1` is a valid disc weight. -/
instance isDiskWeight_one : IsDiskWeight (fun _ : ℂ ↦ (1 : ℝ)) where
  continuousOn := continuousOn_const
  pos _ _ := zero_lt_one

/-- For every real exponent `α : ℝ`, the radial weight `z ↦ (1 - ‖z‖ ^ 2) ^ α` is a valid disc
weight on `Metric.ball (0 : ℂ) 1`. -/
instance isDiskWeight_one_sub_norm_sq_rpow (α : ℝ) :
    IsDiskWeight (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α) where
  continuousOn :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun _ hz ↦
      Or.inl (one_sub_norm_sq_pos hz).ne'
  pos _ hz := Real.rpow_pos_of_pos (one_sub_norm_sq_pos hz) α

end DiskWeight

/-- The weighted Banach space $H_\nu^\infty(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (extended by `0` outside the disc) with finite weighted supremum norm
$\sup_{z \in \mathbb{D}} \nu(z)|f(z)| < \infty$. -/
structure DiskWeightedBanachSpace (ν : ℂ → ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Boundedness of `z ↦ ν z * ‖toFun z‖` on `Metric.ball (0 : ℂ) 1`. -/
  bddAbove' : BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ν z * ‖toFun z‖)

namespace DiskWeightedBanachSpace

section BasicAPI

variable {ν : ℂ → ℝ}

/-- `FunLike` instance viewing `f : DiskWeightedBanachSpace ν` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskWeightedBanachSpace ν) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0)
    (hb : BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ν z * ‖f z‖)) (z : ℂ) :
    (⟨f, hf, h0, hb⟩ : DiskWeightedBanachSpace ν) z = f z := rfl

/-- Holomorphicity of `f : DiskWeightedBanachSpace ν` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskWeightedBanachSpace ν) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Continuity of `f : DiskWeightedBanachSpace ν` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskWeightedBanachSpace ν) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Analyticity of `f : DiskWeightedBanachSpace ν` at any point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskWeightedBanachSpace ν) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z := f.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)

/-- Analyticity of `f : DiskWeightedBanachSpace ν` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskWeightedBanachSpace ν) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `DiskWeightedBanachSpace ν` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : DiskWeightedBanachSpace ν) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Upper boundedness of the weighted pointwise modulus `ν z * ‖f z‖` on `ball (0 : ℂ) 1`. -/
theorem bddAbove (f : DiskWeightedBanachSpace ν) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ν z * ‖f z‖) := f.bddAbove'

/-- Two elements of `DiskWeightedBanachSpace ν` coincide iff they agree on `ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskWeightedBanachSpace ν}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

end BasicAPI

/-- Construct an element of `DiskWeightedBanachSpace ν` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying a uniform weighted bound `∀ z ∈ ball 0 1, ν z * ‖f z‖ ≤ C`. -/
def mkOfDifferentiableOn (ν : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C) :
    DiskWeightedBanachSpace ν where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
  bddAbove' := ⟨C, by
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    dsimp only
    rw [indicator_of_mem hz f]
    exact hC z hz⟩

/-- Definitional expansion of `DiskWeightedBanachSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (ν : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C) (z : ℂ) :
    mkOfDifferentiableOn ν f hf hC z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (ν : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn ν f hf hC z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (ν : ℂ → ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn ν f hf hC z = 0 := indicator_of_notMem hz f

section NormAndZero

variable {ν : ℂ → ℝ}

/-- The canonical weighted supremum norm `⨆ z : ball (0 : ℂ) 1, ν z * ‖f z‖` on
`DiskWeightedBanachSpace ν`. -/
noncomputable instance instNorm : Norm (DiskWeightedBanachSpace ν) where
  norm f := ⨆ z : ball (0 : ℂ) 1, ν z * ‖f z‖

/-- Definitional formula for the norm on `DiskWeightedBanachSpace ν`. -/
theorem norm_def (f : DiskWeightedBanachSpace ν) :
    ‖f‖ = ⨆ z : ball (0 : ℂ) 1, ν z * ‖f z‖ := rfl

/-- Pointwise weighted bound `ν z * ‖f z‖ ≤ ‖f‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mul_norm_apply_le_norm (f : DiskWeightedBanachSpace ν) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ν z * ‖f z‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove ⟨z, hz⟩

/-- Bounding `‖f‖` from a uniform pointwise bound `∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C`. -/
theorem norm_le_of_forall_mem_ball (f : DiskWeightedBanachSpace ν) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖f z‖ ≤ C) :
    ‖f‖ ≤ C := by
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  exact ciSup_le fun z ↦ hC z.val z.property

/-- Zero element of `DiskWeightedBanachSpace ν`. -/
instance instZero : Zero (DiskWeightedBanachSpace ν) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩⟩

/-- Pointwise negation on `DiskWeightedBanachSpace ν`. -/
instance instNeg : Neg (DiskWeightedBanachSpace ν) where
  neg f :=
    ⟨-f, f.differentiableOn.neg, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz],
      ⟨‖f‖, by rintro _ ⟨z, rfl⟩; simpa using f.mul_norm_apply_le_norm z.property⟩⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskWeightedBanachSpace ν) z = 0 := rfl

@[simp, grind =] theorem neg_apply (f : DiskWeightedBanachSpace ν) (z : ℂ) :
    (-f) z = -f z := rfl

end NormAndZero

private lemma weight_pos (ν : ℂ → ℝ) [IsDiskWeight ν] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ν z :=
  IsDiskWeight.pos hz

private lemma weight_nonneg (ν : ℂ → ℝ) [IsDiskWeight ν] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ν z :=
  (weight_pos ν hz).le

section BanachStructure

variable {ν : ℂ → ℝ} [IsDiskWeight ν]

/-- Pointwise addition on `DiskWeightedBanachSpace ν`. -/
instance instAdd : Add (DiskWeightedBanachSpace ν) where
  add f g :=
    ⟨(f : ℂ → ℂ) + (g : ℂ → ℂ), f.differentiableOn.add g.differentiableOn,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz],
      ⟨‖f‖ + ‖g‖, by
        rintro _ ⟨z, rfl⟩
        have hw := weight_nonneg ν z.property
        calc ν z.val * ‖((f : ℂ → ℂ) + (g : ℂ → ℂ)) z.val‖
            ≤ ν z.val * (‖f z.val‖ + ‖g z.val‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le (f z.val) (g z.val)) hw
          _ = ν z.val * ‖f z.val‖ + ν z.val * ‖g z.val‖ := mul_add _ _ _
          _ ≤ ‖f‖ + ‖g‖ := add_le_add (f.mul_norm_apply_le_norm z.property)
              (g.mul_norm_apply_le_norm z.property)⟩⟩

/-- Pointwise subtraction on `DiskWeightedBanachSpace ν`. -/
instance instSub : Sub (DiskWeightedBanachSpace ν) where
  sub f g :=
    ⟨(f : ℂ → ℂ) - (g : ℂ → ℂ), f.differentiableOn.sub g.differentiableOn,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz],
      ⟨‖f‖ + ‖g‖, by
        rintro _ ⟨z, rfl⟩
        have hw := weight_nonneg ν z.property
        calc ν z.val * ‖((f : ℂ → ℂ) - (g : ℂ → ℂ)) z.val‖
            ≤ ν z.val * (‖f z.val‖ + ‖g z.val‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le (f z.val) (g z.val)) hw
          _ = ν z.val * ‖f z.val‖ + ν z.val * ‖g z.val‖ := mul_add _ _ _
          _ ≤ ‖f‖ + ‖g‖ := add_le_add (f.mul_norm_apply_le_norm z.property)
              (g.mul_norm_apply_le_norm z.property)⟩⟩

/-- Complex scalar multiplication on `DiskWeightedBanachSpace ν`. -/
instance instSMulComplex : SMul ℂ (DiskWeightedBanachSpace ν) where
  smul c f :=
    ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz],
      ⟨‖c‖ * ‖f‖, by
        rintro _ ⟨z, rfl⟩
        have hw := weight_nonneg ν z.property
        calc ν z.val * ‖(c • (f : ℂ → ℂ)) z.val‖
            = ‖c‖ * (ν z.val * ‖f z.val‖) := by simp; ring
          _ ≤ ‖c‖ * ‖f‖ :=
              mul_le_mul_of_nonneg_left (f.mul_norm_apply_le_norm z.property) (norm_nonneg c)⟩⟩

/-- Real scalar multiplication on `DiskWeightedBanachSpace ν`. -/
instance instSMulReal : SMul ℝ (DiskWeightedBanachSpace ν) where
  smul r f :=
    ⟨r • (f : ℂ → ℂ),
      by simpa [Complex.real_smul] using f.differentiableOn.const_smul (r : ℂ),
      fun _ hz ↦ by simp [f.eq_zero_of_notMem hz],
      ⟨‖r‖ * ‖f‖, by
        rintro _ ⟨z, rfl⟩
        have hw := weight_nonneg ν z.property
        calc ν z.val * ‖(r • (f : ℂ → ℂ)) z.val‖
            = ‖r‖ * (ν z.val * ‖f z.val‖) := by simp [Complex.real_smul]; ring
          _ ≤ ‖r‖ * ‖f‖ :=
              mul_le_mul_of_nonneg_left (f.mul_norm_apply_le_norm z.property) (norm_nonneg r)⟩⟩

@[simp, grind =] theorem add_apply (f g : DiskWeightedBanachSpace ν) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskWeightedBanachSpace ν) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskWeightedBanachSpace ν) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : DiskWeightedBanachSpace ν) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := by change r • f z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `DiskWeightedBanachSpace ν`. -/
instance instAddCommGroup : AddCommGroup (DiskWeightedBanachSpace ν) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskWeightedBanachSpace ν`. -/
instance instModuleComplex : Module ℂ (DiskWeightedBanachSpace ν) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskWeightedBanachSpace ν`. -/
instance instModuleReal : Module ℝ (DiskWeightedBanachSpace ν) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskWeightedBanachSpace ν`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskWeightedBanachSpace ν) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

private lemma norm_nonneg_aux (f : DiskWeightedBanachSpace ν) : 0 ≤ ‖f‖ := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  exact (mul_nonneg (weight_nonneg ν hz0) (norm_nonneg (f 0))).trans
    (f.mul_norm_apply_le_norm hz0)

/-- The canonical `NormedSpace.Core` witness on `DiskWeightedBanachSpace ν`. -/
theorem normedCore : NormedSpace.Core ℂ (DiskWeightedBanachSpace ν) where
  norm_nonneg := norm_nonneg_aux
  norm_eq_zero_iff f := by
    refine ⟨fun hf0 ↦ ext fun z hz ↦ ?_, fun h ↦ ?_⟩
    · have hle : ν z * ‖f z‖ ≤ 0 := hf0 ▸ f.mul_norm_apply_le_norm hz
      have h0 : ν z * ‖f z‖ = 0 :=
        le_antisymm hle (mul_nonneg (weight_nonneg ν hz) (norm_nonneg _))
      rcases mul_eq_zero.mp h0 with hν0 | hfz
      · exact False.elim ((weight_pos ν hz).ne' hν0)
      · exact norm_eq_zero.mp hfz
    · subst h
      refine le_antisymm (norm_le_of_forall_mem_ball 0 fun z _ ↦ by simp) (norm_nonneg_aux 0)
  norm_smul c f := by
    refine le_antisymm (norm_le_of_forall_mem_ball (c • f) fun z hz ↦ ?_) ?_
    · rw [smul_apply, norm_mul, ← mul_assoc, mul_comm (ν z), mul_assoc]
      exact mul_le_mul_of_nonneg_left (f.mul_norm_apply_le_norm hz) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp [norm_nonneg_aux]
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hc_pos]
        refine norm_le_of_forall_mem_ball f fun z hz ↦ ?_
        rw [le_div_iff₀' hc_pos]
        have hle := (c • f).mul_norm_apply_le_norm hz
        rw [smul_apply, norm_mul] at hle
        linarith
  norm_triangle f g :=
    norm_le_of_forall_mem_ball (f + g) fun z hz ↦ by
      rw [add_apply]
      calc ν z * ‖f z + g z‖
          ≤ ν z * (‖f z‖ + ‖g z‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg ν hz)
        _ = ν z * ‖f z‖ + ν z * ‖g z‖ := mul_add _ _ _
        _ ≤ ‖f‖ + ‖g‖ := add_le_add (f.mul_norm_apply_le_norm hz) (g.mul_norm_apply_le_norm hz)

/-- `NormedAddCommGroup` structure on `DiskWeightedBanachSpace ν`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DiskWeightedBanachSpace ν) :=
  NormedAddCommGroup.ofCore normedCore

/-- Complex `NormedSpace` structure on `DiskWeightedBanachSpace ν`. -/
noncomputable instance instNormedSpaceComplex :
    NormedSpace ℂ (DiskWeightedBanachSpace ν) :=
  NormedSpace.ofCore normedCore

/-- Real `NormedSpace` structure on `DiskWeightedBanachSpace ν`. -/
noncomputable instance instNormedSpaceReal :
    NormedSpace ℝ (DiskWeightedBanachSpace ν) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskWeightedBanachSpace ν)

/-- Pointwise interior evaluation bound `‖f z‖ ≤ (ν z)⁻¹ * ‖f‖` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le (f : DiskWeightedBanachSpace ν) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (ν z)⁻¹ * ‖f‖ := by
  rw [mul_comm (ν z)⁻¹, le_mul_inv_iff₀ (weight_pos ν hz), mul_comm]
  exact f.mul_norm_apply_le_norm hz

/-- Uniform interior evaluation bound on any compact subset `K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskWeightedBanachSpace ν, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      hK.exists_isMinOn hne ((IsDiskWeight.continuousOn (ν := ν)).mono hKsub)
    have hpos : 0 < ν z₀ := weight_pos ν (hKsub hz₀)
    refine ⟨(ν z₀)⁻¹, inv_nonneg.mpr hpos.le, fun f z hz ↦ ?_⟩
    have hinv : (ν z)⁻¹ ≤ (ν z₀)⁻¹ := inv_anti₀ hpos (hmin hz)
    exact (f.norm_eval_le (hKsub hz)).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg f))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- `DiskWeightedBanachSpace ν` is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskWeightedBanachSpace ν) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (ν := ν) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz
    rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  set B₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
    (fun k ↦ ‖f k‖)
  set M : ℝ := max (‖f N₀‖ + 1) B₀
  have hf_le_M : ∀ n : ℕ, ‖f n‖ ≤ M := fun n ↦ by
    rcases le_total n N₀ with hn | hn
    · exact (Finset.le_sup' (f := fun k ↦ ‖f k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have htri : ‖f n‖ ≤ ‖f n - f N₀‖ + ‖f N₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (f n - f N₀) (f N₀)
      have hlt : ‖f n - f N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn N₀ le_rfl
      exact (by linarith : ‖f n‖ ≤ ‖f N₀‖ + 1).trans (le_max_left _ _)
  have hg_bound : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖g z‖ ≤ M := fun z hz ↦ by
    have htend : Tendsto (fun n ↦ ν z * ‖f n z‖) atTop (𝓝 (ν z * ‖g z‖)) :=
      tendsto_const_nhds.mul (hpoint z hz).norm
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦
      (mul_norm_apply_le_norm (f n) hz).trans (hf_le_M n))
  let F : DiskWeightedBanachSpace ν := mkOfDifferentiableOn ν g hg_diff hg_bound
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖f n - F‖ ≤ ε / 2 := norm_le_of_forall_mem_ball (f n - F) fun z hz ↦ by
    have htend : Tendsto (fun m ↦ ν z * ‖f n z - f m z‖) atTop (𝓝 (ν z * ‖(f n - F) z‖)) := by
      rw [sub_apply, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpoint z hz)).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    rw [← sub_apply]
    exact (mul_norm_apply_le_norm (f n - f m) hz).trans (by
      rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  linarith

end BanachStructure

end DiskWeightedBanachSpace

/-! ### Section 2: $H^\infty(\mathbb{D})$ and Growth Spaces $A^{-\alpha}(\mathbb{D})$ -/

/-- The bounded holomorphic space $H^\infty(\mathbb{D}) = H_1^\infty(\mathbb{D})$ on the open unit
disc `Metric.ball (0 : ℂ) 1`. -/
abbrev DiskHInftySpace : Type := DiskWeightedBanachSpace (fun _ : ℂ ↦ (1 : ℝ))

namespace DiskHInftySpace

/-- The analytic monomial $z \mapsto z^m$ in `DiskHInftySpace`. -/
def monomial (m : ℕ) : DiskHInftySpace :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ ↦ 1) (fun z ↦ z ^ m)
    (differentiableOn_pow m) (C := 1) fun z hz ↦ by
      rw [one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le

@[simp, grind =]
theorem monomial_apply_of_mem (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial m z = z ^ m :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

@[grind =]
theorem monomial_apply_of_notMem (m : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial m z = 0 :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz

/-- Every monomial $z \mapsto z^m$ has unit norm `1` in `DiskHInftySpace`. -/
@[simp]
theorem norm_monomial (m : ℕ) : ‖monomial m‖ = 1 := by
  refine le_antisymm (DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_) ?_
  · rw [one_mul, monomial_apply_of_mem m hz, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  · cases m with
    | zero =>
      have h0 := (monomial 0).mul_norm_apply_le_norm (mem_ball_self zero_lt_one)
      simpa using h0
    | succ k =>
      refine le_of_forall_lt_imp_le_of_dense fun r hr1 ↦ ?_
      rcases le_or_gt r 0 with hr0 | hr0
      · exact hr0.trans (norm_nonneg _)
      · set t : ℝ := r ^ ((1 : ℝ) / (k + 1))
        have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
        have ht1 : t < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
        have hmem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht0]; exact ht1
        have hle := (monomial (k + 1)).mul_norm_apply_le_norm hmem
        rw [one_mul, monomial_apply_of_mem (k + 1) hmem, norm_pow,
          Complex.norm_of_nonneg ht0, ← Real.rpow_natCast t (k + 1),
          ← Real.rpow_mul hr0.le] at hle
        have hexp : ((1 : ℝ) / (k + 1)) * ((k + 1 : ℕ) : ℝ) = 1 := by
          push_cast; field_simp
        rw [hexp, Real.rpow_one] at hle
        exact hle

/-- Nontriviality of `DiskHInftySpace`. -/
instance instNontrivial : Nontrivial DiskHInftySpace :=
  ⟨⟨monomial 0, 0, fun h ↦ by
    have hn : ‖monomial 0‖ = ‖(0 : DiskHInftySpace)‖ := congrArg norm h
    have h1 : ‖monomial 0‖ = 1 := norm_monomial 0
    have h0 : ‖(0 : DiskHInftySpace)‖ = 0 := _root_.norm_zero
    exact one_ne_zero (h1.symm.trans (hn.trans h0))⟩⟩

/-- Every element of `DiskHInftySpace` satisfies `IsBoundedHolomorphicOn` on
`Metric.ball (0 : ℂ) 1` with modulus bound `‖f‖`. -/
theorem isBoundedHolomorphicOn (f : DiskHInftySpace) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f :=
  isBoundedHolomorphicOn_iff.mpr
    ⟨f.differentiableOn, ‖f‖, norm_nonneg f, fun z hz ↦ by
      simpa using f.mul_norm_apply_le_norm hz⟩

end DiskHInftySpace

/-- Isometric complex linear isomorphism between `Complex.DiskHInftySpace` and
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
def diskHInftyEquivHInftyBanachAlg :
    DiskHInftySpace ≃ₗᵢ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) where
  toFun f := toHInftyBanachAlg f.isBoundedHolomorphicOn
  invFun F := DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ ↦ 1) (bcfZeroExtend F.val)
    (mem_HInftyBanachAlg_iff.mp F.property) (C := ‖F‖) fun z _ ↦ by
      rw [one_mul]
      exact norm_bcfZeroExtend_le_norm F z
  map_add' f g := by
    ext z
    simp
  map_smul' c f := by
    ext z
    simp
  left_inv f := by
    ext z hz
    dsimp only
    rw [DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
    exact bcfZeroExtend_of_mem (toHInftyBanachAlg f.isBoundedHolomorphicOn).val hz
  right_inv F := by
    ext z
    dsimp only
    rw [coe_toHInftyBanachAlg_apply,
      DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ z.property,
      bcfZeroExtend_of_mem F.val z.property]
  norm_map' f := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_) ?_
    · simpa using f.mul_norm_apply_le_norm z.property
    · refine DiskWeightedBanachSpace.norm_le_of_forall_mem_ball f fun z hz ↦ ?_
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm
        (toHInftyBanachAlg f.isBoundedHolomorphicOn).val ⟨z, hz⟩

/-- The weighted growth space $A^{-\alpha}(\mathbb{D}) = H_{(1 - |z|^2)^\alpha}^\infty(\mathbb{D})$
on `Metric.ball (0 : ℂ) 1`. -/
abbrev DiskGrowthSpace (α : ℝ) : Type :=
  DiskWeightedBanachSpace (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α)

namespace DiskGrowthSpace

/-- The analytic monomial $z \mapsto z^m$ in `DiskGrowthSpace α` for `0 ≤ α`. -/
def monomial (α : ℝ) (hα : 0 ≤ α) (m : ℕ) : DiskGrowthSpace α :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α)
    (fun z ↦ z ^ m) (differentiableOn_pow m) (C := 1) fun z hz ↦ by
      have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
      have hle1 : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
      have hpow1 : (1 - ‖z‖ ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1z.le hle1 hα
      have hzm1 : ‖z ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      exact (mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)).trans (by simpa using hzm1)

@[simp, grind =]
theorem monomial_apply_of_mem (α : ℝ) (hα : 0 ≤ α) (m : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    monomial α hα m z = z ^ m :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

@[grind =]
theorem monomial_apply_of_notMem (α : ℝ) (hα : 0 ≤ α) (m : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    monomial α hα m z = 0 :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz

/-- Nontriviality of `DiskGrowthSpace α` for `0 ≤ α`. -/
instance instNontrivial (α : ℝ) [Fact (0 ≤ α)] : Nontrivial (DiskGrowthSpace α) :=
  ⟨⟨monomial α Fact.out 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskGrowthSpace α ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Uniform upper bound `‖monomial α hα m‖ ≤ 1` in `DiskGrowthSpace α` for `0 ≤ α`. -/
theorem norm_monomial_le_one (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    ‖monomial α hα m‖ ≤ 1 :=
  DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ by
    have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    have hle1 : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
    have hpow1 : (1 - ‖z‖ ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1z.le hle1 hα
    have hzm1 : ‖z ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    rw [monomial_apply_of_mem α hα m hz]
    exact (mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)).trans (by simpa using hzm1)

/-- Lower bound `Real.exp (-1) * (m + 1 : ℝ) ^ (-α) ≤ ‖monomial α hα m‖` in `DiskGrowthSpace α`
for all `0 ≤ α` and `m : ℕ`. -/
theorem le_norm_monomial (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    Real.exp (-1) * (m + 1 : ℝ) ^ (-α) ≤ ‖monomial α hα m‖ := by
  cases m with
  | zero =>
    have h0 := (monomial α hα 0).mul_norm_apply_le_norm (mem_ball_self zero_lt_one)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.one_rpow, monomial_apply_of_mem α hα 0 (mem_ball_self zero_lt_one), pow_zero, norm_one,
      mul_one, Nat.cast_zero, zero_add] at h0 ⊢
    have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simpa using (mul_le_of_le_one_left zero_le_one hexp).trans h0
  | succ k =>
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set u : ℝ := 1 - ((m : ℝ) + 1)⁻¹
    have hu_pos : 0 < u := by
      dsimp only [u]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
    have hu_lt : u < 1 := by
      dsimp only [u]; linarith [inv_pos.mpr hm1_pos]
    set r : ℝ := Real.sqrt u
    have hr0 : 0 ≤ r := Real.sqrt_nonneg u
    have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hu_lt)
    have hr_sq : r ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hz_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
    have hle := (monomial α hα m).mul_norm_apply_le_norm hz_mem
    rw [monomial_apply_of_mem α hα m hz_mem, norm_pow, Complex.norm_of_nonneg hr0, hr_sq] at hle
    have h1u : 1 - u = ((m : ℝ) + 1)⁻¹ := by dsimp only [u]; ring
    have hu_le_r : u ≤ r := by
      have husq : u ^ 2 ≤ u := by nlinarith
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
        _ ≤ Real.sqrt u := Real.sqrt_le_sqrt husq
    have hum : Real.exp (-1) ≤ u ^ m := by
      have hu_inv : u = (1 + (m : ℝ)⁻¹)⁻¹ := by
        dsimp only [u]
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hm10 : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
        field_simp
        ring
      have hexp1 : 1 + (m : ℝ)⁻¹ ≤ Real.exp ((m : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp ((m : ℝ)⁻¹)]
      have hpow_exp : (1 + (m : ℝ)⁻¹) ^ m ≤ Real.exp 1 := by
        calc (1 + (m : ℝ)⁻¹) ^ m
            ≤ (Real.exp ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ (by positivity) hexp1 m
          _ = Real.exp ((m : ℝ) * (m : ℝ)⁻¹) := (Real.exp_natCast_mul m _).symm
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm_pos.ne']
      rw [hu_inv, inv_pow, Real.exp_neg]
      exact inv_anti₀ (by positivity) hpow_exp
    have hrm : Real.exp (-1) ≤ r ^ m := hum.trans (pow_le_pow_left₀ hu_pos.le hu_le_r m)
    rw [h1u, Real.inv_rpow hm1_pos.le, ← Real.rpow_neg hm1_pos.le, mul_comm] at hle
    exact (mul_le_mul_of_nonneg_right hrm (Real.rpow_nonneg hm1_pos.le _)).trans hle

/-- Upper bound `‖monomial α hα m‖ ≤ (2 : ℝ) ^ (2 * α) * (Nat.ceil α).factorial * (m + 1) ^ (-α)`
in `DiskGrowthSpace α` for all `0 ≤ α` and `m : ℕ`. -/
theorem norm_monomial_le (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    ‖monomial α hα m‖ ≤ (2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ) * (m + 1 : ℝ) ^ (-α) := by
  set N : ℕ := Nat.ceil α
  have hαN : α ≤ (N : ℝ) := Nat.le_ceil α
  have hNfac : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * α) := Real.one_le_rpow one_le_two (by linarith)
  refine DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_
  rw [monomial_apply_of_mem α hα m hz, norm_pow]
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  cases m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, Real.one_rpow]
    have hle1 : (1 - r ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1r2.le (by linarith [sq_nonneg r]) hα
    nlinarith
  | succ k =>
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set x : ℝ := 1 - r
    have hx_pos : 0 < x := h1r
    have hrx : r ≤ Real.exp (-x) := by
      have h := Real.add_one_le_exp (-x)
      linarith
    have hrm_exp : r ^ m ≤ Real.exp (-(m * x)) := by
      calc r ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ hr0 hrx m
        _ = Real.exp ((m : ℝ) * (-x)) := (Real.exp_natCast_mul m _).symm
        _ = Real.exp (-(m * x)) := by ring_nf
    set y : ℝ := (m : ℝ) * x
    have hy_pos : 0 < y := mul_pos hm_pos hx_pos
    have hy_bound : y ^ α * Real.exp (-y) ≤ (N.factorial : ℝ) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 : y ^ α ≤ 1 := Real.rpow_le_one hy_pos.le hy1 hα
        have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h12 : y ^ α * Real.exp (-y) ≤ 1 :=
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by simpa using h2)
        exact h12.trans hNfac
      · have h1 : y ^ α ≤ y ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hαN
        have h2 : y ^ N ≤ (N.factorial : ℝ) * Real.exp y := by
          have hdiv := Real.pow_div_factorial_le_exp y hy_pos.le N
          rw [div_le_iff₀ (by positivity)] at hdiv
          linarith
        rw [Real.rpow_natCast] at h1
        calc y ^ α * Real.exp (-y)
            ≤ ((N.factorial : ℝ) * Real.exp y) * Real.exp (-y) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
          _ = (N.factorial : ℝ) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hx_exp_bound : x ^ α * Real.exp (-y) ≤ (N.factorial : ℝ) * (m : ℝ) ^ (-α) := by
      have hxy : x ^ α = (m : ℝ) ^ (-α) * y ^ α := by
        dsimp only [y]
        rw [Real.mul_rpow hm_pos.le hx_pos.le, ← mul_assoc, ← Real.rpow_add hm_pos,
          neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hxy, mul_assoc]
      calc (m : ℝ) ^ (-α) * (y ^ α * Real.exp (-y))
          ≤ (m : ℝ) ^ (-α) * (N.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hy_bound (Real.rpow_nonneg hm_pos.le _)
        _ = (N.factorial : ℝ) * (m : ℝ) ^ (-α) := mul_comm _ _
    have hm_le_m1 : (m : ℝ) ^ (-α) ≤ (2 : ℝ) ^ α * ((m : ℝ) + 1) ^ (-α) := by
      have hm_ge : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
        linarith
      have hrpow_m : (m : ℝ) ^ (-α) ≤ (((m : ℝ) + 1) / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge (neg_nonpos.mpr hα)
      have hdiv_eq : (((m : ℝ) + 1) / 2) ^ (-α) = (2 : ℝ) ^ α * ((m : ℝ) + 1) ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow hm1_pos.le (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      exact hrpow_m.trans_eq hdiv_eq
    have h1r2_le : (1 - r ^ 2) ^ α ≤ (2 : ℝ) ^ α * x ^ α := by
      have h12 : 1 - r ^ 2 ≤ 2 * x := by dsimp only [x]; nlinarith
      calc (1 - r ^ 2) ^ α ≤ (2 * x) ^ α := Real.rpow_le_rpow h1r2.le h12 hα
        _ = (2 : ℝ) ^ α * x ^ α := Real.mul_rpow zero_le_two hx_pos.le
    calc (1 - r ^ 2) ^ α * r ^ m
        ≤ ((2 : ℝ) ^ α * x ^ α) * Real.exp (-y) :=
          mul_le_mul h1r2_le hrm_exp (pow_nonneg hr0 m) (by positivity)
      _ = (2 : ℝ) ^ α * (x ^ α * Real.exp (-y)) := mul_assoc _ _ _
      _ ≤ (2 : ℝ) ^ α * ((N.factorial : ℝ) * (m : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hx_exp_bound (Real.rpow_nonneg zero_le_two _)
      _ ≤ (2 : ℝ) ^ α * ((N.factorial : ℝ) * ((2 : ℝ) ^ α * ((m : ℝ) + 1) ^ (-α))) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * α) * (N.factorial : ℝ) * ((m : ℝ) + 1) ^ (-α) := by
          have h2a : (2 : ℝ) ^ α * (2 : ℝ) ^ α = (2 : ℝ) ^ (2 * α) := by
            rw [← Real.rpow_add zero_lt_two, two_mul]
          calc (2 : ℝ) ^ α * ((N.factorial : ℝ) * ((2 : ℝ) ^ α * ((m : ℝ) + 1) ^ (-α)))
              = ((2 : ℝ) ^ α * (2 : ℝ) ^ α) * (N.factorial : ℝ) * ((m : ℝ) + 1) ^ (-α) := by ring
            _ = (2 : ℝ) ^ (2 * α) * (N.factorial : ℝ) * ((m : ℝ) + 1) ^ (-α) := by rw [h2a]

/-- Lower bound for `1 ≤ m`: `Real.exp (-1) * 2 ^ (-α) * (m : ℝ) ^ (-α) ≤ ‖monomial α hα m‖`. -/
theorem le_norm_monomial_of_pos (α : ℝ) (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1) * (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) ≤ ‖monomial α hα m‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hrpow : (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) ≤ ((m : ℝ) + 1) ^ (-α) := by
    rw [← Real.mul_rpow zero_le_two hm_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm1_le (neg_nonpos.mpr hα)
  calc Real.exp (-1) * (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α)
      = Real.exp (-1) * ((2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α)) := mul_assoc _ _ _
    _ ≤ Real.exp (-1) * ((m : ℝ) + 1) ^ (-α) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
    _ ≤ ‖monomial α hα m‖ := le_norm_monomial α hα m

/-- Upper bound for `1 ≤ m`:
`‖monomial α hα m‖ ≤ (2 : ℝ) ^ (2 * α) * (Nat.ceil α).factorial * (m : ℝ) ^ (-α)`. -/
theorem norm_monomial_le_of_pos (α : ℝ) (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    ‖monomial α hα m‖ ≤ (2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ) * (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrpow : ((m : ℝ) + 1) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hm_pos (by linarith) (neg_nonpos.mpr hα)
  refine (norm_monomial_le α hα m).trans ?_
  gcongr

end DiskGrowthSpace

/-! ### Section 3: Cauchy Derivative Evaluation Bounds on Weighted Spaces -/

section CauchyDerivativeBounds

/-- Cauchy derivative estimate on `Metric.ball (0 : ℂ) 1`: if `f` is holomorphic on
`Metric.ball (0 : ℂ) 1` and satisfies `‖f w‖ ≤ M * (1 - ‖w‖ ^ 2) ^ (-γ)` for all
`w ∈ Metric.ball (0 : ℂ) 1` (`0 ≤ M`, `0 ≤ γ`), then for all `k : ℕ` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖iteratedDeriv k f z‖ ≤ k.factorial * 4 ^ (k + γ) * M * (1 - ‖z‖ ^ 2) ^ (-(k + γ))`. -/
theorem norm_iteratedDeriv_le_of_rpow_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M * (1 - ‖w‖ ^ 2) ^ (-γ))
    (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + γ) * M * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set R : ℝ := (1 - ‖z‖) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hclosed_sub : closedBall z R ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z) z
    have hRdef : R + ‖z‖ = (1 + ‖z‖) / 2 := by dsimp only [R]; ring
    linarith
  have hd_cl : DiffContOnCl ℂ f (ball z R) :=
    ⟨hf.mono (ball_subset_closedBall.trans hclosed_sub),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hclosed_sub)⟩
  set C_sph : ℝ := M * (4 : ℝ) ^ γ * (1 - ‖z‖ ^ 2) ^ (-γ)
  have hsphere : ∀ w ∈ sphere z R, ‖f w‖ ≤ C_sph := fun w hw ↦ by
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hclosed_sub (sphere_subset_closedBall hw)
    rw [mem_sphere_iff_norm] at hw
    have hw_norm_le : ‖w‖ ≤ (1 + ‖z‖) / 2 := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ = R + ‖z‖ := by rw [hw]
        _ = (1 + ‖z‖) / 2 := by dsimp only [R]; ring
    have h1w_ge : (1 - ‖z‖ ^ 2) / 4 ≤ 1 - ‖w‖ ^ 2 := by
      have h1 : (1 - ‖z‖) / 2 ≤ 1 - ‖w‖ := by linarith
      have h2 : (1 + ‖z‖) / 2 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      calc (1 - ‖z‖ ^ 2) / 4 = ((1 - ‖z‖) / 2) * ((1 + ‖z‖) / 2) := by ring
        _ ≤ (1 - ‖w‖) * (1 + ‖w‖) :=
          mul_le_mul h1 h2 (by linarith [norm_nonneg z]) (by linarith)
        _ = 1 - ‖w‖ ^ 2 := by ring
    have hrpow : (1 - ‖w‖ ^ 2) ^ (-γ) ≤ ((1 - ‖z‖ ^ 2) / 4) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1w_ge (neg_nonpos.mpr hγ)
    have hdiv_eq : ((1 - ‖z‖ ^ 2) / 4) ^ (-γ) = (4 : ℝ) ^ γ * (1 - ‖z‖ ^ 2) ^ (-γ) := by
      rw [div_eq_mul_inv, Real.mul_rpow h1z_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    calc ‖f w‖ ≤ M * (1 - ‖w‖ ^ 2) ^ (-γ) := hbound w hw_ball
      _ ≤ M * ((4 : ℝ) ^ γ * (1 - ‖z‖ ^ 2) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left (hrpow.trans_eq hdiv_eq) hM
      _ = C_sph := by dsimp only [C_sph]; ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hd_cl hsphere
  have hR_ge : (1 - ‖z‖ ^ 2) / 4 ≤ R := by
    have h1z_le2 : 1 + ‖z‖ ≤ 2 := by linarith
    dsimp only [R]
    calc (1 - ‖z‖ ^ 2) / 4 = ((1 - ‖z‖) / 4) * (1 + ‖z‖) := by ring
      _ ≤ ((1 - ‖z‖) / 4) * 2 := mul_le_mul_of_nonneg_left h1z_le2 (by linarith)
      _ = (1 - ‖z‖) / 2 := by ring
  have hR_inv : R⁻¹ ^ k ≤ (4 : ℝ) ^ (k : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast R⁻¹ k, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
    have hrpow_k : R ^ (-(k : ℝ)) ≤ ((1 - ‖z‖ ^ 2) / 4) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_ge (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hdiv_k : ((1 - ‖z‖ ^ 2) / 4) ^ (-(k : ℝ)) =
        (4 : ℝ) ^ (k : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(k : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow h1z_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    exact hrpow_k.trans_eq hdiv_k
  calc ‖iteratedDeriv k f z‖
      ≤ (k.factorial : ℝ) * C_sph / R ^ k := hcauchy
    _ = ((k.factorial : ℝ) * C_sph) * R⁻¹ ^ k := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ ((k.factorial : ℝ) * C_sph) * ((4 : ℝ) ^ (k : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hR_inv (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg h1z_pos.le _)))
    _ = (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + γ) * M *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
        dsimp only [C_sph]
        have h4 : (4 : ℝ) ^ (k : ℝ) * (4 : ℝ) ^ γ = (4 : ℝ) ^ ((k : ℝ) + γ) := by
          rw [← Real.rpow_add (by positivity)]
        have hz_pow : (1 - ‖z‖ ^ 2) ^ (-(k : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-γ) =
            (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
          rw [← Real.rpow_add h1z_pos, neg_add]
        calc ((k.factorial : ℝ) * (M * (4 : ℝ) ^ γ * (1 - ‖z‖ ^ 2) ^ (-γ))) *
              ((4 : ℝ) ^ (k : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(k : ℝ)))
            = (k.factorial : ℝ) * ((4 : ℝ) ^ (k : ℝ) * (4 : ℝ) ^ γ) * M *
                ((1 - ‖z‖ ^ 2) ^ (-(k : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-γ)) := by ring
          _ = (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + γ) * M *
                (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by rw [h4, hz_pow]

/-- Derivative point-evaluation bound in `DiskHInftySpace`:
`‖iteratedDeriv k f z‖ ≤ k.factorial * 4 ^ k * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ)))`. -/
theorem DiskHInftySpace.norm_iteratedDeriv_le (f : DiskHInftySpace) (k : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (4 : ℝ) ^ (k : ℝ) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ))) := by
  have h := norm_iteratedDeriv_le_of_rpow_bound f.differentiableOn (norm_nonneg f) le_rfl
    (fun w hw ↦ by simpa using f.mul_norm_apply_le_norm hw) k hz
  simpa using h

/-- Derivative point-evaluation bound in `DiskGrowthSpace α` (`0 ≤ α`):
`‖iteratedDeriv k f z‖ ≤ k.factorial * 4 ^ (k + α) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-(k + α))`. -/
theorem DiskGrowthSpace.norm_iteratedDeriv_le {α : ℝ} (hα : 0 ≤ α)
    (f : DiskGrowthSpace α) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + α) * ‖f‖ *
        (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + α)) := by
  refine norm_iteratedDeriv_le_of_rpow_bound f.differentiableOn (norm_nonneg f) hα
    (fun w hw ↦ ?_) k hz
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw
  have hle := f.mul_norm_apply_le_norm hw
  calc ‖f w‖ = ((1 - ‖w‖ ^ 2) ^ α * ‖f w‖) * (1 - ‖w‖ ^ 2) ^ (-α) := by
        rw [mul_assoc, mul_comm ‖f w‖, ← mul_assoc, ← Real.rpow_add h1w, add_neg_cancel,
          Real.rpow_zero, one_mul]
    _ ≤ ‖f‖ * (1 - ‖w‖ ^ 2) ^ (-α) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1w.le _)

end CauchyDerivativeBounds

end Complex
