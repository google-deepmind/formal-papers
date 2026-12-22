/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measure-Weighted Bergman Spaces and Reproducing Kernels on the Unit Disc

Constructs the general measure-weighted $L^p$ Bergman space `Complex.MeasureLpBergmanSpace p μ`
of holomorphic functions on `Metric.ball (0 : ℂ) 1` (extended by `0` outside) belonging to `L^p(μ)`,
specializes it at `p = 2` to `Complex.MeasureBergmanSpace μ`, and develops the axiomatic
reproducing-kernel Hilbert space predicate `Complex.IsBergmanRKHS μ`, the canonical
`RKHS ℂ (MeasureBergmanSpace μ) ℂ ℂ` instance, the Bergman kernel `Complex.measureBergmanKernel`,
Riesz uniqueness `Complex.measureBergmanKernel_eq_of_mem_of_reproducing`, the general power-series
diagonal moment theorem `Complex.integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum`, and
the classical unweighted Bergman instance `Complex.instIsBergmanRKHSDiskAreaMeasure`.

## Main declarations

* `Complex.MeasureLpBergmanSpace`, `Complex.MeasureLpBergmanSpace.mkOfDifferentiableOn`,
  `Complex.MeasureLpBergmanSpace.cast`:
  general $L^p(\mu)$ holomorphic Bergman space on the open unit disc and exponent reindexing.
* `Complex.MeasureBergmanSpace`, `Complex.MeasureBergmanSpace.mkOfDifferentiableOn`,
  `Complex.MeasureBergmanSpace.toLpLinearMap`, `Complex.MeasureBergmanSpace.monomial`:
  measure-weighted $L^2(\mu)$ Bergman space on the open unit disc and its monomials.
* `Complex.IsBergmanRKHS`, `Complex.IsBergmanRKHS.of_compact_eval_bound`:
  predicate characterizing measures `μ` for which `MeasureBergmanSpace μ` is a closed
  reproducing-kernel Hilbert subspace of `Lp ℂ 2 μ`, with a compact-evaluation-bound
  constructor.
* `Complex.MeasureBergmanSpace.instNormedAddCommGroup`,
  `Complex.MeasureBergmanSpace.instInnerProductSpace`,
  `Complex.MeasureBergmanSpace.instCompleteSpace`,
  `Complex.MeasureBergmanSpace.instRKHS`, `Complex.MeasureBergmanSpace.evalCLM`,
  `Complex.MeasureBergmanSpace.toLp`:
  Hilbert space structure, completeness, bounded point evaluation, and `RKHS` instance.
* `Complex.measureBergmanKernelOf`, `Complex.measureBergmanKernel`, `Complex.IsBergmanKernel`,
  `Complex.measureBergmanKernel_conj_symm`, `Complex.integral_mul_star_measureBergmanKernel`,
  `Complex.measureBergmanKernel_eq_of_mem_of_reproducing`:
  Bergman kernel API, reproducing property, and uniqueness.
* `Complex.integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum`,
  `Complex.tendsto_atTop_of_measureBergmanKernel_eq_tsum`:
  diagonal moment identity and divergence of coefficients for power-series Bergman kernels.
* `Complex.instIsBergmanRKHSDiskAreaMeasure`, `Complex.measureBergmanKernel_diskAreaMeasure`,
  `Complex.measureBergmanKernel_diskAreaMeasure_eq_inv_sq`,
  `Complex.isBergmanKernel_diskAreaMeasure`:
  verification for the classical normalized area measure `Complex.diskAreaMeasure`.

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### General $L^p(\mu)$ Measure-Weighted Bergman Space `MeasureLpBergmanSpace p μ` -/

/-- The measure-weighted Bergman space $L_a^p(\mu)$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (extended by `0` outside `Metric.ball (0 : ℂ) 1`) belonging to
$L^p(\mu)$. -/
structure MeasureLpBergmanSpace (p : ℝ≥0∞) (μ : Measure ℂ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability with respect to `μ`. -/
  memLp' : MemLp toFun p μ
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace MeasureLpBergmanSpace

section BasicAPI

variable {p : ℝ≥0∞} {μ : Measure ℂ}

/-- `FunLike` instance viewing an element of `MeasureLpBergmanSpace p μ` as `ℂ → ℂ`. -/
instance instFunLike : FunLike (MeasureLpBergmanSpace p μ) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f p μ) (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : MeasureLpBergmanSpace p μ) z = f z := rfl

/-- Every element of `MeasureLpBergmanSpace p μ` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : MeasureLpBergmanSpace p μ) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every element of `MeasureLpBergmanSpace p μ` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : MeasureLpBergmanSpace p μ) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `MeasureLpBergmanSpace p μ` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : MeasureLpBergmanSpace p μ) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `MeasureLpBergmanSpace p μ` belongs to `MemLp _ p μ`. -/
theorem memLp (f : MeasureLpBergmanSpace p μ) : MemLp f p μ := f.memLp'

/-- Every element of `MeasureLpBergmanSpace p μ` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : MeasureLpBergmanSpace p μ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `MeasureLpBergmanSpace p μ` are equal iff they agree on `ball 0 1`. -/
@[ext]
theorem ext {f g : MeasureLpBergmanSpace p μ} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `MeasureLpBergmanSpace p μ` from any holomorphic `L^p(μ)` function on
`Metric.ball (0 : ℂ) 1` by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
@[expose] def mkOfDifferentiableOn (p : ℝ≥0∞) (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f p μ) :
    MeasureLpBergmanSpace p μ where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.indicator isOpen_ball.measurableSet.nullMeasurableSet
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `MeasureLpBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ≥0∞) (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f p μ) (z : ℂ) :
    mkOfDifferentiableOn p μ f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ≥0∞) (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f p μ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn p μ f hf hm z = f z :=
  indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ≥0∞) (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f p μ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : mkOfDifferentiableOn p μ f hf hm z = 0 :=
  indicator_of_notMem hz f

instance instZero : Zero (MeasureLpBergmanSpace p μ) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩
instance instAdd : Add (MeasureLpBergmanSpace p μ) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
instance instNeg : Neg (MeasureLpBergmanSpace p μ) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
instance instSub : Sub (MeasureLpBergmanSpace p μ) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
instance instSMulComplex : SMul ℂ (MeasureLpBergmanSpace p μ) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
instance instSMulReal : SMul ℝ (MeasureLpBergmanSpace p μ) where
  smul c f := (c : ℂ) • f

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : MeasureLpBergmanSpace p μ) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : MeasureLpBergmanSpace p μ) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : MeasureLpBergmanSpace p μ) (z : ℂ) :
    (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : MeasureLpBergmanSpace p μ) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : MeasureLpBergmanSpace p μ) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : MeasureLpBergmanSpace p μ) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

instance instAddCommGroup : AddCommGroup (MeasureLpBergmanSpace p μ) :=
  { add_assoc := fun _ _ _ ↦ by ext z _; simp [add_assoc]
    zero_add := fun _ ↦ by ext z _; simp, add_zero := fun _ ↦ by ext z _; simp
    add_comm := fun _ _ ↦ by ext z _; simp [add_comm]
    neg_add_cancel := fun _ ↦ by ext z _; simp
    sub_eq_add_neg := fun _ _ ↦ by ext z _; simp [sub_eq_add_neg]
    nsmul := nsmulRec, zsmul := zsmulRec }

instance instModuleComplex : Module ℂ (MeasureLpBergmanSpace p μ) :=
  { one_smul := fun _ ↦ by ext z _; simp, smul_zero := fun _ ↦ by ext z _; simp
    mul_smul := fun _ _ _ ↦ by ext z _; simp [mul_assoc]
    smul_add := fun _ _ _ ↦ by ext z _; simp [mul_add]
    add_smul := fun _ _ _ ↦ by ext z _; simp [add_mul]
    zero_smul := fun _ ↦ by ext z _; simp }

instance instModuleReal : Module ℝ (MeasureLpBergmanSpace p μ) :=
  { one_smul := fun _ ↦ by ext z _; simp, smul_zero := fun _ ↦ by ext z _; simp
    mul_smul := fun _ _ _ ↦ by ext z _; simp [mul_assoc]
    smul_add := fun _ _ _ ↦ by ext z _; simp
    add_smul := fun _ _ _ ↦ by ext z _; simp [add_mul]
    zero_smul := fun _ ↦ by ext z _; simp }

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (MeasureLpBergmanSpace p μ) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- Reindexing `MeasureLpBergmanSpace p μ` along an equality of exponents `p = q`. -/
@[expose] def cast {q : ℝ≥0∞} (hp : p = q) :
    MeasureLpBergmanSpace p μ ≃ₗ[ℂ] MeasureLpBergmanSpace q μ :=
  { toFun := fun f ↦ ⟨f, f.differentiableOn, hp ▸ f.memLp, f.eq_zero_of_notMem'⟩
    invFun := fun g ↦ ⟨g, g.differentiableOn, hp.symm ▸ g.memLp, g.eq_zero_of_notMem'⟩
    left_inv := fun _ ↦ by ext z _; rfl, right_inv := fun _ ↦ by ext z _; rfl
    map_add' := fun _ _ ↦ by ext z _; rfl, map_smul' := fun _ _ ↦ by ext z _; rfl }

@[simp, grind =] theorem cast_apply {q : ℝ≥0∞} (hp : p = q)
    (f : MeasureLpBergmanSpace p μ) (z : ℂ) : cast hp f z = f z := rfl
@[simp, grind =] theorem cast_symm_apply {q : ℝ≥0∞} (hp : p = q)
    (g : MeasureLpBergmanSpace q μ) (z : ℂ) : (cast hp).symm g z = g z := rfl

end BasicAPI

end MeasureLpBergmanSpace

/-! ### Measure-Weighted $L^2(\mu)$ Bergman Space `MeasureBergmanSpace μ` -/

/-- The measure-weighted Bergman space $L_a^2(\mu)$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (extended by `0` outside `Metric.ball (0 : ℂ) 1`) belonging to
$L^2(\mu)$, realized as `Complex.MeasureLpBergmanSpace 2 μ`. -/
abbrev MeasureBergmanSpace (μ : Measure ℂ) : Type := MeasureLpBergmanSpace 2 μ

namespace MeasureBergmanSpace

section BasicAPI

variable {μ : Measure ℂ}

/-- `FunLike` alias viewing an element of `MeasureBergmanSpace μ` as `ℂ → ℂ`. -/
abbrev instFunLike : FunLike (MeasureBergmanSpace μ) ℂ ℂ := MeasureLpBergmanSpace.instFunLike
@[simp, grind =] theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 μ) (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : MeasureBergmanSpace μ) z = f z := rfl
theorem differentiableOn (f : MeasureBergmanSpace μ) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'
theorem continuousOn (f : MeasureBergmanSpace μ) : ContinuousOn f (ball (0 : ℂ) 1) :=
  MeasureLpBergmanSpace.continuousOn f
theorem analyticOnNhd (f : MeasureBergmanSpace μ) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  MeasureLpBergmanSpace.analyticOnNhd f
theorem memLp (f : MeasureBergmanSpace μ) : MemLp f 2 μ := f.memLp'
@[grind =] theorem apply_of_notMem (f : MeasureBergmanSpace μ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz
@[ext] theorem ext {f g : MeasureBergmanSpace μ} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    f = g := MeasureLpBergmanSpace.ext h

/-- Construct an element of `MeasureBergmanSpace μ` from any holomorphic `L²(μ)` function on
`Metric.ball (0 : ℂ) 1` by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
abbrev mkOfDifferentiableOn (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f 2 μ) :
    MeasureBergmanSpace μ := MeasureLpBergmanSpace.mkOfDifferentiableOn 2 μ f hf hm
theorem mkOfDifferentiableOn_def (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f 2 μ) (z : ℂ) :
    mkOfDifferentiableOn μ f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl
@[grind =] theorem mkOfDifferentiableOn_apply_of_mem (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f 2 μ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn μ f hf hm z = f z := indicator_of_mem hz f
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem (μ : Measure ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f 2 μ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : mkOfDifferentiableOn μ f hf hm z = 0 := indicator_of_notMem hz f

/-- `Zero` alias for `MeasureBergmanSpace μ`. -/
abbrev instZero : Zero (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instZero
/-- `Add` alias for `MeasureBergmanSpace μ`. -/
abbrev instAdd : Add (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instAdd
/-- `Neg` alias for `MeasureBergmanSpace μ`. -/
abbrev instNeg : Neg (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instNeg
/-- `Sub` alias for `MeasureBergmanSpace μ`. -/
abbrev instSub : Sub (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instSub
/-- Complex `SMul` alias for `MeasureBergmanSpace μ`. -/
abbrev instSMulComplex : SMul ℂ (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instSMulComplex
/-- Real `SMul` alias for `MeasureBergmanSpace μ`. -/
abbrev instSMulReal : SMul ℝ (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instSMulReal

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : MeasureBergmanSpace μ) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : MeasureBergmanSpace μ) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : MeasureBergmanSpace μ) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : MeasureBergmanSpace μ) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : MeasureBergmanSpace μ) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : MeasureBergmanSpace μ) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

/-- `AddCommGroup` alias for `MeasureBergmanSpace μ`. -/
abbrev instAddCommGroup : AddCommGroup (MeasureBergmanSpace μ) :=
  MeasureLpBergmanSpace.instAddCommGroup
/-- Complex `Module` alias for `MeasureBergmanSpace μ`. -/
abbrev instModuleComplex : Module ℂ (MeasureBergmanSpace μ) :=
  MeasureLpBergmanSpace.instModuleComplex
/-- Real `Module` alias for `MeasureBergmanSpace μ`. -/
abbrev instModuleReal : Module ℝ (MeasureBergmanSpace μ) := MeasureLpBergmanSpace.instModuleReal
/-- `IsScalarTower ℝ ℂ` alias for `MeasureBergmanSpace μ`. -/
abbrev instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (MeasureBergmanSpace μ) :=
  MeasureLpBergmanSpace.instIsScalarTowerRealComplex

/-- The canonical `ℂ`-linear map embedding `MeasureBergmanSpace μ` into `Lp ℂ 2 μ`. -/
def toLpLinearMap (μ : Measure ℂ) : MeasureBergmanSpace μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

/-- Definitional expansion of `MeasureBergmanSpace.toLpLinearMap`. -/
theorem toLpLinearMap_def (f : MeasureBergmanSpace μ) :
    toLpLinearMap μ f = f.memLp.toLp f := by rfl

/-- `toLpLinearMap μ f` agrees almost everywhere with `f` under `μ`. -/
theorem toLpLinearMap_coeFn_ae (f : MeasureBergmanSpace μ) :
    (toLpLinearMap μ f : ℂ → ℂ) =ᵐ[μ] f := f.memLp.coeFn_toLp

/-- The monomial $z \mapsto z^n$ in `MeasureBergmanSpace μ` (extended by `0` outside
`Metric.ball (0 : ℂ) 1`) for any finite measure `μ`. -/
def monomial (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) : MeasureBergmanSpace μ where
  toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ z ^ n)
  differentiableOn' := (differentiableOn_pow n).congr fun _ hz ↦ indicator_of_mem hz _
  memLp' := MemLp.of_bound
    (((continuous_pow n).aestronglyMeasurable).indicator isOpen_ball.measurableSet) 1 <|
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      · rw [indicator_of_notMem hz, norm_zero]; exact zero_le_one
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz _

/-- Definitional expansion of `MeasureBergmanSpace.monomial`. -/
theorem monomial_def (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) (z : ℂ) :
    monomial μ n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := by rfl

@[simp, grind =] theorem monomial_apply_of_mem (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : monomial μ n z = z ^ n := indicator_of_mem hz _

@[grind =] theorem monomial_apply_of_notMem (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : monomial μ n z = 0 := indicator_of_notMem hz _

end BasicAPI

end MeasureBergmanSpace

/-! ### Reproducing Kernel Hilbert Space Predicate `IsBergmanRKHS` -/

/-- Axiomatic characterization of a finite Borel measure `μ` supported on `Metric.ball (0 : ℂ) 1`
for which the holomorphic `L²(μ)` subspace is a closed reproducing kernel Hilbert space with
unique holomorphic representatives and bounded interior point evaluations. -/
class IsBergmanRKHS (μ : Measure ℂ) : Prop where
  /-- `μ` assigns zero measure to the complement of `Metric.ball (0 : ℂ) 1`. -/
  measure_compl_ball : μ (ball (0 : ℂ) 1)ᶜ = 0
  /-- `μ` is a finite measure. -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- A holomorphic function on `Metric.ball (0 : ℂ) 1` vanishing `μ`-a.e. vanishes identically
  on `Metric.ball (0 : ℂ) 1`. -/
  holomorphic_eqOn_zero_of_ae_zero :
    ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ᵐ z ∂μ, f z = 0) → Set.EqOn f 0 (ball (0 : ℂ) 1)
  /-- The image of holomorphic `L²(μ)` functions in `Lp ℂ 2 μ` is closed. -/
  isClosed_range_toLp :
    IsClosed {u : Lp ℂ 2 μ | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemLp f 2 μ ∧ (u : ℂ → ℂ) =ᵐ[μ] f}
  /-- Point evaluation at every `z ∈ Metric.ball (0 : ℂ) 1` is `L²(μ)`-bounded. -/
  exists_eval_bound :
    ∀ z ∈ ball (0 : ℂ) 1, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball (0 : ℂ) 1) → MemLp f 2 μ →
        ‖f z‖ ^ 2 ≤ C * ∫ w, ‖f w‖ ^ 2 ∂μ

attribute [instance] IsBergmanRKHS.isFiniteMeasure

section BergmanRKHSHelpers

/-- Almost every point with respect to a Bergman RKHS measure `μ` lies in
`Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_of_isBergmanRKHS (μ : Measure ℂ) [IsBergmanRKHS μ] :
    ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff]; exact IsBergmanRKHS.measure_compl_ball

/-- Almost every point with respect to a Bergman RKHS measure `μ` satisfies `‖z‖ < 1`. -/
theorem ae_norm_lt_one_of_isBergmanRKHS (μ : Measure ℂ) [IsBergmanRKHS μ] :
    ∀ᵐ z ∂μ, ‖z‖ < 1 :=
  (ae_mem_ball_of_isBergmanRKHS μ).mono fun _ hz ↦ mem_ball_zero_iff.mp hz

private lemma lp_norm_sq_eq_integral {μ : Measure ℂ} (u : Lp ℂ 2 μ) {f : ℂ → ℂ}
    (hu : (u : ℂ → ℂ) =ᵐ[μ] f) : ‖u‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  refine integral_congr_ae (hu.mono fun w hw ↦ ?_)
  dsimp only
  rw [hw, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

/-- Convenience constructor for `Complex.IsBergmanRKHS`: a finite measure concentrated on
`Metric.ball (0 : ℂ) 1` satisfying the holomorphic `μ`-a.e. identity principle and uniform
pointwise `L²(μ)` bounds on every compact subset `K ⊆ Metric.ball (0 : ℂ) 1` induces a closed
holomorphic subspace of `Lp ℂ 2 μ` and therefore satisfies `IsBergmanRKHS μ`. -/
theorem IsBergmanRKHS.of_compact_eval_bound {μ : Measure ℂ}
    (hcompl : μ (ball (0 : ℂ) 1)ᶜ = 0)
    (hfin : IsFiniteMeasure μ)
    (huniq : ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ᵐ z ∂μ, f z = 0) → Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hcomp : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
        MemLp f 2 μ → ∀ z ∈ K, ‖f z‖ ^ 2 ≤ C * ∫ w, ‖f w‖ ^ 2 ∂μ) :
    IsBergmanRKHS μ where
  measure_compl_ball := hcompl
  isFiniteMeasure := hfin
  holomorphic_eqOn_zero_of_ae_zero := huniq
  isClosed_range_toLp := by
    let S : Set (Lp ℂ 2 μ) := {u : Lp ℂ 2 μ | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemLp f 2 μ ∧ (u : ℂ → ℂ) =ᵐ[μ] f}
    refine isSeqClosed_iff_isClosed.mp fun u x hu hx ↦ ?_
    have hu' : ∀ n : ℕ, ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemLp f 2 μ ∧ ((u n : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] f :=
      fun n ↦ by simpa only [S, mem_ofPred_eq] using hu n
    choose f hf_diff hf_mem hu_ae using hu'
    have hcauchy : CauchySeq u := hx.cauchySeq
    have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
        UniformCauchySeqOn f atTop K := fun K hKsub hK ↦ by
      obtain ⟨C, hC0, hC⟩ := hcomp hK hKsub
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      let δ : ℝ := ε / (Real.sqrt C + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy δ hδ
      refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
      have hbound := hC ((hf_diff m).sub (hf_diff n)) ((hf_mem m).sub (hf_mem n)) z hz
      have hae_mn : ((u m - u n : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] (f m - f n) := by
        filter_upwards [Lp.coeFn_sub (u m) (u n), hu_ae m, hu_ae n] with w hsub hm' hn'
        rw [hsub, Pi.sub_apply, Pi.sub_apply, hm', hn']
      rw [← lp_norm_sq_eq_integral (u m - u n) hae_mn] at hbound
      have hnorm_le : ‖f m z - f n z‖ ≤ Real.sqrt C * ‖u m - u n‖ := by
        have hsq : ‖f m z - f n z‖ ^ 2 ≤ (Real.sqrt C * ‖u m - u n‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC0]; exact hbound
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      rw [dist_eq_norm]
      calc ‖f m z - f n z‖
          ≤ Real.sqrt C * ‖u m - u n‖ := hnorm_le
        _ ≤ (Real.sqrt C + 1) * dist (u m) (u n) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Real.sqrt C + 1) * δ := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
    have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
      ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
        (mem_singleton z)).tendsto_limUnder
    have hloc : TendstoLocallyUniformlyOn f g atTop (ball (0 : ℂ) 1) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
        (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      hloc.differentiableOn (Eventually.of_forall hf_diff) isOpen_ball
    obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    have hball : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := by rw [ae_iff]; exact hcompl
    have hx_ae : (x : ℂ → ℂ) =ᵐ[μ] g := by
      filter_upwards [hns_lim, ae_all_iff.mpr hu_ae, hball] with z hzx hzu hzB
      exact tendsto_nhds_unique hzx
        (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)
    exact ⟨g, hg_diff, (Lp.memLp x).ae_eq hx_ae, hx_ae⟩
  exists_eval_bound := fun z hz ↦ by
    obtain ⟨C, hC0, hC⟩ := hcomp isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨C, hC0, fun f hf hm ↦ hC hf hm z (mem_singleton z)⟩

end BergmanRKHSHelpers

/-! ### Hilbert Space and `RKHS` Structure under `[IsBergmanRKHS μ]` -/

namespace MeasureBergmanSpace

section HilbertAndRKHS

/-- Under `IsBergmanRKHS μ`, the canonical embedding `toLpLinearMap μ` is injective. -/
theorem toLpLinearMap_injective (μ : Measure ℂ) [IsBergmanRKHS μ] :
    Function.Injective (toLpLinearMap μ) := by
  intro f g hfg
  have hae : ∀ᵐ z ∂μ, (f - g : ℂ → ℂ) z = 0 := by
    have hcoe : ((toLpLinearMap μ f : Lp ℂ 2 μ) : ℂ → ℂ) =
        ((toLpLinearMap μ g : Lp ℂ 2 μ) : ℂ → ℂ) := by rw [hfg]
    filter_upwards [toLpLinearMap_coeFn_ae f, toLpLinearMap_coeFn_ae g] with z hf hg
    change f z - g z = 0
    rw [← hf, ← hg, hcoe, sub_self]
  have hzero := IsBergmanRKHS.holomorphic_eqOn_zero_of_ae_zero
    (f.differentiableOn.sub g.differentiableOn) hae
  exact ext fun z hz ↦ sub_eq_zero.mp (hzero hz)

variable {μ : Measure ℂ} [IsBergmanRKHS μ]

/-- `NormedAddCommGroup` structure on `MeasureBergmanSpace μ` induced by `toLpLinearMap μ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MeasureBergmanSpace μ) :=
  NormedAddCommGroup.induced (MeasureBergmanSpace μ) (Lp ℂ 2 μ)
    (toLpLinearMap μ).toAddMonoidHom (toLpLinearMap_injective μ)

/-- Complex `NormedSpace` structure on `MeasureBergmanSpace μ`. -/
instance instNormedSpace : NormedSpace ℂ (MeasureBergmanSpace μ) :=
  NormedSpace.induced ℂ (MeasureBergmanSpace μ) (Lp ℂ 2 μ) (toLpLinearMap μ)

/-- Real `NormedSpace` structure on `MeasureBergmanSpace μ`. -/
instance instNormedSpaceReal : NormedSpace ℝ (MeasureBergmanSpace μ) :=
  NormedSpace.restrictScalars ℝ ℂ (MeasureBergmanSpace μ)

/-- Complex inner product on `MeasureBergmanSpace μ` induced from `Lp ℂ 2 μ`. -/
instance instInner : Inner ℂ (MeasureBergmanSpace μ) where
  inner f g := ⟪toLpLinearMap μ f, toLpLinearMap μ g⟫_ℂ

/-- Complex `InnerProductSpace` structure on `MeasureBergmanSpace μ`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (MeasureBergmanSpace μ) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (toLpLinearMap μ f)
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (toLpLinearMap μ f) (toLpLinearMap μ g)
  add_left f g h := by
    change ⟪toLpLinearMap μ (f + g), toLpLinearMap μ h⟫_ℂ =
      ⟪toLpLinearMap μ f, toLpLinearMap μ h⟫_ℂ + ⟪toLpLinearMap μ g, toLpLinearMap μ h⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g c := by
    change ⟪toLpLinearMap μ (c • f), toLpLinearMap μ g⟫_ℂ =
      starRingEnd ℂ c * ⟪toLpLinearMap μ f, toLpLinearMap μ g⟫_ℂ
    rw [map_smul, inner_smul_left]

variable (μ) in
/-- The canonical linear isometry `MeasureBergmanSpace μ →ₗᵢ[ℂ] Lp ℂ 2 μ`. -/
def toLp : MeasureBergmanSpace μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := toLpLinearMap μ
  norm_map' _ := rfl

/-- Definitional expansion of `MeasureBergmanSpace.toLp`. -/
theorem toLp_def (f : MeasureBergmanSpace μ) : toLp μ f = f.memLp.toLp f := by rfl

/-- `toLp μ f` agrees almost everywhere with `f` under `μ`. -/
theorem toLp_coeFn_ae (f : MeasureBergmanSpace μ) : (toLp μ f : ℂ → ℂ) =ᵐ[μ] f :=
  f.memLp.coeFn_toLp

/-- The squared norm of `f : MeasureBergmanSpace μ` equals `∫ z, ‖f z‖ ^ 2 ∂μ`. -/
theorem norm_sq_eq_integral (f : MeasureBergmanSpace μ) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ :=
  lp_norm_sq_eq_integral (toLp μ f) f.toLp_coeFn_ae

/-- Explicit integral formula for the inner product in `MeasureBergmanSpace μ`. -/
theorem inner_eq_integral (f g : MeasureBergmanSpace μ) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂μ := by
  change ⟪toLp μ f, toLp μ g⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.toLp_coeFn_ae, g.toLp_coeFn_ae] with z hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm, Complex.star_def]

/-- `Set.range (toLp μ)` is precisely the closed holomorphic `L²(μ)` subspace of `Lp ℂ 2 μ`. -/
theorem range_toLp_eq :
    Set.range (toLp μ) = {u : Lp ℂ 2 μ | ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemLp f 2 μ ∧ (u : ℂ → ℂ) =ᵐ[μ] f} := by
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, f.differentiableOn, f.memLp, f.toLp_coeFn_ae⟩
  · rintro ⟨f, hf, hm, hu⟩
    let F : MeasureBergmanSpace μ := mkOfDifferentiableOn μ f hf hm
    refine ⟨F, Lp.ext ?_⟩
    filter_upwards [F.toLp_coeFn_ae, hu, ae_mem_ball_of_isBergmanRKHS μ] with z hF hux hz
    rw [hF, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, hux]

/-- Under `IsBergmanRKHS μ`, `MeasureBergmanSpace μ` is a complete Hilbert space. -/
instance instCompleteSpace : CompleteSpace (MeasureBergmanSpace μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp μ).isometry.uniformContinuous.comp_cauchySeq hf)
  have hclosed : IsClosed (Set.range (toLp μ)) := by
    rw [range_toLp_eq]; exact IsBergmanRKHS.isClosed_range_toLp
  have hu_mem : u ∈ Set.range (toLp μ) :=
    hclosed.mem_of_tendsto hu (Eventually.of_forall fun n ↦ ⟨f n, rfl⟩)
  obtain ⟨F, hF⟩ := hu_mem
  refine ⟨F, ?_⟩
  rw [← hF] at hu
  exact (toLp μ).isometry.tendsto_nhds_iff.mpr hu

/-- Squared pointwise evaluation bound for `f : MeasureBergmanSpace μ` at `z ∈ ball 0 1`. -/
theorem norm_eval_sq_le (f : MeasureBergmanSpace μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖f z‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := IsBergmanRKHS.exists_eval_bound (μ := μ) z hz
  exact ⟨C, hC0, (hC f.differentiableOn f.memLp).trans_eq (by rw [f.norm_sq_eq_integral])⟩

/-- Uniform evaluation constant at `z ∈ Metric.ball (0 : ℂ) 1` on `MeasureBergmanSpace μ`. -/
theorem exists_norm_eval_le (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : MeasureBergmanSpace μ, ‖f z‖ ≤ C * ‖f‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := IsBergmanRKHS.exists_eval_bound (μ := μ) z hz
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg C₀, fun f ↦ ?_⟩
  have hsq : ‖f z‖ ^ 2 ≤ (Real.sqrt C₀ * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₀, f.norm_sq_eq_integral]
    exact hbd f.differentiableOn f.memLp
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

variable (μ) in
/-- Continuous linear point-evaluation functional `f ↦ f z` on `MeasureBergmanSpace μ` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : MeasureBergmanSpace μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (exists_norm_eval_le (μ := μ) z hz).choose
    (exists_norm_eval_le (μ := μ) z hz).choose_spec.2

/-- Definitional expansion of `MeasureBergmanSpace.evalCLM`. -/
theorem evalCLM_def (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    evalCLM μ z hz =
      LinearMap.mkContinuous
        { toFun := fun f ↦ f z
          map_add' := fun f g ↦ add_apply f g z
          map_smul' := fun c f ↦ smul_apply c f z }
        (exists_norm_eval_le (μ := μ) z hz).choose
        (exists_norm_eval_le (μ := μ) z hz).choose_spec.2 := by rfl

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : MeasureBergmanSpace μ) :
    evalCLM μ z hz f = f z := by rfl

/-- Canonical `RKHS` instance on `MeasureBergmanSpace μ` over `ℂ` (with evaluation maps vanishing
outside `Metric.ball (0 : ℂ) 1`), definitionally compatible with `MeasureBergmanSpace.instFunLike`.
-/
instance instRKHS : RKHS ℂ (MeasureBergmanSpace μ) ℂ ℂ where
  coeCLM :=
    { toFun := fun f ↦ (f : ℂ → ℂ)
      map_add' := fun f g ↦ funext fun z ↦ add_apply f g z
      map_smul' := fun c f ↦ funext fun z ↦ smul_apply c f z
      cont := continuous_pi fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · exact (evalCLM μ z hz).continuous
        · have hzero : (fun f : MeasureBergmanSpace μ ↦ f z) = fun _ ↦ 0 :=
            funext fun f ↦ f.apply_of_notMem hz
          rw [hzero]
          exact continuous_const }
  coeCLM_injective := DFunLike.coe_injective

/-- Point evaluation via `RKHS.eval` agrees with function evaluation on `ℂ`. -/
@[grind =]
theorem rkhs_eval_apply (z : ℂ) (f : MeasureBergmanSpace μ) :
    RKHS.eval (MeasureBergmanSpace μ) z f = f z := RKHS.eval_apply z f

/-- `MeasureBergmanSpace μ` is nontrivial under `IsBergmanRKHS μ`, witnessed by `monomial μ 0`. -/
instance instNontrivial : Nontrivial (MeasureBergmanSpace μ) :=
  ⟨⟨monomial μ 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : MeasureBergmanSpace μ ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

end HilbertAndRKHS

end MeasureBergmanSpace

/-! ### Reproducing Bergman Kernel, Uniqueness, and Power-Series Moments -/

section BergmanKernel

/-- Reproducing Bergman kernel `K_μ(z, w)` for a measure `μ` satisfying `IsBergmanRKHS μ`,
given by `RKHS.kernel (MeasureBergmanSpace μ) z w 1` (vanishing automatically outside
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`). -/
def measureBergmanKernelOf (μ : Measure ℂ) [IsBergmanRKHS μ] (z w : ℂ) : ℂ :=
  RKHS.kernel (MeasureBergmanSpace μ) z w 1

/-- Definitional expansion of `Complex.measureBergmanKernelOf`. -/
theorem measureBergmanKernelOf_def (μ : Measure ℂ) [IsBergmanRKHS μ] (z w : ℂ) :
    measureBergmanKernelOf μ z w = RKHS.kernel (MeasureBergmanSpace μ) z w 1 := by rfl

@[simp, grind =]
theorem measureBergmanKernelOf_apply_of_notMem_left (μ : Measure ℂ) [IsBergmanRKHS μ] {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) (w : ℂ) : measureBergmanKernelOf μ z w = 0 := by
  rw [measureBergmanKernelOf_def, ← RKHS.kerFun_apply]
  exact (RKHS.kerFun (MeasureBergmanSpace μ) w 1).apply_of_notMem hz

@[simp, grind =]
theorem measureBergmanKernelOf_apply_of_notMem_right (μ : Measure ℂ) [IsBergmanRKHS μ] (z : ℂ)
    {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) : measureBergmanKernelOf μ z w = 0 := by
  have hker0 : RKHS.kerFun (MeasureBergmanSpace μ) w (1 : ℂ) = 0 := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [RKHS.kerFun_inner, inner_zero_left]
    change ⟪(1 : ℂ), f w⟫_ℂ = 0
    rw [f.apply_of_notMem hw, inner_zero_right]
  rw [measureBergmanKernelOf_def, ← RKHS.kerFun_apply, hker0]
  exact MeasureBergmanSpace.zero_apply z

/-- Reproducing Bergman kernel `measureBergmanKernel μ z w` for an arbitrary measure
`μ : Measure ℂ`, defined as `measureBergmanKernelOf μ z w` when `IsBergmanRKHS μ` holds and `0`
otherwise. -/
def measureBergmanKernel (μ : Measure ℂ) (z w : ℂ) : ℂ :=
  @dite _ (IsBergmanRKHS μ) (Classical.propDecidable _)
    (fun h ↦ @measureBergmanKernelOf μ h z w) (fun _ ↦ 0)

/-- Definitional expansion of `Complex.measureBergmanKernel`. -/
theorem measureBergmanKernel_def (μ : Measure ℂ) (z w : ℂ) :
    measureBergmanKernel μ z w =
      @dite _ (IsBergmanRKHS μ) (Classical.propDecidable _)
        (fun h ↦ @measureBergmanKernelOf μ h z w) (fun _ ↦ 0) := by rfl

/-- When `IsBergmanRKHS μ` holds, `measureBergmanKernel μ` coincides with
`measureBergmanKernelOf μ`. -/
@[simp, grind =]
theorem measureBergmanKernel_eq_measureBergmanKernelOf (μ : Measure ℂ) [h : IsBergmanRKHS μ]
    (z w : ℂ) : measureBergmanKernel μ z w = measureBergmanKernelOf μ z w := by
  rw [measureBergmanKernel_def, dite_eq_left]

/-- When `¬ IsBergmanRKHS μ`, `measureBergmanKernel μ z w = 0`. -/
@[simp]
theorem measureBergmanKernel_of_not_isBergmanRKHS {μ : Measure ℂ} (h : ¬ IsBergmanRKHS μ)
    (z w : ℂ) : measureBergmanKernel μ z w = 0 := by
  rw [measureBergmanKernel_def, dite_eq_right]; exact h

@[simp, grind =]
theorem measureBergmanKernel_of_notMem_left (μ : Measure ℂ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1)
    (w : ℂ) : measureBergmanKernel μ z w = 0 := by
  classical
  by_cases h : IsBergmanRKHS μ
  · rw [measureBergmanKernel_eq_measureBergmanKernelOf,
      measureBergmanKernelOf_apply_of_notMem_left _ hz]
  · rw [measureBergmanKernel_of_not_isBergmanRKHS h]

@[simp, grind =]
theorem measureBergmanKernel_of_notMem_right (μ : Measure ℂ) (z : ℂ) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) : measureBergmanKernel μ z w = 0 := by
  classical
  by_cases h : IsBergmanRKHS μ
  · rw [measureBergmanKernel_eq_measureBergmanKernelOf,
      measureBergmanKernelOf_apply_of_notMem_right _ _ hw]
  · rw [measureBergmanKernel_of_not_isBergmanRKHS h]

/-- Predicate asserting that `K : ℂ → ℂ → ℂ` agrees on
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1` with the Bergman reproducing kernel of some
measure `μ` satisfying `IsBergmanRKHS μ`. -/
def IsBergmanKernel (K : ℂ → ℂ → ℂ) : Prop :=
  ∃ (μ : Measure ℂ), IsBergmanRKHS μ ∧
    ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, measureBergmanKernel μ z w = K z w

/-- Definitional expansion of `Complex.IsBergmanKernel`. -/
theorem isBergmanKernel_def (K : ℂ → ℂ → ℂ) :
    IsBergmanKernel K = (∃ (μ : Measure ℂ), IsBergmanRKHS μ ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, measureBergmanKernel μ z w = K z w) := by rfl

/-- Characterization of `Complex.IsBergmanKernel`. -/
@[simp, grind =]
theorem isBergmanKernel_iff (K : ℂ → ℂ → ℂ) :
    IsBergmanKernel K ↔ ∃ (μ : Measure ℂ), IsBergmanRKHS μ ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, measureBergmanKernel μ z w = K z w := by
  exact Iff.rfl

private lemma kerFun_apply_eq_measureBergmanKernel {μ : Measure ℂ} [IsBergmanRKHS μ]
    (w z : ℂ) :
    (RKHS.kerFun (MeasureBergmanSpace μ) w 1) z = measureBergmanKernel μ z w := by
  rw [measureBergmanKernel_eq_measureBergmanKernelOf, measureBergmanKernelOf_def,
    ← RKHS.kerFun_apply]

private lemma measureBergmanKernel_eq_inner_kerFun {μ : Measure ℂ} [IsBergmanRKHS μ]
    (z w : ℂ) :
    measureBergmanKernel μ z w =
      ⟪RKHS.kerFun (MeasureBergmanSpace μ) z 1,
        RKHS.kerFun (MeasureBergmanSpace μ) w 1⟫_ℂ := by
  rw [measureBergmanKernel_eq_measureBergmanKernelOf, measureBergmanKernelOf_def]
  have hker := RKHS.kerFun_inner (H := MeasureBergmanSpace μ) z (1 : ℂ)
    (RKHS.kerFun (MeasureBergmanSpace μ) w 1)
  have heval : (RKHS.kerFun (MeasureBergmanSpace μ) w 1) z =
      RKHS.kernel (MeasureBergmanSpace μ) z w 1 :=
    RKHS.kerFun_apply (H := MeasureBergmanSpace μ) w 1 z
  rw [heval] at hker
  have h1 : (⟪(1 : ℂ), RKHS.kernel (MeasureBergmanSpace μ) z w 1⟫_ℂ : ℂ) =
      RKHS.kernel (MeasureBergmanSpace μ) z w 1 := by
    simp [RCLike.inner_apply]
  exact (hker.trans h1).symm

/-- Hermitian symmetry `measureBergmanKernel μ w z = star (measureBergmanKernel μ z w)`. -/
theorem measureBergmanKernel_conj_symm (μ : Measure ℂ) (z w : ℂ) :
    measureBergmanKernel μ w z = star (measureBergmanKernel μ z w) := by
  classical
  by_cases hμ : IsBergmanRKHS μ
  · rw [measureBergmanKernel_eq_inner_kerFun w z,
      measureBergmanKernel_eq_inner_kerFun z w, ← inner_conj_symm, Complex.star_def]
  · simp [hμ]

/-- For any `w : ℂ`, `z ↦ measureBergmanKernel μ z w` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_measureBergmanKernel_left {μ : Measure ℂ} [IsBergmanRKHS μ] (w : ℂ) :
    DifferentiableOn ℂ (fun z ↦ measureBergmanKernel μ z w) (ball (0 : ℂ) 1) :=
  (RKHS.kerFun (MeasureBergmanSpace μ) w 1).differentiableOn.congr fun z _ ↦
    (kerFun_apply_eq_measureBergmanKernel w z).symm

/-- For any `w : ℂ`, `z ↦ measureBergmanKernel μ z w` belongs to `L²(μ)`. -/
theorem memLp_measureBergmanKernel_left {μ : Measure ℂ} [IsBergmanRKHS μ] (w : ℂ) :
    MemLp (fun z ↦ measureBergmanKernel μ z w) 2 μ :=
  (RKHS.kerFun (MeasureBergmanSpace μ) w 1).memLp.ae_eq
    (Eventually.of_forall (kerFun_apply_eq_measureBergmanKernel w))

/-- **Reproducing property of the Bergman kernel** for elements of `MeasureBergmanSpace μ`:
`f w = ∫ z, f z * star (measureBergmanKernel μ z w) ∂μ`. -/
theorem integral_mul_star_measureBergmanKernel {μ : Measure ℂ} [IsBergmanRKHS μ]
    (f : MeasureBergmanSpace μ) (w : ℂ) :
    ∫ z, f z * star (measureBergmanKernel μ z w) ∂μ = f w := by
  let kw : MeasureBergmanSpace μ := RKHS.kerFun (MeasureBergmanSpace μ) w 1
  have hrep : ⟪kw, f⟫_ℂ = f w := by
    have hk := RKHS.kerFun_inner (H := MeasureBergmanSpace μ) w (1 : ℂ) f
    have h1 : (⟪(1 : ℂ), f w⟫_ℂ : ℂ) = f w := by simp [RCLike.inner_apply]
    exact hk.trans h1
  rw [← hrep, MeasureBergmanSpace.inner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [kw]
  rw [kerFun_apply_eq_measureBergmanKernel w z, mul_comm]

/-- **Reproducing property of the Bergman kernel** for any holomorphic `f` in `L²(μ)`:
`∫ z, f z * star (measureBergmanKernel μ z w) ∂μ = f w` for all `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem integral_mul_star_measureBergmanKernel_of_differentiableOn {μ : Measure ℂ} [IsBergmanRKHS μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f 2 μ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ z, f z * star (measureBergmanKernel μ z w) ∂μ = f w := by
  let F : MeasureBergmanSpace μ := MeasureBergmanSpace.mkOfDifferentiableOn μ f hf hm
  have hF := integral_mul_star_measureBergmanKernel F w
  rw [MeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw] at hF
  rw [← hF]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_of_isBergmanRKHS μ] with z hz
  rw [MeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]

/-- **Conjugate reproducing property**: `∫ z, measureBergmanKernel μ w z * f z ∂μ = f w`. -/
theorem integral_measureBergmanKernel_mul {μ : Measure ℂ} [IsBergmanRKHS μ]
    (f : MeasureBergmanSpace μ) (w : ℂ) :
    ∫ z, measureBergmanKernel μ w z * f z ∂μ = f w := by
  have h := integral_mul_star_measureBergmanKernel f w
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [measureBergmanKernel_conj_symm μ z w, mul_comm]

/-- **Riesz uniqueness of the Bergman reproducing kernel**: any function `z ↦ k z w` that is
holomorphic on `Metric.ball (0 : ℂ) 1`, belongs to `L²(μ)`, and reproduces evaluation at `w : ℂ`
via `f w = ∫ z, f z * star (k z w) ∂μ` coincides with `measureBergmanKernel μ · w` on
`Metric.ball (0 : ℂ) 1`. -/
theorem measureBergmanKernel_eq_of_mem_of_reproducing {μ : Measure ℂ} [IsBergmanRKHS μ]
    {k : ℂ → ℂ → ℂ} (w : ℂ)
    (hk_diff : DifferentiableOn ℂ (fun z ↦ k z w) (ball (0 : ℂ) 1))
    (hk_mem : MemLp (fun z ↦ k z w) 2 μ)
    (hk_rep : ∀ ⦃f : MeasureBergmanSpace μ⦄, f w = ∫ z, f z * star (k z w) ∂μ) :
    ∀ z ∈ ball (0 : ℂ) 1, measureBergmanKernel μ z w = k z w := by
  let K₀ : MeasureBergmanSpace μ := RKHS.kerFun (MeasureBergmanSpace μ) w 1
  let K₁ : MeasureBergmanSpace μ := MeasureBergmanSpace.mkOfDifferentiableOn μ
    (fun z ↦ k z w) hk_diff hk_mem
  have hK : K₁ = K₀ := by
    refine ext_inner_right ℂ fun f ↦ ?_
    have h1 : ⟪K₁, f⟫_ℂ = f w := by
      rw [MeasureBergmanSpace.inner_eq_integral, hk_rep]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_ball_of_isBergmanRKHS μ] with z hz
      rw [MeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, mul_comm]
    have h0 : ⟪K₀, f⟫_ℂ = f w := by
      rw [MeasureBergmanSpace.inner_eq_integral, ← integral_mul_star_measureBergmanKernel f w]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [K₀]
      rw [kerFun_apply_eq_measureBergmanKernel w z, mul_comm]
    exact h1.trans h0.symm
  intro z hz
  have hz' := congrArg (fun g : MeasureBergmanSpace μ ↦ g z) hK
  rw [MeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
    kerFun_apply_eq_measureBergmanKernel w z] at hz'
  exact hz'.symm

/-- On the diagonal `z ∈ Metric.ball (0 : ℂ) 1`, `(measureBergmanKernel μ z z).re > 0`. -/
theorem re_measureBergmanKernel_self_pos {μ : Measure ℂ} [IsBergmanRKHS μ]
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (measureBergmanKernel μ z z).re := by
  let kz : MeasureBergmanSpace μ := RKHS.kerFun (MeasureBergmanSpace μ) z 1
  have hne : kz ≠ 0 := fun h0 ↦ by
    have h1 : ⟪kz, MeasureBergmanSpace.monomial μ 0⟫_ℂ = 1 := by
      rw [MeasureBergmanSpace.inner_eq_integral]
      have hrep := integral_mul_star_measureBergmanKernel (MeasureBergmanSpace.monomial μ 0) z
      simp only [MeasureBergmanSpace.monomial_apply_of_mem _ _ hz, pow_zero] at hrep
      rw [← hrep]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only [kz]
      rw [kerFun_apply_eq_measureBergmanKernel z w, mul_comm]
    rw [h0, inner_zero_left] at h1
    exact zero_ne_one h1
  rw [measureBergmanKernel_eq_inner_kerFun z z, ← RCLike.re_eq_complex_re,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact pow_pos (norm_pos_iff.mpr hne) 2

end BergmanKernel

/-! ### General Power-Series Diagonal Moment Theorem -/

section PowerSeriesMoment

private lemma hasFPowerSeriesOnBall_of_coeff_bound {a : ℕ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hbd : ∀ k : ℕ, ‖a k‖ * R ^ k ≤ M) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R) := by
  let r₀ : ℝ≥0 := ⟨R, hR.le⟩
  have hr₀ : (r₀ : ℝ≥0∞) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR.le).symm
  rw [← hr₀]
  refine ⟨?_, ENNReal.coe_pos.mpr (NNReal.coe_pos.mpr hR), fun {y} hy ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ M fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hbd k
  · rw [zero_add]
    have hy_norm : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
      exact_mod_cast hy
    have hsumm : Summable (fun k : ℕ ↦ ‖a k * y ^ k‖) := by
      have hq : ‖y‖ / R < 1 := (div_lt_one hR).mpr hy_norm
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg y) hR.le) hq).mul_left (max M 0))
      rw [norm_mul, norm_pow]
      calc ‖a k‖ * ‖y‖ ^ k
          = (‖a k‖ * R ^ k) * (‖y‖ / R) ^ k := by
            rw [div_pow]; field_simp [hR.ne']
        _ ≤ max M 0 * (‖y‖ / R) ^ k :=
            mul_le_mul_of_nonneg_right ((hbd k).trans (le_max_left M 0)) (by positivity)
    exact (Summable.of_norm hsumm).hasSum.congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma hasFPowerSeriesAt_pow (n : ℕ) :
    HasFPowerSeriesAt (fun z : ℂ ↦ z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ if k = n then (1 : ℂ) else 0) 0 := by
  refine ⟨(1 : ℝ≥0∞), ?_, zero_lt_one, fun {y} _ ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    split_ifs <;> simp
  · rw [zero_add]
    have hfin : (fun k : ℕ ↦
        (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ ↦ if k = n then (1 : ℂ) else 0) k)
          (fun _ ↦ y)) = fun k ↦ if k = n then y ^ n else 0 := by
      ext k
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      split_ifs with hk
      · subst hk; rw [one_mul]
      · rw [zero_mul]
    rw [hfin]
    exact hasSum_ite_eq n (y ^ n)

/-- **General power-series diagonal moment theorem**: if `IsBergmanRKHS μ` and the Bergman kernel
`measureBergmanKernel μ z w` admits a power-series expansion `∑' n, c n * (z * star w) ^ n` on
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1` with real coefficients `c : ℕ → ℝ`, then
`c n * ∫ w : ℂ, ‖w‖ ^ (2 * n) ∂μ = 1` for every `n : ℕ`. -/
theorem integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum {μ : Measure ℂ} [IsBergmanRKHS μ]
    {c : ℕ → ℝ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (c n : ℂ) * (z * star w) ^ n) (measureBergmanKernel μ z w)) (n : ℕ) :
    c n * ∫ w : ℂ, ‖w‖ ^ (2 * n) ∂μ = 1 := by
  let f : MeasureBergmanSpace μ := MeasureBergmanSpace.monomial μ n
  have hcoeff_bd : ∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |c k| * r ^ k ≤ M := fun {r} hr0 hr1 ↦ by
    let u : ℂ := (Real.sqrt r : ℂ)
    have hu_mem : u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (Real.sqrt_nonneg r)]
      exact (Real.sqrt_lt' one_pos).mpr (by simpa using hr1)
    have hustar : u * star u = (r : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]
    have hlim : Tendsto (fun k : ℕ ↦ ‖(c k : ℂ) * (r : ℂ) ^ k‖) atTop (𝓝 0) := by
      have hs := (hsum u hu_mem u hu_mem).summable.tendsto_atTop_zero.norm
      simpa only [hustar, norm_zero] using hs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    let M : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k ↦ |c k| * r ^ k)
    refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k < N + 1
    · exact (Finset.le_sup' (fun j ↦ |c j| * r ^ j) (Finset.mem_range.mpr hk)).trans
        (le_max_right _ _)
    · have hlt := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hr0] at hlt
      exact hlt.le.trans (le_max_left _ _)
  let a : ℕ → ℂ := fun k ↦ (c k : ℂ) * ∫ w, (star w) ^ k * f w ∂μ
  have hpow_eq : ∀ z ∈ ball (0 : ℂ) (1 / 2), z ^ n = ∑' k : ℕ, a k * z ^ k := fun z hz ↦ by
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    have hrep := integral_measureBergmanKernel_mul f z
    dsimp only [f] at hrep
    rw [MeasureBergmanSpace.monomial_apply_of_mem _ _ hz1] at hrep
    let r : ℝ := (1 + ‖z‖) / 2
    have hr0 : 0 < r := by positivity
    have hzr : ‖z‖ < r := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
      dsimp [r]; linarith
    have hr1 : r < 1 := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
      dsimp [r]; linarith
    obtain ⟨M, hM0, hM⟩ := hcoeff_bd hr0 hr1
    let F : ℕ → ℂ → ℂ := fun k w ↦ (c k : ℂ) * (z * star w) ^ k * f w
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ by
      have hmeas_ball : AEStronglyMeasurable
          ((ball (0 : ℂ) 1).indicator fun w ↦ (c k : ℂ) * (z * star w) ^ k * w ^ n) μ := by
        refine (Continuous.aestronglyMeasurable ?_).indicator isOpen_ball.measurableSet
        fun_prop
      refine hmeas_ball.congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · simp [F, f, hw]
      · simp [F, f, hw]
    have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
      refine Integrable.of_bound (hF_meas k) (|c k| * ‖z‖ ^ k) (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
        dsimp only [F, f]
        rw [MeasureBergmanSpace.monomial_apply_of_mem _ _ hw]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_star]
        calc |c k| * (‖z‖ * ‖w‖) ^ k * ‖w‖ ^ n
            ≤ |c k| * (‖z‖ * 1) ^ k * 1 ^ n := by gcongr
          _ = |c k| * ‖z‖ ^ k := by simp
      · simp only [F, f, MeasureBergmanSpace.monomial_apply_of_notMem _ _ hw, mul_zero,
          norm_zero]
        exact mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
    have hF_norm_bd : ∀ k : ℕ, ∫ w, ‖F k w‖ ∂μ ≤ (μ.real univ * M) * (‖z‖ / r) ^ k := fun k ↦ by
      have hpt : ∀ w : ℂ, ‖F k w‖ ≤ M * (‖z‖ / r) ^ k := fun w ↦ by
        by_cases hw : w ∈ ball (0 : ℂ) 1
        · have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
          dsimp only [F, f]
          rw [MeasureBergmanSpace.monomial_apply_of_mem _ _ hw]
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_star]
          calc |c k| * (‖z‖ * ‖w‖) ^ k * ‖w‖ ^ n
              ≤ |c k| * (‖z‖ * 1) ^ k * 1 ^ n := by gcongr
            _ = (|c k| * r ^ k) * (‖z‖ / r) ^ k := by
                have hdiv : r ^ k * (‖z‖ / r) ^ k = ‖z‖ ^ k := by
                  rw [← mul_pow, mul_div_cancel₀ _ hr0.ne']
                rw [mul_one, one_pow, mul_one, mul_assoc, hdiv]
            _ ≤ M * (‖z‖ / r) ^ k := mul_le_mul_of_nonneg_right (hM k) (by positivity)
        · simp only [F, f, MeasureBergmanSpace.monomial_apply_of_notMem _ _ hw, mul_zero,
            norm_zero]
          exact mul_nonneg hM0 (by positivity)
      calc ∫ w, ‖F k w‖ ∂μ
          ≤ ∫ _w, M * (‖z‖ / r) ^ k ∂μ :=
            integral_mono (hF_int k).norm (integrable_const _) hpt
        _ = (μ.real univ * M) * (‖z‖ / r) ^ k := by
            rw [integral_const, smul_eq_mul]; ring
    have hF_sum : Summable (fun k : ℕ ↦ ∫ w, ‖F k w‖ ∂μ) :=
      Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_bd
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr0.le)
          ((div_lt_one hr0).mpr hzr)).mul_left (μ.real univ * M))
    have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    have hkernel_sum : (fun w : ℂ ↦ ∑' k : ℕ, F k w) =ᵐ[μ]
        (fun w : ℂ ↦ measureBergmanKernel μ z w * f w) := by
      filter_upwards [ae_mem_ball_of_isBergmanRKHS μ] with w hw
      have hts := ((hsum z hz1 w hw).mul_right (f w)).tsum_eq
      simpa only [F, mul_assoc] using hts
    rw [integral_congr_ae hkernel_sum] at hswap
    have hswap' : ∑' k : ℕ, ∫ w, F k w ∂μ = z ^ n := by rw [← hswap, hrep]
    rw [← hswap']
    refine tsum_congr fun k ↦ ?_
    have hFk : (fun w : ℂ ↦ F k w) = fun w ↦ ((c k : ℂ) * z ^ k) * ((star w) ^ k * f w) := by
      funext w; dsimp only [F]; rw [mul_pow]; ring
    rw [hFk, integral_const_mul]
    dsimp only [a]; ring
  obtain ⟨M₀, hM₀, hbd₀⟩ := hcoeff_bd (r := 3 / 4) (by norm_num) (by norm_num)
  have ha_bd : ∀ k : ℕ, ‖a k‖ * (1 / 2 : ℝ) ^ k ≤ M₀ * μ.real univ := fun k ↦ by
    have hint_le : ‖∫ w, (star w) ^ k * f w ∂μ‖ ≤ μ.real univ := by
      calc ‖∫ w, (star w) ^ k * f w ∂μ‖
          ≤ ∫ w, ‖(star w) ^ k * f w‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _w, (1 : ℝ) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
            by_cases hw : w ∈ ball (0 : ℂ) 1
            · dsimp only [f]
              rw [MeasureBergmanSpace.monomial_apply_of_mem _ _ hw, norm_mul, norm_pow,
                norm_star, norm_pow, ← pow_add]
              exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
            · simp [f, hw]
        _ = μ.real univ := by simp
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc ‖a k‖ * (1 / 2 : ℝ) ^ k
        = |c k| * ‖∫ w, (star w) ^ k * f w ∂μ‖ * (1 / 2 : ℝ) ^ k := by
          simp [a, Real.norm_eq_abs]
      _ ≤ |c k| * μ.real univ * (3 / 4 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)) hpow_le (by positivity)
            (mul_nonneg (abs_nonneg _) MeasureTheory.measureReal_nonneg)
      _ = (|c k| * (3 / 4 : ℝ) ^ k) * μ.real univ := by ring
      _ ≤ M₀ * μ.real univ := mul_le_mul_of_nonneg_right (hbd₀ k) MeasureTheory.measureReal_nonneg
  have hser := (hasFPowerSeriesOnBall_of_coeff_bound (a := a) (R := 1 / 2) (M := M₀ * μ.real univ)
    (by norm_num) ha_bd).hasFPowerSeriesAt
  have hev : (fun z : ℂ ↦ z ^ n) =ᶠ[𝓝 0] (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    exact hpow_eq z hz
  have hfm := (hasFPowerSeriesAt_pow n).eq_formalMultilinearSeries_of_eventually hser hev
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at hfm
  have han : a n = 1 := by
    have := congrFun hfm.symm n
    simpa only [↓reduceIte] using this
  have hInt : ∫ w : ℂ, (star w) ^ n * f w ∂μ = ((∫ w : ℂ, ‖w‖ ^ (2 * n) ∂μ : ℝ) : ℂ) := by
    have hcongr : (fun w : ℂ ↦ (star w) ^ n * f w) =ᵐ[μ]
        (fun w : ℂ ↦ ((‖w‖ ^ (2 * n) : ℝ) : ℂ)) := by
      filter_upwards [ae_mem_ball_of_isBergmanRKHS μ] with w hw
      dsimp only [f]
      rw [MeasureBergmanSpace.monomial_apply_of_mem _ _ hw, ← mul_pow, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul]
    rw [integral_congr_ae hcongr, integral_complex_ofReal]
  dsimp only [a] at han
  rw [hInt, ← Complex.ofReal_mul] at han
  exact Complex.ofReal_injective han

/-- Under the hypotheses of `integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum`, the real
Taylor coefficients satisfy `Tendsto c atTop atTop`. -/
theorem tendsto_atTop_of_measureBergmanKernel_eq_tsum {μ : Measure ℂ} [IsBergmanRKHS μ] {c : ℕ → ℝ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (c n : ℂ) * (z * star w) ^ n) (measureBergmanKernel μ z w)) :
    Tendsto c atTop atTop := by
  let I : ℕ → ℝ := fun n ↦ ∫ w : ℂ, ‖w‖ ^ (2 * n) ∂μ
  have hId : ∀ n : ℕ, c n * I n = 1 := fun n ↦
    integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum hsum n
  have hIpos : ∀ n : ℕ, 0 < I n := fun n ↦ by
    have hne : I n ≠ 0 := fun h0 ↦ by
      have h1 := hId n; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact lt_of_le_of_ne (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) hne.symm
  have hc_eq : c = fun n ↦ (I n)⁻¹ := by
    ext n; exact eq_inv_of_mul_eq_one_left (hId n)
  have hI_tend : Tendsto I atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _w : ℂ, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (continuous_norm.pow (2 * n)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_norm_lt_one_of_isBergmanRKHS μ] with w hw
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)]
      exact pow_le_one₀ (norm_nonneg w) hw.le
    · filter_upwards [ae_norm_lt_one_of_isBergmanRKHS μ] with w hw
      have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖w‖) hsq
      simpa only [pow_mul] using ht
  have hI_nhds : Tendsto I atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within I hI_tend
      (Eventually.of_forall fun n ↦ hIpos n)
  rw [hc_eq]
  exact Tendsto.inv_tendsto_nhdsGT_zero hI_nhds

end PowerSeriesMoment

/-! ### Classical Unweighted Bergman Space `diskAreaMeasure` -/

section ClassicalBergman

/-- `Complex.diskAreaMeasure` satisfies `Complex.IsBergmanRKHS`. -/
instance instIsBergmanRKHSDiskAreaMeasure : IsBergmanRKHS diskAreaMeasure := by
  refine IsBergmanRKHS.of_compact_eval_bound ?_ inferInstance ?_ ?_
  · simpa [compl_def] using ae_iff.mp ae_mem_ball_diskAreaMeasure
  · intro f hf hae
    rw [diskAreaMeasure_def] at hae
    have hae' := Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hae
    exact Measure.eqOn_open_of_ae_eq hae' isOpen_ball hf.continuousOn continuousOn_const
  · intro K hK hKsub
    have : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨C, hC0, hC⟩ := DiskBergmanSpace.exists_norm_eval_le_on_compact (p := 2) hK hKsub
    refine ⟨C ^ 2, sq_nonneg C, fun f hf hm z hz ↦ ?_⟩
    let hm2 : MemLp f (ENNReal.ofReal 2) diskAreaMeasure := by simpa using hm
    let F : DiskBergmanSpace 2 := DiskBergmanSpace.mkOfDifferentiableOn 2 f hf hm2
    have hFz := hC F z hz
    rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ (hKsub hz)] at hFz
    have hnorm2 : ‖F‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂diskAreaMeasure := by
      have hrp : ‖F‖ ^ (2 : ℝ) = ∫ w, ‖F w‖ ^ (2 : ℝ) ∂diskAreaMeasure := F.norm_rpow_eq_integral
      simp only [Real.rpow_two] at hrp
      rw [hrp]
      refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
      simp only [F, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]
    have hsq : ‖f z‖ ^ 2 ≤ (C * ‖F‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hFz 2
    rw [mul_pow, hnorm2] at hsq
    exact hsq

private lemma hasSum_one_sub_sq_inv {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x ^ n) (((1 - x) ^ 2)⁻¹) := by
  have hps := one_div_one_sub_sq_hasFPowerSeriesOnBall_zero
  have hx' : x ∈ eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hx
  have hs := hps.hasSum hx'
  rw [zero_add, one_div] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma summable_norm_taylorCoeff_mul_pow {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0‖ * r ^ n) := by
  let r' : ℝ := (1 + r) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'1 : r' < 1 := by dsimp [r']; linarith
  have hsub : sphere (0 : ℂ) r' ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr'1
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r').exists_bound_of_continuousOn
    (hh.continuousOn.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg (h (r' : ℂ))).trans (hM (r' : ℂ) (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg hr'0.le]))
  have hdiff : DiffContOnCl ℂ h (ball (0 : ℂ) r') :=
    ⟨hh.mono (ball_subset_ball hr'1.le),
      hh.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'1))⟩
  have hbd : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0‖ * r ^ n ≤
      M * (r / r') ^ n := fun n ↦ by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (R := r') (C := M)
      hr'0 hdiff fun w hw ↦ hM w hw
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
    calc (n.factorial : ℝ)⁻¹ * (‖iteratedDeriv n h 0‖ * r ^ n)
        ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial * M / r' ^ n) * r ^ n) := by gcongr
      _ = ((n.factorial : ℝ)⁻¹ * n.factorial) * M * (r ^ n / r' ^ n) := by ring
      _ = M * (r / r') ^ n := by
          have hdiv : r ^ n / r' ^ n = (r / r') ^ n := (div_pow r r' n).symm
          rw [inv_mul_cancel₀ hfac.ne', one_mul, hdiv]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd
    ((summable_geometric_of_lt_one (div_nonneg hr0 hr'0.le)
      ((div_lt_one hr'0).mpr hrr')).mul_left M)

private lemma circleAverage_star_pow_mul_pow (m n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    Real.circleAverage (fun z : ℂ ↦ (star z) ^ n * z ^ m) 0 ρ =
      if m = n then ((ρ ^ (2 * n) : ℝ) : ℂ) else 0 := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp only [Real.circleAverage_zero, star_zero]
    rcases m with _ | m <;> rcases n with _ | n <;> simp
  · rw [Real.circleAverage_def]
    have hpt : ∀ θ : ℝ,
        star (circleMap 0 ρ θ) ^ n * circleMap 0 ρ θ ^ m =
          ((ρ ^ (n + m) : ℝ) : ℂ) *
            Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I)) := by
      intro θ
      have hstar_ρ : star (ρ : ℂ) = (ρ : ℂ) := by simp
      have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      simp only [circleMap, zero_add, mul_pow, star_mul', hstar_ρ, hexp]
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      rw [show ((ρ : ℂ) ^ n * Complex.exp (n * -(θ * Complex.I))) *
            ((ρ : ℂ) ^ m * Complex.exp (m * (θ * Complex.I))) =
          ((ρ : ℂ) ^ n * (ρ : ℂ) ^ m) *
            (Complex.exp (n * -(θ * Complex.I)) * Complex.exp (m * (θ * Complex.I))) by ring,
        ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    split_ifs with hmn
    · subst hmn
      simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, ← two_mul]
      push_cast; field_simp [Real.two_pi_pos.ne']
    · have hmn_int : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hmn)
      have hmn_c : ((m : ℤ) - (n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hmn_int
      have hne : ((m : ℤ) - (n : ℤ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero hmn_c Complex.I_ne_zero
      have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
        have heq : (fun θ : ℝ ↦ Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I))) =
            (fun θ : ℝ ↦ Complex.exp ((((m : ℤ) - (n : ℤ) : ℂ) * Complex.I) * θ)) := by
          funext θ; congr 1; ring
        rw [heq, integral_exp_mul_complex hne]
        have hper : Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
            1 := by
          rw [show ((m : ℤ) - (n : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
      rw [hint0, mul_zero, smul_zero]

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `0 < ρ < 1`, the circle average of
`(star z) ^ n * f z` on radius `ρ` extracts the `n`-th Taylor coefficient times `ρ ^ (2 * n)`. -/
theorem circleAverage_star_pow_mul_holomorphic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    Real.circleAverage (fun z ↦ (star z) ^ n * f z) 0 ρ =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * ((ρ ^ (2 * n) : ℝ) : ℂ) := by
  let a : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  have hsumm_a : Summable (fun m : ℕ ↦ ‖a m‖ * ρ ^ m) :=
    summable_norm_taylorCoeff_mul_pow hf hρ0.le hρ1
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G : ℕ → ℝ → ℂ := fun m θ ↦
    (star (circleMap 0 ρ θ)) ^ n * (a m * (circleMap 0 ρ θ) ^ m)
  have hG_int : ∀ m : ℕ, Integrable (G m) ν := fun m ↦
    ((by fun_prop : Continuous (G m)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hG_bd : ∀ m : ℕ, ∫ θ, ‖G m θ‖ ∂ν ≤ (2 * Real.pi * ρ ^ n) * (‖a m‖ * ρ ^ m) := fun m ↦ by
    have hpt : ∀ θ : ℝ, ‖G m θ‖ = ρ ^ n * (‖a m‖ * ρ ^ m) := fun θ ↦ by
      dsimp only [G]
      rw [norm_mul, norm_pow, Complex.star_def, Complex.norm_conj, norm_circleMap_zero,
        abs_of_pos hρ0, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hρ0]
    have hint_pt : ∫ θ, ‖G m θ‖ ∂ν = ∫ _θ, ρ ^ n * (‖a m‖ * ρ ^ m) ∂ν :=
      integral_congr_ae (Eventually.of_forall hpt)
    dsimp only [ν] at hint_pt ⊢
    rw [hint_pt, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
    exact le_of_eq (by ring)
  have hG_sum : Summable (fun m : ℕ ↦ ∫ θ, ‖G m θ‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_bd
      (hsumm_a.mul_left _)
  have hswap := (integral_tsum_of_summable_integral_norm hG_int hG_sum).symm
  have hsum_eq : (fun θ : ℝ ↦ ∑' m : ℕ, G m θ) =
      fun θ : ℝ ↦ (star (circleMap 0 ρ θ)) ^ n * f (circleMap 0 ρ θ) := by
    ext θ
    have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
    have hts : HasSum (fun m : ℕ ↦ G m θ)
        (star (circleMap 0 ρ θ) ^ n * f (circleMap 0 ρ θ)) :=
      ((Complex.hasSum_taylorSeries_on_ball hf hmem).mul_left
        (star (circleMap 0 ρ θ) ^ n)).congr_fun fun m ↦ by
          dsimp only [G, a]; simp only [sub_zero, smul_eq_mul]; ring
    exact hts.tsum_eq
  rw [hsum_eq] at hswap
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (2 * Real.pi)⁻¹ • ∫ θ, (star (circleMap 0 ρ θ)) ^ n * f (circleMap 0 ρ θ) ∂ν = _
  rw [hswap]
  have hterm : ∀ m : ℕ, (2 * Real.pi)⁻¹ • ∫ θ, G m θ ∂ν =
      if m = n then a n * ((ρ ^ (2 * n) : ℝ) : ℂ) else 0 := fun m ↦ by
    have hG_eq : (fun θ : ℝ ↦ G m θ) =
        fun θ : ℝ ↦ a m * ((star (circleMap 0 ρ θ)) ^ n * (circleMap 0 ρ θ) ^ m) := by
      ext θ; dsimp only [G]; ring
    rw [hG_eq, integral_const_mul, Complex.real_smul, mul_left_comm, ← Complex.real_smul,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change a m * Real.circleAverage (fun z : ℂ ↦ (star z) ^ n * z ^ m) 0 ρ = _
    rw [circleAverage_star_pow_mul_pow m n hρ0.le]
    split_ifs with hmn
    · subst hmn; rfl
    · simp
  have htsum_smul : (2 * Real.pi)⁻¹ • ∑' m : ℕ, ∫ θ, G m θ ∂ν =
      ∑' m : ℕ, (2 * Real.pi)⁻¹ • ∫ θ, G m θ ∂ν := by
    simp only [Complex.real_smul]
    exact (tsum_mul_left (a := (((2 * Real.pi)⁻¹ : ℝ) : ℂ))).symm
  rw [htsum_smul, tsum_congr hterm]
  dsimp only [a]
  simp

/-- Exact closed form for the classical Bergman reproducing kernel of `Complex.diskAreaMeasure`:
for `z, w ∈ Metric.ball (0 : ℂ) 1`,
`measureBergmanKernel diskAreaMeasure z w = (1 - z * star w) ^ (-2 : ℤ)`. -/
theorem measureBergmanKernel_diskAreaMeasure {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel diskAreaMeasure z w = (1 - z * star w) ^ (-2 : ℤ) := by
  let k : ℂ → ℂ → ℂ := fun u v ↦ (1 - u * star v) ^ (-2 : ℤ)
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_ne : ∀ u ∈ ball (0 : ℂ) 1, 1 - u * star w ≠ 0 := fun u hu h0 ↦ by
    have h1 : u * star w = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖u * star w‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖u‖ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact (mem_ball_zero_iff.mp hu).le
        _ = ‖w‖ := one_mul _
        _ < 1 := hw_lt
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hk_diff : DifferentiableOn ℂ (fun u ↦ k u w) (ball (0 : ℂ) 1) := fun u hu ↦ by
    have hd : DifferentiableAt ℂ (fun x : ℂ ↦ (1 - x * star w) ^ (-2 : ℤ)) u :=
      ((differentiableAt_const 1).sub (differentiableAt_id.mul (differentiableAt_const _))).zpow
        (Or.inl (hden_ne u hu))
    exact hd.differentiableWithinAt
  have hk_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖k u w‖ ≤ (1 - ‖w‖)⁻¹ ^ 2 := fun u hu ↦ by
    have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
    have hden_ge : 1 - ‖w‖ ≤ ‖1 - u * star w‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖u * star w‖ ≤ ‖1 - u * star w‖ := norm_sub_norm_le 1 (u * star w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [norm_nonneg u, norm_nonneg w]
    have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    simp only [k, zpow_neg, zpow_two, norm_inv, norm_mul]
    rw [← sq, inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hden_ge 2)
  have hk_mem : MemLp (fun u ↦ k u w) 2 diskAreaMeasure :=
    MemLp.of_bound (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hk_diff.continuousOn)
      ((1 - ‖w‖)⁻¹ ^ 2) (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ hk_bd u hu)
  refine measureBergmanKernel_eq_of_mem_of_reproducing (μ := diskAreaMeasure) w hk_diff hk_mem
    (fun f ↦ ?_) z hz
  have hf_int1 : Integrable (f : ℂ → ℂ) diskAreaMeasure :=
    f.memLp.integrable one_le_two
  let F : ℕ → ℂ → ℂ := fun n u ↦ ((n + 1 : ℕ) : ℂ) * w ^ n * ((star u) ^ n * f u)
  have hF_int : ∀ n : ℕ, Integrable (F n) diskAreaMeasure := fun n ↦ by
    have hbd : ∀ u : ℂ, ‖(star u) ^ n * f u‖ ≤ ‖f u‖ := fun u ↦ by
      by_cases hu : u ∈ ball (0 : ℂ) 1
      · rw [norm_mul, norm_pow, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le)
      · simp [f.apply_of_notMem hu]
    have hmeas : AEStronglyMeasurable (fun u ↦ (star u) ^ n * f u) diskAreaMeasure :=
      ((continuous_star.pow n).aestronglyMeasurable).mul f.memLp.aestronglyMeasurable
    exact (hf_int1.norm.mono' hmeas (Eventually.of_forall hbd)).const_mul _
  have hF_norm_bd : ∀ n : ℕ, ∫ u, ‖F n u‖ ∂diskAreaMeasure ≤
      (n + 1 : ℝ) * ‖w‖ ^ n * ∫ u, ‖f u‖ ∂diskAreaMeasure := fun n ↦ by
    have hpt : ∀ u : ℂ, ‖F n u‖ ≤ ((n + 1 : ℝ) * ‖w‖ ^ n) * ‖f u‖ := fun u ↦ by
      by_cases hu : u ∈ ball (0 : ℂ) 1
      · simp only [F, norm_mul, norm_pow, norm_star]
        have hcast : ‖((n + 1 : ℕ) : ℂ)‖ = (n : ℝ) + 1 := by
          rw [Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        have hu1 : ‖u‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le
        calc ((n : ℝ) + 1) * ‖w‖ ^ n * (‖u‖ ^ n * ‖f u‖)
            ≤ ((n : ℝ) + 1) * ‖w‖ ^ n * (1 * ‖f u‖) := by gcongr
          _ = ((n : ℝ) + 1) * ‖w‖ ^ n * ‖f u‖ := by rw [one_mul]
      · simp [F, f.apply_of_notMem hu]
    calc ∫ u, ‖F n u‖ ∂diskAreaMeasure
        ≤ ∫ u, ((n + 1 : ℝ) * ‖w‖ ^ n) * ‖f u‖ ∂diskAreaMeasure :=
          integral_mono (hF_int n).norm (hf_int1.norm.const_mul _) hpt
      _ = (n + 1 : ℝ) * ‖w‖ ^ n * ∫ u, ‖f u‖ ∂diskAreaMeasure := integral_const_mul _ _
  have hsumm_geom : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ‖w‖ ^ n) := by
    have hps := one_div_one_sub_sq_hasFPowerSeriesOnBall_zero
    have hw' : (‖w‖ : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      have hw_c : ‖(‖w‖ : ℂ)‖ < 1 := by
        simpa [Complex.norm_of_nonneg (norm_nonneg w)] using hw_lt
      exact_mod_cast hw_c
    refine ((FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (n + 1 : ℂ)).summable_norm_apply
      (Metric.eball_subset_eball hps.r_le hw')).congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_of_nonneg (norm_nonneg _)]
    have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [hnorm]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u, ‖F n u‖ ∂diskAreaMeasure) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_bd
      (hsumm_geom.mul_right _)
  have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hstar_k : ∀ u ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (star u * w) ^ n) (star (k u w)) := fun u hu ↦ by
    have hnorm : ‖star u * w‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖u‖ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact (mem_ball_zero_iff.mp hu).le
        _ = ‖w‖ := one_mul _
        _ < 1 := hw_lt
    have hs := hasSum_one_sub_sq_inv hnorm
    have hconj : star (k u w) = ((1 - star u * w) ^ 2)⁻¹ := by
      simp only [k, zpow_neg, zpow_two, star_inv₀, star_mul', star_sub, star_one, star_star]
      rw [← sq]
    rwa [hconj]
  have hsum_ae : (fun u : ℂ ↦ ∑' n : ℕ, F n u) =ᵐ[diskAreaMeasure]
      (fun u : ℂ ↦ f u * star (k u w)) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with u hu
    have hts := ((hstar_k u hu).mul_left (f u)).tsum_eq
    rw [← hts]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]; rw [mul_pow]; ring
  rw [integral_congr_ae hsum_ae] at hswap
  rw [hswap]
  have hterm : ∀ n : ℕ, ∫ u, F n u ∂diskAreaMeasure =
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * w ^ n := fun n ↦ by
    have hFn : (fun u : ℂ ↦ F n u) =
        fun u ↦ ((n + 1 : ℕ) : ℂ) * w ^ n * ((star u) ^ n * f u) := rfl
    rw [hFn, integral_const_mul]
    have hint_st : Integrable (fun u : ℂ ↦ (star u) ^ n * f u) diskAreaMeasure := by
      have hbd : ∀ u : ℂ, ‖(star u) ^ n * f u‖ ≤ ‖f u‖ := fun u ↦ by
        by_cases hu : u ∈ ball (0 : ℂ) 1
        · rw [norm_mul, norm_pow, norm_star]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le)
        · simp [f.apply_of_notMem hu]
      have hmeas : AEStronglyMeasurable (fun u ↦ (star u) ^ n * f u) diskAreaMeasure :=
        ((continuous_star.pow n).aestronglyMeasurable).mul f.memLp.aestronglyMeasurable
      exact hf_int1.norm.mono' hmeas (Eventually.of_forall hbd)
    rw [integral_diskAreaMeasure_eq_integral_circleAverage hint_st]
    have havg : ∫ ρ in Ioo (0 : ℝ) 1,
        (2 * ρ) • Real.circleAverage (fun u ↦ (star u) ^ n * f u) 0 ρ =
          ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * ((n + 1 : ℕ) : ℂ)⁻¹ := by
      have hcongr : EqOn
          (fun ρ : ℝ ↦ (2 * ρ) • Real.circleAverage (fun u ↦ (star u) ^ n * f u) 0 ρ)
          (fun ρ : ℝ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
            ((2 * ρ ^ (2 * n + 1) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) := fun ρ ⟨hρ0, hρ1⟩ ↦ by
        dsimp only
        rw [circleAverage_star_pow_mul_holomorphic f.differentiableOn hρ0 hρ1 n, Complex.real_smul]
        push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
      push_cast
      have hden : (2 * n + 1 + 1 : ℂ) = 2 * ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [hden, one_pow]; field_simp [hn1]; push_cast; rfl
    rw [havg]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn1]
  simp_rw [hterm]
  exact ((Complex.hasSum_taylorSeries_on_ball f.differentiableOn hw).congr_fun fun n ↦ by
    simp only [sub_zero, smul_eq_mul]; ring).tsum_eq.symm

/-- Involution-power form of `measureBergmanKernel_diskAreaMeasure`:
for `z, w ∈ Metric.ball (0 : ℂ) 1`,
`measureBergmanKernel diskAreaMeasure z w = ((1 - z * star w) ^ 2)⁻¹`. -/
theorem measureBergmanKernel_diskAreaMeasure_eq_inv_sq {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel diskAreaMeasure z w = ((1 - z * star w) ^ 2)⁻¹ := by
  rw [measureBergmanKernel_diskAreaMeasure hz hw, zpow_neg, zpow_two, sq]

/-- The classical Bergman kernel `(z, w) ↦ (1 - z * star w) ^ (-2 : ℤ)` satisfies
`Complex.IsBergmanKernel`. -/
theorem isBergmanKernel_diskAreaMeasure :
    IsBergmanKernel (fun z w ↦ (1 - z * star w) ^ (-2 : ℤ)) :=
  ⟨diskAreaMeasure, instIsBergmanRKHSDiskAreaMeasure, fun _ hz _ hw ↦
    measureBergmanKernel_diskAreaMeasure hz hw⟩

end ClassicalBergman

end Complex
