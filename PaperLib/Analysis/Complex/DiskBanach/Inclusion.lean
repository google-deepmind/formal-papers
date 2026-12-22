/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.DirichletIso
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Analytic Banach Spaces on the Unit Disc: Closed-Graph Inclusion and Compactness Criteria

Introduces the typeclass `PaperLib.Complex.IsDiskAnalyticBanachSpace` characterizing complex Banach
spaces of holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized to vanish outside the open
unit disc) with continuous point evaluations, instantiates it on the canonical disc Banach spaces
(`DiskBlochSpace`, `DiskDirichletSpace`, `DiskBergmanSpace`, `DiskWeightedBergmanSpace`,
`DiskHardySpace`, and `DiskAnalyticBesovSpace`), establishes automatic boundedness of linear
operators with pointwise-closed graph and automatic continuity/equivalence of set-theoretic
inclusions via the Closed Graph Theorem, proves the general sequential compactness criterion for
linear and bounded linear operators, and deduces Banach--Steinhaus, Montel, and weak-zero
compactness criteria on disc Banach spaces, all under standard Lean axioms.

## Main declarations

* `PaperLib.Complex.IsDiskAnalyticBanachSpace`: typeclass and evaluation API (`differentiableOn`,
  `analyticOnNhd`, `analyticAt`, `continuousOn`, `eq_zero_of_notMem`, `continuous_eval`,
  `continuous_eval_all`, `add_apply`, `smul_apply`, `zero_apply`, `neg_apply`, `sub_apply`,
  `ext_on_ball`, `evalCLM`, `evalCLM_apply`, `tendsto_eval`, `tendsto_eval_all`).
* Global instances `PaperLib.Complex.DiskBlochSpace.instIsDiskAnalyticBanachSpace`,
  `PaperLib.Complex.DiskDirichletSpace.instIsDiskAnalyticBanachSpace`,
  `PaperLib.Complex.DiskBergmanSpace.instIsDiskAnalyticBanachSpace`,
  `PaperLib.Complex.DiskWeightedBergmanSpace.instIsDiskAnalyticBanachSpace`,
  `PaperLib.Complex.DiskHardySpace.instIsDiskAnalyticBanachSpace`, and
  `PaperLib.Complex.DiskAnalyticBesovSpace.instIsDiskAnalyticBanachSpace`.
* `PaperLib.Complex.IsDiskAnalyticBanachSpace.clmOfPointwiseClosed`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.clmOfPointwiseClosed_apply`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLM`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLM_injective`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLM_comp`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLE`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLE_apply`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.inclusionCLE_symm_apply`:
  automatic continuity of operators with pointwise-closed graph and automatic boundedness /
  topological isomorphism of set-theoretic inclusions between analytic Banach spaces on the disc.
* `PaperLib.LinearMap.isCompactOperator_of_bounded_exists_subseq_tendsto`,
  `PaperLib.ContinuousLinearMap.isCompactOperator_of_bounded_exists_subseq_tendsto`:
  general sequential compactness criterion for linear and bounded linear operators.
* `PaperLib.Complex.IsDiskAnalyticBanachSpace.exists_norm_le_on_compact_of_isBounded`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.exists_subseq_tendstoLocallyUniformlyOn_holomorphic`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.exists_subseq_tendstoLocallyUniformlyOn`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.isCompactOperator_of_tendstoLocallyUniformlyOn_zero`,
  `PaperLib.Complex.IsDiskAnalyticBanachSpace.isCompactOperator_of_tendsto_eval_zero`:
  Banach--Steinhaus uniform compact bounds, Montel subsequence extraction, and weak-zero
  compactness criteria for bounded operators out of disc analytic Banach spaces.

## References

* Kehe Zhu, *Operator Theory in Function Spaces*, Mathematical Surveys and Monographs, vol. 138,
  American Mathematical Society, 2007. ISBN 978-0-8218-3965-2, DOI 10.1090/surv/138.
* Joel H. Shapiro, *Composition Operators and Classical Function Theory*, Universitext, Springer,
  1993. ISBN 978-0-387-94067-0, DOI 10.1007/978-1-4612-0887-7.
* John B. Conway, *Functions of One Complex Variable II*, Graduate Texts in Mathematics, vol. 159,
  Springer, 1995. DOI 10.1007/978-1-4612-0817-4.
* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace PaperLib.Complex

open _root_.Complex

/-! ### Analytic Banach Spaces on the Open Unit Disc -/

/-- A complex Banach space `X` realized via `FunLike X ℂ ℂ` as holomorphic functions on
`Metric.ball (0 : ℂ) 1` (normalized to vanish outside the disc) with continuous interior point
evaluations and pointwise linear operations. -/
class IsDiskAnalyticBanachSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [FunLike X ℂ ℂ] : Prop where
  /-- Every element of `X` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : ∀ f : X, DifferentiableOn ℂ (f : ℂ → ℂ) (ball (0 : ℂ) 1)
  /-- Every element of `X` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ (f : X) {z : ℂ}, z ∉ ball (0 : ℂ) 1 → f z = 0
  /-- Point evaluation at every interior point `z ∈ Metric.ball (0 : ℂ) 1` is continuous. -/
  continuous_eval' : ∀ z ∈ ball (0 : ℂ) 1, Continuous (fun f : X ↦ f z)
  /-- Addition in `X` is evaluated pointwise on `ℂ`. -/
  add_apply' : ∀ (f g : X) (z : ℂ), (f + g) z = f z + g z
  /-- Complex scalar multiplication in `X` is evaluated pointwise on `ℂ`. -/
  smul_apply' : ∀ (c : ℂ) (f : X) (z : ℂ), (c • f) z = c * f z

namespace IsDiskAnalyticBanachSpace

section BasicAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [FunLike X ℂ ℂ] [IsDiskAnalyticBanachSpace X]

/-- Every element of `X` is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : X) : DifferentiableOn ℂ (f : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  differentiableOn' f

/-- Every element of `X` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : X) : AnalyticOnNhd ℂ (f : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  (differentiableOn f).analyticOnNhd isOpen_ball

/-- Every element of `X` is analytic at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (f : ℂ → ℂ) z :=
  (differentiableOn f).analyticAt (isOpen_ball.mem_nhds hz)

/-- Every element of `X` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : X) : ContinuousOn (f : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  (differentiableOn f).continuousOn

/-- Every element of `X` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  eq_zero_of_notMem' f hz

/-- Point evaluation `f ↦ f z` is continuous on `X` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem continuous_eval {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Continuous (fun f : X ↦ f z) :=
  continuous_eval' z hz

/-- Point evaluation `f ↦ f z` is continuous on `X` for every `z : ℂ`. -/
theorem continuous_eval_all (z : ℂ) : Continuous (fun f : X ↦ f z) := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact continuous_eval hz
  · have hzero : (fun f : X ↦ f z) = fun _ ↦ (0 : ℂ) :=
      funext fun f ↦ eq_zero_of_notMem f hz
    rw [hzero]
    exact continuous_const

/-- Pointwise evaluation of addition in `X`. -/
theorem add_apply (f g : X) (z : ℂ) : (f + g) z = f z + g z :=
  add_apply' f g z

/-- Pointwise evaluation of `ℂ`-scalar multiplication in `X`. -/
theorem smul_apply (c : ℂ) (f : X) (z : ℂ) : (c • f) z = c * f z :=
  smul_apply' c f z

/-- Pointwise evaluation of `0 : X`. -/
theorem zero_apply (z : ℂ) : (0 : X) z = 0 := by
  have h0 : (0 : X) = (0 : ℂ) • (0 : X) := (zero_smul ℂ (0 : X)).symm
  rw [h0, smul_apply, zero_mul]

/-- Pointwise evaluation of negation in `X`. -/
theorem neg_apply (f : X) (z : ℂ) : (-f) z = -f z := by
  have hn : -f = (-1 : ℂ) • f := (neg_one_smul ℂ f).symm
  rw [hn, smul_apply, neg_one_mul]

/-- Pointwise evaluation of subtraction in `X`. -/
theorem sub_apply (f g : X) (z : ℂ) : (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

/-- Two elements of `X` are equal if they agree on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : X} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact h z hz
    · rw [eq_zero_of_notMem f hz, eq_zero_of_notMem g hz]

/-- Continuous complex-linear point-evaluation functional `f ↦ f z` on `X` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
@[expose]
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : X →L[ℂ] ℂ where
  toFun f := f z
  map_add' f g := add_apply f g z
  map_smul' c f := smul_apply c f z
  cont := continuous_eval hz

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : X) : evalCLM z hz f = f z := rfl

/-- Norm convergence in `X` implies pointwise convergence at every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_eval {ι : Type*} {l : Filter ι} {u : ι → X} {f : X}
    (hu : Tendsto u l (𝓝 f)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun i ↦ u i z) l (𝓝 (f z)) :=
  ((continuous_eval hz).tendsto f).comp hu

/-- Norm convergence in `X` implies pointwise convergence at every `z : ℂ`. -/
theorem tendsto_eval_all {ι : Type*} {l : Filter ι} {u : ι → X} {f : X}
    (hu : Tendsto u l (𝓝 f)) (z : ℂ) :
    Tendsto (fun i ↦ u i z) l (𝓝 (f z)) :=
  ((continuous_eval_all z).tendsto f).comp hu

end BasicAPI

end IsDiskAnalyticBanachSpace

/-! ### Global Instances on Canonical Disc Banach Spaces -/

/-- `Complex.DiskBlochSpace` is an analytic Banach space on the open unit disc. -/
instance DiskBlochSpace.instIsDiskAnalyticBanachSpace :
    IsDiskAnalyticBanachSpace DiskBlochSpace where
  differentiableOn' := DiskBlochSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_eq_zero_of_notMem hz
  continuous_eval' _ hz := (DiskBlochSpace.evalCLM hz).continuous
  add_apply' := DiskBlochSpace.add_apply
  smul_apply' := DiskBlochSpace.smul_apply

/-- `Complex.DiskDirichletSpace p` ($1 \le p < \infty$) is an analytic Banach space on the open
unit disc. -/
instance DiskDirichletSpace.instIsDiskAnalyticBanachSpace (p : ℝ) [Fact (1 ≤ p)] :
    IsDiskAnalyticBanachSpace (DiskDirichletSpace p) where
  differentiableOn' := DiskDirichletSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_of_notMem hz
  continuous_eval' z hz := (DiskDirichletSpace.evalCLM p z hz).continuous
  add_apply' := DiskDirichletSpace.add_apply
  smul_apply' := DiskDirichletSpace.smul_apply

/-- `Complex.DiskBergmanSpace p` ($1 \le p < \infty$) is an analytic Banach space on the open unit
disc. -/
instance DiskBergmanSpace.instIsDiskAnalyticBanachSpace (p : ℝ) [Fact (1 ≤ p)] :
    IsDiskAnalyticBanachSpace (DiskBergmanSpace p) where
  differentiableOn' := DiskBergmanSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_of_notMem hz
  continuous_eval' z hz := (DiskBergmanSpace.evalCLM p z hz).continuous
  add_apply' := DiskBergmanSpace.add_apply
  smul_apply' := DiskBergmanSpace.smul_apply

/-- `Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) is an analytic
Banach space on the open unit disc. -/
instance DiskWeightedBergmanSpace.instIsDiskAnalyticBanachSpace (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] :
    IsDiskAnalyticBanachSpace (DiskWeightedBergmanSpace p α) where
  differentiableOn' := DiskWeightedBergmanSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.eq_zero_of_notMem hz
  continuous_eval' z hz := (DiskWeightedBergmanSpace.evalCLM p α z hz).continuous
  add_apply' := DiskWeightedBergmanSpace.add_apply
  smul_apply' := DiskWeightedBergmanSpace.smul_apply

/-- `Complex.DiskHardySpace p` ($1 \le p < \infty$) is an analytic Banach space on the open unit
disc. -/
instance DiskHardySpace.instIsDiskAnalyticBanachSpace (p : ℝ) [Fact (1 ≤ p)] :
    IsDiskAnalyticBanachSpace (DiskHardySpace p) where
  differentiableOn' := DiskHardySpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.eq_zero_of_notMem hz
  continuous_eval' z hz := (DiskHardySpace.evalCLM p z hz).continuous
  add_apply' := DiskHardySpace.add_apply
  smul_apply' := DiskHardySpace.smul_apply

/-- `Complex.DiskAnalyticBesovSpace p q` ($1 \le p, q \le \infty$) is an analytic Banach space on
the open unit disc. -/
instance DiskAnalyticBesovSpace.instIsDiskAnalyticBanachSpace (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsDiskAnalyticBanachSpace (DiskAnalyticBesovSpace p q) where
  differentiableOn' := DiskAnalyticBesovSpace.differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_eq_zero_of_notMem hz
  continuous_eval' _ hz := (DiskAnalyticBesovSpace.evalCLM hz).continuous
  add_apply' := DiskAnalyticBesovSpace.add_apply
  smul_apply' := DiskAnalyticBesovSpace.smul_apply

/-! ### Closed Graph Theorem: Pointwise-Closed Operators and Automatic Inclusion Continuity -/

namespace IsDiskAnalyticBanachSpace

section ClosedGraph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [FunLike X ℂ ℂ] [IsDiskAnalyticBanachSpace X]

/-- **Automatic continuity via pointwise-closed graph**: any `ℂ`-linear map `L : Z →ₗ[ℂ] X` from
a complex Banach space `Z` into an analytic Banach space `X` on the unit disc whose graph is
closed under norm convergence in `Z` and pointwise convergence on `Metric.ball (0 : ℂ) 1` is
automatically bounded (`Z →L[ℂ] X`). -/
noncomputable def clmOfPointwiseClosed
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (L : Z →ₗ[ℂ] X)
    (hclosed : ∀ (u : ℕ → Z) (z : Z) (x : X),
      Tendsto u atTop (𝓝 z) →
      (∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ L (u n) w) atTop (𝓝 (x w))) →
      x = L z) :
    Z →L[ℂ] X :=
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u z x huz hLu ↦
    hclosed u z x huz fun _ hw ↦ tendsto_eval hLu hw

@[simp, grind =]
theorem clmOfPointwiseClosed_apply
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (L : Z →ₗ[ℂ] X)
    (hclosed : ∀ (u : ℕ → Z) (z : Z) (x : X),
      Tendsto u atTop (𝓝 z) →
      (∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ L (u n) w) atTop (𝓝 (x w))) →
      x = L z)
    (z : Z) :
    clmOfPointwiseClosed L hclosed z = L z := by
  dsimp only [clmOfPointwiseClosed]
  rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y]

/-- **Automatic continuity of set-theoretic inclusions**: if `Y` and `X` are analytic Banach
spaces on `Metric.ball (0 : ℂ) 1` such that every function in `Y` agrees on `Metric.ball (0 : ℂ) 1`
with an element of `X`, then the canonical inclusion `Y →L[ℂ] X` is a bounded `ℂ`-linear
operator. -/
noncomputable def inclusionCLM
    (hsub : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z) : Y →L[ℂ] X :=
  let L : Y →ₗ[ℂ] X :=
    { toFun := fun y ↦ Classical.choose (hsub y)
      map_add' := fun y₁ y₂ ↦ ext_on_ball fun z hz ↦ by
        rw [Classical.choose_spec (hsub (y₁ + y₂)) z hz, add_apply, add_apply,
          Classical.choose_spec (hsub y₁) z hz, Classical.choose_spec (hsub y₂) z hz]
      map_smul' := fun c y ↦ ext_on_ball fun z hz ↦ by
        rw [RingHom.id_apply, Classical.choose_spec (hsub (c • y)) z hz, smul_apply, smul_apply,
          Classical.choose_spec (hsub y) z hz] }
  clmOfPointwiseClosed L fun u y x huy hLu ↦
    ext_on_ball fun w hw ↦ by
      have hyw : Tendsto (fun n ↦ u n w) atTop (𝓝 (y w)) := tendsto_eval huy hw
      have hLuw : Tendsto (fun n ↦ u n w) atTop (𝓝 (x w)) :=
        (hLu w hw).congr fun n ↦ Classical.choose_spec (hsub (u n)) w hw
      rw [tendsto_nhds_unique hLuw hyw]
      exact (Classical.choose_spec (hsub y) w hw).symm

/-- Pointwise evaluation of `IsDiskAnalyticBanachSpace.inclusionCLM` on all of `ℂ`. -/
@[simp, grind =]
theorem inclusionCLM_apply (hsub : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z)
    (y : Y) (z : ℂ) :
    inclusionCLM hsub y z = y z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact Classical.choose_spec (hsub y) z hz
  · rw [eq_zero_of_notMem (inclusionCLM hsub y) hz, eq_zero_of_notMem y hz]

/-- The canonical inclusion operator `IsDiskAnalyticBanachSpace.inclusionCLM` is injective. -/
theorem inclusionCLM_injective
    (hsub : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z) :
    Function.Injective (inclusionCLM hsub) := fun y₁ y₂ h ↦
  DFunLike.ext y₁ y₂ fun z ↦ by
    rw [← inclusionCLM_apply hsub y₁ z, ← inclusionCLM_apply hsub y₂ z, h]

/-- Functoriality of `IsDiskAnalyticBanachSpace.inclusionCLM` under composition of inclusions. -/
theorem inclusionCLM_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [FunLike W ℂ ℂ] [IsDiskAnalyticBanachSpace W]
    (hWY : ∀ w : W, ∃ y : Y, ∀ z ∈ ball (0 : ℂ) 1, y z = w z)
    (hYX : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z)
    (hWX : ∀ w : W, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = w z) :
    (inclusionCLM hYX).comp (inclusionCLM hWY) = inclusionCLM hWX := by
  ext w
  exact DFunLike.ext _ _ fun z ↦ by simp

/-- Two analytic Banach spaces on `Metric.ball (0 : ℂ) 1` containing the same holomorphic
functions are canonically topologically isomorphic (`Y ≃L[ℂ] X`). -/
noncomputable def inclusionCLE
    (hYX : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z)
    (hXY : ∀ x : X, ∃ y : Y, ∀ z ∈ ball (0 : ℂ) 1, y z = x z) :
    Y ≃L[ℂ] X where
  toLinearEquiv :=
    { toFun := inclusionCLM hYX
      map_add' := map_add (inclusionCLM hYX)
      map_smul' := map_smul (inclusionCLM hYX)
      invFun := inclusionCLM hXY
      left_inv y := DFunLike.ext _ _ fun z ↦ by simp
      right_inv x := DFunLike.ext _ _ fun z ↦ by simp }
  continuous_toFun := (inclusionCLM hYX).continuous
  continuous_invFun := (inclusionCLM hXY).continuous

@[simp, grind =]
theorem inclusionCLE_apply
    (hYX : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z)
    (hXY : ∀ x : X, ∃ y : Y, ∀ z ∈ ball (0 : ℂ) 1, y z = x z)
    (y : Y) (z : ℂ) :
    inclusionCLE hYX hXY y z = y z :=
  inclusionCLM_apply hYX y z

@[simp, grind =]
theorem inclusionCLE_symm_apply
    (hYX : ∀ y : Y, ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = y z)
    (hXY : ∀ x : X, ∃ y : Y, ∀ z ∈ ball (0 : ℂ) 1, y z = x z)
    (x : X) (z : ℂ) :
    (inclusionCLE hYX hXY).symm x z = x z :=
  inclusionCLM_apply hXY x z

end ClosedGraph

end IsDiskAnalyticBanachSpace

end PaperLib.Complex

/-! ### Sequential Compactness Characterization for Linear Operators -/

namespace PaperLib.LinearMap

/-- **Sequential compactness criterion**: a `𝕜`-linear map `T : Z →ₗ[𝕜] X` is a compact operator
(`IsCompactOperator (T : Z → X)`) whenever every norm-bounded sequence `u : ℕ → Z` admits a
strictly increasing subsequence `u ∘ φ` and a point `x₀ : X` such that `T (u (φ n)) → x₀` in
`X`. -/
theorem isCompactOperator_of_bounded_exists_subseq_tendsto
    {𝕜 Z X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : Z →ₗ[𝕜] X)
    (hseq : ∀ u : ℕ → Z, Bornology.IsBounded (Set.range u) →
      ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧
        Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 x₀)) :
    IsCompactOperator (T : Z → X) := by
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T zero_lt_one,
    isCompact_iff_isSeqCompact]
  intro y hy
  have happrox : ∀ n : ℕ, ∃ u : Z, u ∈ closedBall (0 : Z) 1 ∧
      dist (y n) (T u) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp (hy n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    rcases hw_mem with ⟨u, hu, rfl⟩
    exact ⟨u, hu, hw_dist⟩
  choose u hu_ball hu_dist using happrox
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [mem_closedBall_zero_iff] using hu_ball n
  obtain ⟨φ, x₀, hφ_mono, hφ_lim⟩ := hseq u hu_bdd
  have hx₀_mem : x₀ ∈ closure (T '' closedBall (0 : Z) 1) :=
    mem_closure_of_tendsto hφ_lim
      (Eventually.of_forall fun n ↦ mem_image_of_mem T (hu_ball (φ n)))
  refine ⟨x₀, hx₀_mem, φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_of_max_le_left hn
  have hn₂ : N₂ ≤ n := le_of_max_le_right hn
  have h1 : dist (y (φ n)) (T (u (φ n))) < ε / 2 := by
    have hinv : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN₂' : (2 / ε : ℝ) < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast Nat.le_succ_of_le hn₂)
      have hmul := (div_lt_iff₀ hε).mp hN₂'
      linarith
    have hφ_le : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le n))
    exact (hu_dist (φ n)).trans_le (hφ_le.trans hinv.le)
  have h2 : dist (T (u (φ n))) x₀ < ε / 2 := hN₁ n hn₁
  calc dist ((y ∘ φ) n) x₀
      ≤ dist (y (φ n)) (T (u (φ n))) + dist (T (u (φ n))) x₀ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end PaperLib.LinearMap

namespace PaperLib.ContinuousLinearMap

/-- **Sequential compactness criterion**: a bounded `𝕜`-linear operator `T : Z →L[𝕜] X` is a
compact operator (`IsCompactOperator (T : Z → X)`) whenever every norm-bounded sequence
`u : ℕ → Z` admits a strictly increasing subsequence `u ∘ φ` and a point `x₀ : X` such that
`T (u (φ n)) → x₀` in `X`. -/
theorem isCompactOperator_of_bounded_exists_subseq_tendsto
    {𝕜 Z X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : Z →L[𝕜] X)
    (hseq : ∀ u : ℕ → Z, Bornology.IsBounded (Set.range u) →
      ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧
        Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 x₀)) :
    IsCompactOperator (T : Z → X) :=
  PaperLib.LinearMap.isCompactOperator_of_bounded_exists_subseq_tendsto T.toLinearMap hseq

end PaperLib.ContinuousLinearMap

/-! ### Banach--Steinhaus Bounds, Montel Closure, and Weak-Zero Compactness Criteria -/

namespace PaperLib.Complex

open _root_.Complex

namespace IsDiskAnalyticBanachSpace

section MontelCompactness

/-- **Banach--Steinhaus uniform bound on compact sets**: every norm-bounded family `u : ι → Y` in
an analytic Banach space on `Metric.ball (0 : ℂ) 1` is uniformly bounded on every compact subset
`K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_le_on_compact_of_isBounded
    {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y]
    {u : ι → Y} (hu : Bornology.IsBounded (Set.range u))
    {K : Set ℂ} (hKsub : K ⊆ ball (0 : ℂ) 1) (hKcomp : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ z ∈ K, ‖u i z‖ ≤ C := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu
  have hpt : ∀ f : Y, ∃ C : ℝ, ∀ z : K, ‖evalCLM z.val (hKsub z.property) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := hKcomp.exists_bound_of_continuousOn ((continuousOn f).mono hKsub)
    exact ⟨C, fun z ↦ hC z.val z.property⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun z : K ↦ evalCLM z.val (hKsub z.property)) hpt
  refine ⟨max C' 0 * max M 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), fun i z hz ↦ ?_⟩
  calc ‖u i z‖
      = ‖evalCLM z (hKsub hz) (u i)‖ := by rw [evalCLM_apply]
    _ ≤ ‖evalCLM z (hKsub hz)‖ * ‖u i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C' 0 * max M 0 := mul_le_mul ((hC' ⟨z, hz⟩).trans (le_max_left _ _))
        ((hM (u i) ⟨i, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

/-- **Montel subsequence extraction**: every norm-bounded sequence `u : ℕ → Y` in an analytic
Banach space on `Metric.ball (0 : ℂ) 1` admits a strictly increasing subsequence converging locally
uniformly on `Metric.ball (0 : ℂ) 1` to a holomorphic function `g : ℂ → ℂ`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_holomorphic
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y]
    {u : ℕ → Y} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ u (φ n) z) g atTop (ball (0 : ℂ) 1) := by
  have hlocbdd : TauCeti.IsLocallyBoundedOn (fun n z ↦ u n z) (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKsub hKcomp
    obtain ⟨C, _, hC⟩ := exists_norm_le_on_compact_of_isBounded hu hKsub hKcomp
    exact ⟨C, hC⟩
  exact TauCeti.montel isOpen_ball (fun n ↦ differentiableOn (u n)) hlocbdd

/-- **Montel subsequence extraction into `Y`**: under the Montel closure hypothesis on `Y`, every
norm-bounded sequence `u : ℕ → Y` admits a strictly increasing subsequence converging locally
uniformly on `Metric.ball (0 : ℂ) 1` to an element `f : Y`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y]
    {u : ℕ → Y} (hu : Bornology.IsBounded (Set.range u))
    (hmontel : ∀ (v : ℕ → Y) (g : ℂ → ℂ), Bornology.IsBounded (Set.range v) →
      TendstoLocallyUniformlyOn (fun n z ↦ v n z) g atTop (ball (0 : ℂ) 1) →
      ∃ f : Y, ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    ∃ (φ : ℕ → ℕ) (f : Y), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n z ↦ u (φ n) z) f atTop (ball (0 : ℂ) 1) := by
  obtain ⟨φ, g, hφ, _, hloc⟩ := exists_subseq_tendstoLocallyUniformlyOn_holomorphic hu
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ u (φ n)) :=
    hu.subset (Set.range_comp_subset_range φ u)
  obtain ⟨f, hf⟩ := hmontel (fun n ↦ u (φ n)) g hbdd hloc
  exact ⟨φ, f, hφ, hloc.congr_right fun z hz ↦ (hf z hz).symm⟩

/-- **Weak-zero compactness criterion (locally uniform convergence)**: let `Y` be an analytic
Banach space on `Metric.ball (0 : ℂ) 1` satisfying the Montel closure hypothesis `hmontel`. A
bounded `𝕜`-linear operator `T : Y →L[𝕜] X` is compact whenever it maps every norm-bounded
sequence in `Y` converging locally uniformly on `Metric.ball (0 : ℂ) 1` to `0` into a
norm-null sequence in `X`. -/
theorem isCompactOperator_of_tendstoLocallyUniformlyOn_zero
    {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : Y →L[𝕜] X)
    (hmontel : ∀ (v : ℕ → Y) (g : ℂ → ℂ), Bornology.IsBounded (Set.range v) →
      TendstoLocallyUniformlyOn (fun n z ↦ v n z) g atTop (ball (0 : ℂ) 1) →
      ∃ f : Y, ∀ z ∈ ball (0 : ℂ) 1, f z = g z)
    (hzero : ∀ v : ℕ → Y, Bornology.IsBounded (Set.range v) →
      TendstoLocallyUniformlyOn (fun n z ↦ v n z) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 0)) :
    IsCompactOperator (T : Y → X) := by
  refine PaperLib.ContinuousLinearMap.isCompactOperator_of_bounded_exists_subseq_tendsto T
    fun u hu ↦ ?_
  obtain ⟨φ, f, hφ, hloc⟩ := exists_subseq_tendstoLocallyUniformlyOn hu hmontel
  let v : ℕ → Y := fun n ↦ u (φ n) - f
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M + ‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc ‖v n‖ = ‖u (φ n) - f‖ := rfl
      _ ≤ ‖u (φ n)‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ M + ‖f‖ := add_le_add_left (hM (u (φ n)) ⟨φ n, rfl⟩) _
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ℕ) z ↦ f z) (fun z ↦ f z) atTop
      (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K _ _ _ hv
    exact Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hv
  have hv_loc : TendstoLocallyUniformlyOn (fun n z ↦ v n z) (fun _ ↦ (0 : ℂ)) atTop
      (ball (0 : ℂ) 1) := by
    have hsub := (hloc.sub hconst).congr_right fun z _ ↦ sub_self (f z)
    exact hsub.congr fun n z _ ↦ (sub_apply (u (φ n)) f z).symm
  have hlim : Tendsto (fun n ↦ T (v n)) atTop (𝓝 0) := hzero v hv_bdd hv_loc
  refine ⟨φ, T f, hφ, ?_⟩
  have hadd : Tendsto (fun n ↦ T (v n) + T f) atTop (𝓝 (0 + T f)) :=
    hlim.add tendsto_const_nhds
  simpa only [v, map_sub, sub_add_cancel, zero_add] using hadd

/-- **Weak-zero compactness criterion (pointwise convergence)**: under the Montel closure
hypothesis `hmontel` on `Y`, a bounded `𝕜`-linear operator `T : Y →L[𝕜] X` is compact whenever it
maps every norm-bounded sequence in `Y` converging pointwise on `Metric.ball (0 : ℂ) 1` to `0` into
a norm-null sequence in `X`. -/
theorem isCompactOperator_of_tendsto_eval_zero
    {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [FunLike Y ℂ ℂ] [IsDiskAnalyticBanachSpace Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : Y →L[𝕜] X)
    (hmontel : ∀ (v : ℕ → Y) (g : ℂ → ℂ), Bornology.IsBounded (Set.range v) →
      TendstoLocallyUniformlyOn (fun n z ↦ v n z) g atTop (ball (0 : ℂ) 1) →
      ∃ f : Y, ∀ z ∈ ball (0 : ℂ) 1, f z = g z)
    (hzero : ∀ v : ℕ → Y, Bornology.IsBounded (Set.range v) →
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ v n z) atTop (𝓝 0)) →
      Tendsto (fun n ↦ T (v n)) atTop (𝓝 0)) :
    IsCompactOperator (T : Y → X) :=
  isCompactOperator_of_tendstoLocallyUniformlyOn_zero T hmontel fun v hv hloc ↦
    hzero v hv fun _ hz ↦ hloc.tendsto_at hz

end MontelCompactness

section NonVacuityWitness

local instance instFactOneLeTwoENNReal : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

example :
    (evalCLM 0 (mem_ball_self zero_lt_one) : DiskAnalyticBesovSpace 2 2 →L[ℂ] ℂ) ≠ 0 ∧
      IsCompactOperator
        ((evalCLM 0 (mem_ball_self zero_lt_one) : DiskAnalyticBesovSpace 2 2 →L[ℂ] ℂ) :
          DiskAnalyticBesovSpace 2 2 → ℂ) := by
  let T : DiskAnalyticBesovSpace 2 2 →L[ℂ] ℂ :=
    evalCLM 0 (mem_ball_self zero_lt_one)
  refine ⟨?_, ?_⟩
  · intro hT0
    have hval := congrArg (fun S : DiskAnalyticBesovSpace 2 2 →L[ℂ] ℂ ↦
      S (DiskAnalyticBesovSpace.monomial 2 2 0)) hT0
    rw [evalCLM_apply, DiskAnalyticBesovSpace.monomial_apply_of_mem 0
      (mem_ball_self zero_lt_one), pow_zero] at hval
    change (1 : ℂ) = 0 at hval
    exact one_ne_zero hval
  · refine isCompactOperator_of_tendstoLocallyUniformlyOn_zero T ?_ ?_
    · intro v g hv hloc
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hv
      obtain ⟨hg_diff, hg_bound, _, _⟩ :=
        DiskAnalyticBesovSpace.exists_mem_of_tendstoLocallyUniformlyOn hloc
          (fun n ↦ (v n).seminorm_le_norm.trans (hM (v n) ⟨n, rfl⟩))
          (fun n ↦ hM (v n) ⟨n, rfl⟩)
      exact ⟨DiskAnalyticBesovSpace.mkOfDifferentiableOn g hg_diff hg_bound,
        fun z hz ↦ DiskAnalyticBesovSpace.mkOfDifferentiableOn_of_mem g hg_diff hg_bound hz⟩
    · intro v _ hloc
      simpa only [T, evalCLM_apply] using hloc.tendsto_at (mem_ball_self zero_lt_one)

end NonVacuityWitness

end IsDiskAnalyticBanachSpace

end PaperLib.Complex
