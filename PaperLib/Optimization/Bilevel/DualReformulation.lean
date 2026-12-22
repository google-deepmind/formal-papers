/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.EReal.Operations

/-!
# Single-Level Dual Reformulations of Convex Parametric Bilevel Programs

General theory for single-level reformulations of bilevel optimization problems with a
convex, differentiable, affinely equality-coupled lower-level parametric program:

1. **Parametric lower-level programs & Lagrangian duality**: `ParamProgram`, `IsFollowerFeasible`,
   `followerFeasibleSet`, `followerOptVal` (in `EReal`), `followerResponse`, `bilevelFeasibleSet`,
   `lagrangian`, `dualFun` (in `EReal`), `dualOptVal` (in `EReal`), `strongDualSet`,
   `certifiableSet`, `dualityGap`, weak duality, and Lagrangian convexity/stationarity.
2. **Five single-level reformulations & projection equivalence**: `IsMPCCFeasible`,
   `IsWDPFeasibleEps`, `IsMDPFeasibleEps`, `IsEMDPFeasibleEps`, `IsLDRFeasibleEps` (and their
   exact `ε = 0` specializations and `(x, y)`-projection sets), proving that all five exact
   reformulations project onto the identical certifiable subset `certifiableSet P`.
3. **Certified three-term suboptimality & minimum lifting tolerances**: for `0 ≤ ε`, every feasible
   point of `ε`-WDP, `ε`-MDP, `ε`-eMDP, or `ε`-LDR certifies finiteness and nonnegativity of
   follower suboptimality, duality gap, and multiplier suboptimality summing to at most `ε`;
   `dualityGap` gives the exact lifting threshold for `ε`-LDR and `ε`-WDP (with global infimum
   attainment under strong convexity).
4. **Planar non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` programs
   exhibiting simultaneous exact lifting, a strictly positive duality gap `τ = 1`, and sharpness of
   the nonempty-response condition for
   `certifiableSet = bilevelFeasibleSet → strongDualSet = upperSet`.

## Main declarations

- `Optimization.Bilevel.ParamProgram`, `Optimization.Bilevel.ParamProgram.IsFollowerFeasible`,
  `Optimization.Bilevel.ParamProgram.followerFeasibleSet`,
  `Optimization.Bilevel.ParamProgram.followerOptVal`,
  `Optimization.Bilevel.ParamProgram.followerResponse`,
  `Optimization.Bilevel.ParamProgram.bilevelFeasibleSet`,
  `Optimization.Bilevel.ParamProgram.lagrangian`,
  `Optimization.Bilevel.ParamProgram.dualFun`,
  `Optimization.Bilevel.ParamProgram.dualOptVal`,
  `Optimization.Bilevel.ParamProgram.strongDualSet`,
  `Optimization.Bilevel.ParamProgram.certifiableSet`,
  `Optimization.Bilevel.ParamProgram.dualityGap`.
- `Optimization.Bilevel.ParamProgram.IsMPCCFeasible`,
  `Optimization.Bilevel.ParamProgram.IsWDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.IsMDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.IsEMDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.IsLDRFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.mpccProj`,
  `Optimization.Bilevel.ParamProgram.wdpProj`,
  `Optimization.Bilevel.ParamProgram.mdpProj`,
  `Optimization.Bilevel.ParamProgram.emdpProj`,
  `Optimization.Bilevel.ParamProgram.ldrProj`.
- `Optimization.Bilevel.ParamProgram.mpccProj_eq_certifiableSet`,
  `Optimization.Bilevel.ParamProgram.wdpProj_eq_certifiableSet`,
  `Optimization.Bilevel.ParamProgram.mdpProj_eq_certifiableSet`,
  `Optimization.Bilevel.ParamProgram.emdpProj_eq_certifiableSet`,
  `Optimization.Bilevel.ParamProgram.ldrProj_eq_certifiableSet`,
  `Optimization.Bilevel.ParamProgram.certifiableSet_eq_bilevelFeasibleSet_iff`,
  `Optimization.Bilevel.ParamProgram.certifiableSet_eq_bilevelFeasibleSet_iff_strongDualSet`.
- `Optimization.Bilevel.ParamProgram.three_term_suboptimality_of_isWDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.three_term_suboptimality_of_isMDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.three_term_suboptimality_of_isEMDPFeasibleEps`,
  `Optimization.Bilevel.ParamProgram.three_term_suboptimality_of_isLDRFeasibleEps`.
- `Optimization.Bilevel.ParamProgram.ldr_lift_of_dualityGap_lt`,
  `Optimization.Bilevel.ParamProgram.not_ldr_lift_of_lt_dualityGap`,
  `Optimization.Bilevel.ParamProgram.ldr_lift_at_dualityGap_iff`,
  `Optimization.Bilevel.ParamProgram.not_wdp_lift_of_lt_dualityGap`,
  `Optimization.Bilevel.ParamProgram.wdp_lift_of_dualityGap_lt_of_attained`,
  `Optimization.Bilevel.ParamProgram.wdp_lift_at_dualityGap_iff_of_attained`,
  `Optimization.Bilevel.exists_isMinOn_univ_of_strongConvexOn`,
  `Optimization.Bilevel.ParamProgram.wdp_lift_of_dualityGap_lt_of_strongConvexOn`,
  `Optimization.Bilevel.ParamProgram.wdp_lift_at_dualityGap_iff_of_strongConvexOn`,
  `Optimization.Bilevel.ParamProgram.exact_lifts_of_mem_strongDualSet`.
- `Optimization.Bilevel.exists_strongDual_five_formulations_fin2`,
  `Optimization.Bilevel.exists_positive_dualityGap_lifting_fin2`,
  `Optimization.Bilevel.exists_empty_response_certifiable_eq_bilevel_fin2`.

## References

* Novel Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, Anatoly Zlotnik,
  *A Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex
  Relaxations and Single-level Reformulations*, arXiv:2610.14339 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology Gradient InnerProductSpace

namespace Optimization.Bilevel

/-! ### 1. Parametric Lower-Level Programs, Dual Functions, and Strong-Duality Set -/

/-- A parametric lower-level optimization program with upper feasible set `upperSet : Set X`,
lower objective `obj : Y → ℝ`, inequality constraints `ineqCon j y ≤ 0`, and parametric
equality constraints `eqCon x i y = 0`. -/
@[ext]
structure ParamProgram (X Y ιIneq ιEq : Type*) where
  /-- Upper-level feasible decision set. -/
  upperSet : Set X
  /-- Lower-level objective function. -/
  obj : Y → ℝ
  /-- Lower-level inequality constraint functions (`ineqCon j y ≤ 0`). -/
  ineqCon : ιIneq → Y → ℝ
  /-- Parametric lower-level equality constraint functions (`eqCon x i y = 0`). -/
  eqCon : X → ιEq → Y → ℝ

namespace ParamProgram

section CoreDefs

variable {X Y ιIneq ιEq : Type*}

/-- Follower feasibility at upper decision `x`: all equalities vanish and all inequalities are
nonpositive. -/
def IsFollowerFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y) : Prop :=
  (∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon j y ≤ 0)

theorem isFollowerFeasible_def (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y) :
    P.IsFollowerFeasible x y = ((∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon j y ≤ 0)) := rfl

@[simp, grind =] theorem isFollowerFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y) :
    P.IsFollowerFeasible x y ↔ (∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon j y ≤ 0) := Iff.rfl

/-- The follower feasible set `{y | P.IsFollowerFeasible x y}` at `x`. -/
def followerFeasibleSet (P : ParamProgram X Y ιIneq ιEq) (x : X) : Set Y :=
  {y | P.IsFollowerFeasible x y}

theorem followerFeasibleSet_def (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.followerFeasibleSet x = {y | P.IsFollowerFeasible x y} := rfl

@[simp, grind =] theorem mem_followerFeasibleSet_iff (P : ParamProgram X Y ιIneq ιEq)
    {x : X} {y : Y} : y ∈ P.followerFeasibleSet x ↔ P.IsFollowerFeasible x y := Iff.rfl

/-- The optimal value `φ(x) = inf {Q(y) | y ∈ F(x)}` of the lower-level program in `EReal`
(`⊤` when infeasible, `⊥` when unbounded below). -/
noncomputable def followerOptVal (P : ParamProgram X Y ιIneq ιEq) (x : X) : EReal :=
  sInf ((fun y : Y ↦ (P.obj y : EReal)) '' P.followerFeasibleSet x)

theorem followerOptVal_def (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.followerOptVal x = sInf ((fun y : Y ↦ (P.obj y : EReal)) '' P.followerFeasibleSet x) := rfl

/-- Universal lower-bound characterization of `ParamProgram.followerOptVal` in `EReal`. -/
theorem le_followerOptVal_iff (P : ParamProgram X Y ιIneq ιEq) {x : X} {r : EReal} :
    r ≤ P.followerOptVal x ↔ ∀ y, P.IsFollowerFeasible x y → r ≤ (P.obj y : EReal) := by
  rw [followerOptVal_def, le_sInf_iff, Set.forall_mem_image]; rfl

/-- Every follower-feasible point upper-bounds `ParamProgram.followerOptVal`. -/
theorem followerOptVal_le_of_isFollowerFeasible (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    (hy : P.IsFollowerFeasible x y) : P.followerOptVal x ≤ (P.obj y : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- The optimal follower response set `S(x) = argmin {Q(y) | y ∈ F(x)}`. -/
def followerResponse (P : ParamProgram X Y ιIneq ιEq) (x : X) : Set Y :=
  {y | P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj y ≤ P.obj y'}

theorem followerResponse_def (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.followerResponse x =
      {y | P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj y ≤ P.obj y'} :=
  rfl

@[simp, grind =] theorem mem_followerResponse_iff (P : ParamProgram X Y ιIneq ιEq)
    {x : X} {y : Y} :
    y ∈ P.followerResponse x ↔
      P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj y ≤ P.obj y' :=
  Iff.rfl

/-- Characterization of `y ∈ P.followerResponse x` via attainment of `P.followerOptVal x`. -/
theorem mem_followerResponse_iff_followerOptVal_eq (P : ParamProgram X Y ιIneq ιEq)
    {x : X} {y : Y} :
    y ∈ P.followerResponse x ↔ P.IsFollowerFeasible x y ∧ (P.obj y : EReal) = P.followerOptVal x :=
  ⟨fun ⟨hy, hmin⟩ ↦ ⟨hy, le_antisymm
      ((P.le_followerOptVal_iff).2 fun _ hy' ↦ EReal.coe_le_coe_iff.2 (hmin _ hy'))
      (P.followerOptVal_le_of_isFollowerFeasible hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun _ hy' ↦
      EReal.coe_le_coe_iff.1 (heq ▸ P.followerOptVal_le_of_isFollowerFeasible hy')⟩⟩

/-- The bilevel feasible set `{(x, y) | x ∈ P.upperSet ∧ y ∈ P.followerResponse x}`. -/
def bilevelFeasibleSet (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) :=
  {p | p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1}

theorem bilevelFeasibleSet_def (P : ParamProgram X Y ιIneq ιEq) :
    P.bilevelFeasibleSet = {p | p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1} := rfl

@[simp, grind =] theorem mem_bilevelFeasibleSet_iff (P : ParamProgram X Y ιIneq ιEq)
    {p : X × Y} : p ∈ P.bilevelFeasibleSet ↔ p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1 :=
  Iff.rfl

end CoreDefs

section LagrangianAndDual

variable {X Y ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- The follower Lagrangian `L(x, y, u, v) = Q(y) + ∑ j, u j * G_j(y) + ∑ i, v i * H_i(x, y)`. -/
def lagrangian (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : ℝ :=
  P.obj y + (∑ j, u j * P.ineqCon j y) + (∑ i, v i * P.eqCon x i y)

theorem lagrangian_def (P : ParamProgram X Y ιIneq ιEq) :
    P.lagrangian = fun x y u v ↦
      P.obj y + (∑ j, u j * P.ineqCon j y) + (∑ i, v i * P.eqCon x i y) := rfl

@[simp, grind =] theorem lagrangian_apply (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.lagrangian x y u v =
      P.obj y + (∑ j, u j * P.ineqCon j y) + (∑ i, v i * P.eqCon x i y) := rfl

/-- The Lagrangian dual function `d(x, u, v) = inf_{z : Y} L(x, z, u, v)` in `EReal`. -/
noncomputable def dualFun (P : ParamProgram X Y ιIneq ιEq) (x : X)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : EReal :=
  sInf (Set.range fun z : Y ↦ (P.lagrangian x z u v : EReal))

theorem dualFun_def (P : ParamProgram X Y ιIneq ιEq) (x : X) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.dualFun x u v = sInf (Set.range fun z : Y ↦ (P.lagrangian x z u v : EReal)) := rfl

/-- Pointwise lower bound `d(x, u, v) ≤ L(x, z, u, v)`. -/
theorem dualFun_le_lagrangian (P : ParamProgram X Y ιIneq ιEq) (x : X) (z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.dualFun x u v ≤ (P.lagrangian x z u v : EReal) :=
  sInf_le ⟨z, rfl⟩

/-- Universal lower-bound characterization of `ParamProgram.dualFun`. -/
theorem le_dualFun_iff (P : ParamProgram X Y ιIneq ιEq) {x : X} {u : ιIneq → ℝ}
    {v : ιEq → ℝ} {r : EReal} :
    r ≤ P.dualFun x u v ↔ ∀ z : Y, r ≤ (P.lagrangian x z u v : EReal) := by
  rw [dualFun_def, le_sInf_iff, Set.forall_mem_range]

/-- Every `P.dualFun x u v` is strictly less than `⊤` whenever `Y` is nonempty. -/
theorem dualFun_lt_top [Nonempty Y] (P : ParamProgram X Y ιIneq ιEq) (x : X)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : P.dualFun x u v < ⊤ :=
  let z : Y := Classical.arbitrary Y
  (P.dualFun_le_lagrangian x z u v).trans_lt (EReal.coe_lt_top _)

/-- The dual optimal value `d*(x) = sup_{u ≥ 0, v} d(x, u, v)` in `EReal`. -/
noncomputable def dualOptVal (P : ParamProgram X Y ιIneq ιEq) (x : X) : EReal :=
  sSup {r : EReal | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = r}

theorem dualOptVal_def (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.dualOptVal x =
      sSup {r : EReal | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = r} :=
  rfl

/-- Every nonnegative multiplier pair `(u, v)` lower-bounds `P.dualOptVal x`. -/
theorem dualFun_le_dualOptVal (P : ParamProgram X Y ιIneq ιEq) {x : X} {u : ιIneq → ℝ}
    (hu : ∀ j, 0 ≤ u j) (v : ιEq → ℝ) : P.dualFun x u v ≤ P.dualOptVal x :=
  le_sSup ⟨u, v, hu, rfl⟩

/-- Universal upper-bound characterization of `ParamProgram.dualOptVal` in `EReal`. -/
theorem dualOptVal_le_iff (P : ParamProgram X Y ιIneq ιEq) {x : X} {r : EReal} :
    P.dualOptVal x ≤ r ↔ ∀ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) →
      P.dualFun x u v ≤ r := by
  rw [dualOptVal_def, sSup_le_iff]
  exact ⟨fun h u v hu ↦ h _ ⟨u, v, hu, rfl⟩, fun h _ ⟨u, v, hu, heq⟩ ↦ heq ▸ h u v hu⟩

/-- The subset `X_D ⊆ X` of upper-level allocations admitting a zero-gap dual certificate. -/
def strongDualSet (P : ParamProgram X Y ιIneq ιEq) : Set X :=
  {x ∈ P.upperSet | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ),
    (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x}

theorem strongDualSet_def (P : ParamProgram X Y ιIneq ιEq) :
    P.strongDualSet = {x ∈ P.upperSet | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ),
      (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x} := rfl

@[simp, grind =] theorem mem_strongDualSet_iff (P : ParamProgram X Y ιIneq ιEq) {x : X} :
    x ∈ P.strongDualSet ↔ x ∈ P.upperSet ∧
      ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x :=
  Iff.rfl

/-- The certifiable subset `{(x, y) | x ∈ P.strongDualSet ∧ y ∈ P.followerResponse x}` of the
bilevel feasible set. -/
def certifiableSet (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) :=
  {p | p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1}

theorem certifiableSet_def (P : ParamProgram X Y ιIneq ιEq) :
    P.certifiableSet = {p | p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1} := rfl

@[simp, grind =] theorem mem_certifiableSet_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.certifiableSet ↔ p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1 := Iff.rfl

/-- Every certifiable pair lies in the bilevel feasible set. -/
theorem certifiableSet_subset_bilevelFeasibleSet (P : ParamProgram X Y ιIneq ιEq) :
    P.certifiableSet ⊆ P.bilevelFeasibleSet := fun _ ⟨hx, hy⟩ ↦ ⟨hx.1, hy⟩

/-- Unconditional characterization of when `P.certifiableSet = P.bilevelFeasibleSet`. -/
theorem certifiableSet_eq_bilevelFeasibleSet_iff (P : ParamProgram X Y ιIneq ιEq) :
    P.certifiableSet = P.bilevelFeasibleSet ↔
      ∀ x ∈ P.upperSet, (P.followerResponse x).Nonempty → x ∈ P.strongDualSet := by
  refine ⟨fun heq x hx ⟨y, hy⟩ ↦ ?_,
    fun h ↦ subset_antisymm P.certifiableSet_subset_bilevelFeasibleSet ?_⟩
  · have hmem : (x, y) ∈ P.certifiableSet := heq ▸ ⟨hx, hy⟩
    exact hmem.1
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨h x hx ⟨y, hy⟩, hy⟩

/-- Under `∀ x ∈ P.upperSet, (P.followerResponse x).Nonempty`, `certifiableSet =
bilevelFeasibleSet` holds iff `strongDualSet = upperSet`. -/
theorem certifiableSet_eq_bilevelFeasibleSet_iff_strongDualSet
    (P : ParamProgram X Y ιIneq ιEq) (hne : ∀ x ∈ P.upperSet, (P.followerResponse x).Nonempty) :
    P.certifiableSet = P.bilevelFeasibleSet ↔ P.strongDualSet = P.upperSet := by
  rw [P.certifiableSet_eq_bilevelFeasibleSet_iff]
  refine ⟨fun h ↦ subset_antisymm (fun _ hx ↦ hx.1) fun x hx ↦ h x hx (hne x hx),
    fun h x hx _ ↦ h ▸ hx⟩

/-- The duality gap `τ(x) = φ(x) - d*(x)` in `EReal`. -/
noncomputable def dualityGap (P : ParamProgram X Y ιIneq ιEq) (x : X) : EReal :=
  P.followerOptVal x - P.dualOptVal x

theorem dualityGap_def (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.dualityGap x = P.followerOptVal x - P.dualOptVal x := rfl

/-- Unconditional weak duality at a follower-feasible point: `L(x, y, u, v) ≤ Q(y)` when `u ≥ 0`. -/
theorem lagrangian_le_obj_of_isFollowerFeasible (P : ParamProgram X Y ιIneq ιEq)
    {x : X} {y : Y} {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hy : P.IsFollowerFeasible x y) (hu : ∀ j, 0 ≤ u j) :
    P.lagrangian x y u v ≤ P.obj y := by
  have h1 : ∑ j, u j * P.ineqCon j y ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu j) (hy.2 j)
  have h2 : ∑ i, v i * P.eqCon x i y = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy.1 i, mul_zero]
  rw [lagrangian_apply, h2, add_zero]; linarith

/-- Unconditional weak duality for fixed multipliers: `d(x, u, v) ≤ φ(x)` when `u ≥ 0`. -/
theorem dualFun_le_followerOptVal (P : ParamProgram X Y ιIneq ιEq) (x : X)
    {u : ιIneq → ℝ} (hu : ∀ j, 0 ≤ u j) (v : ιEq → ℝ) :
    P.dualFun x u v ≤ P.followerOptVal x :=
  (P.le_followerOptVal_iff).2 fun y hy ↦
    (P.dualFun_le_lagrangian x y u v).trans
      (EReal.coe_le_coe_iff.2 (P.lagrangian_le_obj_of_isFollowerFeasible hy hu))

/-- Unconditional weak duality: `d*(x) ≤ φ(x)` in `EReal`. -/
theorem dualOptVal_le_followerOptVal (P : ParamProgram X Y ιIneq ιEq) (x : X) :
    P.dualOptVal x ≤ P.followerOptVal x :=
  (P.dualOptVal_le_iff).2 fun _ v hu ↦ P.dualFun_le_followerOptVal x hu v

end LagrangianAndDual

/-! ### 2. Convexity, Differentiability, and Stationarity of the Follower Lagrangian -/

section ConvexLagrangian

variable {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ιIneq] [Fintype ιEq]

private lemma convexOn_nonneg_sum_mul {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) {f : κ → E → ℝ}
    (hf : ∀ k, ConvexOn ℝ Set.univ (f k)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ k, w k * f k z) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := (hf k).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at h1
  nlinarith [hw k]

private lemma convexOn_affine_sum {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] (w : κ → ℝ) {g : κ → E → ℝ}
    (hg : ∀ k, ∃ (L : E →L[ℝ] ℝ) (c : ℝ), g k = fun y ↦ L y + c) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ k, w k * g k z) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  choose L c hLc using hg
  have heq (z : E) : (∑ k, w k * g k z) = (∑ k, w k * L k z) + ∑ k, w k * c k := by
    simp only [hLc, mul_add, Finset.sum_add_distrib]
  simp only [smul_eq_mul, heq]
  have hlin : (∑ k, w k * L k (a • y₁ + b • y₂)) =
      a * (∑ k, w k * L k y₁) + b * (∑ k, w k * L k y₂) := by
    simp only [map_add, map_smul, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hc : (∑ k, w k * c k) = a * (∑ k, w k * c k) + b * (∑ k, w k * c k) := by
    rw [← add_mul, hab, one_mul]
  have hres : (∑ k, w k * L k (a • y₁ + b • y₂)) + ∑ k, w k * c k =
      a * ((∑ k, w k * L k y₁) + ∑ k, w k * c k) +
        b * ((∑ k, w k * L k y₂) + ∑ k, w k * c k) := by
    calc (∑ k, w k * L k (a • y₁ + b • y₂)) + ∑ k, w k * c k
        = (a * ∑ k, w k * L k y₁ + b * ∑ k, w k * L k y₂) +
            (a * ∑ k, w k * c k + b * ∑ k, w k * c k) := by
              conv_lhs => rw [hlin, hc]
      _ = a * ((∑ k, w k * L k y₁) + ∑ k, w k * c k) +
            b * ((∑ k, w k * L k y₂) + ∑ k, w k * c k) := by ring
  exact hres.le

/-- Convexity of `z ↦ L(x, z, u, v)` on `Set.univ` when `Q` and each `G_j` are convex,
`u ≥ 0`, and each `H_i(x, ·)` is continuous affine. -/
theorem lagrangian_convexOn (P : ParamProgram X Y ιIneq ιEq) {x : X}
    {u : ιIneq → ℝ} (hu : ∀ j, 0 ≤ u j) (v : ιEq → ℝ)
    (hQ : ConvexOn ℝ Set.univ P.obj) (hG : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hH : ∀ i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    ConvexOn ℝ Set.univ (fun z ↦ P.lagrangian x z u v) := by
  have hGsum := convexOn_nonneg_sum_mul hu hG
  have hHsum := convexOn_affine_sum v hH
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := hQ.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  have h2 := hGsum.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  have h3 := hHsum.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  simp only [lagrangian_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linarith

/-- Global Fréchet differentiability of `z ↦ L(x, z, u, v)` when `Q`, each `G_j`, and each
`H_i(x, ·)` are differentiable. -/
theorem lagrangian_differentiable (P : ParamProgram X Y ιIneq ιEq) {x : X}
    (u : ιIneq → ℝ) (v : ιEq → ℝ)
    (hQ : Differentiable ℝ P.obj) (hG : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH : ∀ i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    Differentiable ℝ (fun z ↦ P.lagrangian x z u v) := by
  have hHdiff : ∀ i, Differentiable ℝ (P.eqCon x i) := fun i ↦ by
    rcases hH i with ⟨L, c, heq⟩; rw [heq]; exact L.differentiable.add_const c
  intro z
  have h1 : DifferentiableAt ℝ P.obj z := hQ z
  have h2 : DifferentiableAt ℝ (fun w ↦ ∑ j, u j * P.ineqCon j w) z :=
    DifferentiableAt.fun_sum fun j _ ↦ (hG j z).const_mul (u j)
  have h3 : DifferentiableAt ℝ (fun w ↦ ∑ i, v i * P.eqCon x i w) z :=
    DifferentiableAt.fun_sum fun i _ ↦ (hHdiff i z).const_mul (v i)
  exact (h1.add h2).add h3

/-- Under convexity and differentiability, vanishing Fréchet derivative of `z ↦ L(x, z, u, v)` at
`z` implies `d(x, u, v) = L(x, z, u, v)`. -/
theorem dualFun_eq_lagrangian_of_fderiv_eq_zero (P : ParamProgram X Y ιIneq ιEq) {x : X} {z : Y}
    {u : ιIneq → ℝ} (hu : ∀ j, 0 ≤ u j) {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hstat : fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0) :
    P.dualFun x u v = (P.lagrangian x z u v : EReal) := by
  have hconv := P.lagrangian_convexOn hu v hQ_conv hG_conv hH_aff
  have hdiff := P.lagrangian_differentiable u v hQ_diff hG_diff hH_aff
  have hfd : HasFDerivAt (fun w ↦ P.lagrangian x w u v) (0 : Y →L[ℝ] ℝ) z :=
    hstat ▸ (hdiff z).hasFDerivAt
  have hmin : IsMinOn (fun w ↦ P.lagrangian x w u v) Set.univ z :=
    hconv.isMinOn_univ_of_hasFDerivAt_zero hfd
  exact le_antisymm (P.dualFun_le_lagrangian x z u v)
    ((P.le_dualFun_iff).2 fun w ↦ EReal.coe_le_coe_iff.2 (hmin (mem_univ w)))

end ConvexLagrangian

section GradientStationarity

variable {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιIneq] [Fintype ιEq]

/-- On a complete real inner product space, `fderiv ℝ (L x · u v) z = 0` is equivalent to
`gradient (L x · u v) z = 0`. -/
theorem fderiv_lagrangian_eq_zero_iff_gradient
    (P : ParamProgram X Y ιIneq ιEq) (x : X) (z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ↔
      ∇ (fun w ↦ P.lagrangian x w u v) z = 0 := by
  rw [gradient, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ Y).symm.injective]

end GradientStationarity

/-! ### 3. Single-Level and ε-Relaxed Formulations -/

section LDRDefs

variable {X Y ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- `ε`-relaxed Lagrange-dual (LDR) feasibility: common constraints and
`(Q(y) : EReal) ≤ d(x, u, v) + (ε : EReal)`. -/
def IsLDRFeasibleEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    (P.obj y : EReal) ≤ P.dualFun x u v + (ε : EReal)

theorem isLDRFeasibleEps_def (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsLDRFeasibleEps ε x y u v =
      (x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        (P.obj y : EReal) ≤ P.dualFun x u v + (ε : EReal)) := rfl

@[simp, grind =] theorem isLDRFeasibleEps_iff (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ)
    (x : X) (y : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsLDRFeasibleEps ε x y u v ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        (P.obj y : EReal) ≤ P.dualFun x u v + (ε : EReal) := Iff.rfl

/-- Exact (`ε = 0`) LDR feasibility. -/
def IsLDRFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop := P.IsLDRFeasibleEps 0 x y u v

@[simp, grind =] theorem isLDRFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsLDRFeasible x y u v ↔ P.IsLDRFeasibleEps 0 x y u v := Iff.rfl

/-- Projection of the `ε`-LDR feasible set onto `(x, y)`. -/
def ldrProjEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) : Set (X × Y) :=
  {p | ∃ u v, P.IsLDRFeasibleEps ε p.1 p.2 u v}

/-- Projection of the exact LDR feasible set onto `(x, y)`. -/
def ldrProj (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) := P.ldrProjEps 0

@[simp, grind =] theorem mem_ldrProjEps_iff (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {p : X × Y} :
    p ∈ P.ldrProjEps ε ↔ ∃ u v, P.IsLDRFeasibleEps ε p.1 p.2 u v := Iff.rfl

@[simp, grind =] theorem mem_ldrProj_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.ldrProj ↔ ∃ u v, P.IsLDRFeasible p.1 p.2 u v := Iff.rfl

end LDRDefs

section ReformulationDefs

variable {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ιIneq] [Fintype ιEq]

/-- KKT-based MPCC feasibility: `x ∈ X`, `y ∈ F(x)`, `u ≥ 0`, `D_y L(x, y, u, v) = 0`, and
complementarity `u_j G_j(y) = 0`. -/
def IsMPCCFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 ∧ ∀ j, u j * P.ineqCon j y = 0

@[simp, grind =] theorem isMPCCFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsMPCCFeasible x y u v ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 ∧ ∀ j, u j * P.ineqCon j y = 0 :=
  Iff.rfl

/-- `ε`-relaxed Wolfe-duality (WDP) feasibility: common constraints, `D_z L(x, z, u, v) = 0`, and
`Q(y) - L(x, z, u, v) ≤ ε`. -/
def IsWDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.lagrangian x z u v ≤ ε

@[simp, grind =] theorem isWDPFeasibleEps_iff (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ)
    (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsWDPFeasibleEps ε x y z u v ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.lagrangian x z u v ≤ ε :=
  Iff.rfl

/-- `ε`-relaxed Mond–Weir (MDP) feasibility: common constraints, `D_z L(x, z, u, v) = 0`,
`Q(y) - Q(z) ≤ ε`, and `∑ u_j G_j(z) + ∑ v_i H_i(x, z) ≥ 0`. -/
def IsMDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.obj z ≤ ε ∧
    0 ≤ (∑ j, u j * P.ineqCon j z) + (∑ i, v i * P.eqCon x i z)

@[simp, grind =] theorem isMDPFeasibleEps_iff (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ)
    (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsMDPFeasibleEps ε x y z u v ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.obj z ≤ ε ∧
        0 ≤ (∑ j, u j * P.ineqCon j z) + (∑ i, v i * P.eqCon x i z) := Iff.rfl

/-- `ε`-relaxed extended Mond–Weir (eMDP) feasibility: common constraints, `D_z L(x, z, u, v) = 0`,
`Q(y) - Q(z) ≤ ε`, `u_j G_j(z) ≥ 0` for all `j`, and `v_i H_i(x, z) = 0` for all `i : ιEq`. -/
def IsEMDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.obj z ≤ ε ∧
    (∀ j, 0 ≤ u j * P.ineqCon j z) ∧ (∀ i, v i * P.eqCon x i z = 0)

@[simp, grind =] theorem isEMDPFeasibleEps_iff (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ)
    (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsEMDPFeasibleEps ε x y z u v ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
        fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj y - P.obj z ≤ ε ∧
        (∀ j, 0 ≤ u j * P.ineqCon j z) ∧ (∀ i, v i * P.eqCon x i z = 0) := Iff.rfl

/-- Exact (`ε = 0`) WDP feasibility. -/
def IsWDPFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop := P.IsWDPFeasibleEps 0 x y z u v

/-- Exact (`ε = 0`) MDP feasibility. -/
def IsMDPFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop := P.IsMDPFeasibleEps 0 x y z u v

/-- Exact (`ε = 0`) eMDP feasibility. -/
def IsEMDPFeasible (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop := P.IsEMDPFeasibleEps 0 x y z u v

@[simp, grind =] theorem isWDPFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsWDPFeasible x y z u v ↔ P.IsWDPFeasibleEps 0 x y z u v := Iff.rfl

@[simp, grind =] theorem isMDPFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsMDPFeasible x y z u v ↔ P.IsMDPFeasibleEps 0 x y z u v := Iff.rfl

@[simp, grind =] theorem isEMDPFeasible_iff (P : ParamProgram X Y ιIneq ιEq) (x : X) (y z : Y)
    (u : ιIneq → ℝ) (v : ιEq → ℝ) :
    P.IsEMDPFeasible x y z u v ↔ P.IsEMDPFeasibleEps 0 x y z u v := Iff.rfl

/-- Projection of the MPCC feasible set onto `(x, y)`. -/
def mpccProj (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) :=
  {p | ∃ u v, P.IsMPCCFeasible p.1 p.2 u v}

/-- Projection of the `ε`-WDP feasible set onto `(x, y)`. -/
def wdpProjEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) : Set (X × Y) :=
  {p | ∃ z u v, P.IsWDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of the `ε`-MDP feasible set onto `(x, y)`. -/
def mdpProjEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) : Set (X × Y) :=
  {p | ∃ z u v, P.IsMDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of the `ε`-eMDP feasible set onto `(x, y)`. -/
def emdpProjEps (P : ParamProgram X Y ιIneq ιEq) (ε : ℝ) : Set (X × Y) :=
  {p | ∃ z u v, P.IsEMDPFeasibleEps ε p.1 p.2 z u v}

/-- Projection of the exact WDP feasible set onto `(x, y)`. -/
def wdpProj (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) := P.wdpProjEps 0

/-- Projection of the exact MDP feasible set onto `(x, y)`. -/
def mdpProj (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) := P.mdpProjEps 0

/-- Projection of the exact eMDP feasible set onto `(x, y)`. -/
def emdpProj (P : ParamProgram X Y ιIneq ιEq) : Set (X × Y) := P.emdpProjEps 0

@[simp, grind =] theorem mem_mpccProj_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.mpccProj ↔ ∃ u v, P.IsMPCCFeasible p.1 p.2 u v := Iff.rfl

@[simp, grind =] theorem mem_wdpProjEps_iff (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {p : X × Y} :
    p ∈ P.wdpProjEps ε ↔ ∃ z u v, P.IsWDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl

@[simp, grind =] theorem mem_mdpProjEps_iff (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {p : X × Y} :
    p ∈ P.mdpProjEps ε ↔ ∃ z u v, P.IsMDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl

@[simp, grind =] theorem mem_emdpProjEps_iff (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ}
    {p : X × Y} :
    p ∈ P.emdpProjEps ε ↔ ∃ z u v, P.IsEMDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl

@[simp, grind =] theorem mem_wdpProj_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.wdpProj ↔ ∃ z u v, P.IsWDPFeasible p.1 p.2 z u v := Iff.rfl

@[simp, grind =] theorem mem_mdpProj_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.mdpProj ↔ ∃ z u v, P.IsMDPFeasible p.1 p.2 z u v := Iff.rfl

@[simp, grind =] theorem mem_emdpProj_iff (P : ParamProgram X Y ιIneq ιEq) {p : X × Y} :
    p ∈ P.emdpProj ↔ ∃ z u v, P.IsEMDPFeasible p.1 p.2 z u v := Iff.rfl

/-- Every `ε`-eMDP feasible point is `ε`-MDP feasible. -/
theorem IsEMDPFeasibleEps.toMDP (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {x : X} {y z : Y}
    {u : ιIneq → ℝ} {v : ιEq → ℝ} (h : P.IsEMDPFeasibleEps ε x y z u v) :
    P.IsMDPFeasibleEps ε x y z u v := by
  rcases h with ⟨hx, hy, hu, hstat, hgap, huG, hvH⟩
  refine ⟨hx, hy, hu, hstat, hgap, ?_⟩
  have h1 : 0 ≤ ∑ j, u j * P.ineqCon j z := Finset.sum_nonneg fun j _ ↦ huG j
  have h2 : ∑ i, v i * P.eqCon x i z = 0 := Finset.sum_eq_zero fun i _ ↦ hvH i
  linarith

/-- Every `ε`-MDP feasible point is `ε`-WDP feasible. -/
theorem IsMDPFeasibleEps.toWDP (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {x : X} {y z : Y}
    {u : ιIneq → ℝ} {v : ιEq → ℝ} (h : P.IsMDPFeasibleEps ε x y z u v) :
    P.IsWDPFeasibleEps ε x y z u v := by
  rcases h with ⟨hx, hy, hu, hstat, hgap, hdual⟩
  refine ⟨hx, hy, hu, hstat, ?_⟩
  rw [lagrangian_apply]; linarith

end ReformulationDefs

/-! ### 4. Projection Equivalence, Suboptimality Bounds, and Minimum Lifting Tolerances -/

section LDRTheorems

variable {X Y ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- **Three-term suboptimality bound (core LDR form)**: any `ε`-LDR feasible point forces
`followerOptVal x`, `dualOptVal x`, and `dualFun x u v` to be finite real numbers whose three
nonnegative gap terms sum to at most `ε` (hence automatically `0 ≤ ε`). -/
theorem three_term_suboptimality_of_isLDRFeasibleEps (P : ParamProgram X Y ιIneq ιEq)
    {ε : ℝ} {x : X} {y : Y} {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (h : P.IsLDRFeasibleEps ε x y u v) :
    ∃ (φ dStar duv : ℝ),
      P.followerOptVal x = (φ : EReal) ∧
      P.dualOptVal x = (dStar : EReal) ∧
      P.dualFun x u v = (duv : EReal) ∧
      0 ≤ P.obj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (P.obj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε := by
  rcases h with ⟨_, hy, hu, hldr⟩
  have h1 : P.dualFun x u v ≤ P.dualOptVal x := P.dualFun_le_dualOptVal hu v
  have h2 : P.dualOptVal x ≤ P.followerOptVal x := P.dualOptVal_le_followerOptVal x
  have h3 : P.followerOptVal x ≤ (P.obj y : EReal) := P.followerOptVal_le_of_isFollowerFeasible hy
  have hQy_le : ((P.obj y - ε : ℝ) : EReal) ≤ P.dualFun x u v := by
    have hadd := add_le_add hldr (le_refl (-ε : EReal))
    have hrhs : P.dualFun x u v + (ε : EReal) + (-ε : EReal) = P.dualFun x u v := by
      rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    have hlhs : (P.obj y : EReal) + (-ε : EReal) = ((P.obj y - ε : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
    rwa [hlhs, hrhs] at hadd
  have hduv_ne_bot : P.dualFun x u v ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hQy_le; exact EReal.coe_ne_bot _ (le_antisymm hQy_le bot_le)
  have hduv_ne_top : P.dualFun x u v ≠ ⊤ := fun htop ↦ by
    have hle := h1.trans (h2.trans h3)
    rw [htop] at hle; exact EReal.coe_ne_top _ (le_antisymm le_top hle)
  have hdStar_ne_bot : P.dualOptVal x ≠ ⊥ := fun hbot ↦
    hduv_ne_bot (le_antisymm (h1.trans (le_of_eq hbot)) bot_le)
  have hdStar_ne_top : P.dualOptVal x ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top _ (le_antisymm le_top (htop ▸ (h2.trans h3)))
  have hφ_ne_bot : P.followerOptVal x ≠ ⊥ := fun hbot ↦
    hdStar_ne_bot (le_antisymm (h2.trans (le_of_eq hbot)) bot_le)
  have hφ_ne_top : P.followerOptVal x ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top _ (le_antisymm le_top (htop ▸ h3))
  set φ : ℝ := (P.followerOptVal x).toReal
  set dStar : ℝ := (P.dualOptVal x).toReal
  set duv : ℝ := (P.dualFun x u v).toReal
  have hφ_eq : P.followerOptVal x = (φ : EReal) := (EReal.coe_toReal hφ_ne_top hφ_ne_bot).symm
  have hdStar_eq : P.dualOptVal x = (dStar : EReal) :=
    (EReal.coe_toReal hdStar_ne_top hdStar_ne_bot).symm
  have hduv_eq : P.dualFun x u v = (duv : EReal) :=
    (EReal.coe_toReal hduv_ne_top hduv_ne_bot).symm
  have hl1 : duv ≤ dStar := EReal.coe_le_coe_iff.1 (hduv_eq ▸ hdStar_eq ▸ h1)
  have hl2 : dStar ≤ φ := EReal.coe_le_coe_iff.1 (hdStar_eq ▸ hφ_eq ▸ h2)
  have hl3 : φ ≤ P.obj y := EReal.coe_le_coe_iff.1 (hφ_eq ▸ h3)
  have hle_eps : P.obj y - duv ≤ ε := by
    have h0 := EReal.coe_le_coe_iff.1 (hduv_eq ▸ hQy_le); linarith
  exact ⟨φ, dStar, duv, hφ_eq, hdStar_eq, hduv_eq, sub_nonneg.2 hl3, sub_nonneg.2 hl2,
    sub_nonneg.2 hl1, by linarith⟩

/-- **Minimum lifting tolerance for LDR (above threshold)**: for `x ∈ P.upperSet`,
`y ∈ P.followerResponse x`, and `ε > τ(x)`, `(x, y)` lifts to `ε`-LDR. -/
theorem ldr_lift_of_dualityGap_lt (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε : ℝ}
    (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x) (hgt : P.dualityGap x < (ε : EReal)) :
    (x, y) ∈ P.ldrProjEps ε := by
  have hy_feas : P.IsFollowerFeasible x y := hy.1
  have hopt : P.followerOptVal x = (P.obj y : EReal) :=
    ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy).2.symm
  have hd_lt : ((P.obj y - ε : ℝ) : EReal) < P.dualOptVal x := by
    rw [dualityGap_def, hopt] at hgt
    have hle_opt : P.dualOptVal x ≤ (P.obj y : EReal) := hopt ▸ P.dualOptVal_le_followerOptVal x
    rcases eq_or_ne (P.dualOptVal x) ⊥ with hbot | hne_bot
    · rw [hbot] at hgt; exact absurd hgt (not_lt.2 le_top)
    · lift P.dualOptVal x to ℝ using ⟨(hle_opt.trans_lt (EReal.coe_lt_top _)).ne, hne_bot⟩ with d
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hgt
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r, ⟨u, v, hu, rfl⟩, hr⟩ := lt_sSup_iff.1 hd_lt
  refine ⟨u, v, hx, hy_feas, hu, ?_⟩
  have hadd := add_le_add hr.le (le_refl (ε : EReal))
  rw [← EReal.coe_add, sub_add_cancel] at hadd
  exact hadd

/-- **Minimum lifting tolerance for LDR (below threshold)**: for `y ∈ P.followerResponse x` and
`ε < τ(x)`, no lift to `ε`-LDR exists. -/
theorem not_ldr_lift_of_lt_dualityGap (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε : ℝ}
    (hy : y ∈ P.followerResponse x) (hlt : (ε : EReal) < P.dualityGap x) :
    (x, y) ∉ P.ldrProjEps ε := by
  rintro ⟨u, v, _, _, hu, hldr⟩
  have hopt : P.followerOptVal x = (P.obj y : EReal) :=
    ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy).2.symm
  have hd_le : P.dualFun x u v ≤ P.dualOptVal x := P.dualFun_le_dualOptVal hu v
  have hle_sum : (P.obj y : EReal) ≤ P.dualOptVal x + (ε : EReal) :=
    hldr.trans (add_le_add hd_le (le_refl (ε : EReal)))
  have hle_opt : P.dualOptVal x ≤ (P.obj y : EReal) := hopt ▸ P.dualOptVal_le_followerOptVal x
  rcases eq_or_ne (P.dualOptVal x) ⊥ with hbot | hne_bot
  · rw [hbot, EReal.bot_add] at hle_sum
    exact EReal.coe_ne_bot _ (le_antisymm hle_sum bot_le)
  · rw [dualityGap_def, hopt] at hlt
    lift P.dualOptVal x to ℝ using ⟨(hle_opt.trans_lt (EReal.coe_lt_top _)).ne, hne_bot⟩ with d
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle_sum
    linarith

/-- **Minimum lifting tolerance for LDR (at threshold `ε = τ(x)`)**: a lift exists if and only
if the dual supremum `d*(x)` is attained. -/
theorem ldr_lift_at_dualityGap_iff (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε : ℝ}
    (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x) (heq : (ε : EReal) = P.dualityGap x) :
    (x, y) ∈ P.ldrProjEps ε ↔
      ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.dualOptVal x := by
  have hy_feas : P.IsFollowerFeasible x y := hy.1
  have hopt : P.followerOptVal x = (P.obj y : EReal) :=
    ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy).2.symm
  have hle_opt : P.dualOptVal x ≤ (P.obj y : EReal) := hopt ▸ P.dualOptVal_le_followerOptVal x
  have hne_bot : P.dualOptVal x ≠ ⊥ := fun hbot ↦ by
    rw [dualityGap_def, hopt, hbot] at heq
    exact EReal.coe_ne_top ε heq
  have hne_top : P.dualOptVal x ≠ ⊤ := (hle_opt.trans_lt (EReal.coe_lt_top _)).ne
  set d : ℝ := (P.dualOptVal x).toReal
  have hd_real : P.dualOptVal x = (d : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have heps : ε = P.obj y - d := by
    rw [dualityGap_def, hopt, hd_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    exact heq
  refine ⟨fun ⟨u, v, _, _, hu, hldr⟩ ↦
      ⟨u, v, hu, le_antisymm (P.dualFun_le_dualOptVal hu v) ?_⟩,
    fun ⟨u, v, hu, hd_eq⟩ ↦ ⟨u, v, hx, hy_feas, hu, ?_⟩⟩
  · have hsum : ((P.obj y - ε : ℝ) : EReal) ≤ P.dualFun x u v := by
      have h1 := add_le_add hldr (le_refl (-ε : EReal))
      have h2 : P.dualFun x u v + (ε : EReal) + (-ε : EReal) = P.dualFun x u v := by
        rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      have h3 : (P.obj y : EReal) + (-ε : EReal) = ((P.obj y - ε : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
      rwa [h3, h2] at h1
    rwa [heps, sub_sub_cancel, ← hd_real] at hsum
  · rw [hd_eq, hd_real, ← EReal.coe_add, heps, add_sub_cancel]

end LDRTheorems

section MainTheorems

variable {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ιIneq] [Fintype ιEq]

private lemma ldr_of_wdpEps (P : ParamProgram X Y ιIneq ιEq) {ε : ℝ} {x : X} {y z : Y}
    {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (h : P.IsWDPFeasibleEps ε x y z u v) : P.IsLDRFeasibleEps ε x y u v := by
  rcases h with ⟨hx, hy, hu, hstat, hgap⟩
  have hd : P.dualFun x u v = (P.lagrangian x z u v : EReal) :=
    P.dualFun_eq_lagrangian_of_fderiv_eq_zero hu hQ_conv hQ_diff hG_conv hG_diff (hH_aff x) hstat
  refine ⟨hx, hy, hu, ?_⟩
  rw [hd, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma ldr_of_mpcc (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (h : P.IsMPCCFeasible x y u v) : P.IsLDRFeasible x y u v := by
  rcases h with ⟨hx, hy, hu, hstat, hcompl⟩
  have hd : P.dualFun x u v = (P.lagrangian x y u v : EReal) :=
    P.dualFun_eq_lagrangian_of_fderiv_eq_zero hu hQ_conv hQ_diff hG_conv hG_diff (hH_aff x) hstat
  have hL : P.lagrangian x y u v = P.obj y := by
    rw [lagrangian_apply, Finset.sum_eq_zero fun j _ ↦ hcompl j,
      Finset.sum_eq_zero fun i _ ↦ by rw [hy.1 i, mul_zero], add_zero, add_zero]
  refine ⟨hx, hy, hu, ?_⟩
  rw [hd, hL, EReal.coe_zero, add_zero]

private lemma mpcc_and_emdp_of_mem_certifiableSet (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    (hQ_diff : Differentiable ℝ P.obj) (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hp : (x, y) ∈ P.certifiableSet) :
    ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.IsMPCCFeasible x y u v ∧
      (∀ ε, 0 ≤ ε → P.IsEMDPFeasibleEps ε x y y u v) ∧
      (∀ ε, 0 ≤ ε → P.IsLDRFeasibleEps ε x y u v) := by
  rcases hp with ⟨⟨hx, u, v, hu, hdual⟩, hy_resp⟩
  rcases (P.mem_followerResponse_iff_followerOptVal_eq).1 hy_resp with ⟨hy_feas, hopt⟩
  have hd_eq : P.dualFun x u v = (P.obj y : EReal) := hdual.trans hopt.symm
  have hd_le_L : P.dualFun x u v ≤ (P.lagrangian x y u v : EReal) := P.dualFun_le_lagrangian x y u v
  have hL_le_Q : (P.lagrangian x y u v : EReal) ≤ (P.obj y : EReal) :=
    EReal.coe_le_coe_iff.2 (P.lagrangian_le_obj_of_isFollowerFeasible hy_feas hu)
  have hL_eq : P.lagrangian x y u v = P.obj y :=
    EReal.coe_eq_coe_iff.1 (le_antisymm hL_le_Q (hd_eq ▸ hd_le_L))
  have hsumG : ∑ j, u j * P.ineqCon j y = 0 := by
    have heq0 : ∑ i, v i * P.eqCon x i y = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hy_feas.1 i, mul_zero]
    have h := hL_eq
    rw [lagrangian_apply, heq0, add_zero] at h
    linarith
  have hcompl : ∀ j, u j * P.ineqCon j y = 0 := fun j ↦ by
    have hnonpos : ∀ k ∈ (Finset.univ : Finset ιIneq), u k * P.ineqCon k y ≤ 0 := fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hu k) (hy_feas.2 k)
    exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsumG j (Finset.mem_univ j)
  have hmin : IsMinOn (fun w ↦ P.lagrangian x w u v) Set.univ y := fun w _ ↦
    EReal.coe_le_coe_iff.1 (by
      calc (P.lagrangian x y u v : EReal) = (P.obj y : EReal) :=
            congrArg (fun r : ℝ ↦ (r : EReal)) hL_eq
        _ = P.dualFun x u v := hd_eq.symm
        _ ≤ (P.lagrangian x w u v : EReal) := P.dualFun_le_lagrangian x w u v)
  have hloc : IsLocalMin (fun w ↦ P.lagrangian x w u v) y :=
    Eventually.of_forall fun w ↦ hmin (mem_univ w)
  have hdiff := P.lagrangian_differentiable u v hQ_diff hG_diff (hH_aff x) y
  have hstat : fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 :=
    hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  refine ⟨u, v, hu, ⟨hx, hy_feas, hu, hstat, hcompl⟩, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · refine ⟨hx, hy_feas, hu, hstat, by linarith, fun j ↦ (hcompl j).ge, fun i ↦ by
      rw [hy_feas.1 i, mul_zero]⟩
  · refine ⟨hx, hy_feas, hu, ?_⟩
    rw [hd_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Projection equivalence (LDR)**: the projection of exact LDR onto `(x, y)` equals
`P.certifiableSet`. -/
theorem ldrProj_eq_certifiableSet (P : ParamProgram X Y ιIneq ιEq)
    (hQ_diff : Differentiable ℝ P.obj) (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.ldrProj = P.certifiableSet := by
  ext ⟨x, y⟩
  refine ⟨fun ⟨u, v, hx, hy, hu, hle⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [EReal.coe_zero, add_zero] at hle
    have hd_le_opt : P.dualFun x u v ≤ P.followerOptVal x := P.dualFun_le_followerOptVal x hu v
    have hopt_le_Q : P.followerOptVal x ≤ (P.obj y : EReal) :=
      P.followerOptVal_le_of_isFollowerFeasible hy
    have heq_opt : P.followerOptVal x = (P.obj y : EReal) :=
      le_antisymm hopt_le_Q (hle.trans hd_le_opt)
    have hdual : P.dualFun x u v = P.followerOptVal x :=
      le_antisymm hd_le_opt (heq_opt ▸ hle)
    exact ⟨⟨hx, u, v, hu, hdual⟩,
      (P.mem_followerResponse_iff_followerOptVal_eq).2 ⟨hy, heq_opt.symm⟩⟩
  · obtain ⟨u, v, _, _, _, hldr⟩ :=
      mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff hp
    exact ⟨u, v, hldr 0 le_rfl⟩

/-- **Projection equivalence (MPCC)**: the projection of MPCC onto `(x, y)` equals
`P.certifiableSet`. -/
theorem mpccProj_eq_certifiableSet (P : ParamProgram X Y ιIneq ιEq)
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.mpccProj = P.certifiableSet := by
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨u, v, hmpcc⟩
    rw [← P.ldrProj_eq_certifiableSet hQ_diff hG_diff hH_aff]
    exact ⟨u, v, ldr_of_mpcc P hQ_conv hQ_diff hG_conv hG_diff hH_aff hmpcc⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨u, v, _, hmpcc, _, _⟩ :=
      mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff hp
    exact ⟨u, v, hmpcc⟩

/-- **Projection equivalence (WDP)**: the projection of exact WDP onto `(x, y)` equals
`P.certifiableSet`. -/
theorem wdpProj_eq_certifiableSet (P : ParamProgram X Y ιIneq ιEq)
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.wdpProj = P.certifiableSet := by
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨z, u, v, hwdp⟩
    rw [← P.ldrProj_eq_certifiableSet hQ_diff hG_diff hH_aff]
    exact ⟨u, v, ldr_of_wdpEps P hQ_conv hQ_diff hG_conv hG_diff hH_aff hwdp⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨u, v, _, _, hemdp, _⟩ :=
      mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff hp
    exact ⟨y, u, v, (hemdp 0 le_rfl).toMDP.toWDP⟩

/-- **Projection equivalence (MDP)**: the projection of exact MDP onto `(x, y)` equals
`P.certifiableSet`. -/
theorem mdpProj_eq_certifiableSet (P : ParamProgram X Y ιIneq ιEq)
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.mdpProj = P.certifiableSet := by
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨z, u, v, hmdp⟩
    rw [← P.wdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff]
    exact ⟨z, u, v, hmdp.toWDP⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨u, v, _, _, hemdp, _⟩ :=
      mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff hp
    exact ⟨y, u, v, (hemdp 0 le_rfl).toMDP⟩

/-- **Projection equivalence (eMDP)**: the projection of exact eMDP onto `(x, y)` equals
`P.certifiableSet`. -/
theorem emdpProj_eq_certifiableSet (P : ParamProgram X Y ιIneq ιEq)
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.emdpProj = P.certifiableSet := by
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨z, u, v, hemdp⟩
    rw [← P.mdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff]
    exact ⟨z, u, v, hemdp.toMDP⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨u, v, _, _, hemdp, _⟩ :=
      mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff hp
    exact ⟨y, u, v, hemdp 0 le_rfl⟩

/-- **Three-term suboptimality bound (WDP)**: holds for every `ε`-WDP feasible point under
convexity, Fréchet differentiability, and continuous affinity. -/
theorem three_term_suboptimality_of_isWDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq)
    {ε : ℝ} {x : X} {y z : Y} {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (h : P.IsWDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      P.followerOptVal x = (φ : EReal) ∧
      P.dualOptVal x = (dStar : EReal) ∧
      P.dualFun x u v = (duv : EReal) ∧
      0 ≤ P.obj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (P.obj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  P.three_term_suboptimality_of_isLDRFeasibleEps
    (ldr_of_wdpEps P hQ_conv hQ_diff hG_conv hG_diff hH_aff h)

/-- **Three-term suboptimality bound (MDP)**: holds for every `ε`-MDP feasible point under
convexity, Fréchet differentiability, and continuous affinity. -/
theorem three_term_suboptimality_of_isMDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq)
    {ε : ℝ} {x : X} {y z : Y} {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (h : P.IsMDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      P.followerOptVal x = (φ : EReal) ∧
      P.dualOptVal x = (dStar : EReal) ∧
      P.dualFun x u v = (duv : EReal) ∧
      0 ≤ P.obj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (P.obj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  P.three_term_suboptimality_of_isWDPFeasibleEps hQ_conv hQ_diff hG_conv hG_diff hH_aff h.toWDP

/-- **Three-term suboptimality bound (eMDP)**: holds for every `ε`-eMDP feasible point under
convexity, Fréchet differentiability, and continuous affinity. -/
theorem three_term_suboptimality_of_isEMDPFeasibleEps (P : ParamProgram X Y ιIneq ιEq)
    {ε : ℝ} {x : X} {y z : Y} {u : ιIneq → ℝ} {v : ιEq → ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (h : P.IsEMDPFeasibleEps ε x y z u v) :
    ∃ (φ dStar duv : ℝ),
      P.followerOptVal x = (φ : EReal) ∧
      P.dualOptVal x = (dStar : EReal) ∧
      P.dualFun x u v = (duv : EReal) ∧
      0 ≤ P.obj y - φ ∧
      0 ≤ φ - dStar ∧
      0 ≤ dStar - duv ∧
      (P.obj y - φ) + (φ - dStar) + (dStar - duv) ≤ ε :=
  P.three_term_suboptimality_of_isMDPFeasibleEps hQ_conv hQ_diff hG_conv hG_diff hH_aff h.toMDP

/-- **Minimum lifting tolerance for WDP (below threshold)**: for `y ∈ P.followerResponse x` and
`ε < τ(x)`, no lift to `ε`-WDP exists. -/
theorem not_wdp_lift_of_lt_dualityGap (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε : ℝ}
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hy : y ∈ P.followerResponse x) (hlt : (ε : EReal) < P.dualityGap x) :
    (x, y) ∉ P.wdpProjEps ε := fun ⟨_, u, v, hwdp⟩ ↦
  P.not_ldr_lift_of_lt_dualityGap hy hlt
    ⟨u, v, ldr_of_wdpEps P hQ_conv hQ_diff hG_conv hG_diff hH_aff hwdp⟩

/-- **Minimum lifting tolerance for WDP (above threshold)**: under Fréchet differentiability of
`P.obj` and `P.ineqCon j` and continuous affinity of `P.eqCon x i`, when `ε > τ(x)` and the
Lagrangian infimum is attained at lifting multipliers, `(x, y)` lifts to `ε`-WDP. -/
theorem wdp_lift_of_dualityGap_lt_of_attained (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    {ε : ℝ} (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x)
    (hQ_diff : Differentiable ℝ P.obj) (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hgt : P.dualityGap x < (ε : EReal))
    (hatt : ∀ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) →
      (P.obj y : EReal) ≤ P.dualFun x u v + (ε : EReal) →
      ∃ z : Y, P.dualFun x u v = (P.lagrangian x z u v : EReal)) :
    (x, y) ∈ P.wdpProjEps ε := by
  obtain ⟨u, v, _, hy_feas, hu, hldr⟩ := P.ldr_lift_of_dualityGap_lt hx hy hgt
  obtain ⟨z, hz⟩ := hatt u v hu hldr
  have hmin : IsMinOn (fun w ↦ P.lagrangian x w u v) Set.univ z := fun w _ ↦
    EReal.coe_le_coe_iff.1 (hz ▸ P.dualFun_le_lagrangian x w u v)
  have hloc : IsLocalMin (fun w ↦ P.lagrangian x w u v) z :=
    Eventually.of_forall fun w ↦ hmin (mem_univ w)
  have hdiff := P.lagrangian_differentiable u v hQ_diff hG_diff (hH_aff x) z
  have hstat : fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 :=
    hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  have hgap : P.obj y - P.lagrangian x z u v ≤ ε := by
    rw [hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hldr; linarith
  exact ⟨z, u, v, hx, hy_feas, hu, hstat, hgap⟩

/-- **Minimum lifting tolerance for WDP (at threshold `ε = τ(x)`)**: under convexity, Fréchet
differentiability, and continuous affinity, when the Lagrangian infimum is attained at dual-optimal
multipliers, a `τ(x)`-WDP lift exists iff `d*(x)` is attained. -/
theorem wdp_lift_at_dualityGap_iff_of_attained (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    {ε : ℝ} (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x)
    (hQ_conv : ConvexOn ℝ Set.univ P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (heq : (ε : EReal) = P.dualityGap x)
    (hatt : ∀ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) →
      P.dualFun x u v = P.dualOptVal x →
      ∃ z : Y, P.dualFun x u v = (P.lagrangian x z u v : EReal)) :
    (x, y) ∈ P.wdpProjEps ε ↔
      ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.dualOptVal x := by
  refine ⟨fun ⟨_, u, v, hwdp⟩ ↦ (P.ldr_lift_at_dualityGap_iff hx hy heq).1
      ⟨u, v, ldr_of_wdpEps P hQ_conv hQ_diff hG_conv hG_diff hH_aff hwdp⟩,
    fun ⟨u, v, hu, hduv⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := hatt u v hu hduv
  have hmin : IsMinOn (fun w ↦ P.lagrangian x w u v) Set.univ z := fun w _ ↦
    EReal.coe_le_coe_iff.1 (hz ▸ P.dualFun_le_lagrangian x w u v)
  have hloc : IsLocalMin (fun w ↦ P.lagrangian x w u v) z :=
    Eventually.of_forall fun w ↦ hmin (mem_univ w)
  have hdiff := P.lagrangian_differentiable u v hQ_diff hG_diff (hH_aff x) z
  have hstat : fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 :=
    hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  have hopt : P.followerOptVal x = (P.obj y : EReal) :=
    ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy).2.symm
  have hle_opt : P.dualOptVal x ≤ (P.obj y : EReal) := hopt ▸ P.dualOptVal_le_followerOptVal x
  have hne_bot : P.dualOptVal x ≠ ⊥ := fun hbot ↦ by
    rw [dualityGap_def, hopt, hbot] at heq
    exact EReal.coe_ne_top ε heq
  have hne_top : P.dualOptVal x ≠ ⊤ := (hle_opt.trans_lt (EReal.coe_lt_top _)).ne
  set d : ℝ := (P.dualOptVal x).toReal
  have hd_real : P.dualOptVal x = (d : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have heps : ε = P.obj y - d := by
    rw [dualityGap_def, hopt, hd_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    exact heq
  have hd_eq_real : P.lagrangian x z u v = d :=
    EReal.coe_eq_coe_iff.1 (hz.symm.trans (hduv.trans hd_real))
  exact ⟨z, u, v, hx, hy.1, hu, hstat, by linarith⟩

/-- **Exact lifting at strong-duality allocations**: if `x ∈ P.strongDualSet` and
`y ∈ P.followerResponse x`, then `(x, y)` lifts to MPCC and to all four `ε`-relaxed dual
formulations for every `ε ≥ 0`. -/
theorem exact_lifts_of_mem_strongDualSet (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y}
    (hx : x ∈ P.strongDualSet) (hy : y ∈ P.followerResponse x)
    (hQ_diff : Differentiable ℝ P.obj) (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    (x, y) ∈ P.mpccProj ∧ ∀ ε : ℝ, 0 ≤ ε →
      (x, y) ∈ P.wdpProjEps ε ∧ (x, y) ∈ P.mdpProjEps ε ∧
        (x, y) ∈ P.emdpProjEps ε ∧ (x, y) ∈ P.ldrProjEps ε := by
  obtain ⟨u, v, _, hmpcc, hemdp, hldr⟩ :=
    mpcc_and_emdp_of_mem_certifiableSet P hQ_diff hG_diff hH_aff ⟨hx, hy⟩
  exact ⟨⟨u, v, hmpcc⟩, fun ε hε ↦ ⟨⟨y, u, v, (hemdp ε hε).toMDP.toWDP⟩,
    ⟨y, u, v, (hemdp ε hε).toMDP⟩, ⟨y, u, v, hemdp ε hε⟩, ⟨u, v, hldr ε hε⟩⟩⟩

end MainTheorems

end ParamProgram

/-! ### 5. Strongly Convex Infimum Attainment and WDP Specialization -/

section StronglyConvexAttainment

private lemma quadratic_lb_of_strongConvexOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) :
    ∃ A B : ℝ, ∀ z : E, (m / 2) * ‖z‖ ^ 2 - A * ‖z‖ - B ≤ f z := by
  have hcont : Continuous f :=
    continuousOn_univ.1 ((hf.convexOn (fun _ ↦ by positivity)).continuousOn isOpen_univ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨M + |f 0| + m / 2, M + |f 0| + m / 2, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have hz_b : z ∈ Metric.closedBall (0 : E) 1 :=
      Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hz)
    have hfz : -M ≤ f z := (abs_le.1 (by simpa [Real.norm_eq_abs] using hM z hz_b)).1
    have hm_bound : (m / 2) * ‖z‖ ^ 2 ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z]) (by positivity)).trans_eq
        (mul_one _)
    have hAn : 0 ≤ (M + |f 0| + m / 2) * ‖z‖ := by positivity
    linarith [abs_nonneg (f 0)]
  · let t : ℝ := ‖z‖⁻¹
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
    have hconv := hf.2 (mem_univ z) (mem_univ (0 : E)) (inv_nonneg.2 hz0.le)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hz.le)) (add_sub_cancel t 1)
    simp only [smul_zero, add_zero, sub_zero, smul_eq_mul] at hconv
    have hpt_norm : ‖t • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz0.le), inv_mul_cancel₀ hz0.ne']
    have hpt_ball : t • z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hpt_norm]
    have hpt_lb : -M ≤ f (t • z) :=
      (abs_le.1 (by simpa [Real.norm_eq_abs] using hM (t • z) hpt_ball)).1
    have hmul := mul_le_mul_of_nonneg_left (hpt_lb.trans hconv) hz0.le
    have ht_mul : ‖z‖ * t = 1 := mul_inv_cancel₀ hz0.ne'
    have hrew : ‖z‖ * (t * f z + (1 - ‖z‖⁻¹) * f 0 - t * (1 - ‖z‖⁻¹) * (m / 2 * ‖z‖ ^ 2)) =
        f z + (‖z‖ - 1) * f 0 - (m / 2) * ‖z‖ ^ 2 + (m / 2) * ‖z‖ := by
      change ‖z‖ * (t * f z + (1 - t) * f 0 - t * (1 - t) * (m / 2 * ‖z‖ ^ 2)) = _
      calc ‖z‖ * (t * f z + (1 - t) * f 0 - t * (1 - t) * (m / 2 * ‖z‖ ^ 2))
          = (‖z‖ * t) * f z + (‖z‖ - ‖z‖ * t) * f 0 -
              (m / 2) * ((‖z‖ * t) * (‖z‖ - ‖z‖ * t) * ‖z‖) := by ring
        _ = f z + (‖z‖ - 1) * f 0 - (m / 2) * ‖z‖ ^ 2 + (m / 2) * ‖z‖ := by rw [ht_mul]; ring
    rw [hrew, mul_neg, mul_comm ‖z‖ M] at hmul
    have hf0 : (‖z‖ - 1) * f 0 ≤ |f 0| * ‖z‖ + |f 0| := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (f 0)) (sub_nonneg.2 hz.le),
        abs_nonneg (f 0)]
    rw [add_mul, add_mul]; linarith [hmul, hf0, hM0]

/-- Every `m`-strongly convex function (`m > 0`) on a finite-dimensional real normed space attains
its global minimum. -/
theorem exists_isMinOn_univ_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) : ∃ z : E, IsMinOn f Set.univ z := by
  have hcont : Continuous f :=
    continuousOn_univ.1 ((hf.convexOn (fun _ ↦ by positivity)).continuousOn isOpen_univ)
  obtain ⟨A, B, hlb⟩ := quadratic_lb_of_strongConvexOn_univ hm hf
  let S : Set E := {z : E | f z ≤ f 0}
  have hS_closed : IsClosed S := isClosed_le hcont continuous_const
  let R : ℝ := max 1 ((|A| + |B + f 0| + 1) / (m / 2))
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨R, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    have hR1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hlt
    have hR2 : (|A| + |B + f 0| + 1) / (m / 2) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hlt
    have hfz : f z ≤ f 0 := hz
    have hq := hlb z
    have hAz : A * ‖z‖ ≤ |A| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg z)
    have hBf : B + f 0 ≤ |B + f 0| * ‖z‖ := by
      have h1 : B + f 0 ≤ |B + f 0| := le_abs_self _
      have h2 : |B + f 0| ≤ |B + f 0| * ‖z‖ := le_mul_of_one_le_right (abs_nonneg _) hR1.le
      linarith
    have hm2 : |A| + |B + f 0| + 1 < (m / 2) * ‖z‖ := (div_lt_iff₀' (half_pos hm)).1 hR2
    nlinarith [norm_nonneg z]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨z, _, hz_min⟩ := hS_comp.exists_isMinOn ⟨0, show f 0 ≤ f 0 from le_rfl⟩ hcont.continuousOn
  refine ⟨z, fun w _ ↦ ?_⟩
  by_cases hw : w ∈ S
  · exact hz_min hw
  · exact (hz_min (show f 0 ≤ f 0 from le_rfl)).trans (lt_of_not_ge hw).le

/-- Under `m`-strong convexity of `P.obj` (`m > 0`) on a finite-dimensional real normed space,
the Lagrangian infimum `P.dualFun x u v` is attained for every `u ≥ 0` and `v`. -/
theorem ParamProgram.exists_dualFun_eq_lagrangian_of_strongConvexOn
    {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιIneq] [Fintype ιEq] (P : ParamProgram X Y ιIneq ιEq) (x : X)
    {u : ιIneq → ℝ} (hu : ∀ j, 0 ≤ u j) (v : ιEq → ℝ) {m : ℝ} (hm : 0 < m)
    (hQ_strong : StrongConvexOn Set.univ m P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hH_aff : ∀ i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    ∃ z : Y, P.dualFun x u v = (P.lagrangian x z u v : EReal) := by
  have hGsum := convexOn_nonneg_sum_mul hu hG_conv
  have hHsum := convexOn_affine_sum v hH_aff
  have hstrong_L : StrongConvexOn Set.univ m (fun z ↦ P.lagrangian x z u v) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hQ2 := hQ_strong.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    have hG2 := hGsum.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    have hH2 := hHsum.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [ParamProgram.lagrangian_apply, smul_eq_mul] at hQ2 hG2 hH2 ⊢
    linarith
  obtain ⟨z, hz⟩ := exists_isMinOn_univ_of_strongConvexOn hm hstrong_L
  exact ⟨z, le_antisymm (P.dualFun_le_lagrangian x z u v)
    ((P.le_dualFun_iff).2 fun w ↦ EReal.coe_le_coe_iff.2 (hz (mem_univ w)))⟩

/-- **WDP minimum lifting tolerance under strong convexity (above threshold)**: for `m`-strongly
convex differentiable `P.obj` (`m > 0`), convex differentiable `P.ineqCon j`, and continuous
affine `P.eqCon x i` on finite-dimensional `Y`, `(x, y)` lifts to `ε`-WDP for every `ε > τ(x)`. -/
theorem ParamProgram.wdp_lift_of_dualityGap_lt_of_strongConvexOn
    {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιIneq] [Fintype ιEq] (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε m : ℝ}
    (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x) (hm : 0 < m)
    (hQ_strong : StrongConvexOn Set.univ m P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hgt : P.dualityGap x < (ε : EReal)) : (x, y) ∈ P.wdpProjEps ε :=
  P.wdp_lift_of_dualityGap_lt_of_attained hx hy hQ_diff hG_diff hH_aff hgt
    fun _ v hu _ ↦ P.exists_dualFun_eq_lagrangian_of_strongConvexOn x hu v hm hQ_strong hG_conv
      (hH_aff x)

/-- **WDP minimum lifting tolerance under strong convexity (at threshold)**: for `m`-strongly
convex `P.obj` (`m > 0`) on finite-dimensional `Y`, a `τ(x)`-WDP lift exists iff `d*(x)` is
attained. -/
theorem ParamProgram.wdp_lift_at_dualityGap_iff_of_strongConvexOn
    {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιIneq] [Fintype ιEq] (P : ParamProgram X Y ιIneq ιEq) {x : X} {y : Y} {ε m : ℝ}
    (hx : x ∈ P.upperSet) (hy : y ∈ P.followerResponse x) (hm : 0 < m)
    (hQ_strong : StrongConvexOn Set.univ m P.obj) (hQ_diff : Differentiable ℝ P.obj)
    (hG_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))
    (hG_diff : ∀ j, Differentiable ℝ (P.ineqCon j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (heq : (ε : EReal) = P.dualityGap x) :
    (x, y) ∈ P.wdpProjEps ε ↔
      ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.dualOptVal x :=
  P.wdp_lift_at_dualityGap_iff_of_attained hx hy (hQ_strong.convexOn (fun _ ↦ by positivity))
    hQ_diff hG_conv hG_diff hH_aff heq
    fun _ v hu _ ↦ P.exists_dualFun_eq_lagrangian_of_strongConvexOn x hu v hm hQ_strong hG_conv
      (hH_aff x)

end StronglyConvexAttainment

/-! ### 6. Planar Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev pr2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma differentiable_norm_sq_r2 :
    Differentiable ℝ (fun y : R2 ↦ y 0 ^ 2 + y 1 ^ 2) :=
  ((pr2 0).differentiable.pow 2).add ((pr2 1).differentiable.pow 2)

/-- Positive strong-duality witness on `EuclideanSpace ℝ (Fin 2)`: `Q(y) = y₀² + y₁²`,
`G(y) = y₀ - 1`, `H(x, y) = y₀ + y₁ - x` at `x = 2` has optimal response `y = (1, 1)` with
`x ∈ strongDualSet` and simultaneous membership in all five single-level projections. -/
theorem exists_strongDual_five_formulations_fin2 :
    ∃ (P : ParamProgram ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      x ∈ P.strongDualSet ∧ y ∈ P.followerResponse x ∧
        (x, y) ∈ P.mpccProj ∧ (x, y) ∈ P.wdpProj ∧ (x, y) ∈ P.mdpProj ∧
        (x, y) ∈ P.emdpProj ∧ (x, y) ∈ P.ldrProj := by
  let P : ParamProgram ℝ R2 (Fin 1) (Fin 1) :=
    ⟨{2}, fun y ↦ y 0 ^ 2 + y 1 ^ 2, fun _ y ↦ y 0 - 1, fun x _ y ↦ y 0 + y 1 - x⟩
  let y₀ : R2 := WithLp.toLp 2 ![1, 1]
  have hy_feas : P.IsFollowerFeasible 2 y₀ :=
    ⟨fun _ ↦ by change (1 : ℝ) + 1 - 2 = 0; norm_num,
      fun _ ↦ by change (1 : ℝ) - 1 ≤ 0; norm_num⟩
  have hy_resp : y₀ ∈ P.followerResponse 2 := ⟨hy_feas, fun y' hy' ↦ by
    have heq : y' 0 + y' 1 - 2 = 0 := hy'.1 0
    change (1 : ℝ) ^ 2 + 1 ^ 2 ≤ y' 0 ^ 2 + y' 1 ^ 2
    nlinarith [sq_nonneg (y' 0 - y' 1)]⟩
  let u : Fin 1 → ℝ := fun _ ↦ 0
  let v : Fin 1 → ℝ := fun _ ↦ -2
  have hdual_val : P.dualFun 2 u v = (2 : EReal) := by
    change P.dualFun 2 u v = ((2 : ℝ) : EReal)
    refine le_antisymm ?_ ((P.le_dualFun_iff).2 fun z ↦ EReal.coe_le_coe_iff.2 ?_)
    · refine (P.dualFun_le_lagrangian 2 y₀ u v).trans (EReal.coe_le_coe_iff.2 ?_)
      simp only [P, ParamProgram.lagrangian_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, u, v, zero_mul, add_zero]
      change (1 : ℝ) ^ 2 + 1 ^ 2 + -2 * (1 + 1 - 2) ≤ 2; norm_num
    · simp only [P, ParamProgram.lagrangian_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, u, v, zero_mul, add_zero]
      nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1 - 1)]
  have hopt_val : P.followerOptVal 2 = (2 : EReal) := by
    have h := ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy_resp).2.symm
    have hval : P.obj y₀ = 2 := by change (1 : ℝ) ^ 2 + 1 ^ 2 = 2; norm_num
    rwa [hval] at h
  have hx_sd : (2 : ℝ) ∈ P.strongDualSet :=
    ⟨rfl, u, v, fun _ ↦ le_rfl, hdual_val.trans hopt_val.symm⟩
  have hdiff_G : ∀ j : Fin 1, Differentiable ℝ (P.ineqCon j) := fun _ ↦
    (pr2 0).differentiable.sub_const 1
  have haff_H : ∀ (x : ℝ) (i : Fin 1), ∃ (L : R2 →L[ℝ] ℝ) (c : ℝ),
      P.eqCon x i = fun y ↦ L y + c := fun x _ ↦
    ⟨pr2 0 + pr2 1, -x, funext fun y ↦ by simp [P, sub_eq_add_neg]⟩
  obtain ⟨hmpcc, hrest⟩ := P.exact_lifts_of_mem_strongDualSet hx_sd hy_resp
    differentiable_norm_sq_r2 hdiff_G haff_H
  obtain ⟨hwdp, hmdp, hemdp, hldr⟩ := hrest 0 le_rfl
  exact ⟨P, 2, y₀, hx_sd, hy_resp, hmpcc, hwdp, hmdp, hemdp, hldr⟩

/-- Positive duality-gap witness on `EuclideanSpace ℝ (Fin 2)`: `Q(y) = -y₀`,
`G₀(y) = (‖y‖ - y₁)²`, `G₁(y) = y₀ - 1` gives `φ = 0`, `d* = -1`, and `τ = 1 > 0`, so no
`ε < 1` lifts to `ε`-LDR whereas `ε = 1` and every `ε > 1` lifts. -/
theorem exists_positive_dualityGap_lifting_fin2 :
    ∃ (P : ParamProgram Unit (EuclideanSpace ℝ (Fin 2)) (Fin 2) Empty)
      (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ P.followerResponse () ∧
      P.dualityGap () = (1 : EReal) ∧
      (∀ ε : ℝ, ε < 1 → ((), y) ∉ P.ldrProjEps ε) ∧
      (∀ ε : ℝ, 1 ≤ ε → ((), y) ∈ P.ldrProjEps ε) := by
  let h : R2 → ℝ := fun y ↦ ‖y‖ - y 1
  let G0 : R2 → ℝ := fun y ↦ (h y) ^ 2
  let P : ParamProgram Unit R2 (Fin 2) Empty :=
    ⟨Set.univ, fun y ↦ -y 0, fun j y ↦ if j = 0 then G0 y else y 0 - 1, fun _ ↦ isEmptyElim⟩
  let y₀ : R2 := 0
  have hy_feas : P.IsFollowerFeasible () y₀ :=
    ⟨isEmptyElim, fun j ↦ by fin_cases j <;> simp [P, G0, h, y₀]⟩
  have hnorm_ge : ∀ z : R2, |z 1| ≤ ‖z‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
  have hy_coord0 : ∀ z : R2, P.IsFollowerFeasible () z → z 0 = 0 := fun z hz ↦ by
    have h0 : G0 z ≤ 0 := by simpa [P] using hz.2 0
    have hsq0 : h z = 0 := sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))
    have hnorm_eq : ‖z‖ = z 1 := sub_eq_zero.1 hsq0
    have hsum : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    rw [hnorm_eq] at hsum
    exact sq_eq_zero_iff.1 (by linarith)
  have hy_resp : y₀ ∈ P.followerResponse () := ⟨hy_feas, fun z hz ↦ by
    change -(y₀ 0) ≤ -(z 0); simp [y₀, hy_coord0 z hz]⟩
  have hopt : P.followerOptVal () = (0 : EReal) := by
    have h := ((P.mem_followerResponse_iff_followerOptVal_eq).1 hy_resp).2.symm
    simpa [P, y₀] using h
  let u1 : Fin 2 → ℝ := ![0, 1]
  have hu1_nn : ∀ j, 0 ≤ u1 j := fun j ↦ by fin_cases j <;> norm_num [u1]
  have hdu1 : P.dualFun () u1 isEmptyElim = (-1 : EReal) := by
    refine le_antisymm ?_ ((P.le_dualFun_iff).2 fun z ↦ EReal.coe_le_coe_iff.2 ?_)
    · refine (P.dualFun_le_lagrangian () 0 u1 isEmptyElim).trans (EReal.coe_le_coe_iff.2 ?_)
      simp [P, ParamProgram.lagrangian_apply, Fin.sum_univ_two, u1]
    · simp [P, ParamProgram.lagrangian_apply, Fin.sum_univ_two, u1]
  have hdual_opt : P.dualOptVal () = (-1 : EReal) := by
    refine le_antisymm ((P.dualOptVal_le_iff).2 fun u v hu ↦ ?_)
      (hdu1 ▸ P.dualFun_le_dualOptVal hu1_nn isEmptyElim)
    have hEmpty : v = isEmptyElim := funext isEmptyElim
    subst hEmpty
    by_cases hu1 : u 1 = 1
    · refine (P.dualFun_le_lagrangian () 0 u isEmptyElim).trans (EReal.coe_le_coe_iff.2 ?_)
      simp [P, ParamProgram.lagrangian_apply, Fin.sum_univ_two, G0, h, hu1]
    · suffices hbot : P.dualFun () u isEmptyElim = ⊥ by rw [hbot]; exact bot_le
      have hle_real : ∀ r : ℝ, P.dualFun () u isEmptyElim ≤ (r : EReal) := fun r ↦ by
        let s : ℝ := if u 1 < 1 then 1 else -1
        have hs_abs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hs_mul : (u 1 - 1) * s = -|u 1 - 1| := by
          dsimp [s]; split_ifs with hlt
          · rw [abs_of_neg (sub_neg.2 hlt)]; ring
          · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hlt))]; ring
        have hpos_coef : 0 < |u 1 - 1| := abs_pos.2 (sub_ne_zero.2 hu1)
        let t : ℝ := max 1 ((u 0 / 4 + (-u 1) - r) / |u 1 - 1|)
        let z : R2 := WithLp.toLp 2 ![s * t, t ^ 2]
        have hz_norm_sq : ‖z‖ ^ 2 = t ^ 2 + t ^ 4 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue]
          change (s * t) ^ 2 + (t ^ 2) ^ 2 = t ^ 2 + t ^ 4
          linear_combination t ^ 2 * hs_abs
        have hz_G0 : G0 z ≤ 1 / 4 := by
          have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hdiff_eq : (‖z‖ - t ^ 2) * (‖z‖ + t ^ 2) = t ^ 2 := by
            nlinarith [Real.sq_sqrt (show 0 ≤ t ^ 2 + t ^ 4 by positivity),
              show ‖z‖ = Real.sqrt (t ^ 2 + t ^ 4) by
                rw [← Real.sqrt_sq (norm_nonneg z), hz_norm_sq]]
          have hh_le : h z ≤ 1 / 2 := by
            change ‖z‖ - t ^ 2 ≤ 1 / 2
            have hden : 2 * t ^ 2 ≤ ‖z‖ + t ^ 2 := by
              nlinarith [norm_nonneg z, hz_norm_sq, sq_nonneg t]
            have h1 : (‖z‖ - t ^ 2) * (2 * t ^ 2) ≤ t ^ 2 :=
              (mul_le_mul_of_nonneg_left hden (by nlinarith [norm_nonneg z, hz_norm_sq])).trans_eq
                hdiff_eq
            nlinarith [sq_pos_of_pos ht0]
          have hh_nn : 0 ≤ h z := sub_nonneg.2 (le_trans (le_abs_self _) (hnorm_ge z))
          change (h z) ^ 2 ≤ 1 / 4; nlinarith
        have hL : P.lagrangian () z u isEmptyElim = -|u 1 - 1| * t - u 1 + u 0 * G0 z := by
          simp only [P, ParamProgram.lagrangian_apply, Fin.sum_univ_two, Fintype.sum_empty,
            add_zero]
          have hif1 : (if (1 : Fin 2) = 0 then G0 z else z.ofLp 0 - 1) = z.ofLp 0 - 1 := by simp
          rw [ite_true, hif1, show z 0 = s * t from rfl]
          linear_combination t * hs_mul
        have huG_le : u 0 * G0 z ≤ u 0 / 4 := by nlinarith [hu 0, hz_G0]
        have ht_mul : u 0 / 4 + (-u 1) - r ≤ |u 1 - 1| * t :=
          (div_le_iff₀' hpos_coef).1 (le_max_right _ _)
        exact (P.dualFun_le_lagrangian () z u isEmptyElim).trans
          (EReal.coe_le_coe_iff.2 (by linarith))
      by_contra hne
      set d : ℝ := (P.dualFun () u isEmptyElim).toReal
      have hd : P.dualFun () u isEmptyElim = (d : EReal) :=
        (EReal.coe_toReal (P.dualFun_lt_top () u isEmptyElim).ne hne).symm
      have hlt := hle_real (d - 1)
      rw [hd, EReal.coe_le_coe_iff] at hlt; linarith
  have hgap : P.dualityGap () = (1 : EReal) := by
    rw [ParamProgram.dualityGap_def, hopt, hdual_opt]; norm_num [sub_eq_add_neg]
  refine ⟨P, y₀, hy_resp, hgap, fun ε hε ↦ P.not_ldr_lift_of_lt_dualityGap hy_resp ?_,
    fun ε hε ↦ ?_⟩
  · rw [hgap, ← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hε
  · rcases eq_or_lt_of_le hε with rfl | hlt
    · exact (P.ldr_lift_at_dualityGap_iff (mem_univ ()) hy_resp hgap.symm).2
        ⟨u1, isEmptyElim, hu1_nn, hdu1.trans hdual_opt.symm⟩
    · refine P.ldr_lift_of_dualityGap_lt (mem_univ ()) hy_resp ?_
      rw [hgap, ← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hlt

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` for
`certifiableSet_eq_bilevelFeasibleSet_iff_strongDualSet`: when `x = 1` is follower
infeasible, `certifiableSet = bilevelFeasibleSet` holds while `strongDualSet ≠ upperSet`. -/
theorem exists_empty_response_certifiable_eq_bilevel_fin2 :
    ∃ (P : ParamProgram ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)),
      P.certifiableSet = P.bilevelFeasibleSet ∧ P.strongDualSet ≠ P.upperSet := by
  let P : ParamProgram ℝ R2 (Fin 1) (Fin 1) :=
    ⟨{0, 1}, fun y ↦ y 0 ^ 2 + y 1 ^ 2, fun _ y ↦ y 0 ^ 2 + y 1 ^ 2 - 1,
      fun x _ y ↦ y 0 - 2 * x⟩
  refine ⟨P, (P.certifiableSet_eq_bilevelFeasibleSet_iff).2 fun x hx ⟨y, hy⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hx0 : x = 0 := by
      rcases hx with rfl | hx1
      · rfl
      · rw [Set.mem_singleton_iff] at hx1; subst hx1
        nlinarith [hy.1.1 0, hy.1.2 0, sq_nonneg (y 1)]
    subst hx0
    refine ⟨Or.inl rfl, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
    have hy0 : y = 0 := by
      have hy0_eq : y 0 = 0 := by linarith [hy.1.1 0]
      have hsq : y 0 ^ 2 + y 1 ^ 2 ≤ 0 := by
        simpa [P] using hy.2 0 ⟨fun _ ↦ by simp [P], fun _ ↦ by simp [P]⟩
      ext i; fin_cases i
      · exact hy0_eq
      · change y 1 = 0; nlinarith [sq_nonneg (y 0)]
    have hopt : P.followerOptVal 0 = (0 : EReal) := by
      have h := ((P.mem_followerResponse_iff_followerOptVal_eq).1 (hy0 ▸ hy)).2.symm
      simpa [P] using h
    have hdual : P.dualFun 0 (fun _ ↦ 0) (fun _ ↦ 0) = (0 : EReal) :=
      le_antisymm
        (by simpa [P, ParamProgram.lagrangian_apply] using
          P.dualFun_le_lagrangian 0 0 (fun _ ↦ 0) (fun _ ↦ 0))
        ((P.le_dualFun_iff).2 fun z ↦ EReal.coe_le_coe_iff.2 (by
          simp only [P, ParamProgram.lagrangian_apply, zero_mul, Finset.sum_const_zero, add_zero]
          positivity))
    exact hdual.trans hopt.symm
  · rcases (heq ▸ (Or.inr rfl) : (1 : ℝ) ∈ P.strongDualSet) with ⟨_, u, v, _, hdual⟩
    have hinf : P.followerFeasibleSet 1 = ∅ := by
      ext y; simp only [ParamProgram.followerFeasibleSet_def, Set.mem_ofPred_eq,
        ParamProgram.isFollowerFeasible_iff, P, mem_empty_iff_false, iff_false, not_and]
      intro heq_y hle; nlinarith [heq_y 0, hle 0, sq_nonneg (y 1)]
    have htop : P.followerOptVal 1 = ⊤ := by simp [ParamProgram.followerOptVal_def, hinf]
    have hlt := P.dualFun_lt_top 1 u v
    rw [hdual, htop] at hlt; exact (lt_irrefl (⊤ : EReal)) hlt

end Witnesses

end Optimization.Bilevel
