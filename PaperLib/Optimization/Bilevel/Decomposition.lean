/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multiobjective Bilevel Optimization and Bilevel Optimization-Based Decomposition

Reusable foundational theory for two extensions of single-objective continuous bilevel
programming, proved under standard Lean axioms:

1. **Multiobjective bilevel optimization and semi-vectorial scalarization**:
   `MOBilevelProgram`, `paretoReactionSet`, `moInducibleRegion`, `IsOptimisticMOOptimum`,
   recovery of single-objective bilevel programs on singleton objective index types (`Fin 1` /
   `[Unique]`), and semi-vectorial weighted-sum scalarization via `Multiobjective.IsEfficient` and
   `Multiobjective.weightedObj`.
2. **Bilevel Optimization-Based Decomposition (BOBD)**: `BOBDProgram` over canonical
   `Optimization.NonlinearProgram`, coordinate-splitting equivalence between an
   inequality-constrained single-level program and its same-objective bilevel reformulation under
   lower-variable independence of upper-level constraints, lower-slice attainment converse
   (`IsOptimisticOptimum`), equality of infimal optimal values, and an explicit non-attainment
   sharpness witness on `ℝ × ℝ`.

## Main declarations

- `Optimization.Bilevel.MOBilevelProgram`, `MOBilevelProgram.toConstraintBilevel`,
  `MOBilevelProgram.lowerFeasibleSet`, `MOBilevelProgram.constraintSet`,
  `MOBilevelProgram.lowerFeasibleSet_eq_bilevelProgram`,
  `MOBilevelProgram.constraintSet_eq_bilevelProgram`,
  `MOBilevelProgram.paretoReactionSet`, `MOBilevelProgram.moInducibleRegion`,
  `MOBilevelProgram.IsOptimisticMOOptimum`.
- `Optimization.Bilevel.MOBilevelProgram.toScalarBilevel`,
  `MOBilevelProgram.mem_moInducibleRegion_iff_scalar`,
  `MOBilevelProgram.isOptimisticMOOptimum_iff_scalar`,
  `MOBilevelProgram.weightedLowerBilevel`,
  `MOBilevelProgram.weighted_reactionSet_subset_pareto`,
  `MOBilevelProgram.weighted_inducibleRegion_subset_mo`,
  `MOBilevelProgram.sInf_mo_le_sInf_weighted`.
- `Optimization.Bilevel.BOBDProgram`, `BOBDProgram.toBilevelProgram`,
  `BOBDProgram.UpperOnlyConstraints`, `BOBDProgram.sigma_mem_feasibleSet_of_mem_inducibleRegion`,
  `BOBDProgram.isOptimisticOptimum_of_isGlobalMin`,
  `BOBDProgram.isOptimisticOptimum_iff_isGlobalMin_of_attained`,
  `BOBDProgram.sInf_single_eq_sInf_bilevel_of_attained`.
- `Optimization.Bilevel.exists_bobd_failure_without_attainment`.

## References

* Dhaval Pujara, Ankur Sinha, *A Review of Bilevel Optimization: Methods, Emerging Applications,
  and Recent Advancements*, arXiv:2511.03448 (2025) (source licensed under CC BY 4.0).
-/

open Set

namespace Optimization.Bilevel

public section

/-! ### 1. Multiobjective Bilevel Optimization and Semi-Vectorial Scalarization -/

/-- A multiobjective bilevel optimization program `M = (F, f, G, g)` over upper space `U`,
lower space `L`, upper objective indices `ιF`, lower objective indices `ιf`, upper constraint
indices `ιU`, and lower constraint indices `ιL`. -/
@[ext]
structure MOBilevelProgram (U L ιF ιf ιU ιL : Type*) where
  /-- Upper-level vector objective `F(x, y) : ιF → ℝ`. -/
  upperObj : U → L → ιF → ℝ
  /-- Lower-level vector objective `f(x, y) : ιf → ℝ`. -/
  lowerObj : U → L → ιf → ℝ
  /-- Upper-level inequality constraints `G_p(x, y) ≤ 0`. -/
  upperCon : ιU → U → L → ℝ
  /-- Lower-level inequality constraints `g_q(x, y) ≤ 0`. -/
  lowerCon : ιL → U → L → ℝ

namespace MOBilevelProgram

section Formulations

variable {U L ιF ιf ιU ιL : Type*} (M : MOBilevelProgram U L ιF ιf ιU ιL)

/-- Underlying constraint-only `BilevelProgram` sharing the upper and lower inequality
constraints of `M` (with zero scalar objectives). -/
def toConstraintBilevel : BilevelProgram U L ιU ιL where
  upperObj := fun _ _ ↦ 0
  lowerObj := fun _ _ ↦ 0
  upperCon := M.upperCon
  lowerCon := M.lowerCon

theorem toConstraintBilevel_def :
    M.toConstraintBilevel =
      { upperObj := fun _ _ ↦ 0
        lowerObj := fun _ _ ↦ 0
        upperCon := M.upperCon
        lowerCon := M.lowerCon } := by rfl

@[simp, grind =]
lemma toConstraintBilevel_upperObj (x : U) (y : L) :
    M.toConstraintBilevel.upperObj x y = 0 := by rfl

@[simp, grind =]
lemma toConstraintBilevel_lowerObj (x : U) (y : L) :
    M.toConstraintBilevel.lowerObj x y = 0 := by rfl

@[simp, grind =]
lemma toConstraintBilevel_upperCon (p : ιU) (x : U) (y : L) :
    M.toConstraintBilevel.upperCon p x y = M.upperCon p x y := by rfl

@[simp, grind =]
lemma toConstraintBilevel_lowerCon (q : ιL) (x : U) (y : L) :
    M.toConstraintBilevel.lowerCon q x y = M.lowerCon q x y := by rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Lower-level feasible set `Ω(x) = {y ∈ L | ∀ q, g_q(x, y) ≤ 0}` for `M`, unified with
`BilevelProgram.lowerFeasibleSet` via `M.toConstraintBilevel`. -/
abbrev lowerFeasibleSet (x : U) : Set L := M.toConstraintBilevel.lowerFeasibleSet x

theorem lowerFeasibleSet_def (x : U) :
    M.lowerFeasibleSet x = {y | ∀ q, M.lowerCon q x y ≤ 0} :=
  BilevelProgram.lowerFeasibleSet_def M.toConstraintBilevel x

lemma mem_lowerFeasibleSet_iff {x : U} {y : L} :
    y ∈ M.lowerFeasibleSet x ↔ ∀ q, M.lowerCon q x y ≤ 0 :=
  BilevelProgram.mem_lowerFeasibleSet_iff M.toConstraintBilevel

/-- Any scalar `BilevelProgram` sharing `M`'s lower constraints has the exact same
`BilevelProgram.lowerFeasibleSet` as `M.lowerFeasibleSet`. -/
theorem lowerFeasibleSet_eq_bilevelProgram {P : BilevelProgram U L ιU ιL}
    (h : P.lowerCon = M.lowerCon) (x : U) :
    P.lowerFeasibleSet x = M.lowerFeasibleSet x := by
  ext y
  simp [BilevelProgram.mem_lowerFeasibleSet_iff, h]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Joint constraint region `Φ` of `M`, unified with `BilevelProgram.constraintSet` via
`M.toConstraintBilevel`. -/
abbrev constraintSet : Set (U × L) := M.toConstraintBilevel.constraintSet

theorem constraintSet_def :
    M.constraintSet =
      {z | (∀ p, M.upperCon p z.1 z.2 ≤ 0) ∧ (∀ q, M.lowerCon q z.1 z.2 ≤ 0)} :=
  BilevelProgram.constraintSet_def M.toConstraintBilevel

lemma mem_constraintSet_iff {z : U × L} :
    z ∈ M.constraintSet ↔
      (∀ p, M.upperCon p z.1 z.2 ≤ 0) ∧ (∀ q, M.lowerCon q z.1 z.2 ≤ 0) :=
  BilevelProgram.mem_constraintSet_iff M.toConstraintBilevel

/-- Any scalar `BilevelProgram` sharing `M`'s upper and lower constraints has the exact same
`BilevelProgram.constraintSet` as `M.constraintSet`. -/
theorem constraintSet_eq_bilevelProgram {P : BilevelProgram U L ιU ιL}
    (hU : P.upperCon = M.upperCon) (hL : P.lowerCon = M.lowerCon) :
    P.constraintSet = M.constraintSet := by
  ext z
  simp [BilevelProgram.mem_constraintSet_iff, hU, hL]

/-- Lower-level Pareto reaction set `Ψ_MO(x) = {y ∈ Ω(x) | IsEfficient (Ω x) (f x) y}`. -/
def paretoReactionSet (x : U) : Set L :=
  {y | Multiobjective.IsEfficient (M.lowerFeasibleSet x) (M.lowerObj x) y}

theorem paretoReactionSet_def (x : U) :
    M.paretoReactionSet x =
      {y | Multiobjective.IsEfficient (M.lowerFeasibleSet x) (M.lowerObj x) y} := by rfl

@[simp, grind =]
lemma mem_paretoReactionSet_iff {x : U} {y : L} :
    y ∈ M.paretoReactionSet x ↔
      Multiobjective.IsEfficient (M.lowerFeasibleSet x) (M.lowerObj x) y := by rfl

/-- Multiobjective inducible region `I_MO = {(x, y) ∈ Φ | y ∈ Ψ_MO(x)}`. -/
def moInducibleRegion : Set (U × L) := {z ∈ M.constraintSet | z.2 ∈ M.paretoReactionSet z.1}

theorem moInducibleRegion_def :
    M.moInducibleRegion = {z ∈ M.constraintSet | z.2 ∈ M.paretoReactionSet z.1} := by rfl

@[simp, grind =]
lemma mem_moInducibleRegion_iff {z : U × L} :
    z ∈ M.moInducibleRegion ↔ z ∈ M.constraintSet ∧ z.2 ∈ M.paretoReactionSet z.1 := by rfl

/-- An optimistic multiobjective bilevel solution is a Pareto-efficient point of
`(x, y) ↦ F(x, y)` over `I_MO`. -/
def IsOptimisticMOOptimum (z : U × L) : Prop :=
  Multiobjective.IsEfficient M.moInducibleRegion (fun w ↦ M.upperObj w.1 w.2) z

theorem isOptimisticMOOptimum_def (z : U × L) :
    M.IsOptimisticMOOptimum z =
      Multiobjective.IsEfficient M.moInducibleRegion (fun w ↦ M.upperObj w.1 w.2) z := by rfl

@[simp, grind =]
lemma isOptimisticMOOptimum_iff {z : U × L} :
    M.IsOptimisticMOOptimum z ↔
      Multiobjective.IsEfficient M.moInducibleRegion (fun w ↦ M.upperObj w.1 w.2) z := by rfl

end Formulations

section SingleObjectiveRecovery

variable {U L ιF ιf ιU ιL : Type*} [Unique ιF] [Unique ιf]

/-- Scalar bilevel program induced by a `[Unique ιF]` / `[Unique ιf]` multiobjective bilevel
program via evaluation at `default`. -/
def toScalarBilevel (M : MOBilevelProgram U L ιF ιf ιU ιL) : BilevelProgram U L ιU ιL where
  upperObj := fun x y ↦ M.upperObj x y default
  lowerObj := fun x y ↦ M.lowerObj x y default
  upperCon := M.upperCon
  lowerCon := M.lowerCon

@[simp, grind =]
lemma toScalarBilevel_upperObj (M : MOBilevelProgram U L ιF ιf ιU ιL) (x : U) (y : L) :
    M.toScalarBilevel.upperObj x y = M.upperObj x y default := by rfl

@[simp, grind =]
lemma toScalarBilevel_lowerObj (M : MOBilevelProgram U L ιF ιf ιU ιL) (x : U) (y : L) :
    M.toScalarBilevel.lowerObj x y = M.lowerObj x y default := by rfl

@[simp, grind =]
lemma toScalarBilevel_upperCon (M : MOBilevelProgram U L ιF ιf ιU ιL) (p : ιU) (x : U) (y : L) :
    M.toScalarBilevel.upperCon p x y = M.upperCon p x y := by rfl

@[simp, grind =]
lemma toScalarBilevel_lowerCon (M : MOBilevelProgram U L ιF ιf ιU ιL) (q : ιL) (x : U) (y : L) :
    M.toScalarBilevel.lowerCon q x y = M.lowerCon q x y := by rfl

@[simp, grind =]
lemma toScalarBilevel_lowerFeasibleSet (M : MOBilevelProgram U L ιF ιf ιU ιL) (x : U) :
    M.toScalarBilevel.lowerFeasibleSet x = M.lowerFeasibleSet x :=
  M.lowerFeasibleSet_eq_bilevelProgram rfl x

@[simp, grind =]
lemma toScalarBilevel_constraintSet (M : MOBilevelProgram U L ιF ιf ιU ιL) :
    M.toScalarBilevel.constraintSet = M.constraintSet :=
  M.constraintSet_eq_bilevelProgram rfl rfl

/-- On singleton objective index types, `paretoReactionSet` coincides with scalar
`reactionSet`. -/
theorem mem_paretoReactionSet_iff_scalar (M : MOBilevelProgram U L ιF ιf ιU ιL) (x : U) (y : L) :
    y ∈ M.paretoReactionSet x ↔ y ∈ M.toScalarBilevel.reactionSet x := by
  rw [mem_paretoReactionSet_iff, Multiobjective.isEfficient_iff_mem_and_isMinOn_unique,
    BilevelProgram.mem_reactionSet_iff]
  simp [isMinOn_iff]

/-- On singleton objective index types, `I_MO` coincides with the scalar inducible region. -/
theorem mem_moInducibleRegion_iff_scalar (M : MOBilevelProgram U L ιF ιf ιU ιL) (z : U × L) :
    z ∈ M.moInducibleRegion ↔ z ∈ M.toScalarBilevel.inducibleRegion := by
  simp only [mem_moInducibleRegion_iff, BilevelProgram.mem_inducibleRegion_iff,
    toScalarBilevel_constraintSet, mem_paretoReactionSet_iff_scalar]

/-- On singleton objective index types, `IsOptimisticMOOptimum` coincides with scalar
`IsOptimisticOptimum`. -/
theorem isOptimisticMOOptimum_iff_scalar (M : MOBilevelProgram U L ιF ιf ιU ιL) (z : U × L) :
    M.IsOptimisticMOOptimum z ↔ M.toScalarBilevel.IsOptimisticOptimum z := by
  rw [isOptimisticMOOptimum_iff, Multiobjective.isEfficient_iff_mem_and_isMinOn_unique,
    BilevelProgram.isOptimisticOptimum_iff]
  simp only [mem_moInducibleRegion_iff_scalar, isMinOn_iff, toScalarBilevel_upperObj]

end SingleObjectiveRecovery

section SemiVectorialScalarization

variable {U L ιF ιf ιU ιL : Type*} [Fintype ιf]

/-- Weighted-sum lower-level scalarized bilevel program for a semi-vectorial problem (`ιF` single
criterion via `i₀ : ιF` and positive lower-level weights `w : ιf → ℝ`). -/
def weightedLowerBilevel (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF) (w : ιf → ℝ) :
    BilevelProgram U L ιU ιL where
  upperObj := fun x y ↦ M.upperObj x y i₀
  lowerObj := fun x y ↦ Multiobjective.weightedObj w (M.lowerObj x) y
  upperCon := M.upperCon
  lowerCon := M.lowerCon

@[simp, grind =]
lemma weightedLowerBilevel_upperObj (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) (x : U) (y : L) :
    (M.weightedLowerBilevel i₀ w).upperObj x y = M.upperObj x y i₀ := by rfl

@[simp, grind =]
lemma weightedLowerBilevel_lowerObj (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) (x : U) (y : L) :
    (M.weightedLowerBilevel i₀ w).lowerObj x y =
      Multiobjective.weightedObj w (M.lowerObj x) y := by rfl

@[simp, grind =]
lemma weightedLowerBilevel_upperCon (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) (p : ιU) (x : U) (y : L) :
    (M.weightedLowerBilevel i₀ w).upperCon p x y = M.upperCon p x y := by rfl

@[simp, grind =]
lemma weightedLowerBilevel_lowerCon (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) (q : ιL) (x : U) (y : L) :
    (M.weightedLowerBilevel i₀ w).lowerCon q x y = M.lowerCon q x y := by rfl

@[simp, grind =]
lemma weightedLowerBilevel_lowerFeasibleSet (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) (x : U) :
    (M.weightedLowerBilevel i₀ w).lowerFeasibleSet x = M.lowerFeasibleSet x :=
  M.lowerFeasibleSet_eq_bilevelProgram rfl x

@[simp, grind =]
lemma weightedLowerBilevel_constraintSet (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    (w : ιf → ℝ) :
    (M.weightedLowerBilevel i₀ w).constraintSet = M.constraintSet :=
  M.constraintSet_eq_bilevelProgram rfl rfl

/-- For any positive weight vector `w > 0`, the scalarized lower reaction set `Ψ_w(x)` is
contained in the lower-level Pareto reaction set `Ψ_MO(x)`. -/
theorem weighted_reactionSet_subset_pareto (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    {w : ιf → ℝ} (hw : ∀ k, 0 < w k) (x : U) :
    (M.weightedLowerBilevel i₀ w).reactionSet x ⊆ M.paretoReactionSet x := by
  intro y hy
  rw [BilevelProgram.mem_reactionSet_iff, weightedLowerBilevel_lowerFeasibleSet] at hy
  rw [mem_paretoReactionSet_iff]
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hy.1 hw fun z hz ↦ by
    simpa [weightedLowerBilevel_lowerObj] using hy.2 z hz

/-- For any positive weight vector `w > 0`, the scalarized inducible region `I_w` is contained in
`I_MO`. -/
theorem weighted_inducibleRegion_subset_mo (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    {w : ιf → ℝ} (hw : ∀ k, 0 < w k) :
    (M.weightedLowerBilevel i₀ w).inducibleRegion ⊆ M.moInducibleRegion := by
  intro z hz
  rw [BilevelProgram.mem_inducibleRegion_iff, weightedLowerBilevel_constraintSet] at hz
  rw [mem_moInducibleRegion_iff]
  exact ⟨hz.1, M.weighted_reactionSet_subset_pareto i₀ hw z.1 hz.2⟩

/-- Semi-vectorial upper value bound: when the upper level has a single objective coordinate `i₀`
and `F(·, ·, i₀)` is bounded below on `I_MO` while `I_w` is nonempty, the infimal multiobjective
upper value over `I_MO` is at most the infimal upper value over `I_w`. -/
theorem sInf_mo_le_sInf_weighted (M : MOBilevelProgram U L ιF ιf ιU ιL) (i₀ : ιF)
    {w : ιf → ℝ} (hw : ∀ k, 0 < w k)
    (hne : ((M.weightedLowerBilevel i₀ w).inducibleRegion).Nonempty)
    (hbdd : BddBelow ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion)) :
    sInf ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion) ≤
      sInf ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) ''
        (M.weightedLowerBilevel i₀ w).inducibleRegion) :=
  csInf_le_csInf hbdd (hne.image _) (image_mono (M.weighted_inducibleRegion_subset_mo i₀ hw))

end SemiVectorialScalarization

end MOBilevelProgram

/-! ### 2. Single-Level Programs and Bilevel Optimization-Based Decomposition (BOBD) -/

/-- Bilevel Optimization-Based Decomposition (BOBD) data: an inequality-constrained single-level
nonlinear program `single : Optimization.NonlinearProgram (ιV → ℝ) Empty ιC` (`0 ≤ ineqCon r x`),
an equivalence `varEquiv : ιU ⊕ ιL ≃ ιV` splitting decision variables into upper indices `ιU` and
lower indices `ιL`, and an equivalence `conEquiv : ιCPlus ⊕ ιCMinus ≃ ιC` splitting constraints
into upper-only indices `ιCPlus` and lower-level indices `ιCMinus`. -/
structure BOBDProgram (ιV ιC ιU ιL ιCPlus ιCMinus : Type*) where
  /-- Original inequality-constrained single-level optimization program. -/
  single : Optimization.NonlinearProgram (ιV → ℝ) Empty ιC
  /-- Variable index partition `ιU ⊕ ιL ≃ ιV`. -/
  varEquiv : ιU ⊕ ιL ≃ ιV
  /-- Constraint index partition `ιCPlus ⊕ ιCMinus ≃ ιC`. -/
  conEquiv : ιCPlus ⊕ ιCMinus ≃ ιC

namespace BOBDProgram

section Equivalence

variable {ιV ιC ιU ιL ιCPlus ιCMinus : Type*} (B : BOBDProgram ιV ιC ιU ιL ιCPlus ιCMinus)

/-- Canonical coordinate assembly `σ(u, l) : ιV → ℝ` from upper vector `u : ιU → ℝ` and lower
vector `l : ιL → ℝ`. -/
def sigma (u : ιU → ℝ) (l : ιL → ℝ) : ιV → ℝ :=
  fun v ↦ Sum.elim u l (B.varEquiv.symm v)

theorem sigma_def (u : ιU → ℝ) (l : ιL → ℝ) :
    B.sigma u l = fun v ↦ Sum.elim u l (B.varEquiv.symm v) := by rfl

@[simp, grind =]
lemma sigma_apply (u : ιU → ℝ) (l : ιL → ℝ) (v : ιV) :
    B.sigma u l v = Sum.elim u l (B.varEquiv.symm v) := by rfl

/-- Left projection extracting the upper vector `u` from `x : ιV → ℝ`. -/
def upperProj (x : ιV → ℝ) : ιU → ℝ := fun i ↦ x (B.varEquiv (.inl i))

theorem upperProj_def (x : ιV → ℝ) :
    B.upperProj x = fun i ↦ x (B.varEquiv (.inl i)) := by rfl

@[simp, grind =]
lemma upperProj_apply (x : ιV → ℝ) (i : ιU) :
    B.upperProj x i = x (B.varEquiv (.inl i)) := by rfl

/-- Right projection extracting the lower vector `l` from `x : ιV → ℝ`. -/
def lowerProj (x : ιV → ℝ) : ιL → ℝ := fun j ↦ x (B.varEquiv (.inr j))

theorem lowerProj_def (x : ιV → ℝ) :
    B.lowerProj x = fun j ↦ x (B.varEquiv (.inr j)) := by rfl

@[simp, grind =]
lemma lowerProj_apply (x : ιV → ℝ) (j : ιL) :
    B.lowerProj x j = x (B.varEquiv (.inr j)) := by rfl

@[simp, grind =]
lemma sigma_upperProj_lowerProj (x : ιV → ℝ) :
    B.sigma (B.upperProj x) (B.lowerProj x) = x := by
  ext v
  simp only [sigma_apply]
  cases h : B.varEquiv.symm v with
  | inl i =>
    have hv : B.varEquiv (.inl i) = v := B.varEquiv.eq_symm_apply.mp h.symm
    simp [hv]
  | inr j =>
    have hv : B.varEquiv (.inr j) = v := B.varEquiv.eq_symm_apply.mp h.symm
    simp [hv]

@[simp, grind =]
lemma upperProj_sigma (u : ιU → ℝ) (l : ιL → ℝ) :
    B.upperProj (B.sigma u l) = u := by
  ext i; simp

@[simp, grind =]
lemma lowerProj_sigma (u : ιU → ℝ) (l : ιL → ℝ) :
    B.lowerProj (B.sigma u l) = l := by
  ext j; simp

/-- The BOBD bilevel reformulation of `B.single`, negating `B.single.ineqCon` (`0 ≤ g_r(x)`) into
standard `≤ 0` bilevel inequalities `-g_r(x) ≤ 0`. -/
def toBilevelProgram : BilevelProgram (ιU → ℝ) (ιL → ℝ) ιCPlus ιCMinus where
  upperObj := fun u l ↦ B.single.obj (B.sigma u l)
  lowerObj := fun u l ↦ B.single.obj (B.sigma u l)
  upperCon := fun rP u l ↦ -B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l)
  lowerCon := fun rM u l ↦ -B.single.ineqCon (B.conEquiv (.inr rM)) (B.sigma u l)

@[simp, grind =]
lemma toBilevelProgram_upperObj (u : ιU → ℝ) (l : ιL → ℝ) :
    B.toBilevelProgram.upperObj u l = B.single.obj (B.sigma u l) := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerObj (u : ιU → ℝ) (l : ιL → ℝ) :
    B.toBilevelProgram.lowerObj u l = B.single.obj (B.sigma u l) := by rfl

@[simp, grind =]
lemma toBilevelProgram_upperCon (rP : ιCPlus) (u : ιU → ℝ) (l : ιL → ℝ) :
    B.toBilevelProgram.upperCon rP u l =
      -B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l) := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerCon (rM : ιCMinus) (u : ιU → ℝ) (l : ιL → ℝ) :
    B.toBilevelProgram.lowerCon rM u l =
      -B.single.ineqCon (B.conEquiv (.inr rM)) (B.sigma u l) := by rfl

/-- Independence of upper-retained constraints `ιCPlus` from the lower variables `l`. -/
def UpperOnlyConstraints : Prop :=
  ∀ (rP : ιCPlus) (u : ιU → ℝ) (l₁ l₂ : ιL → ℝ),
    B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₁) =
      B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₂)

theorem upperOnlyConstraints_def :
    B.UpperOnlyConstraints =
      (∀ (rP : ιCPlus) (u : ιU → ℝ) (l₁ l₂ : ιL → ℝ),
        B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₁) =
          B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₂)) := by rfl

@[simp, grind =]
lemma upperOnlyConstraints_iff :
    B.UpperOnlyConstraints ↔
      ∀ (rP : ιCPlus) (u : ιU → ℝ) (l₁ l₂ : ιL → ℝ),
        B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₁) =
          B.single.ineqCon (B.conEquiv (.inl rP)) (B.sigma u l₂) := by rfl

/-- `B.UpperOnlyConstraints` implies `B.toBilevelProgram.IsUncoupled`. -/
theorem toBilevelProgram_isUncoupled (huo : B.UpperOnlyConstraints) :
    B.toBilevelProgram.IsUncoupled := by
  rw [BilevelProgram.isUncoupled_iff]
  intro rP u l₁ l₂
  simpa [toBilevelProgram_upperCon] using congrArg Neg.neg (huo rP u l₁ l₂)

/-- Characterization of single-level feasibility of `B.sigma u l` via upper and lower BOBD
constraints. -/
theorem sigma_mem_feasibleSet_iff (u : ιU → ℝ) (l : ιL → ℝ) :
    B.sigma u l ∈ B.single.feasibleSet ↔ (u, l) ∈ B.toBilevelProgram.constraintSet := by
  simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, IsEmpty.forall_iff, true_and,
    BilevelProgram.mem_constraintSet_iff, toBilevelProgram_upperCon, toBilevelProgram_lowerCon,
    neg_nonpos]
  constructor
  · intro h
    exact ⟨fun rP ↦ h (B.conEquiv (.inl rP)), fun rM ↦ h (B.conEquiv (.inr rM))⟩
  · intro ⟨hP, hM⟩ r
    cases hr : B.conEquiv.symm r with
    | inl rP =>
      have : B.conEquiv (.inl rP) = r := B.conEquiv.eq_symm_apply.mp hr.symm
      simpa [this] using hP rP
    | inr rM =>
      have : B.conEquiv (.inr rM) = r := B.conEquiv.eq_symm_apply.mp hr.symm
      simpa [this] using hM rM

/-- **BOBD equivalence (i)**: every inducible pair `(u, l) ∈ I_BOBD` maps under `σ` to a feasible
point `σ(u, l) ∈ S_feas`. -/
theorem sigma_mem_feasibleSet_of_mem_inducibleRegion {u : ιU → ℝ} {l : ιL → ℝ}
    (h : (u, l) ∈ B.toBilevelProgram.inducibleRegion) :
    B.sigma u l ∈ B.single.feasibleSet :=
  (B.sigma_mem_feasibleSet_iff u l).mpr (B.toBilevelProgram.mem_inducibleRegion_iff.mp h).1

/-- **BOBD equivalence (ii)**: every global minimizer `x⋆ ∈ B.single.feasibleSet` of
`B.single.obj` on `B.single.feasibleSet` decomposes into an optimistic optimum `(u⋆, l⋆)` of
`B.toBilevelProgram` with `σ(u⋆, l⋆) = x⋆`. -/
theorem isOptimisticOptimum_of_isGlobalMin (huo : B.UpperOnlyConstraints) {xStar : ιV → ℝ}
    (hxFeas : xStar ∈ B.single.feasibleSet)
    (hmin : IsMinOn B.single.obj B.single.feasibleSet xStar) :
    B.toBilevelProgram.IsOptimisticOptimum (B.upperProj xStar, B.lowerProj xStar) := by
  have hx_eq : B.sigma (B.upperProj xStar) (B.lowerProj xStar) = xStar :=
    B.sigma_upperProj_lowerProj xStar
  have hmin' := isMinOn_iff.mp hmin
  have hxΦ : (B.upperProj xStar, B.lowerProj xStar) ∈ B.toBilevelProgram.constraintSet := by
    rw [← B.sigma_mem_feasibleSet_iff, hx_eq]
    exact hxFeas
  have hxΦ' := B.toBilevelProgram.mem_constraintSet_iff.mp hxΦ
  have hlΨ : B.lowerProj xStar ∈ B.toBilevelProgram.reactionSet (B.upperProj xStar) := by
    rw [BilevelProgram.mem_reactionSet_iff]
    refine ⟨B.toBilevelProgram.mem_lowerFeasibleSet_iff.mpr hxΦ'.2, fun l' hl' ↦ ?_⟩
    have hl'Φ : (B.upperProj xStar, l') ∈ B.toBilevelProgram.constraintSet := by
      rw [BilevelProgram.mem_constraintSet_iff]
      refine ⟨fun rP ↦ ?_, B.toBilevelProgram.mem_lowerFeasibleSet_iff.mp hl'⟩
      simpa [toBilevelProgram_upperCon, huo rP (B.upperProj xStar) l' (B.lowerProj xStar)]
        using hxΦ'.1 rP
    have hfeas' : B.sigma (B.upperProj xStar) l' ∈ B.single.feasibleSet :=
      (B.sigma_mem_feasibleSet_iff (B.upperProj xStar) l').mpr hl'Φ
    simpa [toBilevelProgram_lowerObj, hx_eq] using
      hmin' (B.sigma (B.upperProj xStar) l') hfeas'
  rw [BilevelProgram.isOptimisticOptimum_iff]
  refine ⟨B.toBilevelProgram.mem_inducibleRegion_iff.mpr ⟨hxΦ, hlΨ⟩, fun w hwI ↦ ?_⟩
  have hw_feas : B.sigma w.1 w.2 ∈ B.single.feasibleSet :=
    B.sigma_mem_feasibleSet_of_mem_inducibleRegion hwI
  simpa [toBilevelProgram_upperObj, hx_eq] using hmin' (B.sigma w.1 w.2) hw_feas

private lemma exists_inducible_le_of_attained (huo : B.UpperOnlyConstraints)
    (hatt : ∀ u : ιU → ℝ, (∃ l : ιL → ℝ, B.sigma u l ∈ B.single.feasibleSet) →
      (B.toBilevelProgram.reactionSet u).Nonempty)
    {x : ιV → ℝ} (hx : x ∈ B.single.feasibleSet) :
    ∃ z ∈ B.toBilevelProgram.inducibleRegion,
      B.toBilevelProgram.upperObj z.1 z.2 ≤ B.single.obj x := by
  let u := B.upperProj x
  let l := B.lowerProj x
  have hx_eq : B.sigma u l = x := B.sigma_upperProj_lowerProj x
  have hxΦ : (u, l) ∈ B.toBilevelProgram.constraintSet := by
    rw [← B.sigma_mem_feasibleSet_iff, hx_eq]
    exact hx
  have hxΦ' := B.toBilevelProgram.mem_constraintSet_iff.mp hxΦ
  obtain ⟨lHat, hlHatΨ⟩ := hatt u ⟨l, hx_eq.symm ▸ hx⟩
  have hlHatΨ' := B.toBilevelProgram.mem_reactionSet_iff.mp hlHatΨ
  have hlHatΦ : (u, lHat) ∈ B.toBilevelProgram.constraintSet := by
    rw [BilevelProgram.mem_constraintSet_iff]
    refine ⟨fun rP ↦ ?_, B.toBilevelProgram.mem_lowerFeasibleSet_iff.mp hlHatΨ'.1⟩
    simpa [toBilevelProgram_upperCon, huo rP u lHat l] using hxΦ'.1 rP
  refine ⟨(u, lHat), B.toBilevelProgram.mem_inducibleRegion_iff.mpr ⟨hlHatΦ, hlHatΨ⟩, ?_⟩
  have hle : B.toBilevelProgram.lowerObj u lHat ≤ B.toBilevelProgram.lowerObj u l :=
    hlHatΨ'.2 l (B.toBilevelProgram.mem_lowerFeasibleSet_iff.mpr hxΦ'.2)
  simpa [toBilevelProgram_upperObj, toBilevelProgram_lowerObj, hx_eq] using hle

/-- **BOBD equivalence (iii)**: under `UpperOnlyConstraints` and lower-level attainment on every
upper slice admitting a single-level feasible extension, `(u⋆, l⋆)` is an optimistic optimum of
`B.toBilevelProgram` iff `σ(u⋆, l⋆) ∈ B.single.feasibleSet` minimizes `B.single.obj` on
`B.single.feasibleSet`. -/
theorem isOptimisticOptimum_iff_isGlobalMin_of_attained (huo : B.UpperOnlyConstraints)
    (hatt : ∀ u : ιU → ℝ, (∃ l : ιL → ℝ, B.sigma u l ∈ B.single.feasibleSet) →
      (B.toBilevelProgram.reactionSet u).Nonempty)
    (uStar : ιU → ℝ) (lStar : ιL → ℝ) :
    B.toBilevelProgram.IsOptimisticOptimum (uStar, lStar) ↔
      B.sigma uStar lStar ∈ B.single.feasibleSet ∧
        IsMinOn B.single.obj B.single.feasibleSet (B.sigma uStar lStar) := by
  constructor
  · intro hopt
    rw [BilevelProgram.isOptimisticOptimum_iff] at hopt
    refine ⟨B.sigma_mem_feasibleSet_of_mem_inducibleRegion hopt.1, isMinOn_iff.mpr fun x' hx' ↦ ?_⟩
    obtain ⟨z, hzI, hzle⟩ := B.exists_inducible_le_of_attained huo hatt hx'
    exact (hopt.2 z hzI).trans hzle
  · rintro ⟨hxFeas, hmin⟩
    have hopt := B.isOptimisticOptimum_of_isGlobalMin huo hxFeas hmin
    simpa [upperProj_sigma, lowerProj_sigma] using hopt

/-- Equality of infimal optimal values between `B.single` and `B.toBilevelProgram` under
`UpperOnlyConstraints` and lower-level attainment on feasible upper slices. -/
theorem sInf_single_eq_sInf_bilevel_of_attained (huo : B.UpperOnlyConstraints)
    (hatt : ∀ u : ιU → ℝ, (∃ l : ιL → ℝ, B.sigma u l ∈ B.single.feasibleSet) →
      (B.toBilevelProgram.reactionSet u).Nonempty)
    (hne : B.single.feasibleSet.Nonempty)
    (hbdd : BddBelow (B.single.obj '' B.single.feasibleSet)) :
    sInf (B.single.obj '' B.single.feasibleSet) =
      sInf ((fun z : (ιU → ℝ) × (ιL → ℝ) ↦ B.toBilevelProgram.upperObj z.1 z.2) ''
        B.toBilevelProgram.inducibleRegion) := by
  have hsub : ((fun z : (ιU → ℝ) × (ιL → ℝ) ↦ B.toBilevelProgram.upperObj z.1 z.2) ''
      B.toBilevelProgram.inducibleRegion) ⊆ B.single.obj '' B.single.feasibleSet := by
    rintro _ ⟨⟨u, l⟩, hI, rfl⟩
    exact ⟨B.sigma u l, B.sigma_mem_feasibleSet_of_mem_inducibleRegion hI, rfl⟩
  have hI_ne : B.toBilevelProgram.inducibleRegion.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hzI, -⟩ := B.exists_inducible_le_of_attained huo hatt hx
    exact ⟨z, hzI⟩
  refine le_antisymm (csInf_le_csInf hbdd (hI_ne.image _) hsub) ?_
  have hbddI : BddBelow ((fun z : (ιU → ℝ) × (ιL → ℝ) ↦ B.toBilevelProgram.upperObj z.1 z.2) ''
      B.toBilevelProgram.inducibleRegion) := hbdd.mono hsub
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hzI, hzle⟩ := B.exists_inducible_le_of_attained huo hatt hx
  exact (csInf_le hbddI ⟨z, hzI, rfl⟩).trans hzle

end Equivalence

end BOBDProgram

/-- **BOBD sharpness witness without lower-level attainment**: with `F(u, l) = -l`, upper
constraints `0 ≤ u ≤ 1` (`Fin 2`), and lower constraints `-l ≤ 0`, `u * l ≤ 0` (`Fin 2`) on
`ℝ × ℝ`, `I_BOBD = (0, 1] × {0}` makes `(1, 0)` an optimistic bilevel optimum with value `0`,
yet `(0, l) ∈ S_feas` for all `l ≥ 0` gives `F(0, l) = -l`, so `(1, 0)` fails to be globally
optimal for the single-level problem. -/
theorem exists_bobd_failure_without_attainment :
    ∃ B : BOBDProgram (Fin 2) (Fin 4) (Fin 1) (Fin 1) (Fin 2) (Fin 2),
      B.UpperOnlyConstraints ∧
      B.toBilevelProgram.IsOptimisticOptimum (fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)) ∧
      ¬ IsMinOn B.single.obj B.single.feasibleSet
          (B.sigma (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))) ∧
      ∀ l ≥ (0 : ℝ), B.sigma (fun _ ↦ (0 : ℝ)) (fun _ ↦ l) ∈ B.single.feasibleSet ∧
        B.single.obj (B.sigma (fun _ ↦ (0 : ℝ)) (fun _ ↦ l)) = -l := by
  let vEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := fun s ↦ match s with | .inl _ => 0 | .inr _ => 1
      invFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      left_inv := fun s ↦ by
        cases s with
        | inl i => fin_cases i; rfl
        | inr j => fin_cases j; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let cEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := fun s ↦ match s with
        | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2 | .inr 1 => 3
      invFun := fun i ↦ match i with
        | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0 | 3 => .inr 1
      left_inv := fun s ↦ by
        cases s with
        | inl i => fin_cases i <;> rfl
        | inr j => fin_cases j <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let S : Optimization.NonlinearProgram (Fin 2 → ℝ) Empty (Fin 4) :=
    { obj := fun x ↦ -x 1
      eqCon := Empty.elim
      ineqCon := fun r x ↦ match r with
        | 0 => x 0
        | 1 => 1 - x 0
        | 2 => x 1
        | 3 => -(x 0 * x 1) }
  let B : BOBDProgram (Fin 2) (Fin 4) (Fin 1) (Fin 1) (Fin 2) (Fin 2) :=
    { single := S, varEquiv := vEquiv, conEquiv := cEquiv }
  have huo : B.UpperOnlyConstraints := fun rP _ _ _ ↦ by
    fin_cases rP <;> rfl
  have hΩ : ∀ u l, l ∈ B.toBilevelProgram.lowerFeasibleSet u ↔ -l 0 ≤ 0 ∧ u 0 * l 0 ≤ 0 :=
    fun u l ↦ by
      rw [BilevelProgram.mem_lowerFeasibleSet_iff]
      refine ⟨fun h ↦ ⟨h 0, by simpa [B, S, cEquiv, vEquiv, BOBDProgram.sigma_apply] using h 1⟩,
        fun ⟨h0, h1⟩ q ↦ ?_⟩
      fin_cases q
      · exact h0
      · simpa [B, S, cEquiv, vEquiv, BOBDProgram.sigma_apply] using h1
  have hΨ_pos : ∀ u : Fin 1 → ℝ, 0 < u 0 →
      B.toBilevelProgram.reactionSet u = {fun _ ↦ (0 : ℝ)} := fun u hu ↦ by
    ext l
    simp only [BilevelProgram.mem_reactionSet_iff, hΩ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hl0, hul⟩, _⟩
      have hl_le : l 0 ≤ 0 := by
        by_contra hgt; push Not at hgt
        linarith [mul_pos hu hgt]
      ext j; fin_cases j; change l 0 = 0; linarith
    · rintro rfl
      refine ⟨⟨by simp, by simp⟩, fun l' ⟨hl'0, hul'⟩ ↦ ?_⟩
      have hl'_le : l' 0 ≤ 0 := by
        by_contra hgt; push Not at hgt
        linarith [mul_pos hu hgt]
      change -(0 : ℝ) ≤ -l' 0
      linarith
  have hΨ_nonpos : ∀ u : Fin 1 → ℝ, u 0 ≤ 0 →
      B.toBilevelProgram.reactionSet u = ∅ := fun u hu ↦ by
    ext l
    simp only [BilevelProgram.mem_reactionSet_iff, hΩ, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨hl0, _⟩ hmin
    have hl1_feas : -(l 0 + 1) ≤ 0 ∧ u 0 * (l 0 + 1) ≤ 0 :=
      ⟨by linarith, mul_nonpos_of_nonpos_of_nonneg hu (by linarith)⟩
    have hle : -l 0 ≤ -(l 0 + 1) := hmin (fun _ ↦ l 0 + 1) hl1_feas
    linarith
  have hI_mem : ∀ u l, (u, l) ∈ B.toBilevelProgram.inducibleRegion ↔
      0 < u 0 ∧ u 0 ≤ 1 ∧ l = fun _ ↦ (0 : ℝ) := fun u l ↦ by
    rw [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff]
    constructor
    · rintro ⟨⟨hU, _⟩, hΨ⟩
      have hu0 : -u 0 ≤ 0 := hU 0
      have hu1 : -(1 - u 0) ≤ 0 := hU 1
      by_cases hu_pos : 0 < u 0
      · rw [hΨ_pos u hu_pos] at hΨ
        exact ⟨hu_pos, by linarith, hΨ⟩
      · push Not at hu_pos
        rw [hΨ_nonpos u hu_pos] at hΨ
        exact False.elim hΨ
    · rintro ⟨hu0, hu1, rfl⟩
      refine ⟨⟨fun rP ↦ ?_, fun rM ↦ ?_⟩, ?_⟩
      · fin_cases rP
        · change -u 0 ≤ 0; linarith
        · change -(1 - u 0) ≤ 0; linarith
      · fin_cases rM
        · change -(0 : ℝ) ≤ 0; simp
        · change - -(u 0 * 0) ≤ 0; simp
      · rw [hΨ_pos u hu0]; rfl
  have hopt : B.toBilevelProgram.IsOptimisticOptimum (fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)) := by
    rw [BilevelProgram.isOptimisticOptimum_iff]
    refine ⟨(hI_mem _ _).mpr ⟨one_pos, le_rfl, rfl⟩, fun ⟨u, l⟩ hwI ↦ ?_⟩
    rcases (hI_mem u l).mp hwI with ⟨_, _, rfl⟩
    exact le_rfl
  have hslice : ∀ l ≥ (0 : ℝ), B.sigma (fun _ ↦ (0 : ℝ)) (fun _ ↦ l) ∈ B.single.feasibleSet ∧
      B.single.obj (B.sigma (fun _ ↦ (0 : ℝ)) (fun _ ↦ l)) = -l := fun l hl ↦ by
    refine ⟨(Optimization.NonlinearProgram.mem_feasibleSet_iff _).mpr
      ((Optimization.NonlinearProgram.isFeasible_iff _ _).mpr
        ⟨fun i ↦ Empty.elim i, fun r ↦ ?_⟩), rfl⟩
    fin_cases r
    · change (0 : ℝ) ≤ 0; simp
    · change 0 ≤ (1 : ℝ) - 0; norm_num
    · change 0 ≤ l; exact hl
    · change 0 ≤ -((0 : ℝ) * l); simp
  have hnot_min :
      ¬ IsMinOn B.single.obj B.single.feasibleSet
          (B.sigma (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))) := by
    intro hmin
    have hle : -(0 : ℝ) ≤ -(1 : ℝ) :=
      isMinOn_iff.mp hmin (B.sigma (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (hslice 1 zero_le_one).1
    linarith
  exact ⟨B, huo, hopt, hnot_min, hslice⟩

end

end Optimization.Bilevel
