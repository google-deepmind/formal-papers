/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalStability.OuterApproximation
public import Mathlib.Analysis.Convex.Function

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Semi-Infinite Programming Foundations: Envelopes, Compactness, and Minimax Epigraphs

This module develops foundational theory for semi-infinite programming (SIP) problems of the form
$$\min_{x \in C} f(x) \quad \text{subject to} \quad g(x, u) \le 0 \quad (u \in U)$$
over a decision carrier `X` and a potentially infinite constraint index carrier `I`:

1. **Core SIP carrier and relaxed subproblems**: `PaperLib.Optimization.SemiInfiniteProgram`
   bundling the base set `C ⊆ X`, full index set `U ⊆ I`, objective `f : X → ℝ`, and constraint
   family `g : X → I → ℝ`, together with `S`-relaxed feasibility (`feasibleOn`, `IsFeasibleOn`),
   full feasibility (`feasibleSet`, `IsFeasible`), optimality (`IsOptimalOn`, `IsOptimal`),
   supremum constraint violation (`maxViolationOn`, `maxViolation`), worst-case indices
   (`IsWorstCaseIndexOn`, `IsWorstCaseIndex`), index-set antitonicity, relaxation lower bounds, and
   convexity of the feasible region.
2. **Supremum characterization, worst-case attainment, and Berge envelope regularity**: guarded
   `sSup` characterizations of `maxViolationOn` and feasibility, exact value evaluation at
   worst-case indices, Weierstrass worst-case index attainment on compact index sets, closedness,
   compactness, and primal existence on topological decision spaces without Hausdorff separation
   assumptions, Heine–Cantor equicontinuity on compact product domains
   (`isEquicontinuousFamilyOn_of_isCompact_prod`), joint uniform bounds
   (`exists_bounds_on_isCompact_prod`), and continuity of the supremum
   violation envelope (`continuousOn_maxViolationOn_of_equicontinuous`,
   `continuousOn_maxViolationOn_of_isCompact`).
3. **Epigraph reformulation of robust minimax problems**: `SemiInfiniteProgram.ofMinimax` lifting
   $\min_{x \in C_0,\, g_0(x, u) \le 0} \sup_{u \in U} J(x, u)$ to an equivalent SIP on `X × ℝ`,
   with pointwise and `sSup` feasibility characterizations and full primal-epigraph optimality
   equivalence (`isOptimalOn_ofMinimax_iff`, `isOptimal_ofMinimax_iff`).
4. **Concrete non-vacuity and sharpness witnesses on `ℝ`**: explicit quadratic SIP and minimax
   epigraph witness on `[-2, 2] × [-1, 1]`, together with an unboundedness counterexample on
   `Set.Ici (0 : ℝ)` demonstrating sharpness of `BddAbove` in
   `isFeasibleOn_iff_maxViolationOn_nonpos`.

## Main declarations

- `PaperLib.Optimization.SemiInfiniteProgram`, `SemiInfiniteProgram.feasibleOn`,
  `SemiInfiniteProgram.feasibleSet`, `SemiInfiniteProgram.IsFeasibleOn`,
  `SemiInfiniteProgram.IsFeasible`, `SemiInfiniteProgram.IsOptimalOn`,
  `SemiInfiniteProgram.IsOptimal`, `SemiInfiniteProgram.maxViolationOn`,
  `SemiInfiniteProgram.maxViolation`, `SemiInfiniteProgram.IsWorstCaseIndexOn`,
  `SemiInfiniteProgram.IsWorstCaseIndex`.
- `SemiInfiniteProgram.feasibleOn_anti`, `SemiInfiniteProgram.feasibleSet_subset_feasibleOn`,
  `SemiInfiniteProgram.obj_le_of_isOptimalOn`,
  `SemiInfiniteProgram.obj_le_of_isOptimalOn_of_subset`,
  `SemiInfiniteProgram.isOptimalOn_of_subset`, `SemiInfiniteProgram.convex_feasibleOn`,
  `SemiInfiniteProgram.convex_feasibleSet`.
- `SemiInfiniteProgram.le_maxViolationOn`, `SemiInfiniteProgram.maxViolationOn_le_iff`,
  `SemiInfiniteProgram.isFeasibleOn_iff_maxViolationOn_nonpos`,
  `SemiInfiniteProgram.isFeasible_iff_maxViolation_nonpos`,
  `SemiInfiniteProgram.maxViolationOn_eq_of_isWorstCaseIndexOn`,
  `SemiInfiniteProgram.isFeasibleOn_iff_of_isWorstCaseIndexOn`,
  `SemiInfiniteProgram.exists_isWorstCaseIndexOn`, `SemiInfiniteProgram.exists_isWorstCaseIndex`,
  `SemiInfiniteProgram.isClosed_feasibleOn`, `SemiInfiniteProgram.isCompact_feasibleOn`,
  `SemiInfiniteProgram.exists_isOptimalOn_of_isCompact`,
  `SemiInfiniteProgram.exists_isOptimal_of_isCompact`.
- `SemiInfiniteProgram.isEquicontinuousFamilyOn_of_isCompact_prod`,
  `SemiInfiniteProgram.exists_bounds_on_isCompact_prod`,
  `SemiInfiniteProgram.continuousOn_maxViolationOn_of_equicontinuous`,
  `SemiInfiniteProgram.continuousOn_maxViolationOn_of_isCompact`,
  `SemiInfiniteProgram.continuousOn_maxViolation_of_isCompact`.
- `SemiInfiniteProgram.ofMinimax`, `SemiInfiniteProgram.isFeasibleOn_ofMinimax_iff`,
  `SemiInfiniteProgram.isFeasibleOn_ofMinimax_iff_sSup_le`,
  `SemiInfiniteProgram.isOptimalOn_ofMinimax_iff`, `SemiInfiniteProgram.isOptimal_ofMinimax_iff`.
- `PaperLib.Optimization.sipRealPosWitness`,
  `PaperLib.Optimization.sipRealPosWitness_feasibleSet`,
  `PaperLib.Optimization.sipRealPosWitness_maxViolation`,
  `PaperLib.Optimization.sipRealPosWitness_isOptimal_iff`,
  `PaperLib.Optimization.sipRealPosWitness_ofMinimax_isOptimal_iff`,
  `PaperLib.Optimization.sipRealUnbddWitness`,
  `PaperLib.Optimization.sipRealUnbddWitness_maxViolationOn_nonpos_not_feasible`.

## References

* Marta Zagorowska, Paola Falugi, Edward O'Dwyer, Eric C. Kerrigan, *Automatic scenario
  generation for efficient solution of robust optimal control problems*, arXiv:2303.08540 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Semi-Infinite Programs, Relaxed Feasibility, Optimality, and Convexity -/

/-- A semi-infinite programming (SIP) problem minimizing `obj : X → ℝ` over `x ∈ baseSet`
subject to a family of inequality constraints `constraint x u ≤ 0` indexed by `u ∈ indexSet`. -/
@[ext]
structure SemiInfiniteProgram (X I : Type*) where
  /-- Base constraint set `C ⊆ X`. -/
  baseSet : Set X
  /-- Full constraint index set `U ⊆ I`. -/
  indexSet : Set I
  /-- Objective function `f : X → ℝ`. -/
  obj : X → ℝ
  /-- Parametric constraint family `g : X → I → ℝ`, representing `g x u ≤ 0`. -/
  constraint : X → I → ℝ

namespace SemiInfiniteProgram

section Basic

variable {X I : Type*}

/-- The `S`-relaxed feasible set `{x ∈ P.baseSet | ∀ u ∈ S, P.constraint x u ≤ 0}` enforcing only
constraints indexed by `S : Set I`. -/
def feasibleOn (P : SemiInfiniteProgram X I) (S : Set I) : Set X :=
  {x ∈ P.baseSet | ∀ u ∈ S, P.constraint x u ≤ 0}

/-- Definitional unfolding of `SemiInfiniteProgram.feasibleOn`. -/
theorem feasibleOn_def (P : SemiInfiniteProgram X I) (S : Set I) :
    P.feasibleOn S = {x ∈ P.baseSet | ∀ u ∈ S, P.constraint x u ≤ 0} := by
  rfl

/-- Membership characterization for `SemiInfiniteProgram.feasibleOn`. -/
@[grind =]
theorem mem_feasibleOn_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} :
    x ∈ P.feasibleOn S ↔ x ∈ P.baseSet ∧ ∀ u ∈ S, P.constraint x u ≤ 0 := by
  rfl

/-- The full feasible set `P.feasibleOn P.indexSet` of `P`. -/
def feasibleSet (P : SemiInfiniteProgram X I) : Set X :=
  P.feasibleOn P.indexSet

/-- Definitional unfolding of `SemiInfiniteProgram.feasibleSet`. -/
theorem feasibleSet_def (P : SemiInfiniteProgram X I) :
    P.feasibleSet = P.feasibleOn P.indexSet := by
  rfl

/-- Membership characterization for `SemiInfiniteProgram.feasibleSet`. -/
@[grind =]
theorem mem_feasibleSet_iff {P : SemiInfiniteProgram X I} {x : X} :
    x ∈ P.feasibleSet ↔ x ∈ P.baseSet ∧ ∀ u ∈ P.indexSet, P.constraint x u ≤ 0 := by
  rfl

/-- Predicate stating that `x` is feasible for the `S`-relaxed subproblem of `P`. -/
def IsFeasibleOn (P : SemiInfiniteProgram X I) (S : Set I) (x : X) : Prop :=
  x ∈ P.feasibleOn S

/-- Definitional unfolding of `SemiInfiniteProgram.IsFeasibleOn`. -/
theorem isFeasibleOn_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.IsFeasibleOn S x = (x ∈ P.feasibleOn S) := by
  rfl

/-- Equivalence between `SemiInfiniteProgram.IsFeasibleOn` and membership in `P.feasibleOn S`. -/
@[simp, grind =]
theorem isFeasibleOn_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} :
    P.IsFeasibleOn S x ↔ x ∈ P.feasibleOn S := by
  rfl

/-- Predicate stating that `x` is feasible for the full semi-infinite program `P`. -/
def IsFeasible (P : SemiInfiniteProgram X I) (x : X) : Prop :=
  x ∈ P.feasibleSet

/-- Definitional unfolding of `SemiInfiniteProgram.IsFeasible`. -/
theorem isFeasible_def (P : SemiInfiniteProgram X I) (x : X) :
    P.IsFeasible x = (x ∈ P.feasibleSet) := by
  rfl

/-- Equivalence between `SemiInfiniteProgram.IsFeasible` and membership in `P.feasibleSet`. -/
@[simp, grind =]
theorem isFeasible_iff {P : SemiInfiniteProgram X I} {x : X} :
    P.IsFeasible x ↔ x ∈ P.feasibleSet := by
  rfl

/-- Predicate stating that `x` is a global minimizer of `P.obj` over the `S`-relaxed feasible set
`P.feasibleOn S`. -/
def IsOptimalOn (P : SemiInfiniteProgram X I) (S : Set I) (x : X) : Prop :=
  x ∈ P.feasibleOn S ∧ IsMinOn P.obj (P.feasibleOn S) x

/-- Definitional unfolding of `SemiInfiniteProgram.IsOptimalOn`. -/
theorem isOptimalOn_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.IsOptimalOn S x = (x ∈ P.feasibleOn S ∧ IsMinOn P.obj (P.feasibleOn S) x) := by
  rfl

/-- Unfolding equivalence for `SemiInfiniteProgram.IsOptimalOn`. -/
@[simp, grind =]
theorem isOptimalOn_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} :
    P.IsOptimalOn S x ↔ x ∈ P.feasibleOn S ∧ IsMinOn P.obj (P.feasibleOn S) x := by
  rfl

/-- Predicate stating that `x` is a global optimal solution of the full semi-infinite program `P`.
-/
def IsOptimal (P : SemiInfiniteProgram X I) (x : X) : Prop :=
  P.IsOptimalOn P.indexSet x

/-- Definitional unfolding of `SemiInfiniteProgram.IsOptimal`. -/
theorem isOptimal_def (P : SemiInfiniteProgram X I) (x : X) :
    P.IsOptimal x = P.IsOptimalOn P.indexSet x := by
  rfl

/-- Unfolding equivalence for `SemiInfiniteProgram.IsOptimal` in terms of `P.feasibleSet`. -/
@[simp, grind =]
theorem isOptimal_iff {P : SemiInfiniteProgram X I} {x : X} :
    P.IsOptimal x ↔ x ∈ P.feasibleSet ∧ IsMinOn P.obj P.feasibleSet x := by
  rfl

/-- Supremum constraint violation `sup_{u ∈ S} g(x, u)` over `S : Set I`, defined via
`sSup ((P.constraint x) '' S)`. -/
noncomputable def maxViolationOn (P : SemiInfiniteProgram X I) (S : Set I) (x : X) : ℝ :=
  sSup ((P.constraint x) '' S)

/-- Definitional unfolding of `SemiInfiniteProgram.maxViolationOn`. -/
theorem maxViolationOn_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) :
    P.maxViolationOn S x = sSup ((P.constraint x) '' S) := by
  rfl

/-- Full supremum constraint violation `sup_{u ∈ P.indexSet} g(x, u)` at `x`. -/
noncomputable def maxViolation (P : SemiInfiniteProgram X I) (x : X) : ℝ :=
  P.maxViolationOn P.indexSet x

/-- Definitional unfolding of `SemiInfiniteProgram.maxViolation`. -/
theorem maxViolation_def (P : SemiInfiniteProgram X I) (x : X) :
    P.maxViolation x = P.maxViolationOn P.indexSet x := by
  rfl

/-- Evaluation of `SemiInfiniteProgram.maxViolation` as a supremum over `P.indexSet`. -/
theorem maxViolation_eq_sSup (P : SemiInfiniteProgram X I) (x : X) :
    P.maxViolation x = sSup ((P.constraint x) '' P.indexSet) := by
  rfl

/-- Predicate stating that `u ∈ S` attains the maximum of `v ↦ P.constraint x v` on `S`. -/
def IsWorstCaseIndexOn (P : SemiInfiniteProgram X I) (S : Set I) (x : X) (u : I) : Prop :=
  u ∈ S ∧ IsMaxOn (P.constraint x) S u

/-- Definitional unfolding of `SemiInfiniteProgram.IsWorstCaseIndexOn`. -/
theorem isWorstCaseIndexOn_def (P : SemiInfiniteProgram X I) (S : Set I) (x : X) (u : I) :
    P.IsWorstCaseIndexOn S x u = (u ∈ S ∧ IsMaxOn (P.constraint x) S u) := by
  rfl

/-- Unfolding equivalence for `SemiInfiniteProgram.IsWorstCaseIndexOn`. -/
@[simp, grind =]
theorem isWorstCaseIndexOn_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I} :
    P.IsWorstCaseIndexOn S x u ↔ u ∈ S ∧ IsMaxOn (P.constraint x) S u := by
  rfl

/-- Predicate stating that `u ∈ P.indexSet` attains the worst-case constraint value at `x` over
`P.indexSet`. -/
def IsWorstCaseIndex (P : SemiInfiniteProgram X I) (x : X) (u : I) : Prop :=
  P.IsWorstCaseIndexOn P.indexSet x u

/-- Definitional unfolding of `SemiInfiniteProgram.IsWorstCaseIndex`. -/
theorem isWorstCaseIndex_def (P : SemiInfiniteProgram X I) (x : X) (u : I) :
    P.IsWorstCaseIndex x u = P.IsWorstCaseIndexOn P.indexSet x u := by
  rfl

/-- Unfolding equivalence for `SemiInfiniteProgram.IsWorstCaseIndex`. -/
@[simp, grind =]
theorem isWorstCaseIndex_iff {P : SemiInfiniteProgram X I} {x : X} {u : I} :
    P.IsWorstCaseIndex x u ↔ u ∈ P.indexSet ∧ IsMaxOn (P.constraint x) P.indexSet u := by
  rfl

/-- With an empty index set, the relaxed feasible set coincides with `P.baseSet`. -/
@[simp]
theorem feasibleOn_empty (P : SemiInfiniteProgram X I) :
    P.feasibleOn ∅ = P.baseSet := by
  ext x
  simp [mem_feasibleOn_iff]

/-- Relaxed feasible set for a singleton index set `{u}`. -/
@[simp]
theorem feasibleOn_singleton (P : SemiInfiniteProgram X I) (u : I) :
    P.feasibleOn {u} = {x ∈ P.baseSet | P.constraint x u ≤ 0} := by
  ext x
  simp [mem_feasibleOn_iff]

/-- Relaxed feasible set for a binary union `S₁ ∪ S₂` of index sets. -/
@[simp]
theorem feasibleOn_union (P : SemiInfiniteProgram X I) (S₁ S₂ : Set I) :
    P.feasibleOn (S₁ ∪ S₂) = P.feasibleOn S₁ ∩ P.feasibleOn S₂ := by
  ext x
  simp only [mem_feasibleOn_iff, mem_union, mem_inter_iff, or_imp, forall_and]
  tauto

/-- Relaxed feasible set upon inserting a single cut index `u` into `S`. -/
@[simp]
theorem feasibleOn_insert (P : SemiInfiniteProgram X I) (u : I) (S : Set I) :
    P.feasibleOn (insert u S) = {x ∈ P.baseSet | P.constraint x u ≤ 0} ∩ P.feasibleOn S := by
  ext x
  simp only [mem_feasibleOn_iff, mem_insert_iff, mem_sep_iff, mem_inter_iff, forall_eq_or_imp]
  tauto

/-- Every `S`-relaxed feasible point belongs to `P.baseSet`. -/
theorem feasibleOn_subset_baseSet (P : SemiInfiniteProgram X I) (S : Set I) :
    P.feasibleOn S ⊆ P.baseSet :=
  fun _ hx ↦ hx.1

/-- Every feasible point of `P` belongs to `P.baseSet`. -/
theorem feasibleSet_subset_baseSet (P : SemiInfiniteProgram X I) :
    P.feasibleSet ⊆ P.baseSet :=
  P.feasibleOn_subset_baseSet P.indexSet

/-- Antitonicity of `SemiInfiniteProgram.feasibleOn` in the active index set: enlarging the index
set shrinks the feasible set. -/
theorem feasibleOn_anti {P : SemiInfiniteProgram X I} {S₁ S₂ : Set I} (h : S₁ ⊆ S₂) :
    P.feasibleOn S₂ ⊆ P.feasibleOn S₁ :=
  fun _ hx ↦ ⟨hx.1, fun u hu ↦ hx.2 u (h hu)⟩

/-- Any subset `S ⊆ P.indexSet` defines an outer relaxation `P.feasibleSet ⊆ P.feasibleOn S` of the
full feasible set. -/
theorem feasibleSet_subset_feasibleOn {P : SemiInfiniteProgram X I} {S : Set I}
    (h : S ⊆ P.indexSet) :
    P.feasibleSet ⊆ P.feasibleOn S :=
  P.feasibleOn_anti h

/-- An `S`-optimal solution achieves an objective value no larger than any `S`-feasible point. -/
theorem obj_le_of_isOptimalOn {P : SemiInfiniteProgram X I} {S : Set I} {x y : X}
    (hx : P.IsOptimalOn S x) (hy : y ∈ P.feasibleOn S) :
    P.obj x ≤ P.obj y :=
  isMinOn_iff.1 hx.2 y hy

/-- A full optimal solution achieves an objective value no larger than any feasible point. -/
theorem obj_le_of_isOptimal {P : SemiInfiniteProgram X I} {x y : X}
    (hx : P.IsOptimal x) (hy : y ∈ P.feasibleSet) :
    P.obj x ≤ P.obj y :=
  P.obj_le_of_isOptimalOn hx hy

/-- Relaxation lower bound: if `S₁ ⊆ S₂`, any `S₁`-optimal solution `x₁` bounds from below the
objective at every `S₂`-feasible point `x₂`. -/
theorem obj_le_of_isOptimalOn_of_subset {P : SemiInfiniteProgram X I} {S₁ S₂ : Set I}
    {x₁ x₂ : X} (hS : S₁ ⊆ S₂) (hx₁ : P.IsOptimalOn S₁ x₁) (hx₂ : x₂ ∈ P.feasibleOn S₂) :
    P.obj x₁ ≤ P.obj x₂ :=
  P.obj_le_of_isOptimalOn hx₁ (P.feasibleOn_anti hS hx₂)

/-- Optimality promotion across nested index sets: if `S₁ ⊆ S₂` and an `S₁`-optimal point `x` is
already feasible for `S₂`, then `x` is optimal for `S₂`. -/
theorem isOptimalOn_of_subset {P : SemiInfiniteProgram X I} {S₁ S₂ : Set I} {x : X}
    (hS : S₁ ⊆ S₂) (hx : P.IsOptimalOn S₁ x) (hfeas : x ∈ P.feasibleOn S₂) :
    P.IsOptimalOn S₂ x :=
  ⟨hfeas, isMinOn_iff.2 fun _ hy ↦ P.obj_le_of_isOptimalOn_of_subset hS hx hy⟩

/-- If `S ⊆ P.indexSet` and an `S`-optimal point `x` is feasible for the full SIP, then `x` is
globally optimal for `P`. -/
theorem isOptimal_of_isOptimalOn {P : SemiInfiniteProgram X I} {S : Set I} {x : X}
    (hS : S ⊆ P.indexSet) (hx : P.IsOptimalOn S x) (hfeas : x ∈ P.feasibleSet) :
    P.IsOptimal x :=
  P.isOptimalOn_of_subset hS hx hfeas

/-- Convexity of the `S`-relaxed feasible set when `P.baseSet` is convex and each constraint
`x ↦ P.constraint x u` (`u ∈ S`) is convex on `P.baseSet`. -/
theorem convex_feasibleOn [AddCommMonoid X] [Module ℝ X] {P : SemiInfiniteProgram X I}
    {S : Set I} (hC : Convex ℝ P.baseSet)
    (hg : ∀ u ∈ S, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) :
    Convex ℝ (P.feasibleOn S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, fun u hu ↦ ?_⟩
  calc
    P.constraint (a • x + b • y) u
      ≤ a • P.constraint x u + b • P.constraint y u := (hg u hu).2 hx.1 hy.1 ha hb hab
    _ = a * P.constraint x u + b * P.constraint y u := by simp [smul_eq_mul]
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 u hu))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 u hu))

/-- Convexity of the full feasible set `P.feasibleSet` when `P.baseSet` is convex and every
constraint `x ↦ P.constraint x u` (`u ∈ P.indexSet`) is convex on `P.baseSet`. -/
theorem convex_feasibleSet [AddCommMonoid X] [Module ℝ X] {P : SemiInfiniteProgram X I}
    (hC : Convex ℝ P.baseSet)
    (hg : ∀ u ∈ P.indexSet, ConvexOn ℝ P.baseSet (fun x ↦ P.constraint x u)) :
    Convex ℝ P.feasibleSet :=
  P.convex_feasibleOn hC hg

end Basic

/-! ### 2. Supremum Violation Characterization, Attainment, and Envelope Regularity -/

section SupremumViolation

variable {X I : Type*}

/-- Every constraint value `P.constraint x u` with `u ∈ S` is bounded above by
`P.maxViolationOn S x` whenever `(P.constraint x) '' S` is bounded above. -/
theorem le_maxViolationOn {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {u : I}
    (hbdd : BddAbove ((P.constraint x) '' S)) (hu : u ∈ S) :
    P.constraint x u ≤ P.maxViolationOn S x :=
  le_csSup hbdd (mem_image_of_mem (P.constraint x) hu)

/-- Every constraint value `P.constraint x u` with `u ∈ P.indexSet` is bounded above by
`P.maxViolation x` whenever `(P.constraint x) '' P.indexSet` is bounded above. -/
theorem le_maxViolation {P : SemiInfiniteProgram X I} {x : X} {u : I}
    (hbdd : BddAbove ((P.constraint x) '' P.indexSet)) (hu : u ∈ P.indexSet) :
    P.constraint x u ≤ P.maxViolation x :=
  P.le_maxViolationOn hbdd hu

/-- Upper-bound characterization of `SemiInfiniteProgram.maxViolationOn` over a nonempty index set
`S` on which `P.constraint x` is bounded above. -/
theorem maxViolationOn_le_iff {P : SemiInfiniteProgram X I} {S : Set I} {x : X} {c : ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove ((P.constraint x) '' S)) :
    P.maxViolationOn S x ≤ c ↔ ∀ u ∈ S, P.constraint x u ≤ c := by
  rw [maxViolationOn_def, csSup_le_iff hbdd (hS.image (P.constraint x)), forall_mem_image]

/-- Upper-bound characterization of `SemiInfiniteProgram.maxViolation` when `P.indexSet` is
nonempty and `(P.constraint x) '' P.indexSet` is bounded above. -/
theorem maxViolation_le_iff {P : SemiInfiniteProgram X I} {x : X} {c : ℝ}
    (hU : P.indexSet.Nonempty) (hbdd : BddAbove ((P.constraint x) '' P.indexSet)) :
    P.maxViolation x ≤ c ↔ ∀ u ∈ P.indexSet, P.constraint x u ≤ c :=
  P.maxViolationOn_le_iff hU hbdd

/-- Envelope reformulation of `S`-relaxed feasibility: when `S` is nonempty and `P.constraint x` is
bounded above on `S`, `x` is `S`-feasible if and only if `x ∈ P.baseSet` and
`P.maxViolationOn S x ≤ 0`. -/
theorem isFeasibleOn_iff_maxViolationOn_nonpos {P : SemiInfiniteProgram X I} {S : Set I} {x : X}
    (hS : S.Nonempty) (hbdd : BddAbove ((P.constraint x) '' S)) :
    P.IsFeasibleOn S x ↔ x ∈ P.baseSet ∧ P.maxViolationOn S x ≤ 0 := by
  rw [isFeasibleOn_iff, mem_feasibleOn_iff, P.maxViolationOn_le_iff hS hbdd]

/-- Envelope reformulation of full feasibility: when `P.indexSet` is nonempty and `P.constraint x`
is bounded above on `P.indexSet`, `x` is feasible if and only if `x ∈ P.baseSet` and
`P.maxViolation x ≤ 0`. -/
theorem isFeasible_iff_maxViolation_nonpos {P : SemiInfiniteProgram X I} {x : X}
    (hU : P.indexSet.Nonempty) (hbdd : BddAbove ((P.constraint x) '' P.indexSet)) :
    P.IsFeasible x ↔ x ∈ P.baseSet ∧ P.maxViolation x ≤ 0 :=
  P.isFeasibleOn_iff_maxViolationOn_nonpos hU hbdd

/-- At any worst-case index `u` of `P` on `S` at `x`, the supremum violation `P.maxViolationOn S x`
equals `P.constraint x u`. -/
theorem maxViolationOn_eq_of_isWorstCaseIndexOn {P : SemiInfiniteProgram X I} {S : Set I}
    {x : X} {u : I} (hw : P.IsWorstCaseIndexOn S x u) :
    P.maxViolationOn S x = P.constraint x u := by
  rcases hw with ⟨hu, hmax⟩
  rw [maxViolationOn_def]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨P.constraint x u, mem_image_of_mem _ hu⟩
    (forall_mem_image.2 (isMaxOn_iff.1 hmax))
    fun c hc ↦ ⟨P.constraint x u, mem_image_of_mem _ hu, hc⟩

/-- At any worst-case index `u` of `P` at `x`, `P.maxViolation x` equals `P.constraint x u`. -/
theorem maxViolation_eq_of_isWorstCaseIndex {P : SemiInfiniteProgram X I} {x : X} {u : I}
    (hw : P.IsWorstCaseIndex x u) :
    P.maxViolation x = P.constraint x u :=
  P.maxViolationOn_eq_of_isWorstCaseIndexOn hw

/-- Given a worst-case index `u` on `S` at `x`, `S`-feasibility of `x` reduces to `x ∈ P.baseSet`
and the single inequality `P.constraint x u ≤ 0`. -/
theorem isFeasibleOn_iff_of_isWorstCaseIndexOn {P : SemiInfiniteProgram X I} {S : Set I}
    {x : X} {u : I} (hw : P.IsWorstCaseIndexOn S x u) :
    P.IsFeasibleOn S x ↔ x ∈ P.baseSet ∧ P.constraint x u ≤ 0 := by
  rw [isFeasibleOn_iff, mem_feasibleOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h u hw.1, fun h v hv ↦ ?_⟩
  exact (isMaxOn_iff.1 hw.2 v hv).trans h

/-- Given a worst-case index `u` at `x`, full feasibility of `x` reduces to `x ∈ P.baseSet` and the
single inequality `P.constraint x u ≤ 0`. -/
theorem isFeasible_iff_of_isWorstCaseIndex {P : SemiInfiniteProgram X I} {x : X} {u : I}
    (hw : P.IsWorstCaseIndex x u) :
    P.IsFeasible x ↔ x ∈ P.baseSet ∧ P.constraint x u ≤ 0 :=
  P.isFeasibleOn_iff_of_isWorstCaseIndexOn hw

end SupremumViolation

section TopologicalAttainment

/-- Continuity of `u ↦ P.constraint x u` on a compact index set `S` implies boundedness above of
the image `(P.constraint x) '' S`. -/
theorem bddAbove_constraint_of_isCompact {X I : Type*} [TopologicalSpace I]
    {P : SemiInfiniteProgram X I} {S : Set I} (hS_comp : IsCompact S) {x : X}
    (hcont : ContinuousOn (P.constraint x) S) :
    BddAbove ((P.constraint x) '' S) :=
  (hS_comp.image_of_continuousOn hcont).bddAbove

/-- Weierstrass worst-case index attainment on a nonempty compact index set `S`: if
`u ↦ P.constraint x u` is continuous on `S`, there exists `u` satisfying
`P.IsWorstCaseIndexOn S x u`. -/
theorem exists_isWorstCaseIndexOn {X I : Type*} [TopologicalSpace I]
    {P : SemiInfiniteProgram X I} {S : Set I} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {x : X} (hcont : ContinuousOn (P.constraint x) S) :
    ∃ u, P.IsWorstCaseIndexOn S x u :=
  hS_comp.exists_isMaxOn hS_ne hcont

/-- Weierstrass worst-case index attainment on a nonempty compact `P.indexSet`. -/
theorem exists_isWorstCaseIndex {X I : Type*} [TopologicalSpace I]
    {P : SemiInfiniteProgram X I} (hU_ne : P.indexSet.Nonempty) (hU_comp : IsCompact P.indexSet)
    {x : X} (hcont : ContinuousOn (P.constraint x) P.indexSet) :
    ∃ u, P.IsWorstCaseIndex x u :=
  P.exists_isWorstCaseIndexOn hU_ne hU_comp hcont

/-- Closedness of the `S`-relaxed feasible set when `P.baseSet` is closed and every constraint
`x ↦ P.constraint x u` (`u ∈ S`) is continuous on `P.baseSet`. -/
theorem isClosed_feasibleOn {X I : Type*} [TopologicalSpace X] {P : SemiInfiniteProgram X I}
    {S : Set I} (hC : IsClosed P.baseSet)
    (hg : ∀ u ∈ S, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet) :
    IsClosed (P.feasibleOn S) := by
  have heq : P.feasibleOn S =
      P.baseSet ∩ ⋂ u ∈ S, P.baseSet ∩ (fun x ↦ P.constraint x u) ⁻¹' Iic 0 := by
    ext x
    simp only [mem_feasibleOn_iff, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
    exact ⟨fun hx ↦ ⟨hx.1, fun u hu ↦ ⟨hx.1, hx.2 u hu⟩⟩,
      fun hx ↦ ⟨hx.1, fun u hu ↦ (hx.2 u hu).2⟩⟩
  rw [heq]
  exact hC.inter (isClosed_biInter fun u hu ↦ (hg u hu).preimage_isClosed_of_isClosed hC
    isClosed_Iic)

/-- Closedness of `P.feasibleSet` when `P.baseSet` is closed and every constraint
`x ↦ P.constraint x u` (`u ∈ P.indexSet`) is continuous on `P.baseSet`. -/
theorem isClosed_feasibleSet {X I : Type*} [TopologicalSpace X] {P : SemiInfiniteProgram X I}
    (hC : IsClosed P.baseSet)
    (hg : ∀ u ∈ P.indexSet, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet) :
    IsClosed P.feasibleSet :=
  P.isClosed_feasibleOn hC hg

/-- Compactness of the `S`-relaxed feasible set when `P.baseSet` is compact and every constraint
`x ↦ P.constraint x u` (`u ∈ S`) is continuous on `P.baseSet` (without requiring `T2Space X`). -/
theorem isCompact_feasibleOn {X I : Type*} [TopologicalSpace X] {P : SemiInfiniteProgram X I}
    {S : Set I} (hC : IsCompact P.baseSet)
    (hg : ∀ u ∈ S, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet) :
    IsCompact (P.feasibleOn S) := by
  have hcomp_univ : CompactSpace P.baseSet := isCompact_iff_compactSpace.1 hC
  let K : Set P.baseSet := ⋂ u ∈ S, (P.baseSet.domRestrict fun x ↦ P.constraint x u) ⁻¹' Iic 0
  have hK_closed : IsClosed K :=
    isClosed_biInter fun u hu ↦
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.1 (hg u hu))
  have hK_comp : IsCompact K := hK_closed.isCompact
  have himg : Subtype.val '' K = P.feasibleOn S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyK, rfl⟩
      exact ⟨hy, fun u hu ↦ mem_iInter₂.1 hyK u hu⟩
    · rintro ⟨hxC, hxS⟩
      exact ⟨⟨x, hxC⟩, mem_iInter₂.2 fun u hu ↦ hxS u hu, rfl⟩
  rw [← himg]
  exact hK_comp.image continuous_subtypeVal

/-- Compactness of `P.feasibleSet` when `P.baseSet` is compact and every constraint
`x ↦ P.constraint x u` (`u ∈ P.indexSet`) is continuous on `P.baseSet`. -/
theorem isCompact_feasibleSet {X I : Type*} [TopologicalSpace X] {P : SemiInfiniteProgram X I}
    (hC : IsCompact P.baseSet)
    (hg : ∀ u ∈ P.indexSet, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet) :
    IsCompact P.feasibleSet :=
  P.isCompact_feasibleOn hC hg

/-- Primal Weierstrass existence for the `S`-relaxed SIP: if `P.baseSet` is compact, `P.obj` and
each `x ↦ P.constraint x u` (`u ∈ S`) are continuous on `P.baseSet`, and `P.feasibleOn S` is
nonempty, then `P` admits an `S`-optimal solution. -/
theorem exists_isOptimalOn_of_isCompact {X I : Type*} [TopologicalSpace X]
    {P : SemiInfiniteProgram X I} {S : Set I} (hC : IsCompact P.baseSet)
    (hf : ContinuousOn P.obj P.baseSet)
    (hg : ∀ u ∈ S, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet)
    (hne : (P.feasibleOn S).Nonempty) :
    ∃ x, P.IsOptimalOn S x :=
  (P.isCompact_feasibleOn hC hg).exists_isMinOn hne (hf.mono (P.feasibleOn_subset_baseSet S))

/-- Primal Weierstrass existence for the full SIP: if `P.baseSet` is compact, `P.obj` and each
`x ↦ P.constraint x u` (`u ∈ P.indexSet`) are continuous on `P.baseSet`, and `P.feasibleSet` is
nonempty, then `P` admits a global optimal solution. -/
theorem exists_isOptimal_of_isCompact {X I : Type*} [TopologicalSpace X]
    {P : SemiInfiniteProgram X I} (hC : IsCompact P.baseSet) (hf : ContinuousOn P.obj P.baseSet)
    (hg : ∀ u ∈ P.indexSet, ContinuousOn (fun x ↦ P.constraint x u) P.baseSet)
    (hne : P.feasibleSet.Nonempty) :
    ∃ x, P.IsOptimal x :=
  P.exists_isOptimalOn_of_isCompact hC hf hg hne

/-- Joint Weierstrass uniform lower and upper bounds for `P.constraint` on a nonempty compact
product `P.baseSet ×ˢ S`. -/
theorem exists_bounds_on_isCompact_prod {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    {P : SemiInfiniteProgram X I} {S : Set I} (hC_ne : P.baseSet.Nonempty)
    (hC : IsCompact P.baseSet) (hS_ne : S.Nonempty) (hS : IsCompact S)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ S)) :
    ∃ m M : ℝ, ∀ x ∈ P.baseSet, ∀ u ∈ S, m ≤ P.constraint x u ∧ P.constraint x u ≤ M := by
  have hCS_ne : (P.baseSet ×ˢ S).Nonempty := hC_ne.prod hS_ne
  have hCS_comp : IsCompact (P.baseSet ×ˢ S) := hC.prod hS
  obtain ⟨p_min, _, hp_min⟩ := hCS_comp.exists_isMinOn hCS_ne hg
  obtain ⟨p_max, _, hp_max⟩ := hCS_comp.exists_isMaxOn hCS_ne hg
  exact ⟨Function.uncurry P.constraint p_min, Function.uncurry P.constraint p_max,
    fun x hx u hu ↦ ⟨isMinOn_iff.1 hp_min (x, u) ⟨hx, hu⟩,
      isMaxOn_iff.1 hp_max (x, u) ⟨hx, hu⟩⟩⟩

end TopologicalAttainment

section EnvelopeContinuity

/-- Heine–Cantor equicontinuity of a parametric constraint family: if `P.baseSet` and `S` are
compact in pseudometric spaces and `(x, u) ↦ P.constraint x u` is jointly continuous on
`P.baseSet ×ˢ S`, then `fun u x ↦ P.constraint x u` satisfies
`VariationalAnalysis.IsEquicontinuousFamilyOn` across `S` on `P.baseSet`. -/
theorem isEquicontinuousFamilyOn_of_isCompact_prod {X I : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace I] {P : SemiInfiniteProgram X I} {S : Set I}
    (hC : IsCompact P.baseSet) (hS : IsCompact S)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ S)) :
    VariationalAnalysis.IsEquicontinuousFamilyOn (fun u x ↦ P.constraint x u) S P.baseSet := by
  have hunif : UniformContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ S) :=
    (hC.prod hS).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [VariationalAnalysis.isEquicontinuousFamilyOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hball⟩ := hunif ε hε
  refine ⟨δ, hδ, fun x' hx' hdist u hu ↦ ?_⟩
  have hprod_dist : dist (x, u) (x', u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hdist
  have hlt := hball (x, u) ⟨hx, hu⟩ (x', u) ⟨hx', hu⟩ hprod_dist
  rw [Real.dist_eq, abs_sub_comm] at hlt
  exact hlt.le

/-- Continuity of the supremum violation envelope `P.maxViolationOn S` on `P.baseSet` when `S` is
nonempty, `P.constraint x` is pointwise bounded above on `S` for `x ∈ P.baseSet`, and the family
`fun u x ↦ P.constraint x u` is equicontinuous on `P.baseSet` across `S`. -/
theorem continuousOn_maxViolationOn_of_equicontinuous {X I : Type*} [PseudoMetricSpace X]
    {P : SemiInfiniteProgram X I} {S : Set I} (hS_ne : S.Nonempty)
    (hbdd : ∀ x ∈ P.baseSet, BddAbove ((P.constraint x) '' S))
    (hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun u x ↦ P.constraint x u) S P.baseSet) :
    ContinuousOn (P.maxViolationOn S) P.baseSet := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    (VariationalAnalysis.isEquicontinuousFamilyOn_iff.1 hequi) x hx (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hle₁ : P.maxViolationOn S x' - P.maxViolationOn S x ≤ ε / 2 := by
    rw [sub_le_iff_le_add, P.maxViolationOn_le_iff hS_ne (hbdd x' hx')]
    intro u hu
    have hu_diff := (abs_sub_le_iff.1 (hball x' hx' hdist u hu)).1
    have hu_sup := P.le_maxViolationOn (hbdd x hx) hu
    linarith
  have hle₂ : P.maxViolationOn S x - P.maxViolationOn S x' ≤ ε / 2 := by
    rw [sub_le_iff_le_add, P.maxViolationOn_le_iff hS_ne (hbdd x hx)]
    intro u hu
    have hu_diff := (abs_sub_le_iff.1 (hball x' hx' hdist u hu)).2
    have hu_sup := P.le_maxViolationOn (hbdd x' hx') hu
    linarith
  exact (abs_sub_le_iff.2 ⟨hle₁, hle₂⟩).trans_lt (half_lt_self hε)

/-- Berge-type continuity of `P.maxViolationOn S` on `P.baseSet` when `P.baseSet` and `S` are
compact (`S` nonempty) and `P.constraint` is jointly continuous on `P.baseSet ×ˢ S`. -/
theorem continuousOn_maxViolationOn_of_isCompact {X I : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace I] {P : SemiInfiniteProgram X I} {S : Set I}
    (hC : IsCompact P.baseSet) (hS_ne : S.Nonempty) (hS : IsCompact S)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ S)) :
    ContinuousOn (P.maxViolationOn S) P.baseSet := by
  refine P.continuousOn_maxViolationOn_of_equicontinuous hS_ne (fun x hx ↦ ?_)
    (P.isEquicontinuousFamilyOn_of_isCompact_prod hC hS hg)
  have hslice : ContinuousOn (P.constraint x) S :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ ⟨hx, hu⟩
  exact P.bddAbove_constraint_of_isCompact hS hslice

/-- Berge-type continuity of `P.maxViolation` on `P.baseSet` when `P.baseSet` and `P.indexSet` are
compact (`P.indexSet` nonempty) and `P.constraint` is jointly continuous on
`P.baseSet ×ˢ P.indexSet`. -/
theorem continuousOn_maxViolation_of_isCompact {X I : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace I] {P : SemiInfiniteProgram X I}
    (hC : IsCompact P.baseSet) (hU_ne : P.indexSet.Nonempty) (hU : IsCompact P.indexSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet)) :
    ContinuousOn P.maxViolation P.baseSet :=
  P.continuousOn_maxViolationOn_of_isCompact hC hU_ne hU hg

end EnvelopeContinuity

/-! ### 3. Epigraph Reformulation of Robust Minimax Problems -/

section MinimaxEpigraph

variable {X I : Type*}

/-- Epigraph semi-infinite program on `X × ℝ` associated with the robust minimax problem
`min_{x ∈ C₀} sup_{u ∈ U} J x u` subject to `∀ u ∈ U, g₀ x u ≤ 0`, minimizing `(x, γ) ↦ γ` over
`C₀ ×ˢ Set.univ` subject to `max (J x u - γ) (g₀ x u) ≤ 0`. -/
def ofMinimax (C₀ : Set X) (U : Set I) (J : X → I → ℝ) (g₀ : X → I → ℝ) :
    SemiInfiniteProgram (X × ℝ) I where
  baseSet := C₀ ×ˢ Set.univ
  indexSet := U
  obj := Prod.snd
  constraint p u := max (J p.1 u - p.2) (g₀ p.1 u)

/-- Definitional unfolding of `SemiInfiniteProgram.ofMinimax`. -/
theorem ofMinimax_def (C₀ : Set X) (U : Set I) (J g₀ : X → I → ℝ) :
    ofMinimax C₀ U J g₀ =
      { baseSet := C₀ ×ˢ Set.univ
        indexSet := U
        obj := Prod.snd
        constraint := fun p u ↦ max (J p.1 u - p.2) (g₀ p.1 u) } := by
  rfl

/-- Base set projection for `SemiInfiniteProgram.ofMinimax`. -/
@[simp, grind =]
theorem ofMinimax_baseSet (C₀ : Set X) (U : Set I) (J g₀ : X → I → ℝ) :
    (ofMinimax C₀ U J g₀).baseSet = C₀ ×ˢ Set.univ := by
  rfl

/-- Index set projection for `SemiInfiniteProgram.ofMinimax`. -/
@[simp, grind =]
theorem ofMinimax_indexSet (C₀ : Set X) (U : Set I) (J g₀ : X → I → ℝ) :
    (ofMinimax C₀ U J g₀).indexSet = U := by
  rfl

/-- Objective projection for `SemiInfiniteProgram.ofMinimax`. -/
@[simp, grind =]
theorem ofMinimax_obj (C₀ : Set X) (U : Set I) (J g₀ : X → I → ℝ) :
    (ofMinimax C₀ U J g₀).obj = Prod.snd := by
  rfl

/-- Constraint projection for `SemiInfiniteProgram.ofMinimax`. -/
@[simp, grind =]
theorem ofMinimax_constraint (C₀ : Set X) (U : Set I) (J g₀ : X → I → ℝ) (p : X × ℝ) (u : I) :
    (ofMinimax C₀ U J g₀).constraint p u = max (J p.1 u - p.2) (g₀ p.1 u) := by
  rfl

/-- Pointwise characterization of `S`-relaxed feasibility in `SemiInfiniteProgram.ofMinimax`:
`(x, γ)` is `S`-feasible if and only if `x ∈ C₀`, `J x u ≤ γ` for all `u ∈ S`, and `g₀ x u ≤ 0`
for all `u ∈ S`. -/
theorem isFeasibleOn_ofMinimax_iff {C₀ : Set X} {U S : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} :
    (ofMinimax C₀ U J g₀).IsFeasibleOn S (x, γ) ↔
      x ∈ C₀ ∧ (∀ u ∈ S, J x u ≤ γ) ∧ (∀ u ∈ S, g₀ x u ≤ 0) := by
  simp only [isFeasibleOn_iff, mem_feasibleOn_iff, ofMinimax_baseSet, mem_prod, mem_univ,
    and_true, ofMinimax_constraint, max_le_iff, sub_nonpos, forall_and]

/-- Pointwise characterization of full feasibility in `SemiInfiniteProgram.ofMinimax`. -/
theorem isFeasible_ofMinimax_iff {C₀ : Set X} {U : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} :
    (ofMinimax C₀ U J g₀).IsFeasible (x, γ) ↔
      x ∈ C₀ ∧ (∀ u ∈ U, J x u ≤ γ) ∧ (∀ u ∈ U, g₀ x u ≤ 0) :=
  isFeasibleOn_ofMinimax_iff

/-- Epigraph `sSup` characterization of `S`-relaxed feasibility in `SemiInfiniteProgram.ofMinimax`
when `S` is nonempty and `(J x) '' S` is bounded above. -/
theorem isFeasibleOn_ofMinimax_iff_sSup_le {C₀ : Set X} {U S : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} (hS : S.Nonempty) (hbdd : BddAbove ((J x) '' S)) :
    (ofMinimax C₀ U J g₀).IsFeasibleOn S (x, γ) ↔
      x ∈ C₀ ∧ sSup ((J x) '' S) ≤ γ ∧ ∀ u ∈ S, g₀ x u ≤ 0 := by
  rw [isFeasibleOn_ofMinimax_iff, csSup_le_iff hbdd (hS.image (J x)), forall_mem_image]

/-- Epigraph `sSup` characterization of full feasibility in `SemiInfiniteProgram.ofMinimax` when
`U` is nonempty and `(J x) '' U` is bounded above. -/
theorem isFeasible_ofMinimax_iff_sSup_le {C₀ : Set X} {U : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} (hU : U.Nonempty) (hbdd : BddAbove ((J x) '' U)) :
    (ofMinimax C₀ U J g₀).IsFeasible (x, γ) ↔
      x ∈ C₀ ∧ sSup ((J x) '' U) ≤ γ ∧ ∀ u ∈ U, g₀ x u ≤ 0 :=
  isFeasibleOn_ofMinimax_iff_sSup_le hU hbdd

/-- Epigraph reformulation equivalence for `S`-relaxed minimax optimization: when `S` is nonempty
and `J y` is bounded above on `S` at every `S`-feasible `y ∈ C₀`, `(x, γ)` is `S`-optimal for
`ofMinimax C₀ U J g₀` if and only if `x` is `S`-feasible, `γ = sSup ((J x) '' S)`, and `x`
minimizes `y ↦ sSup ((J y) '' S)` over `{y ∈ C₀ | ∀ u ∈ S, g₀ y u ≤ 0}`. -/
theorem isOptimalOn_ofMinimax_iff {C₀ : Set X} {U S : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} (hS : S.Nonempty)
    (hbdd : ∀ y ∈ C₀, (∀ u ∈ S, g₀ y u ≤ 0) → BddAbove ((J y) '' S)) :
    (ofMinimax C₀ U J g₀).IsOptimalOn S (x, γ) ↔
      x ∈ C₀ ∧ (∀ u ∈ S, g₀ x u ≤ 0) ∧ γ = sSup ((J x) '' S) ∧
        IsMinOn (fun y ↦ sSup ((J y) '' S)) {y ∈ C₀ | ∀ u ∈ S, g₀ y u ≤ 0} x := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hfeas' : (ofMinimax C₀ U J g₀).IsFeasibleOn S (x, γ) := hfeas
    obtain ⟨hxC, _, hg₀⟩ := isFeasibleOn_ofMinimax_iff.1 hfeas'
    have hbdd_x := hbdd x hxC hg₀
    have hsSup_le : sSup ((J x) '' S) ≤ γ :=
      ((isFeasibleOn_ofMinimax_iff_sSup_le hS hbdd_x).1 hfeas').2.1
    have hfeas_tight : (x, sSup ((J x) '' S)) ∈ (ofMinimax C₀ U J g₀).feasibleOn S :=
      (isFeasibleOn_ofMinimax_iff_sSup_le hS hbdd_x).2 ⟨hxC, le_rfl, hg₀⟩
    have hle_sSup : γ ≤ sSup ((J x) '' S) := isMinOn_iff.1 hmin _ hfeas_tight
    have hγ_eq : γ = sSup ((J x) '' S) := le_antisymm hle_sSup hsSup_le
    refine ⟨hxC, hg₀, hγ_eq, isMinOn_iff.2 fun y ⟨hyC, hyg⟩ ↦ ?_⟩
    have hy_feas : (y, sSup ((J y) '' S)) ∈ (ofMinimax C₀ U J g₀).feasibleOn S :=
      (isFeasibleOn_ofMinimax_iff_sSup_le hS (hbdd y hyC hyg)).2 ⟨hyC, le_rfl, hyg⟩
    have hle_y : γ ≤ sSup ((J y) '' S) := isMinOn_iff.1 hmin _ hy_feas
    exact hγ_eq ▸ hle_y
  · rintro ⟨hxC, hg₀, rfl, hmin_x⟩
    have hfeas_x : (x, sSup ((J x) '' S)) ∈ (ofMinimax C₀ U J g₀).feasibleOn S :=
      (isFeasibleOn_ofMinimax_iff_sSup_le hS (hbdd x hxC hg₀)).2 ⟨hxC, le_rfl, hg₀⟩
    refine ⟨hfeas_x, isMinOn_iff.2 fun ⟨y, η⟩ hfeas_y ↦ ?_⟩
    have hfeas_y' : (ofMinimax C₀ U J g₀).IsFeasibleOn S (y, η) := hfeas_y
    obtain ⟨hyC, _, hyg⟩ := isFeasibleOn_ofMinimax_iff.1 hfeas_y'
    have hsSup_y : sSup ((J y) '' S) ≤ η :=
      ((isFeasibleOn_ofMinimax_iff_sSup_le hS (hbdd y hyC hyg)).1 hfeas_y').2.1
    exact (isMinOn_iff.1 hmin_x y ⟨hyC, hyg⟩).trans hsSup_y

/-- Epigraph reformulation equivalence for the full robust minimax problem (`S = U`). -/
theorem isOptimal_ofMinimax_iff {C₀ : Set X} {U : Set I} {J g₀ : X → I → ℝ}
    {x : X} {γ : ℝ} (hU : U.Nonempty)
    (hbdd : ∀ y ∈ C₀, (∀ u ∈ U, g₀ y u ≤ 0) → BddAbove ((J y) '' U)) :
    (ofMinimax C₀ U J g₀).IsOptimal (x, γ) ↔
      x ∈ C₀ ∧ (∀ u ∈ U, g₀ x u ≤ 0) ∧ γ = sSup ((J x) '' U) ∧
        IsMinOn (fun y ↦ sSup ((J y) '' U)) {y ∈ C₀ | ∀ u ∈ U, g₀ y u ≤ 0} x :=
  isOptimalOn_ofMinimax_iff hU hbdd

end MinimaxEpigraph

end SemiInfiniteProgram

/-! ### 4. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Concrete quadratic semi-infinite program on `ℝ`: minimize `x ↦ x ^ 2` over `[-2, 2]` subject to
`u - x ≤ 0` for all `u ∈ [-1, 1]`. -/
def sipRealPosWitness : SemiInfiniteProgram ℝ ℝ where
  baseSet := Set.Icc (-2 : ℝ) 2
  indexSet := Set.Icc (-1 : ℝ) 1
  obj x := x ^ 2
  constraint x u := u - x

/-- The feasible set of `sipRealPosWitness` is `[1, 2]`. -/
theorem sipRealPosWitness_feasibleSet :
    sipRealPosWitness.feasibleSet = Set.Icc (1 : ℝ) 2 := by
  ext x
  simp only [SemiInfiniteProgram.mem_feasibleSet_iff, sipRealPosWitness, mem_Icc, sub_nonpos]
  constructor
  · rintro ⟨⟨_, hx₂⟩, hall⟩
    exact ⟨hall 1 ⟨by norm_num, le_rfl⟩, hx₂⟩
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨⟨by linarith, hx₂⟩, fun u hu ↦ hu.2.trans hx₁⟩

/-- At every `x : ℝ`, `u = 1` is a worst-case index of `sipRealPosWitness` and
`sipRealPosWitness.maxViolation x = 1 - x`. -/
theorem sipRealPosWitness_maxViolation (x : ℝ) :
    sipRealPosWitness.maxViolation x = 1 - x := by
  have hw : sipRealPosWitness.IsWorstCaseIndex x 1 :=
    ⟨⟨by norm_num, le_rfl⟩, isMaxOn_iff.2 fun u hu ↦ sub_le_sub_right hu.2 x⟩
  exact sipRealPosWitness.maxViolation_eq_of_isWorstCaseIndex hw

/-- The unique global optimal solution of `sipRealPosWitness` is `x = 1`. -/
theorem sipRealPosWitness_isOptimal_iff (x : ℝ) :
    sipRealPosWitness.IsOptimal x ↔ x = 1 := by
  rw [SemiInfiniteProgram.isOptimal_iff, sipRealPosWitness_feasibleSet]
  constructor
  · rintro ⟨⟨hx₁, _⟩, hmin⟩
    have hle : x ^ 2 ≤ 1 ^ 2 := isMinOn_iff.1 hmin 1 ⟨le_rfl, by norm_num⟩
    nlinarith
  · rintro rfl
    refine ⟨⟨le_rfl, by norm_num⟩, isMinOn_iff.2 fun y ⟨hy₁, _⟩ ↦ ?_⟩
    dsimp [sipRealPosWitness]
    nlinarith

/-- Epigraph reformulation witness on `ℝ × ℝ`: for `C₀ = [-2, 2]`, `U = [-1, 1]`, `J x _ = x ^ 2`,
and `g₀ x u = u - x`, the unique optimal pair of `SemiInfiniteProgram.ofMinimax` is `(1, 1)`. -/
theorem sipRealPosWitness_ofMinimax_isOptimal_iff (p : ℝ × ℝ) :
    (SemiInfiniteProgram.ofMinimax (Set.Icc (-2 : ℝ) 2) (Set.Icc (-1 : ℝ) 1)
      (fun x _ : ℝ ↦ x ^ 2) (fun x u : ℝ ↦ u - x)).IsOptimal p ↔ p = (1, 1) := by
  rcases p with ⟨x, γ⟩
  have hU : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hSup : ∀ y : ℝ, sSup ((fun _ : ℝ ↦ y ^ 2) '' Set.Icc (-1 : ℝ) 1) = y ^ 2 := fun y ↦ by
    rw [hU.image_const, csSup_singleton]
  have hbdd : ∀ y ∈ Set.Icc (-2 : ℝ) 2, (∀ u ∈ Set.Icc (-1 : ℝ) 1, u - y ≤ 0) →
      BddAbove ((fun _ : ℝ ↦ y ^ 2) '' Set.Icc (-1 : ℝ) 1) := fun y _ _ ↦ by
    rw [hU.image_const]
    exact bddAbove_singleton
  rw [SemiInfiniteProgram.isOptimal_ofMinimax_iff hU hbdd]
  have hfeas_eq : {y ∈ Set.Icc (-2 : ℝ) 2 | ∀ u ∈ Set.Icc (-1 : ℝ) 1, u - y ≤ 0} =
      sipRealPosWitness.feasibleSet := by rfl
  simp only [hSup, hfeas_eq, sipRealPosWitness_feasibleSet, Prod.mk.injEq]
  constructor
  · rintro ⟨hxC, hg₀, rfl, hmin⟩
    have hx_mem : x ∈ Set.Icc (1 : ℝ) 2 := by
      rw [← sipRealPosWitness_feasibleSet]
      exact ⟨hxC, hg₀⟩
    have hle : x ^ 2 ≤ 1 ^ 2 := isMinOn_iff.1 hmin 1 ⟨le_rfl, by norm_num⟩
    have hx_eq : x = 1 := by nlinarith [hx_mem.1]
    exact ⟨hx_eq, by rw [hx_eq, one_pow]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨by norm_num, by norm_num⟩, fun u hu ↦ by linarith [hu.2], by norm_num, ?_⟩
    exact isMinOn_iff.2 fun y ⟨hy₁, _⟩ ↦ by nlinarith

/-- Sharpness witness for `BddAbove` in `isFeasibleOn_iff_maxViolationOn_nonpos`: unbounded linear
constraint `g x u = u` over `S = Set.Ici 0` on `baseSet = Set.univ`. -/
def sipRealUnbddWitness : SemiInfiniteProgram ℝ ℝ where
  baseSet := Set.univ
  indexSet := Set.Ici (0 : ℝ)
  obj x := x
  constraint _ u := u

/-- Without `BddAbove`, Lean's totalized `Real.sSup` evaluates
`sipRealUnbddWitness.maxViolationOn (Set.Ici 0) 0` to `0 ≤ 0` even though `0` violates `g 0 1 ≤ 0`,
confirming sharpness of `BddAbove` in `isFeasibleOn_iff_maxViolationOn_nonpos`. -/
theorem sipRealUnbddWitness_maxViolationOn_nonpos_not_feasible :
    (Set.Ici (0 : ℝ)).Nonempty ∧ (0 : ℝ) ∈ sipRealUnbddWitness.baseSet ∧
      sipRealUnbddWitness.maxViolationOn (Set.Ici (0 : ℝ)) 0 ≤ 0 ∧
      ¬ sipRealUnbddWitness.IsFeasibleOn (Set.Ici (0 : ℝ)) 0 := by
  refine ⟨⟨0, le_rfl⟩, mem_univ 0, ?_, ?_⟩
  · rw [SemiInfiniteProgram.maxViolationOn_def]
    have himg : (sipRealUnbddWitness.constraint 0) '' Set.Ici (0 : ℝ) = Set.Ici (0 : ℝ) :=
      image_id _
    rw [himg, Real.sSup_of_not_bddAbove (not_bddAbove_Ici (0 : ℝ))]
  · rw [SemiInfiniteProgram.isFeasibleOn_iff, SemiInfiniteProgram.mem_feasibleOn_iff]
    rintro ⟨_, hall⟩
    have h1 : (1 : ℝ) ≤ 0 := hall 1 zero_le_one
    norm_num at h1

end Witnesses

end PaperLib.Optimization
