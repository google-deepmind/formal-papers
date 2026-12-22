/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.Simplicial

import Mathlib.Tactic.FinCases

/-!
# Strict Pareto Efficiency, Maximizing Nondominance, and Ordering Cones

This module develops strict Pareto efficiency, maximizing nondominance, standard ordering cones,
and restricted function dominance in `Multiobjective`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Multiobjective.IsStrictlyEfficient`, `Multiobjective.strictParetoSet`: strict Pareto efficiency
  and the strict Pareto set over `[LE α]`.
* `Multiobjective.IsMaxNondominated`, `Multiobjective.maxNondominatedSet`: maximizing nondominance
  over `[Preorder α]` via `OrderDual` and its real-valued negation set.
* `Multiobjective.nonnegCone`, `Multiobjective.semiPosCone`, `Multiobjective.posCone`: the
  nonnegative orthant, semipositive, and strictly positive ordering cones in `ι → ℝ`.
* `Multiobjective.FnWeaklyDominatesOn`, `Multiobjective.FnDominatesOn`: pointwise weak and strict
  dominance of vector-valued functions restricted to a domain subset `A : Set α`.

## Main results

* `Multiobjective.IsStrictlyEfficient.isEfficient`,
  `Multiobjective.IsStrictlyEfficient.isWeaklyEfficient`: the strict-to-Pareto-to-weak efficiency
  hierarchy.
* `Multiobjective.isStrictlyEfficient_iff_isEfficient_and_eq`,
  `Multiobjective.isStrictlyEfficient_of_injOn_iff`,
  `Multiobjective.isStrictlyEfficient_of_injective_iff`,
  `Multiobjective.strictParetoSet_id_eq_paretoSet`: partial-order fiber-uniqueness decomposition
  and collapse to `IsEfficient` under injectivity.
* `Multiobjective.isStrictlyEfficient_of_strictMinOn_weightedObj`: sufficiency of strict
  nonnegative weighted-sum minimization for strict Pareto efficiency.
* `Multiobjective.exists_isEfficient_not_isStrictlyEfficient`: planar separation between Pareto
  efficiency and strict Pareto efficiency when the objective is not injective.
* `Multiobjective.isMaxNondominated_iff_isEfficient_neg`,
  `Multiobjective.mem_maxNondominatedSet_id_iff`: characterization of maximizing nondominance via
  negation over ordered commutative groups and on `ℝ`.
* `Multiobjective.stdSimplexSet_subset_semiPosCone`,
  `Multiobjective.le_iff_mem_sub_nonnegCone`, `Multiobjective.le_iff_mem_add_nonnegCone`,
  `Multiobjective.lt_iff_mem_sub_semiPosCone`, `Multiobjective.lt_iff_mem_add_semiPosCone`,
  `Multiobjective.stronglyDominates_iff_mem_sub_posCone`,
  `Multiobjective.stronglyDominates_iff_mem_add_posCone`: ordering-cone inclusions and Minkowski
  cone-difference characterizations of `≤`, `<`, and `StronglyDominates`.
* `Multiobjective.fnWeaklyDominatesOn_iff_domRestrict_le`,
  `Multiobjective.fnDominatesOn_iff_domRestrict_lt`: characterizations of restricted function
  dominance via the `Pi` order on `↥A → ι → β`.

## References

* A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal. Appl.
  (1968), `doi:10.1016/0022-247x(68)90201-1`.
* P. L. Yu, *Cone convexity, cone extreme points, and nondominated solutions in decision problems
  with multiobjectives*, J. Optim. Theory Appl. (1974), `doi:10.1007/bf00932614`.
* H. P. Benson, *An improved definition of proper efficiency for vector maximization with respect to
  cones*, J. Math. Anal. Appl. (1979), `doi:10.1016/0022-247x(79)90226-9`.
* D. T. Luc, *Theory of Vector Optimization*, Springer, 1989,
  `doi:10.1007/978-3-642-50280-4`.
* J. Jahn, *Vector Optimization*, Springer, 2004, `doi:10.1007/978-3-540-24828-6`.
* Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, et
  al., *Multicriteria Adjustable Robustness*, arXiv:2406.07959 (2024) (source licensed under CC
  BY 4.0).

## Tags

multiobjective optimization, strict Pareto efficiency, maximizing nondominance, ordering cones
-/

public section

namespace Multiobjective

open scoped Pointwise

/-! ### Strict Pareto efficiency and strict Pareto sets -/

section StrictEfficiency

section LE

variable {U ι α : Type*} [LE α]

/-- `uStar` is strictly Pareto efficient on `S` for `J` if `uStar ∈ S` and no distinct decision
`u ∈ S` satisfies `J u ≤ J uStar` coordinatewise. -/
@[expose] def IsStrictlyEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar

/-- Definitional equality for `Multiobjective.IsStrictlyEfficient`. -/
theorem isStrictlyEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsStrictlyEfficient S J uStar = (uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar) := rfl

/-- Logical characterization of `Multiobjective.IsStrictlyEfficient`. -/
@[simp, grind =]
theorem isStrictlyEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsStrictlyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, u ≠ uStar → ¬ J u ≤ J uStar := Iff.rfl

/-- Feasibility projection for `IsStrictlyEfficient`. -/
theorem IsStrictlyEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStrictlyEfficient S J uStar) : uStar ∈ S := h.1

/-- Non-weak-dominance projection for `IsStrictlyEfficient` at any distinct feasible point. -/
theorem IsStrictlyEfficient.not_le {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsStrictlyEfficient S J uStar) (hu : u ∈ S) (hne : u ≠ uStar) : ¬ J u ≤ J uStar :=
  h.2 u hu hne

/-- Contrapositive characterization of `IsStrictlyEfficient`: `uStar ∈ S` and every `u ∈ S` with
`J u ≤ J uStar` equals `uStar`. -/
theorem isStrictlyEfficient_iff_eq_of_le {S : Set U} {J : U → ι → α} {uStar : U} :
    IsStrictlyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, J u ≤ J uStar → u = uStar := by
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [ne_eq, not_imp_not]

/-- Restriction of `IsStrictlyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsStrictlyEfficient.of_subset {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsStrictlyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsStrictlyEfficient S J uStar :=
  ⟨huStar, fun _ hu hne ↦ hT.not_le (hST hu) hne⟩

/-- Every point `uStar` is strictly Pareto efficient on the singleton `{uStar}`. -/
theorem isStrictlyEfficient_singleton (J : U → ι → α) (uStar : U) :
    IsStrictlyEfficient {uStar} J uStar :=
  ⟨rfl, fun _ hu hne ↦ (hne hu).elim⟩

/-- The strict Pareto set `{u | IsStrictlyEfficient S J u}` of all strictly Pareto-efficient
decisions for `J` on `S`. -/
@[expose] def strictParetoSet (S : Set U) (J : U → ι → α) : Set U :=
  {u | IsStrictlyEfficient S J u}

/-- Definitional equality for `Multiobjective.strictParetoSet`. -/
theorem strictParetoSet_def (S : Set U) (J : U → ι → α) :
    strictParetoSet S J = {u | IsStrictlyEfficient S J u} := rfl

/-- Membership characterization for `Multiobjective.strictParetoSet`. -/
@[simp, grind =]
theorem mem_strictParetoSet_iff {S : Set U} {J : U → ι → α} {u : U} :
    u ∈ strictParetoSet S J ↔ IsStrictlyEfficient S J u := Iff.rfl

/-- Every point of `strictParetoSet S J` belongs to the feasible set `S`. -/
theorem strictParetoSet_subset (S : Set U) (J : U → ι → α) :
    strictParetoSet S J ⊆ S := fun _ hu ↦ hu.mem

end LE

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Over `[Preorder α]`, strict Pareto efficiency implies Pareto efficiency. -/
theorem IsStrictlyEfficient.isEfficient {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStrictlyEfficient S J uStar) : IsEfficient S J uStar :=
  ⟨h.mem, fun _ hu hlt ↦ h.not_le hu (fun heq ↦ lt_irrefl _ (heq ▸ hlt)) hlt.le⟩

/-- Over `[Preorder α]` and `[Nonempty ι]`, strict Pareto efficiency implies weak Pareto
efficiency. -/
theorem IsStrictlyEfficient.isWeaklyEfficient [Nonempty ι] {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStrictlyEfficient S J uStar) : IsWeaklyEfficient S J uStar :=
  h.isEfficient.isWeaklyEfficient

end Preorder

/-- For real-valued objectives, `strictParetoSet S J` is contained in `paretoSet S J`. -/
theorem strictParetoSet_subset_paretoSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    strictParetoSet S J ⊆ paretoSet S J := fun _ hu ↦ hu.isEfficient

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- Over `[PartialOrder α]`, `uStar` is strictly Pareto efficient on `S` if and only if `uStar` is
Pareto efficient on `S` and `J` has trivial fiber at `uStar` on `S`
(`∀ u ∈ S, J u = J uStar → u = uStar`). -/
theorem isStrictlyEfficient_iff_isEfficient_and_eq {S : Set U} {J : U → ι → α} {uStar : U} :
    IsStrictlyEfficient S J uStar ↔
      IsEfficient S J uStar ∧ ∀ u ∈ S, J u = J uStar → u = uStar := by
  rw [isStrictlyEfficient_iff_eq_of_le, isEfficient_iff_eq_of_le]
  constructor
  · rintro ⟨huStar, hle_eq⟩
    exact ⟨⟨huStar, fun u hu hle ↦ by rw [hle_eq u hu hle]⟩,
      fun u hu heq ↦ hle_eq u hu heq.le⟩
  · rintro ⟨⟨huStar, heff⟩, hinj⟩
    exact ⟨huStar, fun u hu hle ↦ hinj u hu (heff u hu hle)⟩

/-- When `J` is injective on `S`, strict Pareto efficiency and Pareto efficiency on `S` coincide. -/
theorem isStrictlyEfficient_of_injOn_iff {S : Set U} {J : U → ι → α} {uStar : U}
    (hinj : Set.InjOn J S) :
    IsStrictlyEfficient S J uStar ↔ IsEfficient S J uStar := by
  rw [isStrictlyEfficient_iff_isEfficient_and_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u hu heq ↦ hinj hu h.mem heq⟩⟩

/-- When `J` is globally injective, strict Pareto efficiency and Pareto efficiency coincide on
every subset `S`. -/
theorem isStrictlyEfficient_of_injective_iff {S : Set U} {J : U → ι → α} {uStar : U}
    (hinj : Function.Injective J) :
    IsStrictlyEfficient S J uStar ↔ IsEfficient S J uStar :=
  isStrictlyEfficient_of_injOn_iff hinj.injOn

/-- For the identity objective `id` on `S : Set (ι → α)` over `[PartialOrder α]`, strict Pareto
efficiency coincides with Pareto efficiency. -/
theorem isStrictlyEfficient_id_iff {S : Set (ι → α)} {y : ι → α} :
    IsStrictlyEfficient S id y ↔ IsEfficient S id y :=
  isStrictlyEfficient_of_injective_iff Function.injective_id

end PartialOrder

/-- For the identity objective `id` on `S : Set (ι → ℝ)`, the strict Pareto set coincides with
`paretoSet S id`. -/
@[simp]
theorem strictParetoSet_id_eq_paretoSet {ι : Type*} (S : Set (ι → ℝ)) :
    strictParetoSet S id = paretoSet S id := by
  ext y
  simp only [mem_strictParetoSet_iff, mem_paretoSet_iff, isStrictlyEfficient_id_iff]

/-- Strict weighted-sum minimization sufficiency: if `w : ι → ℝ` has nonnegative coordinates and
`uStar ∈ S` strictly minimizes `weightedObj w J` on `S` (`u ≠ uStar → weightedObj w J uStar <
weightedObj w J u`), then `uStar` is strictly Pareto efficient on `S` for `J`. -/
theorem isStrictlyEfficient_of_strictMinOn_weightedObj {U ι : Type*} [Fintype ι] {S : Set U}
    {J : U → ι → ℝ} {w : ι → ℝ} {uStar : U} (hw : ∀ i, 0 ≤ w i) (huStar : uStar ∈ S)
    (hmin : ∀ u ∈ S, u ≠ uStar → weightedObj w J uStar < weightedObj w J u) :
    IsStrictlyEfficient S J uStar :=
  ⟨huStar, fun u hu hne hle ↦
    not_le_of_gt (hmin u hu hne) (weightedObj_mono hw hle)⟩

end StrictEfficiency

/-! ### Maximizing nondominance -/

section MaximizingEfficiency

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- `uStar` is maximizing nondominated (maximizing Pareto efficient) on `S` for `J` if `uStar`
is Pareto efficient on `S` with respect to the dual preorder `OrderDual.toDual ∘ J ·`. -/
@[expose] def IsMaxNondominated (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  IsEfficient S (fun u ↦ OrderDual.toDual ∘ J u) uStar

/-- Definitional equality for `Multiobjective.IsMaxNondominated`. -/
theorem isMaxNondominated_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsMaxNondominated S J uStar = IsEfficient S (fun u ↦ OrderDual.toDual ∘ J u) uStar := rfl

/-- Logical characterization of `Multiobjective.IsMaxNondominated`. -/
@[simp, grind =]
theorem isMaxNondominated_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxNondominated S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ¬ J uStar < J u := by
  simp only [isMaxNondominated_def, isEfficient_iff, Pi.lt_def, Pi.le_def, Function.comp_apply,
    OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual]

/-- Feasibility projection for `IsMaxNondominated`. -/
theorem IsMaxNondominated.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsMaxNondominated S J uStar) : uStar ∈ S := h.1

end Preorder

/-- Over an ordered commutative group, maximizing nondominance for `J` is equivalent to minimizing
Pareto efficiency for `-J`. -/
theorem isMaxNondominated_iff_isEfficient_neg {U ι α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] {S : Set U} {J : U → ι → α} {uStar : U} :
    IsMaxNondominated S J uStar ↔ IsEfficient S (fun u i ↦ -J u i) uStar := by
  simp only [isMaxNondominated_iff, isEfficient_iff, Pi.lt_def, Pi.le_def, neg_le_neg_iff,
    neg_lt_neg_iff]

/-- The maximizing nondominated set `paretoSet S (fun u i ↦ -J u i)` of real-valued maximizing
nondominated decisions on `S`. -/
@[expose] def maxNondominatedSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) : Set U :=
  paretoSet S (fun u i ↦ -J u i)

/-- Definitional equality for `Multiobjective.maxNondominatedSet`. -/
theorem maxNondominatedSet_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    maxNondominatedSet S J = paretoSet S (fun u i ↦ -J u i) := rfl

/-- Membership characterization for `Multiobjective.maxNondominatedSet`. -/
@[simp, grind =]
theorem mem_maxNondominatedSet_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {u : U} :
    u ∈ maxNondominatedSet S J ↔ IsMaxNondominated S J u :=
  mem_paretoSet_iff.trans isMaxNondominated_iff_isEfficient_neg.symm

/-- Every point of `maxNondominatedSet S J` belongs to the feasible set `S`. -/
theorem maxNondominatedSet_subset {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    maxNondominatedSet S J ⊆ S := paretoSet_subset S _

/-- Characterization of maximizing nondominated points `maxNondominatedSet S id` for a subset
`S : Set (ι → ℝ)`: `y ∈ maxNondominatedSet S id` iff `y ∈ S` and every `z ∈ S` with `y ≤ z`
equals `y`. -/
theorem mem_maxNondominatedSet_id_iff {ι : Type*} {S : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ maxNondominatedSet S id ↔ y ∈ S ∧ ∀ z ∈ S, y ≤ z → z = y := by
  rw [mem_maxNondominatedSet_iff, isMaxNondominated_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  simp only [id_eq, lt_iff_le_and_ne, not_and, not_ne_iff]
  exact ⟨fun h hle ↦ (h hle).symm, fun h hle ↦ (h hle).symm⟩

end MaximizingEfficiency

/-! ### Ordering cones and restricted function dominance -/

section ConesAndFnDominance

/-- The nonnegative orthant cone `{v : ι → ℝ | 0 ≤ v}` in `ι → ℝ`. -/
@[expose] def nonnegCone (ι : Type*) : Set (ι → ℝ) := {v | 0 ≤ v}

/-- Definitional equality for `Multiobjective.nonnegCone`. -/
theorem nonnegCone_def (ι : Type*) : nonnegCone ι = {v | 0 ≤ v} := rfl

/-- Membership characterization for `Multiobjective.nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ nonnegCone ι ↔ 0 ≤ v := Iff.rfl

/-- The semipositive cone `{v : ι → ℝ | 0 < v}` of nonzero coordinatewise nonnegative vectors in
`ι → ℝ`. -/
@[expose] def semiPosCone (ι : Type*) : Set (ι → ℝ) := {v | 0 < v}

/-- Definitional equality for `Multiobjective.semiPosCone`. -/
theorem semiPosCone_def (ι : Type*) : semiPosCone ι = {v | 0 < v} := rfl

/-- Membership characterization for `Multiobjective.semiPosCone`. -/
@[simp, grind =]
theorem mem_semiPosCone_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ semiPosCone ι ↔ 0 < v := Iff.rfl

/-- The strictly positive cone `{v : ι → ℝ | StronglyDominates 0 v}` of vectors with strictly
positive coordinates in `ι → ℝ`. -/
@[expose] def posCone (ι : Type*) : Set (ι → ℝ) := {v | StronglyDominates 0 v}

/-- Definitional equality for `Multiobjective.posCone`. -/
theorem posCone_def (ι : Type*) : posCone ι = {v | StronglyDominates 0 v} := rfl

/-- Membership characterization for `Multiobjective.posCone`. -/
@[simp, grind =]
theorem mem_posCone_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ posCone ι ↔ StronglyDominates 0 v := Iff.rfl

/-- The semipositive cone is contained in the nonnegative cone. -/
theorem semiPosCone_subset_nonnegCone (ι : Type*) :
    semiPosCone ι ⊆ nonnegCone ι :=
  fun _ hv ↦ mem_nonnegCone_iff.mpr (mem_semiPosCone_iff.mp hv).le

/-- On `[Nonempty ι]`, the strictly positive cone is contained in the semipositive cone. -/
theorem posCone_subset_semiPosCone (ι : Type*) [Nonempty ι] :
    posCone ι ⊆ semiPosCone ι :=
  fun _ hv ↦ mem_semiPosCone_iff.mpr (mem_posCone_iff.mp hv).lt

/-- Every probability weight vector in `stdSimplexSet ℓ` belongs to `semiPosCone (Fin ℓ)`. -/
theorem stdSimplexSet_subset_semiPosCone (ℓ : ℕ) :
    stdSimplexSet ℓ ⊆ semiPosCone (Fin ℓ) := by
  intro w hw
  rw [mem_stdSimplexSet_iff] at hw
  rw [mem_semiPosCone_iff, Pi.lt_def]
  refine ⟨fun i ↦ hw.1 i, ?_⟩
  by_contra hall
  push Not at hall
  have hsum : ∑ i : Fin ℓ, w i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw.1 i)
  exact one_ne_zero (hw.2.symm.trans hsum)

private lemma mem_singleton_sub_iff {G : Type*} [AddCommGroup G] {y z : G} {K : Set G} :
    y ∈ ({z} : Set G) - K ↔ z - y ∈ K := by
  rw [Set.singleton_sub, Set.mem_image]
  refine ⟨?_, fun h ↦ ⟨z - y, h, sub_sub_cancel z y⟩⟩
  rintro ⟨v, hv, rfl⟩
  dsimp only
  rwa [sub_sub_cancel]

private lemma mem_singleton_add_iff {G : Type*} [AddCommGroup G] {y z : G} {K : Set G} :
    z ∈ ({y} : Set G) + K ↔ z - y ∈ K := by
  rw [Set.singleton_add, Set.mem_image]
  refine ⟨?_, fun h ↦ ⟨z - y, h, add_sub_cancel y z⟩⟩
  rintro ⟨v, hv, rfl⟩
  rwa [add_sub_cancel_left]

/-- Cone-difference characterization of `y ≤ z` via `z - nonnegCone ι`. -/
theorem le_iff_mem_sub_nonnegCone {ι : Type*} {y z : ι → ℝ} :
    y ≤ z ↔ y ∈ ({z} : Set (ι → ℝ)) - nonnegCone ι := by
  rw [mem_singleton_sub_iff, mem_nonnegCone_iff, sub_nonneg]

/-- Cone-sum characterization of `y ≤ z` via `y + nonnegCone ι`. -/
theorem le_iff_mem_add_nonnegCone {ι : Type*} {y z : ι → ℝ} :
    y ≤ z ↔ z ∈ ({y} : Set (ι → ℝ)) + nonnegCone ι := by
  rw [mem_singleton_add_iff, mem_nonnegCone_iff, sub_nonneg]

/-- Cone-difference characterization of `y < z` via `z - semiPosCone ι`. -/
theorem lt_iff_mem_sub_semiPosCone {ι : Type*} {y z : ι → ℝ} :
    y < z ↔ y ∈ ({z} : Set (ι → ℝ)) - semiPosCone ι := by
  rw [mem_singleton_sub_iff, mem_semiPosCone_iff, sub_pos]

/-- Cone-sum characterization of `y < z` via `y + semiPosCone ι`. -/
theorem lt_iff_mem_add_semiPosCone {ι : Type*} {y z : ι → ℝ} :
    y < z ↔ z ∈ ({y} : Set (ι → ℝ)) + semiPosCone ι := by
  rw [mem_singleton_add_iff, mem_semiPosCone_iff, sub_pos]

/-- Cone-difference characterization of `StronglyDominates y z` via `z - posCone ι`. -/
theorem stronglyDominates_iff_mem_sub_posCone {ι : Type*} {y z : ι → ℝ} :
    StronglyDominates y z ↔ y ∈ ({z} : Set (ι → ℝ)) - posCone ι := by
  rw [mem_singleton_sub_iff, mem_posCone_iff, stronglyDominates_iff, stronglyDominates_iff]
  exact forall_congr' fun _ ↦ sub_pos.symm

/-- Cone-sum characterization of `StronglyDominates y z` via `y + posCone ι`. -/
theorem stronglyDominates_iff_mem_add_posCone {ι : Type*} {y z : ι → ℝ} :
    StronglyDominates y z ↔ z ∈ ({y} : Set (ι → ℝ)) + posCone ι := by
  rw [mem_singleton_add_iff, mem_posCone_iff, stronglyDominates_iff, stronglyDominates_iff]
  exact forall_congr' fun _ ↦ sub_pos.symm

/-- Pointwise weak dominance of vector-valued functions `f, g : α → ι → β` restricted to a subset
`A : Set α`: `f a ≤ g a` for every `a ∈ A`. -/
@[expose] def FnWeaklyDominatesOn {α ι β : Type*} [LE β] (A : Set α) (f g : α → ι → β) : Prop :=
  ∀ a ∈ A, f a ≤ g a

/-- Definitional equality for `Multiobjective.FnWeaklyDominatesOn`. -/
theorem fnWeaklyDominatesOn_def {α ι β : Type*} [LE β] (A : Set α) (f g : α → ι → β) :
    FnWeaklyDominatesOn A f g = (∀ a ∈ A, f a ≤ g a) := rfl

/-- Logical characterization of `Multiobjective.FnWeaklyDominatesOn`. -/
@[simp, grind =]
theorem fnWeaklyDominatesOn_iff {α ι β : Type*} [LE β] {A : Set α} {f g : α → ι → β} :
    FnWeaklyDominatesOn A f g ↔ ∀ a ∈ A, f a ≤ g a := Iff.rfl

/-- Pointwise strict dominance of vector-valued functions `f, g : α → ι → β` restricted to
`A : Set α`: `f a ≤ g a` for all `a ∈ A` and `f a < g a` for at least one `a ∈ A`. -/
@[expose] def FnDominatesOn {α ι β : Type*} [Preorder β] (A : Set α) (f g : α → ι → β) : Prop :=
  (∀ a ∈ A, f a ≤ g a) ∧ ∃ a ∈ A, f a < g a

/-- Definitional equality for `Multiobjective.FnDominatesOn`. -/
theorem fnDominatesOn_def {α ι β : Type*} [Preorder β] (A : Set α) (f g : α → ι → β) :
    FnDominatesOn A f g = ((∀ a ∈ A, f a ≤ g a) ∧ ∃ a ∈ A, f a < g a) := rfl

/-- Logical characterization of `Multiobjective.FnDominatesOn`. -/
@[simp, grind =]
theorem fnDominatesOn_iff {α ι β : Type*} [Preorder β] {A : Set α} {f g : α → ι → β} :
    FnDominatesOn A f g ↔ (∀ a ∈ A, f a ≤ g a) ∧ ∃ a ∈ A, f a < g a := Iff.rfl

/-- `FnDominatesOn A f g` implies `FnWeaklyDominatesOn A f g`. -/
theorem FnDominatesOn.fnWeaklyDominatesOn {α ι β : Type*} [Preorder β] {A : Set α}
    {f g : α → ι → β} (h : FnDominatesOn A f g) : FnWeaklyDominatesOn A f g := h.1

/-- `FnWeaklyDominatesOn A f g` is equivalent to `A.domRestrict f ≤ A.domRestrict g` in the `Pi`
order on `↥A → ι → β`. -/
theorem fnWeaklyDominatesOn_iff_domRestrict_le {α ι β : Type*} [LE β] {A : Set α}
    {f g : α → ι → β} :
    FnWeaklyDominatesOn A f g ↔ A.domRestrict f ≤ A.domRestrict g := by
  simp only [fnWeaklyDominatesOn_iff, Pi.le_def, Subtype.forall, Set.domRestrict_apply]

/-- `FnDominatesOn A f g` is equivalent to `A.domRestrict f < A.domRestrict g` in the `Pi` preorder
on `↥A → ι → β`. -/
theorem fnDominatesOn_iff_domRestrict_lt {α ι β : Type*} [Preorder β] {A : Set α}
    {f g : α → ι → β} :
    FnDominatesOn A f g ↔ A.domRestrict f < A.domRestrict g := by
  rw [fnDominatesOn_iff, Pi.lt_def, ← fnWeaklyDominatesOn_iff_domRestrict_le,
    fnWeaklyDominatesOn_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨a, ha, hlt⟩ ↦ ⟨⟨a, ha⟩, hlt⟩, fun ⟨⟨a, ha⟩, hlt⟩ ↦ ⟨a, ha, hlt⟩⟩

end ConesAndFnDominance

section StrictEfficiencyWitnesses

/-- Non-vacuity and separation witness on `Fin 2 → ℝ`: when `J` is not injective on `S` (here
`S = {(0, 1), (1, 0), (2, 2)}` with `J u = (u 0 + u 1, (u 0 + u 1) ^ 2)`), `![0, 1]` is Pareto
efficient (`IsEfficient`) with non-constant image on `S`, yet not strictly Pareto efficient
(`¬ IsStrictlyEfficient`). -/
theorem exists_isEfficient_not_isStrictlyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar u₂ : Fin 2 → ℝ),
      u₂ ∈ S ∧ J u₂ ≠ J uStar ∧ IsEfficient S J uStar ∧ ¬ IsStrictlyEfficient S J uStar := by
  let S : Set (Fin 2 → ℝ) := {![0, 1], ![1, 0], ![2, 2]}
  let J : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u ↦ ![u 0 + u 1, (u 0 + u 1) ^ 2]
  refine ⟨S, J, ![0, 1], ![2, 2], by simp [S], ?_, ?_, ?_⟩
  · intro heq
    have h0 := congr_fun heq 0
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  · refine ⟨by simp [S], ?_⟩
    rintro u (rfl | rfl | rfl) hlt
    · exact lt_irrefl _ hlt
    · obtain ⟨_, i, hi⟩ := Pi.lt_def.mp hlt
      fin_cases i <;> simp [J] at hi
    · have h0 := (Pi.lt_def.mp hlt).1 0
      simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      norm_num at h0
  · intro hstrict
    refine hstrict.not_le (u := ![1, 0]) (by simp [S]) ?_ (fun i ↦ ?_)
    · intro heq
      have h0 := congr_fun heq 0
      norm_num at h0
    · fin_cases i <;> simp [J]

end StrictEfficiencyWitnesses

end Multiobjective
