module

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Entering Forests, Arc Replacement, and Rooted Tree Reorientation

This module develops entering (incoming) forests and entering trees on arbitrary and finite vertex
types `V`, dual to `PaperLib.Combinatorics.Digraph.OutForest` and
`PaperLib.Combinatorics.Digraph.RootedForest`, together with exterior cut sets, arc replacement
`Digraph.replaceOutArcs`, subset entering trees, canonical root orientations of undirected trees,
and three-vertex positive and sharpness witnesses:

1. **Entering forests, root partitions, and entering trees**:
   `Digraph.IsEnteringForest` (`F.reverse.IsOutForest`), outdegree and oriented-forest
   characterizations (`Digraph.isEnteringForest_iff_isAcyclic_and_outDegree_le_one`,
   `Digraph.isEnteringForest_iff_isOrientedForest_and_subsingleton`), inclusive simple-graph
   acyclicity `Digraph.IsEnteringForest.isAcyclic_toSimpleGraphInclusive`, roots
   `Digraph.enteringRoots`, finite unique root reachability
   `Digraph.IsEnteringForest.existsUnique_root_reflTransGen`, component partition
   `Digraph.enteringTreeVerts`, arc count
   `Digraph.IsEnteringForest.arcCount_add_card_enteringRootFinset`, and `Digraph.IsEnteringTree` /
   `Digraph.IsEnteringTreeAt`.
2. **Exterior neighborhoods and arc-replacement preservation**:
   `Digraph.inCutSet` ($\mathcal{N}^{\mathrm{in}}_S$), `Digraph.outCutSet`
   ($\mathcal{N}^{\mathrm{out}}_S$), `Digraph.replaceOutArcs` ($F^G_{\uparrow S}$), vanishing cuts
   on tree components (`Digraph.inCutSet_enteringTreeVerts_eq_empty`,
   `Digraph.IsEnteringForest.outCutSet_enteringTreeVerts_eq_empty`), single-forest replacement
   (`Digraph.IsEnteringForest.replaceOutArcs`), and two-way component-cut replacement
   (`Digraph.IsEnteringForest.replaceOutArcs_pair`).
3. **Subset trees and orientation bijection**:
   `Digraph.restrictVerts`, `Digraph.SupportedOn`, `Digraph.IsEnteringTreeOn`,
   `SimpleGraph.IsUndirTreeOn`, `SimpleGraph.orientToRoot`, the inverse identity
   `SimpleGraph.orientToRoot_toSimpleGraphInclusive`, and the canonical bijection
   `SimpleGraph.enteringTreeOnEquivUndirTreeOn` between entering trees of `G.toDigraph` on `S`
   rooted at `q ∈ S` and undirected trees of `G` on `S`.
4. **Three-vertex witnesses**:
   `Digraph.enteringForest_replaceOutArcs_fin_three` and
   `Digraph.not_isEnteringForest_replaceOutArcs_fin_three`.

## Main declarations

- `Digraph.IsEnteringForest`, `Digraph.isEnteringForest_def`, `Digraph.isEnteringForest_iff`,
  `Digraph.isEnteringForest_iff_isAcyclic_and_outDegree_le_one`,
  `Digraph.isEnteringForest_iff_isOrientedForest_and_subsingleton`
- `Digraph.enteringRoots`, `Digraph.enteringRootFinset`,
  `Digraph.IsEnteringForest.existsUnique_root_reflTransGen`, `Digraph.enteringRoot`,
  `Digraph.enteringTreeVerts`, `Digraph.enteringTreeFinset`,
  `Digraph.IsEnteringForest.arcCount_add_card_enteringRootFinset`
- `Digraph.IsEnteringTree`, `Digraph.IsEnteringTreeAt`,
  `Digraph.isEnteringTree_iff_exists_isEnteringTreeAt`,
  `Digraph.isEnteringTree_iff_isEnteringForest_and_card_enteringRootFinset`,
  `Digraph.isEnteringTree_iff_isOrientedTree_and_outNeighborSet_subsingleton`,
  `Digraph.IsEnteringTree.arcCount_add_one_eq_card`
- `Digraph.inCutSet`, `Digraph.outCutSet`, `Digraph.replaceOutArcs`,
  `Digraph.inCutSet_enteringTreeVerts_eq_empty`,
  `Digraph.IsEnteringForest.outCutSet_enteringTreeVerts_eq_empty`,
  `Digraph.IsEnteringForest.replaceOutArcs`, `Digraph.IsEnteringForest.replaceOutArcs_pair`
- `Digraph.restrictVerts`, `Digraph.SupportedOn`, `Digraph.IsEnteringTreeOn`,
  `SimpleGraph.IsUndirTreeOn`, `SimpleGraph.orientToRoot`,
  `SimpleGraph.toSimpleGraphInclusive_orientToRoot`,
  `SimpleGraph.orientToRoot_toSimpleGraphInclusive`,
  `SimpleGraph.enteringTreeOnEquivUndirTreeOn`
- `Digraph.enteringForest_replaceOutArcs_fin_three`,
  `Digraph.not_isEnteringForest_replaceOutArcs_fin_three`

## References

* Vasily Buslov, *Digraphs of potential barriers: properties of their tree structure and
  algorithm for constructing minimum spanning forests*, arXiv:2504.14484 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section EnteringForest
variable {V : Type*}

/-- A digraph `F` is an entering (incoming) forest if `F.reverse` is an out-forest: `F` is
acyclic and every vertex has at most one out-neighbor. -/
def IsEnteringForest (F : Digraph V) : Prop := F.reverse.IsOutForest

lemma isEnteringForest_def (F : Digraph V) : F.IsEnteringForest = F.reverse.IsOutForest := rfl

@[simp, grind =] theorem isEnteringForest_reverse_iff {F : Digraph V} :
    F.reverse.IsEnteringForest ↔ F.IsOutForest := by
  simp [isEnteringForest_def]

theorem isEnteringForest_iff {F : Digraph V} :
    F.IsEnteringForest ↔ F.IsAcyclic ∧ ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := by
  rw [isEnteringForest_def, isOutForest_iff, isAcyclic_reverse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v₁ v₂ h₁ h₂ ↦ h v₁ v₂ u h₁ h₂, ?_⟩
  intro h v₁ v₂ u h₁ h₂; exact h u v₁ v₂ h₁ h₂

theorem IsEnteringForest.isAcyclic {F : Digraph V} (h : F.IsEnteringForest) : F.IsAcyclic :=
  isAcyclic_reverse_iff.mp h.1

theorem IsEnteringForest.eq_of_adj_left {F : Digraph V} (h : F.IsEnteringForest) {u v₁ v₂ : V}
    (h₁ : F.Adj u v₁) (h₂ : F.Adj u v₂) : v₁ = v₂ :=
  (isEnteringForest_iff.mp h).2 u v₁ v₂ h₁ h₂

theorem IsEnteringForest.isOriented {F : Digraph V} (h : F.IsEnteringForest) : F.IsOriented :=
  h.isAcyclic.isOriented

theorem IsEnteringForest.isLoopless {F : Digraph V} (h : F.IsEnteringForest) : F.IsLoopless :=
  h.isAcyclic.isLoopless

theorem IsEnteringForest.outNeighborSet_subsingleton {F : Digraph V} (h : F.IsEnteringForest)
    (u : V) : (F.outNeighborSet u).Subsingleton :=
  fun _ h₁ _ h₂ ↦ h.eq_of_adj_left h₁ h₂

theorem IsEnteringForest.isAcyclic_toSimpleGraphInclusive {F : Digraph V}
    (h : F.IsEnteringForest) : F.toSimpleGraphInclusive.IsAcyclic := by
  simpa only [toSimpleGraphInclusive_reverse] using
    IsOutForest.isAcyclic_toSimpleGraphInclusive h

theorem IsEnteringForest.isOrientedForest {F : Digraph V} (h : F.IsEnteringForest) :
    F.IsOrientedForest :=
  ⟨h.isOriented, h.isAcyclic_toSimpleGraphInclusive⟩

/-- An entering forest is equivalently an oriented forest whose out-neighborhoods are subsingletons.
-/
theorem isEnteringForest_iff_isOrientedForest_and_subsingleton {F : Digraph V} :
    F.IsEnteringForest ↔ F.IsOrientedForest ∧ ∀ u : V, (F.outNeighborSet u).Subsingleton := by
  refine ⟨fun h ↦ ⟨h.isOrientedForest, h.outNeighborSet_subsingleton⟩, fun ⟨hof, hsub⟩ ↦ ?_⟩
  rw [isEnteringForest_iff]
  exact ⟨hof.isAcyclic, fun u _ _ h₁ h₂ ↦ hsub u h₁ h₂⟩

@[simp] theorem isEnteringForest_bot : (⊥ : Digraph V).IsEnteringForest := by
  simp [isEnteringForest_def]

theorem isEnteringForest_of_isEmpty [IsEmpty V] (F : Digraph V) : F.IsEnteringForest :=
  isOutForest_of_isEmpty F.reverse

theorem IsEnteringForest.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (h : F₂.IsEnteringForest) :
    F₁.IsEnteringForest :=
  IsOutForest.anti (reverse_mono hle) h

theorem IsEnteringForest.induce {F : Digraph V} (h : F.IsEnteringForest) (S : Set V) :
    (F.induce S).IsEnteringForest := by
  rw [isEnteringForest_def, reverse_induce]
  exact IsOutForest.induce h S

/-- A finite digraph is an entering forest if and only if it is acyclic and every vertex has
outdegree at most `1`. -/
theorem isEnteringForest_iff_isAcyclic_and_outDegree_le_one [Fintype V] {F : Digraph V} :
    F.IsEnteringForest ↔ F.IsAcyclic ∧ ∀ u : V, F.outDegree u ≤ 1 := by
  rw [isEnteringForest_def, isOutForest_iff_isAcyclic_and_inDegree_le_one, isAcyclic_reverse_iff]
  simp [inDegree_reverse]

theorem IsEnteringForest.outDegree_le_one [Fintype V] {F : Digraph V} (h : F.IsEnteringForest)
    (u : V) : F.outDegree u ≤ 1 :=
  (isEnteringForest_iff_isAcyclic_and_outDegree_le_one.mp h).2 u

theorem IsEnteringForest.reflTransGen_iff_of_adj {F : Digraph V} (h : F.IsEnteringForest)
    {c v u : V} (hcv : F.Adj c v) :
    ReflTransGen F.Adj c u ↔ c = u ∨ ReflTransGen F.Adj v u := by
  have h1 := IsOutForest.reflTransGen_iff_of_adj h (u := u) (v := v) (c := c) hcv
  rw [reflTransGen_reverse_iff, reflTransGen_reverse_iff, eq_comm] at h1
  exact h1

theorem IsEnteringForest.comparable_of_reflTransGen_left {F : Digraph V} (h : F.IsEnteringForest)
    {u v w : V} (hwu : ReflTransGen F.Adj w u) (hwv : ReflTransGen F.Adj w v) :
    ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u := by
  have h1 := IsOutForest.comparable_of_reflTransGen_right h
    (reflTransGen_reverse_iff.mpr hwu) (reflTransGen_reverse_iff.mpr hwv)
  rw [reflTransGen_reverse_iff, reflTransGen_reverse_iff] at h1
  exact h1.symm

end EnteringForest

section RootsAndComponents
variable {V : Type*}

/-- The set of root vertices (sinks, having no outgoing arcs) of an entering forest or digraph. -/
def enteringRoots (F : Digraph V) : Set V := {v | F.IsSink v}

lemma enteringRoots_def (F : Digraph V) : F.enteringRoots = {v | F.IsSink v} := rfl

@[simp, grind =] theorem mem_enteringRoots_iff {F : Digraph V} {v : V} :
    v ∈ F.enteringRoots ↔ F.IsSink v := .rfl

@[simp] theorem enteringRoots_bot : (⊥ : Digraph V).enteringRoots = Set.univ := by
  ext v; simp

theorem enteringRoots_eq_reverse_rootSet (F : Digraph V) :
    F.enteringRoots = F.reverse.rootSet := by
  ext v; simp [enteringRoots_def, rootSet_def, isSource_reverse_iff]

/-- The finite set of root vertices (sinks) of `F`. -/
noncomputable def enteringRootFinset [Fintype V] (F : Digraph V) : Finset V :=
  @Finset.filter V F.IsSink (Classical.decPred _) Finset.univ

lemma enteringRootFinset_def [Fintype V] (F : Digraph V) :
    F.enteringRootFinset = @Finset.filter V F.IsSink (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_enteringRootFinset_iff [Fintype V] {F : Digraph V} {v : V} :
    v ∈ F.enteringRootFinset ↔ F.IsSink v := by
  simp [enteringRootFinset_def]

@[simp] theorem coe_enteringRootFinset [Fintype V] (F : Digraph V) :
    (F.enteringRootFinset : Set V) = F.enteringRoots := by
  ext v; simp

@[simp] theorem enteringRootFinset_bot [Fintype V] :
    (⊥ : Digraph V).enteringRootFinset = Finset.univ := by
  ext v; simp

/-- In a finite entering forest, every vertex `v` reaches a unique root (sink) `r`. -/
theorem IsEnteringForest.existsUnique_root_reflTransGen [Finite V] {F : Digraph V}
    (h : F.IsEnteringForest) (v : V) : ∃! r : V, F.IsSink r ∧ ReflTransGen F.Adj v r := by
  simpa only [← isSource_reverse_iff, reflTransGen_reverse_iff] using
    IsOutForest.existsUnique_root_reflTransGen h v

/-- The unique root reached from `v` in a finite entering forest `F`. -/
noncomputable def enteringRoot [Finite V] {F : Digraph V} (h : F.IsEnteringForest) (v : V) : V :=
  (h.existsUnique_root_reflTransGen v).choose

theorem enteringRoot_spec [Finite V] {F : Digraph V} (h : F.IsEnteringForest) (v : V) :
    F.IsSink (enteringRoot h v) ∧ ReflTransGen F.Adj v (enteringRoot h v) :=
  (h.existsUnique_root_reflTransGen v).choose_spec.1

theorem enteringRoot_eq_iff [Finite V] {F : Digraph V} (h : F.IsEnteringForest) {v r : V} :
    enteringRoot h v = r ↔ F.IsSink r ∧ ReflTransGen F.Adj v r := by
  refine ⟨fun heq ↦ heq ▸ enteringRoot_spec h v, fun hr ↦ ?_⟩
  exact ((h.existsUnique_root_reflTransGen v).unique (enteringRoot_spec h v) hr)

theorem IsEnteringForest.toWCC_eq_iff_of_mem_enteringRoots {F : Digraph V} (h : F.IsEnteringForest)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ F.enteringRoots) (hr₂ : r₂ ∈ F.enteringRoots) :
    F.toWCC r₁ = F.toWCC r₂ ↔ r₁ = r₂ := by
  rw [← toWCC_reverse_eq_iff]
  rw [enteringRoots_eq_reverse_rootSet] at hr₁ hr₂
  exact IsOutForest.toWCC_eq_iff_of_mem_rootSet h hr₁ hr₂

/-- In a finite entering forest, every weakly connected component contains a unique root. -/
theorem IsEnteringForest.existsUnique_root_in_wcc [Finite V] {F : Digraph V}
    (h : F.IsEnteringForest) (W : F.WCC) : ∃! r : V, r ∈ W.carrier ∧ F.IsSink r := by
  let W' : F.reverse.WCC := F.wccReverseEquiv.symm W
  have hW' : W'.carrier = W.carrier := by
    have := F.carrier_wccReverseEquiv W'
    simpa [W'] using this.symm
  simpa only [hW', ← isSource_reverse_iff] using IsOutForest.existsUnique_root_in_wcc h W'

/-- The set of vertices in `F` reaching a vertex `r` (the vertex set of `T^F_r` when
`r ∈ F.enteringRoots`). -/
def enteringTreeVerts (F : Digraph V) (r : V) : Set V := {v | ReflTransGen F.Adj v r}

lemma enteringTreeVerts_def (F : Digraph V) (r : V) :
    F.enteringTreeVerts r = {v | ReflTransGen F.Adj v r} := rfl

@[simp, grind =] theorem mem_enteringTreeVerts_iff {F : Digraph V} {r v : V} :
    v ∈ F.enteringTreeVerts r ↔ ReflTransGen F.Adj v r := .rfl

theorem self_mem_enteringTreeVerts (F : Digraph V) (r : V) : r ∈ F.enteringTreeVerts r :=
  .refl

theorem IsEnteringForest.eq_root_of_mem_enteringTreeVerts {F : Digraph V} (h : F.IsEnteringForest)
    {r₁ r₂ v : V} (hr₁ : F.IsSink r₁) (hr₂ : F.IsSink r₂)
    (hv₁ : v ∈ F.enteringTreeVerts r₁) (hv₂ : v ∈ F.enteringTreeVerts r₂) : r₁ = r₂ := by
  rcases h.comparable_of_reflTransGen_left hv₁ hv₂ with h₁₂ | h₂₁
  · exact (hr₁.eq_of_reflTransGen h₁₂).symm
  · exact hr₂.eq_of_reflTransGen h₂₁

theorem IsEnteringForest.disjoint_enteringTreeVerts {F : Digraph V} (h : F.IsEnteringForest)
    {r₁ r₂ : V} (hr₁ : F.IsSink r₁) (hr₂ : F.IsSink r₂) (hne : r₁ ≠ r₂) :
    Disjoint (F.enteringTreeVerts r₁) (F.enteringTreeVerts r₂) :=
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne (h.eq_root_of_mem_enteringTreeVerts hr₁ hr₂ hv₁ hv₂)

theorem IsEnteringForest.enteringTreeVerts_eq_wcc_carrier {F : Digraph V} (h : F.IsEnteringForest)
    {r : V} (hr : F.IsSink r) : F.enteringTreeVerts r = (F.toWCC r).carrier := by
  ext v
  refine ⟨fun hv ↦ WCC.mem_carrier.mpr (toWCC_eq_of_reflTransGen hv), fun hv ↦ ?_⟩
  have hrW : r ∈ (F.reverse.toWCC r).carrier := rfl
  have hvW : v ∈ (F.reverse.toWCC r).carrier := by
    rw [WCC.mem_carrier, toWCC_reverse_eq_iff]; exact WCC.mem_carrier.mp hv
  exact reflTransGen_reverse_iff.mp
    (IsOutForest.reflTransGen_of_isSource_of_mem_carrier h hrW (isSource_reverse_iff.mpr hr) hvW)

/-- The finite vertex set of `T^F_r`. -/
noncomputable def enteringTreeFinset [Fintype V] (F : Digraph V) (r : V) : Finset V :=
  @Finset.filter V (fun v ↦ ReflTransGen F.Adj v r) (Classical.decPred _) Finset.univ

lemma enteringTreeFinset_def [Fintype V] (F : Digraph V) (r : V) :
    F.enteringTreeFinset r =
      @Finset.filter V (fun v ↦ ReflTransGen F.Adj v r) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_enteringTreeFinset_iff [Fintype V] {F : Digraph V} {r v : V} :
    v ∈ F.enteringTreeFinset r ↔ ReflTransGen F.Adj v r := by
  simp [enteringTreeFinset_def]

@[simp] theorem coe_enteringTreeFinset [Fintype V] (F : Digraph V) (r : V) :
    (F.enteringTreeFinset r : Set V) = F.enteringTreeVerts r := by
  ext v; simp

theorem IsEnteringForest.biUnion_enteringTreeFinset [Fintype V] [DecidableEq V] {F : Digraph V}
    (h : F.IsEnteringForest) :
    F.enteringRootFinset.biUnion F.enteringTreeFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, mem_enteringRootFinset_iff, mem_enteringTreeFinset_iff,
    Finset.mem_univ, iff_true]
  obtain ⟨r, hr, -⟩ := h.existsUnique_root_reflTransGen v
  exact ⟨r, hr.1, hr.2⟩

theorem IsEnteringForest.pairwiseDisjoint_enteringTreeFinset [Fintype V] {F : Digraph V}
    (h : F.IsEnteringForest) :
    (F.enteringRootFinset : Set V).PairwiseDisjoint F.enteringTreeFinset := by
  intro r₁ hr₁ r₂ hr₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne (h.eq_root_of_mem_enteringTreeVerts
    (mem_enteringRootFinset_iff.mp (Finset.mem_coe.mp hr₁))
    (mem_enteringRootFinset_iff.mp (Finset.mem_coe.mp hr₂))
    (mem_enteringTreeFinset_iff.mp hv₁) (mem_enteringTreeFinset_iff.mp hv₂))

theorem IsEnteringForest.sum_card_enteringTreeFinset [Fintype V] {F : Digraph V}
    (h : F.IsEnteringForest) :
    ∑ r ∈ F.enteringRootFinset, (F.enteringTreeFinset r).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion h.pairwiseDisjoint_enteringTreeFinset,
    h.biUnion_enteringTreeFinset, Finset.card_univ]

/-- In a finite entering forest `F`, `F.arcCount + F.enteringRootFinset.card = Fintype.card V`. -/
theorem IsEnteringForest.arcCount_add_card_enteringRootFinset [Fintype V] {F : Digraph V}
    (h : F.IsEnteringForest) :
    F.arcCount + F.enteringRootFinset.card = Fintype.card V := by
  classical
  have hrev : F.reverse.IsRootedForest := by
    rw [isRootedForest_iff]
    exact ⟨⟨isOriented_reverse_iff.mpr h.isOriented,
      by simpa using h.isAcyclic_toSimpleGraphInclusive⟩,
      fun v ↦ by simpa [inNeighborSet_reverse] using h.outNeighborSet_subsingleton v⟩
  have harc := hrev.arcCount_eq_card_nonSources
  rw [arcCount_reverse] at harc
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun v : V ↦ F.IsSink v)
  have hconv₁ :
      (@Finset.filter V (fun v ↦ ¬ F.reverse.IsSource v) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun v ↦ ¬ F.IsSink v) := by
    ext v; simp [isSource_reverse_iff]
  have hconv₂ : F.enteringRootFinset = Finset.univ.filter (fun v ↦ F.IsSink v) := by
    ext v; simp
  rw [hconv₁] at harc
  rw [← harc, ← hconv₂, add_comm] at hpart
  simpa only [Finset.card_univ] using hpart

end RootsAndComponents

section EnteringTrees
variable {V : Type*}

/-- A digraph `T` is an entering tree if it is an entering forest whose inclusive underlying simple
graph is connected. -/
def IsEnteringTree (T : Digraph V) : Prop :=
  T.IsEnteringForest ∧ T.toSimpleGraphInclusive.Connected

lemma isEnteringTree_def (T : Digraph V) :
    T.IsEnteringTree = (T.IsEnteringForest ∧ T.toSimpleGraphInclusive.Connected) := rfl

@[grind =] theorem isEnteringTree_iff {T : Digraph V} :
    T.IsEnteringTree ↔ T.IsEnteringForest ∧ T.toSimpleGraphInclusive.Connected := .rfl

theorem IsEnteringTree.isEnteringForest {T : Digraph V} (h : T.IsEnteringTree) :
    T.IsEnteringForest := h.1

theorem IsEnteringTree.connected {T : Digraph V} (h : T.IsEnteringTree) :
    T.toSimpleGraphInclusive.Connected := h.2

theorem IsEnteringTree.nonempty {T : Digraph V} (h : T.IsEnteringTree) : Nonempty V :=
  h.2.nonempty

theorem IsEnteringTree.isTree_toSimpleGraphInclusive {T : Digraph V} (h : T.IsEnteringTree) :
    T.toSimpleGraphInclusive.IsTree :=
  ⟨h.2, h.1.isAcyclic_toSimpleGraphInclusive⟩

theorem IsEnteringTree.isOrientedTree {T : Digraph V} (h : T.IsEnteringTree) :
    T.IsOrientedTree :=
  ⟨h.1.isOriented, h.isTree_toSimpleGraphInclusive⟩

/-- An entering tree is equivalently an oriented tree whose out-neighborhoods are subsingletons. -/
theorem isEnteringTree_iff_isOrientedTree_and_outNeighborSet_subsingleton {T : Digraph V} :
    T.IsEnteringTree ↔ T.IsOrientedTree ∧ ∀ u : V, (T.outNeighborSet u).Subsingleton := by
  refine ⟨fun h ↦ ⟨h.isOrientedTree, h.1.outNeighborSet_subsingleton⟩, fun ⟨hot, hsub⟩ ↦ ?_⟩
  exact ⟨isEnteringForest_iff_isOrientedForest_and_subsingleton.mpr
    ⟨hot.isOrientedForest, hsub⟩, hot.connected_toSimpleGraphInclusive⟩

/-- In a finite entering tree `T`, `T.arcCount + 1 = Fintype.card V`. -/
theorem IsEnteringTree.arcCount_add_one_eq_card [Fintype V] {T : Digraph V}
    (h : T.IsEnteringTree) : T.arcCount + 1 = Fintype.card V :=
  h.isOrientedTree.arcCount_add_one_eq_card

/-- A digraph `T` is an entering tree rooted at `r` if `T` is an entering forest, `r` is a sink,
and every vertex reaches `r` along `T`. -/
def IsEnteringTreeAt (T : Digraph V) (r : V) : Prop :=
  T.IsEnteringForest ∧ T.IsSink r ∧ ∀ v : V, ReflTransGen T.Adj v r

lemma isEnteringTreeAt_def (T : Digraph V) (r : V) :
    T.IsEnteringTreeAt r =
      (T.IsEnteringForest ∧ T.IsSink r ∧ ∀ v : V, ReflTransGen T.Adj v r) := rfl

@[grind =] theorem isEnteringTreeAt_iff {T : Digraph V} {r : V} :
    T.IsEnteringTreeAt r ↔ T.IsEnteringForest ∧ T.IsSink r ∧ ∀ v : V, ReflTransGen T.Adj v r :=
  .rfl

theorem IsEnteringTreeAt.isEnteringTree {T : Digraph V} {r : V} (h : T.IsEnteringTreeAt r) :
    T.IsEnteringTree := by
  refine ⟨h.1, { preconnected := fun u v ↦ ?_, nonempty := ⟨r⟩ }⟩
  have hru : T.toWCC u = T.toWCC r := toWCC_eq_of_reflTransGen (h.2.2 u)
  have hrv : T.toWCC v = T.toWCC r := toWCC_eq_of_reflTransGen (h.2.2 v)
  exact toWCC_eq_iff_reachable.mp (hru.trans hrv.symm)

theorem IsEnteringTreeAt.eq_root {T : Digraph V} {r : V} (h : T.IsEnteringTreeAt r) {s : V}
    (hs : T.IsSink s) : s = r :=
  (hs.eq_of_reflTransGen (h.2.2 s)).symm

theorem IsEnteringTree.existsUnique_sink [Finite V] {T : Digraph V} (h : T.IsEnteringTree) :
    ∃! r : V, T.IsSink r ∧ ∀ v : V, ReflTransGen T.Adj v r := by
  have : Nonempty V := h.nonempty
  let v₀ : V := Classical.arbitrary V
  obtain ⟨r, ⟨hr, _⟩, _⟩ := h.1.existsUnique_root_reflTransGen v₀
  have hall : ∀ v : V, ReflTransGen T.Adj v r := fun v ↦ by
    have hvW : v ∈ (T.toWCC r).carrier := by
      rw [WCC.mem_carrier]
      exact toWCC_eq_iff_reachable.mpr (h.2.preconnected v r)
    exact (h.1.enteringTreeVerts_eq_wcc_carrier hr ▸ hvW : v ∈ T.enteringTreeVerts r)
  refine ⟨r, ⟨hr, hall⟩, fun s ⟨hs, _⟩ ↦ (hs.eq_of_reflTransGen (hall s)).symm⟩

/-- A finite digraph is an entering tree if and only if it is an entering tree rooted at some
vertex. -/
theorem isEnteringTree_iff_exists_isEnteringTreeAt [Finite V] {T : Digraph V} :
    T.IsEnteringTree ↔ ∃ r : V, T.IsEnteringTreeAt r :=
  ⟨fun h ↦ let ⟨r, hr, _⟩ := h.existsUnique_sink; ⟨r, h.1, hr⟩,
    fun ⟨_, hr⟩ ↦ hr.isEnteringTree⟩

theorem isEnteringTree_iff_isEnteringForest_and_card_enteringRootFinset [Fintype V]
    {T : Digraph V} :
    T.IsEnteringTree ↔ T.IsEnteringForest ∧ T.enteringRootFinset.card = 1 := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hf, hc⟩ ↦ ?_⟩
  · obtain ⟨r, hr, _⟩ := h.existsUnique_sink
    refine Finset.card_eq_one.mpr ⟨r, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hr.1], ?_⟩⟩
    intro s hs
    exact ((mem_enteringRootFinset_iff.mp hs).eq_of_reflTransGen (hr.2 s)).symm
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
    have hrs : T.IsSink r := by
      have : r ∈ T.enteringRootFinset := hr ▸ Finset.mem_singleton_self r
      simpa using this
    have hall : ∀ v : V, ReflTransGen T.Adj v r := fun v ↦ by
      obtain ⟨s, hs, _⟩ := hf.existsUnique_root_reflTransGen v
      have hsr : s = r := Finset.mem_singleton.mp (hr ▸ mem_enteringRootFinset_iff.mpr hs.1)
      exact hsr ▸ hs.2
    exact IsEnteringTreeAt.isEnteringTree ⟨hf, hrs, hall⟩

end EnteringTrees

section CutsAndReplacement
variable {V : Type*}

/-- The incoming exterior neighborhood $\mathcal{N}^{\mathrm{in}}_S(D)$: vertices outside `S`
having an arc into `S`. -/
def inCutSet (D : Digraph V) (S : Set V) : Set V := {u | u ∉ S ∧ ∃ v ∈ S, D.Adj u v}

lemma inCutSet_def (D : Digraph V) (S : Set V) :
    D.inCutSet S = {u | u ∉ S ∧ ∃ v ∈ S, D.Adj u v} := rfl

@[simp, grind =] theorem mem_inCutSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.inCutSet S ↔ u ∉ S ∧ ∃ v ∈ S, D.Adj u v := .rfl

/-- The outgoing exterior neighborhood $\mathcal{N}^{\mathrm{out}}_S(D)$: vertices outside `S`
entered by an arc from `S`. -/
def outCutSet (D : Digraph V) (S : Set V) : Set V := {v | v ∉ S ∧ ∃ u ∈ S, D.Adj u v}

lemma outCutSet_def (D : Digraph V) (S : Set V) :
    D.outCutSet S = {v | v ∉ S ∧ ∃ u ∈ S, D.Adj u v} := rfl

@[simp, grind =] theorem mem_outCutSet_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ D.outCutSet S ↔ v ∉ S ∧ ∃ u ∈ S, D.Adj u v := .rfl

/-- Arc replacement $F^G_{\uparrow S}$: replaces outgoing arcs from vertices in `S` with those in
`G`, keeping outgoing arcs from vertices outside `S` as in `F`. -/
def replaceOutArcs (F G : Digraph V) (S : Set V) : Digraph V where
  Adj u v := (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v)

lemma replaceOutArcs_def (F G : Digraph V) (S : Set V) :
    F.replaceOutArcs G S = ⟨fun u v ↦ (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v)⟩ := rfl

@[simp, grind =] theorem replaceOutArcs_adj (F G : Digraph V) (S : Set V) (u v : V) :
    (F.replaceOutArcs G S).Adj u v ↔ (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v) := .rfl

@[simp] theorem replaceOutArcs_self (F : Digraph V) (S : Set V) :
    F.replaceOutArcs F S = F := by
  ext u v; simp only [replaceOutArcs_adj]; tauto

@[simp] theorem replaceOutArcs_empty (F G : Digraph V) : F.replaceOutArcs G ∅ = F := by
  ext u v; simp

@[simp] theorem replaceOutArcs_univ (F G : Digraph V) : F.replaceOutArcs G Set.univ = G := by
  ext u v; simp

theorem replaceOutArcs_le_sup (F G : Digraph V) (S : Set V) : F.replaceOutArcs G S ≤ F ⊔ G := by
  intro u v huv
  rcases (replaceOutArcs_adj F G S u v).mp huv with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- Sink characterization under arc replacement `F.replaceOutArcs G S`. -/
@[simp] theorem isSink_replaceOutArcs_iff {F G : Digraph V} {S : Set V} {u : V} :
    (F.replaceOutArcs G S).IsSink u ↔ (u ∈ S ∧ G.IsSink u) ∨ (u ∉ S ∧ F.IsSink u) := by
  by_cases hu : u ∈ S
  · simp [isSink_iff, hu]
  · simp [isSink_iff, hu]

/-- No arc of `F` enters the component vertex set `F.enteringTreeVerts r` from outside. -/
theorem inCutSet_enteringTreeVerts_eq_empty (F : Digraph V) (r : V) :
    F.inCutSet (F.enteringTreeVerts r) = ∅ := by
  ext u
  simp only [mem_inCutSet_iff, mem_enteringTreeVerts_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hu v hv huv
  exact hu (.head huv hv)

/-- No arc of an entering forest `F` leaves a root component `F.enteringTreeVerts r`. -/
theorem IsEnteringForest.outCutSet_enteringTreeVerts_eq_empty {F : Digraph V}
    (h : F.IsEnteringForest) {r : V} (hr : F.IsSink r) :
    F.outCutSet (F.enteringTreeVerts r) = ∅ := by
  ext v
  simp only [mem_outCutSet_iff, mem_enteringTreeVerts_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hv u hu huv
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨w, huw, hwr⟩
  · exact (hr v huv).elim
  · exact hv (h.eq_of_adj_left huv huw ▸ hwr)

private lemma reflTransGen_of_closed_step {H G : Digraph V} {S : Set V}
    (hclosed : ∀ {u v : V}, u ∈ S → H.Adj u v → v ∈ S ∧ G.Adj u v)
    {a b : V} (ha : a ∈ S) (h : ReflTransGen H.Adj a b) :
    b ∈ S ∧ ReflTransGen G.Adj a b := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨hd, hcdG⟩ := hclosed ih.1 hcd
    exact ⟨hd, ih.2.tail hcdG⟩

private lemma reflTransGen_of_backward_step {H G : Digraph V} {S : Set V}
    (hback : ∀ {u v : V}, v ∈ S → H.Adj u v → u ∈ S ∧ G.Adj u v)
    {a b : V} (hb : b ∈ S) (h : ReflTransGen H.Adj a b) :
    a ∈ S ∧ ReflTransGen G.Adj a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hb, .refl⟩
  | @head c d hcd _ ih =>
    obtain ⟨hd, hdx⟩ := ih
    obtain ⟨hc, hcdG⟩ := hback hd hcd
    exact ⟨hc, .head hcdG hdx⟩

private lemma transGen_of_backward_step {H G : Digraph V} {S : Set V}
    (hback : ∀ {u v : V}, v ∈ S → H.Adj u v → u ∈ S ∧ G.Adj u v)
    {x : V} (hx : x ∈ S) (h : TransGen H.Adj x x) : TransGen G.Adj x x := by
  obtain ⟨c, hxc, hcx⟩ := TransGen.head'_iff.mp h
  obtain ⟨hc, hcxG⟩ := reflTransGen_of_backward_step hback hx hcx
  obtain ⟨_, hxcG⟩ := hback hc hxc
  exact .head' hxcG hcxG

private lemma transGen_of_closed_step {H F : Digraph V} {S : Set V}
    (hclosed : ∀ {u v : V}, u ∈ S → H.Adj u v → v ∈ S ∧ F.Adj u v)
    {x : V} (hx : x ∈ S) (h : TransGen H.Adj x x) : TransGen F.Adj x x := by
  obtain ⟨c, hxc, hcx⟩ := TransGen.head'_iff.mp h
  obtain ⟨hc, hxcF⟩ := hclosed hx hxc
  obtain ⟨_, hcxF⟩ := reflTransGen_of_closed_step hclosed hc hcx
  exact .head' hxcF hcxF

/-- **Forest preservation under arc replacement**: if `F` and `G` are entering forests on `V`
and no arc of `F` enters `D`, then `F.replaceOutArcs G D` is an entering forest. -/
theorem IsEnteringForest.replaceOutArcs {F G : Digraph V} (hF : F.IsEnteringForest)
    (hG : G.IsEnteringForest) {D : Set V} (hin : F.inCutSet D = ∅) :
    (F.replaceOutArcs G D).IsEnteringForest := by
  let H := F.replaceOutArcs G D
  rw [isEnteringForest_iff]
  refine ⟨fun x hx ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · have hback : ∀ {u v : V}, v ∈ D → H.Adj u v → u ∈ D ∧ G.Adj u v := by
      intro u v hv huv
      by_cases hu : u ∈ D
      · exact ⟨hu, ((replaceOutArcs_adj F G D u v).mp huv).elim (·.2) (fun h ↦ (h.1 hu).elim)⟩
      · have huF : F.Adj u v :=
          ((replaceOutArcs_adj F G D u v).mp huv).elim (fun h ↦ (hu h.1).elim) (·.2)
        have hmem : u ∈ F.inCutSet D := ⟨hu, v, hv, huF⟩
        rw [hin] at hmem; exact hmem.elim
    have hclosed : ∀ {u v : V}, u ∉ D → H.Adj u v → v ∉ D ∧ F.Adj u v := by
      intro u v hu huv
      have huF : F.Adj u v :=
        ((replaceOutArcs_adj F G D u v).mp huv).elim (fun h ↦ (hu h.1).elim) (·.2)
      refine ⟨fun hv ↦ ?_, huF⟩
      have hmem : u ∈ F.inCutSet D := ⟨hu, v, hv, huF⟩
      rw [hin] at hmem; exact hmem
    by_cases hxD : x ∈ D
    · exact hG.isAcyclic x (transGen_of_backward_step hback hxD hx)
    · exact hF.isAcyclic x (transGen_of_closed_step (S := Dᶜ) hclosed hxD hx)
  · by_cases hu : u ∈ D
    · exact hG.eq_of_adj_left
        (((replaceOutArcs_adj F G D u v₁).mp h₁).elim (·.2) (fun h ↦ (h.1 hu).elim))
        (((replaceOutArcs_adj F G D u v₂).mp h₂).elim (·.2) (fun h ↦ (h.1 hu).elim))
    · exact hF.eq_of_adj_left
        (((replaceOutArcs_adj F G D u v₁).mp h₁).elim (fun h ↦ (hu h.1).elim) (·.2))
        (((replaceOutArcs_adj F G D u v₂).mp h₂).elim (fun h ↦ (hu h.1).elim) (·.2))

private lemma reflTransGen_mem_of_notMem_outCut {H G : Digraph V} {S D : Set V}
    (hH_in : ∀ {u v : V}, v ∈ S → H.Adj u v → u ∈ S)
    (hHG : ∀ {u v : V}, u ∈ D → H.Adj u v → G.Adj u v)
    (hout : ∀ {u v : V}, u ∈ D → G.Adj u v → v ∉ D → v ∉ S)
    {x : V} (hxS : x ∈ S) {a b : V} (ha : a ∈ D) (hab : ReflTransGen H.Adj a b)
    (hbx : ReflTransGen H.Adj b x) : b ∈ D ∧ ReflTransGen G.Adj a b := by
  induction hab with
  | refl => exact ⟨ha, .refl⟩
  | @tail c d _ hcd ih =>
    have hc := ih (hbx.head hcd)
    have hdS : d ∈ S := (reflTransGen_of_backward_step (G := H)
      (fun hv huv ↦ ⟨hH_in hv huv, huv⟩) hxS hbx).1
    have hcdG : G.Adj c d := hHG hc.1 hcd
    have hdD : d ∈ D := by_contra fun hdnot ↦ hout hc.1 hcdG hdnot hdS
    exact ⟨hdD, hc.2.tail hcdG⟩

/-- **Two-way forest preservation under component-cut replacement**: if `F` and `G` are entering
forests with vertices `rF` and `rG` (in particular, roots), and
`D ⊆ V(T^F_{rF}) ∩ V(T^G_{rG})` satisfies `G.inCutSet D = ∅` and
`G.outCutSet D ⊆ V(T^G_{rG}) \ V(T^F_{rF})`, then both `F.replaceOutArcs G D` and
`G.replaceOutArcs F D` are entering forests. -/
theorem IsEnteringForest.replaceOutArcs_pair {F G : Digraph V} (hF : F.IsEnteringForest)
    (hG : G.IsEnteringForest) {rF rG : V} {D : Set V}
    (hD : D ⊆ F.enteringTreeVerts rF ∩ G.enteringTreeVerts rG)
    (hin : G.inCutSet D = ∅)
    (hout : G.outCutSet D ⊆ G.enteringTreeVerts rG \ F.enteringTreeVerts rF) :
    (F.replaceOutArcs G D).IsEnteringForest ∧ (G.replaceOutArcs F D).IsEnteringForest := by
  refine ⟨?_, hG.replaceOutArcs hF hin⟩
  let H := F.replaceOutArcs G D
  let SF := F.enteringTreeVerts rF
  have hDSF : D ⊆ SF := fun _ hx ↦ (hD hx).1
  have hH_in : ∀ {u v : V}, v ∈ SF → H.Adj u v → u ∈ SF := by
    intro u v hv huv
    by_cases hu : u ∈ SF
    · exact hu
    · have huD : u ∉ D := fun h ↦ hu (hDSF h)
      have huF : F.Adj u v :=
        ((replaceOutArcs_adj F G D u v).mp huv).elim (fun h ↦ (huD h.1).elim) (·.2)
      exact .head huF hv
  have hHG : ∀ {u v : V}, u ∈ D → H.Adj u v → G.Adj u v := fun {_ _} hu huv ↦
    ((replaceOutArcs_adj F G D _ _).mp huv).elim (·.2) (fun h ↦ (h.1 hu).elim)
  have hHF : ∀ {u v : V}, u ∉ D → H.Adj u v → F.Adj u v := fun {_ _} hu huv ↦
    ((replaceOutArcs_adj F G D _ _).mp huv).elim (fun h ↦ (hu h.1).elim) (·.2)
  have houtSF : ∀ {u v : V}, u ∈ D → G.Adj u v → v ∉ D → v ∉ SF := fun {_ _} hu huv hvnot ↦
    (hout ⟨hvnot, _, hu, huv⟩).2
  rw [isEnteringForest_iff]
  refine ⟨fun x hx ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · by_cases hxD : x ∈ D
    · obtain ⟨c, hxc, hcx⟩ := TransGen.head'_iff.mp hx
      have hcS := reflTransGen_mem_of_notMem_outCut hH_in hHG houtSF (hDSF hxD) hxD
        (.single hxc) hcx
      obtain ⟨_, hc_to_x⟩ := reflTransGen_mem_of_notMem_outCut hH_in hHG houtSF (hDSF hxD)
        hcS.1 hcx .refl
      exact hG.isAcyclic x (.head' (hHG hxD hxc) hc_to_x)
    · have havoid : ∀ {y : V}, ReflTransGen H.Adj x y → ReflTransGen H.Adj y x → y ∉ D := by
        intro y hxy hyx hyD
        have hstep_out : ∀ {a b : V}, a ∈ D → ReflTransGen H.Adj a b → b ∉ D →
            ∃ w ∉ SF, ReflTransGen H.Adj w b := by
          intro a b ha hab hb
          induction hab with
          | refl => exact absurd ha hb
          | @tail c d _ hcd ih =>
            by_cases hcD : c ∈ D
            · exact ⟨d, houtSF hcD (hHG hcD hcd) hb, .refl⟩
            · obtain ⟨w, hwS, hwc⟩ := ih hcD
              exact ⟨w, hwS, hwc.tail hcd⟩
        obtain ⟨w, hwS, hwx⟩ := hstep_out hyD hyx hxD
        exact hwS (reflTransGen_of_backward_step (G := H)
          (fun hv huv ↦ ⟨hH_in hv huv, huv⟩) (hDSF hyD) (hwx.trans hxy)).1
      obtain ⟨c, hxc, hcx⟩ := TransGen.head'_iff.mp hx
      have hFwalk : ∀ {a b : V}, ReflTransGen H.Adj x a → ReflTransGen H.Adj b x →
          ReflTransGen H.Adj a b → ReflTransGen F.Adj a b := by
        intro a b hxa hbx hab
        induction hab with
        | refl => exact .refl
        | @tail c d hcd_pre hcd ih =>
          have hcd_not : c ∉ D := havoid (hxa.trans hcd_pre) (hbx.head hcd)
          exact (ih (hbx.head hcd)).tail (hHF hcd_not hcd)
      exact hF.isAcyclic x (.head' (hHF hxD hxc) (hFwalk (.single hxc) .refl hcx))
  · by_cases hu : u ∈ D
    · exact hG.eq_of_adj_left (hHG hu h₁) (hHG hu h₂)
    · exact hF.eq_of_adj_left (hHF hu h₁) (hHF hu h₂)

end CutsAndReplacement

section SubsetTrees
variable {V : Type*}

/-- Vertex-restricted subdigraph $D|_S$ on `V`, keeping only arcs with both endpoints in `S`. -/
def restrictVerts (D : Digraph V) (S : Set V) : Digraph V where
  Adj u v := D.Adj u v ∧ u ∈ S ∧ v ∈ S

lemma restrictVerts_def (D : Digraph V) (S : Set V) :
    D.restrictVerts S = ⟨fun u v ↦ D.Adj u v ∧ u ∈ S ∧ v ∈ S⟩ := rfl

@[simp, grind =] theorem restrictVerts_adj (D : Digraph V) (S : Set V) (u v : V) :
    (D.restrictVerts S).Adj u v ↔ D.Adj u v ∧ u ∈ S ∧ v ∈ S := .rfl

theorem restrictVerts_le (D : Digraph V) (S : Set V) : D.restrictVerts S ≤ D :=
  fun _ _ h ↦ h.1

@[simp] theorem restrictVerts_univ (D : Digraph V) : D.restrictVerts Set.univ = D := by
  ext; simp

@[simp] theorem restrictVerts_empty (D : Digraph V) : D.restrictVerts ∅ = ⊥ := by
  ext; simp

@[simp] theorem restrictVerts_bot (S : Set V) : (⊥ : Digraph V).restrictVerts S = ⊥ := by
  ext; simp

@[simp] theorem restrictVerts_reverse (D : Digraph V) (S : Set V) :
    (D.restrictVerts S).reverse = D.reverse.restrictVerts S := by
  ext; simp [and_comm]

theorem IsEnteringForest.restrictVerts {F : Digraph V} (h : F.IsEnteringForest) (S : Set V) :
    (F.restrictVerts S).IsEnteringForest :=
  h.anti (F.restrictVerts_le S)

/-- A digraph `T` is supported on `S` if both endpoints of every arc lie in `S`. -/
def SupportedOn (T : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, T.Adj u v → u ∈ S ∧ v ∈ S

lemma supportedOn_def (T : Digraph V) (S : Set V) :
    T.SupportedOn S ↔ ∀ ⦃u v : V⦄, T.Adj u v → u ∈ S ∧ v ∈ S := Iff.rfl

@[simp] theorem supportedOn_restrictVerts (D : Digraph V) (S : Set V) :
    (D.restrictVerts S).SupportedOn S := fun _ _ h ↦ h.2

theorem SupportedOn.restrictVerts_eq {T : Digraph V} {S : Set V} (h : T.SupportedOn S) :
    T.restrictVerts S = T := by
  ext u v; exact ⟨(·.1), fun huv ↦ ⟨huv, h huv⟩⟩

theorem SupportedOn.mono {T : Digraph V} {S₁ S₂ : Set V} (h : T.SupportedOn S₁) (hS : S₁ ⊆ S₂) :
    T.SupportedOn S₂ := fun _ _ huv ↦ ⟨hS (h huv).1, hS (h huv).2⟩

/-- `T` is an entering tree of `D` on vertex subset `S` rooted at `q`
(`T ∈ \mathcal{T}^{\bullet q}_S`). -/
def IsEnteringTreeOn (D : Digraph V) (S : Set V) (q : V) (T : Digraph V) : Prop :=
  T ≤ D ∧ T.SupportedOn S ∧ T.IsEnteringForest ∧ q ∈ S ∧ T.IsSink q ∧
    ∀ x ∈ S, ReflTransGen T.Adj x q

lemma isEnteringTreeOn_def (D : Digraph V) (S : Set V) (q : V) (T : Digraph V) :
    D.IsEnteringTreeOn S q T ↔
      T ≤ D ∧ T.SupportedOn S ∧ T.IsEnteringForest ∧ q ∈ S ∧ T.IsSink q ∧
        ∀ x ∈ S, ReflTransGen T.Adj x q := Iff.rfl

theorem IsEnteringTreeOn.le {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) : T ≤ D := h.1

theorem IsEnteringTreeOn.supportedOn {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) : T.SupportedOn S := h.2.1

theorem IsEnteringTreeOn.isEnteringForest {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) : T.IsEnteringForest := h.2.2.1

theorem IsEnteringTreeOn.root_mem {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) : q ∈ S := h.2.2.2.1

theorem IsEnteringTreeOn.isSink {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) : T.IsSink q := h.2.2.2.2.1

theorem IsEnteringTreeOn.reaches {D : Digraph V} {S : Set V} {q : V} {T : Digraph V}
    (h : D.IsEnteringTreeOn S q T) {x : V} (hx : x ∈ S) : ReflTransGen T.Adj x q :=
  h.2.2.2.2.2 x hx

theorem IsEnteringTreeOn.induce_isEnteringTreeAt {D : Digraph V} {S : Set V} {q : V}
    {T : Digraph V} (h : D.IsEnteringTreeOn S q T) :
    (T.induce S).IsEnteringTreeAt ⟨q, h.root_mem⟩ := by
  refine ⟨h.isEnteringForest.induce S, fun ⟨w, _⟩ hw ↦ h.isSink w (induce_adj.mp hw),
    fun ⟨x, hx⟩ ↦ ?_⟩
  have hlift : ∀ {a b : V}, ReflTransGen T.Adj a b → (ha : a ∈ S) → (hb : b ∈ S) →
      ReflTransGen (T.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; cases Subsingleton.elim (α := a ∈ S) ha hb; exact .refl
    | @tail c d _ hcd ih =>
      intro ha hd
      have hc := (h.supportedOn hcd).1
      exact (ih ha hc).tail (induce_adj.mpr hcd)
  exact hlift (h.reaches hx) hx h.root_mem

theorem isEnteringTreeOn_iff_induce {D : Digraph V} {S : Set V} {q : V} {T : Digraph V} :
    D.IsEnteringTreeOn S q T ↔
      T ≤ D ∧ T.SupportedOn S ∧ ∃ hq : q ∈ S, (T.induce S).IsEnteringTreeAt ⟨q, hq⟩ := by
  refine ⟨fun h ↦ ⟨h.le, h.supportedOn, h.root_mem, h.induce_isEnteringTreeAt⟩, ?_⟩
  rintro ⟨hle, hsupp, hq, hind⟩
  refine ⟨hle, hsupp, ?_, hq, ?_, ?_⟩
  · rw [isEnteringForest_iff]
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · have hmap : ∀ {a b : V}, TransGen T.Adj a b → a ∈ S →
          ∃ ha hb, TransGen (T.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab ha
        induction hab with
        | single hadj => exact ⟨ha, (hsupp hadj).2, .single (induce_adj.mpr hadj)⟩
        | @tail c d _ hcd ih =>
          obtain ⟨_, hc, hcd'⟩ := ih
          exact ⟨ha, (hsupp hcd).2, hcd'.tail (induce_adj.mpr hcd)⟩
      obtain ⟨c, hvc, _⟩ := TransGen.head'_iff.mp hv
      obtain ⟨ha, hb, htr⟩ := hmap hv (hsupp hvc).1
      cases Subsingleton.elim ha hb
      exact hind.1.isAcyclic ⟨v, ha⟩ htr
    · have hu := (hsupp h₁).1
      exact congrArg Subtype.val (hind.1.eq_of_adj_left (u := ⟨u, hu⟩) (v₁ := ⟨v₁, (hsupp h₁).2⟩)
        (v₂ := ⟨v₂, (hsupp h₂).2⟩) (induce_adj.mpr h₁) (induce_adj.mpr h₂))
  · intro w hw
    exact hind.2.1 ⟨w, (hsupp hw).2⟩ (induce_adj.mpr hw)
  · intro x hx
    have hmap : ∀ {a b : S}, ReflTransGen (T.induce S).Adj a b →
        ReflTransGen T.Adj a.val b.val := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (induce_adj.mp hadj)
    exact hmap (hind.2.2 ⟨x, hx⟩)

theorem IsEnteringForest.isEnteringTreeOn_enteringTreeVerts {F : Digraph V}
    (h : F.IsEnteringForest) {r : V} (hr : F.IsSink r) :
    F.IsEnteringTreeOn (F.enteringTreeVerts r) r (F.restrictVerts (F.enteringTreeVerts r)) := by
  refine ⟨F.restrictVerts_le _, supportedOn_restrictVerts _ _, h.restrictVerts _,
    self_mem_enteringTreeVerts F r, fun w hw ↦ hr w hw.1, fun x hx ↦ ?_⟩
  have hwalk : ∀ {a b : V}, ReflTransGen F.Adj a b → b ∈ F.enteringTreeVerts r →
      ReflTransGen (F.restrictVerts (F.enteringTreeVerts r)).Adj a b := by
    intro a b hab hb
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head c d hcd hdb ih =>
      have hd : d ∈ F.enteringTreeVerts r := hdb.trans hb
      have hc : c ∈ F.enteringTreeVerts r := .head hcd hd
      exact .head ⟨hcd, hc, hd⟩ ih
  exact hwalk hx (self_mem_enteringTreeVerts F r)

end SubsetTrees

end Digraph

namespace SimpleGraph

section UndirTreesAndOrientation
variable {V : Type*}

/-- Vertex-restricted simple graph $G|_S$ on `V`. -/
def restrictVerts (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

lemma restrictVerts_def (G : SimpleGraph V) (S : Set V) :
    G.restrictVerts S = ⟨fun u v ↦ G.Adj u v ∧ u ∈ S ∧ v ∈ S,
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩, ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩⟩ := rfl

@[simp, grind =] theorem restrictVerts_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (G.restrictVerts S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := .rfl

/-- A simple graph `U` is supported on `S` if both endpoints of every edge lie in `S`. -/
def SupportedOn (U : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, U.Adj u v → u ∈ S ∧ v ∈ S

lemma supportedOn_def (U : SimpleGraph V) (S : Set V) :
    U.SupportedOn S ↔ ∀ ⦃u v : V⦄, U.Adj u v → u ∈ S ∧ v ∈ S := Iff.rfl

@[simp] theorem supportedOn_restrictVerts (G : SimpleGraph V) (S : Set V) :
    (G.restrictVerts S).SupportedOn S := fun _ _ h ↦ h.2

theorem SupportedOn.restrictVerts_eq {U : SimpleGraph V} {S : Set V} (h : U.SupportedOn S) :
    U.restrictVerts S = U := by
  ext u v; exact ⟨(·.1), fun huv ↦ ⟨huv, h huv⟩⟩

/-- An undirected tree `U` of `G` on vertex subset `S` (`U ∈ \textsc{T}_S`). -/
def IsUndirTreeOn (G : SimpleGraph V) (S : Set V) (U : SimpleGraph V) : Prop :=
  U ≤ G ∧ U.SupportedOn S ∧ S.Nonempty ∧ (U.induce S).IsTree

lemma isUndirTreeOn_def (G : SimpleGraph V) (S : Set V) (U : SimpleGraph V) :
    G.IsUndirTreeOn S U ↔ U ≤ G ∧ U.SupportedOn S ∧ S.Nonempty ∧ (U.induce S).IsTree := Iff.rfl

/-- Canonical orientation of an undirected tree `U` toward root `q`: arc `u → v` iff `U.Adj u v`
and `U.dist q v + 1 = U.dist q u`. -/
noncomputable def orientToRoot (U : SimpleGraph V) (q : V) : Digraph V where
  Adj u v := U.Adj u v ∧ U.dist q v + 1 = U.dist q u

lemma orientToRoot_def (U : SimpleGraph V) (q : V) :
    U.orientToRoot q = ⟨fun u v ↦ U.Adj u v ∧ U.dist q v + 1 = U.dist q u⟩ := rfl

@[simp, grind =] theorem orientToRoot_adj (U : SimpleGraph V) (q u v : V) :
    (U.orientToRoot q).Adj u v ↔ U.Adj u v ∧ U.dist q v + 1 = U.dist q u := .rfl

theorem isSink_orientToRoot (U : SimpleGraph V) (q : V) : (U.orientToRoot q).IsSink q := by
  intro v ⟨_, hdist⟩
  rw [SimpleGraph.dist_self] at hdist
  omega

theorem isOriented_orientToRoot (U : SimpleGraph V) (q : V) :
    (U.orientToRoot q).IsOriented := by
  intro u v ⟨_, h₁⟩ ⟨_, h₂⟩
  omega

/-- Forgetting the orientation of `U.orientToRoot q` recovers `U`. -/
theorem toSimpleGraphInclusive_orientToRoot {U : SimpleGraph V} (hU : U.IsTree) (q : V) :
    (U.orientToRoot q).toSimpleGraphInclusive = U := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientToRoot_adj]
  refine ⟨fun h ↦ h.2.elim (·.1) (fun h' ↦ h'.1.symm), fun huv ↦ ⟨huv.ne, ?_⟩⟩
  rcases hU.dist_eq_dist_add_one_of_adj q huv with h | h
  · exact Or.inl ⟨huv, h.symm⟩
  · exact Or.inr ⟨huv.symm, h.symm⟩

private lemma not_mem_support_of_dist_le {U : SimpleGraph V} {q v u : V}
    {p : U.Walk v q} (hp : p.length = U.dist q v) (hdist : U.dist q v < U.dist q u) :
    u ∉ p.support := by
  intro hu
  classical
  have hle := U.dist_le (p.dropUntil u hu)
  have hlen := p.length_dropUntil_le_length hu
  rw [U.dist_comm (u := q) (v := u)] at hdist
  omega

/-- Orienting an undirected tree `U` toward `q` produces an entering tree rooted at `q`. -/
theorem isEnteringTreeAt_orientToRoot {U : SimpleGraph V} (hU : U.IsTree) (q : V) :
    (U.orientToRoot q).IsEnteringTreeAt q := by
  have horient : (U.orientToRoot q).IsOriented := isOriented_orientToRoot U q
  have hsg : (U.orientToRoot q).toSimpleGraphInclusive = U :=
    toSimpleGraphInclusive_orientToRoot hU q
  have hsub : ∀ u : V, ((U.orientToRoot q).outNeighborSet u).Subsingleton := by
    intro u v₁ h₁ v₂ h₂
    obtain ⟨hadj₁, hd₁⟩ := h₁
    obtain ⟨hadj₂, hd₂⟩ := h₂
    obtain ⟨p₁, hp₁, hlen₁⟩ := (hU.connected v₁ q).exists_path_of_dist
    obtain ⟨p₂, hp₂, hlen₂⟩ := (hU.connected v₂ q).exists_path_of_dist
    rw [U.dist_comm (u := v₁) (v := q)] at hlen₁
    rw [U.dist_comm (u := v₂) (v := q)] at hlen₂
    have hu₁ : u ∉ p₁.support := not_mem_support_of_dist_le hlen₁ (by omega)
    have hu₂ : u ∉ p₂.support := not_mem_support_of_dist_le hlen₂ (by omega)
    have hq₁ : (Walk.cons hadj₁ p₁).IsPath := (Walk.cons_isPath_iff hadj₁ p₁).mpr ⟨hp₁, hu₁⟩
    have hq₂ : (Walk.cons hadj₂ p₂).IsPath := (Walk.cons_isPath_iff hadj₂ p₂).mpr ⟨hp₂, hu₂⟩
    have heq := (hU.existsUnique_path u q).unique hq₁ hq₂
    simpa using congrArg Walk.snd heq
  have hacyc : (U.orientToRoot q).toSimpleGraphInclusive.IsAcyclic := by
    rw [hsg]; exact hU.isAcyclic
  have hf : (U.orientToRoot q).IsEnteringForest :=
    Digraph.isEnteringForest_iff_isOrientedForest_and_subsingleton.mpr
      ⟨⟨horient, hacyc⟩, hsub⟩
  have hreach : ∀ n : ℕ, ∀ v : V, U.dist q v = n → ReflTransGen (U.orientToRoot q).Adj v q := by
    intro n
    induction n with
    | zero =>
      intro v hv0
      have hqv : q = v := (hU.connected q v).dist_eq_zero_iff.mp hv0
      exact hqv ▸ .refl
    | succ m ih =>
      intro v hvm
      obtain ⟨p, _, hlen⟩ := (hU.connected v q).exists_path_of_dist
      rw [U.dist_comm (u := v) (v := q), hvm] at hlen
      cases p with
      | nil => simp at hlen
      | @cons _ w _ hadj p' =>
        have hdist_w : U.dist q w = m := by
          have h1 : U.dist q w ≤ m := by
            rw [U.dist_comm (u := q) (v := w)]
            have := U.dist_le p'
            simp only [Walk.length_cons] at hlen
            omega
          rcases hU.dist_eq_dist_add_one_of_adj q hadj with h | h <;> omega
        exact .head ⟨hadj, by omega⟩ (ih w hdist_w)
  exact ⟨hf, isSink_orientToRoot U q, fun v ↦ hreach (U.dist q v) v rfl⟩

/-- Reorienting an entering tree `T` rooted at `q` via its inclusive underlying simple graph
recovers `T` identically. -/
theorem orientToRoot_toSimpleGraphInclusive {T : Digraph V} {q : V}
    (hT : T.IsEnteringTreeAt q) :
    T.toSimpleGraphInclusive.orientToRoot q = T := by
  let G := T.toSimpleGraphInclusive
  have htree : G.IsTree := hT.isEnteringTree.isTree_toSimpleGraphInclusive
  have hdist_step : ∀ n : ℕ, ∀ u : V, G.dist q u = n →
      ∀ v : V, T.Adj u v → G.dist q v + 1 = G.dist q u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hdist v huv
      cases n with
      | zero =>
        have hqu : q = u := (htree.connected q u).dist_eq_zero_iff.mp hdist
        exact (hT.2.1 v (hqu ▸ huv)).elim
      | succ m =>
        obtain ⟨p, _, hlen⟩ := (htree.connected u q).exists_path_of_dist
        rw [G.dist_comm (u := u) (v := q), hdist] at hlen
        cases p with
        | nil => simp at hlen
        | @cons _ w _ hadj p' =>
          have hw_dist : G.dist q w = m := by
            have h1 : G.dist q w ≤ m := by
              rw [G.dist_comm (u := q) (v := w)]
              have := G.dist_le p'
              simp only [Walk.length_cons] at hlen
              omega
            rcases htree.dist_eq_dist_add_one_of_adj q hadj with h | h <;> omega
          have hTor : T.Adj u w ∨ T.Adj w u := by
            simp only [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
            exact hadj.2
          have huw : T.Adj u w := hTor.resolve_right fun hwu ↦ by
            have := ih m (Nat.lt_succ_self m) w hw_dist u hwu
            omega
          rw [hT.1.eq_of_adj_left huv huw, hw_dist, hdist]
  have hle : T ≤ G.orientToRoot q := fun u v huv ↦
    ⟨⟨hT.1.isLoopless.ne_of_adj huv, .inl huv⟩, hdist_step (G.dist q u) u rfl v huv⟩
  refine le_antisymm ?_ hle
  intro u v ⟨hadj, hdv⟩
  have hTor : T.Adj u v ∨ T.Adj v u := by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    exact hadj.2
  exact hTor.resolve_right fun hvu ↦
    (isOriented_orientToRoot G q ⟨hadj, hdv⟩ (hle hvu)).elim

/-- Lift an entering tree on `↥S` back to a `Digraph V` supported on `S`. -/
def liftDigraph (S : Set V) (T : Digraph S) : Digraph V where
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, T.Adj ⟨u, hu⟩ ⟨v, hv⟩

lemma liftDigraph_def (S : Set V) (T : Digraph S) :
    liftDigraph S T = ⟨fun u v ↦ ∃ hu : u ∈ S, ∃ hv : v ∈ S, T.Adj ⟨u, hu⟩ ⟨v, hv⟩⟩ := rfl

@[simp, grind =] theorem liftDigraph_adj (S : Set V) (T : Digraph S) (u v : V) :
    (liftDigraph S T).Adj u v ↔ ∃ hu : u ∈ S, ∃ hv : v ∈ S, T.Adj ⟨u, hu⟩ ⟨v, hv⟩ := .rfl

/-- Canonical orientation of an undirected tree `U` supported on `S` toward `q ∈ S`, lifted to
`Digraph V`. -/
noncomputable def orientToRootOn (U : SimpleGraph V) (S : Set V) {q : V} (hq : q ∈ S) :
    Digraph V :=
  liftDigraph S ((U.induce S).orientToRoot ⟨q, hq⟩)

lemma orientToRootOn_def (U : SimpleGraph V) (S : Set V) {q : V} (hq : q ∈ S) :
    orientToRootOn U S hq = liftDigraph S ((U.induce S).orientToRoot ⟨q, hq⟩) := rfl

/-- Forgetting the orientation of `orientToRootOn U S hq` recovers `U`. -/
theorem toSimpleGraphInclusive_orientToRootOn {G U : SimpleGraph V} {S : Set V}
    (hU : G.IsUndirTreeOn S U) {q : V} (hq : q ∈ S) :
    (orientToRootOn U S hq).toSimpleGraphInclusive = U := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientToRootOn_def,
    liftDigraph_adj]
  constructor
  · rintro ⟨hne, ⟨hu, hv, hadj⟩ | ⟨hv, hu, hadj⟩⟩
    · have hsg : (U.induce S).orientToRoot ⟨q, hq⟩ |>.toSimpleGraphInclusive.Adj
          ⟨u, hu⟩ ⟨v, hv⟩ := ⟨fun h ↦ hne (congrArg Subtype.val h), .inl hadj⟩
      rw [toSimpleGraphInclusive_orientToRoot hU.2.2.2 ⟨q, hq⟩] at hsg
      exact hsg
    · have hsg : (U.induce S).orientToRoot ⟨q, hq⟩ |>.toSimpleGraphInclusive.Adj
          ⟨u, hu⟩ ⟨v, hv⟩ := ⟨fun h ↦ hne (congrArg Subtype.val h), .inr hadj⟩
      rw [toSimpleGraphInclusive_orientToRoot hU.2.2.2 ⟨q, hq⟩] at hsg
      exact hsg
  · intro huv
    obtain ⟨hu, hv⟩ := hU.2.1 huv
    have hsg : ((U.induce S).orientToRoot ⟨q, hq⟩).toSimpleGraphInclusive.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [toSimpleGraphInclusive_orientToRoot hU.2.2.2 ⟨q, hq⟩]
      exact huv
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hsg
    refine ⟨huv.ne, ?_⟩
    rcases hsg.2 with h1 | h2
    · exact Or.inl ⟨hu, hv, h1⟩
    · exact Or.inr ⟨hv, hu, h2⟩

/-- Orienting an undirected tree `U` of `G` on `S` toward `q ∈ S` produces an entering tree of
`G.toDigraph` on `S` rooted at `q`. -/
theorem isEnteringTreeOn_orientToRootOn {G U : SimpleGraph V} {S : Set V}
    (hU : G.IsUndirTreeOn S U) {q : V} (hq : q ∈ S) :
    G.toDigraph.IsEnteringTreeOn S q (orientToRootOn U S hq) := by
  rw [Digraph.isEnteringTreeOn_iff_induce]
  refine ⟨?_, fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hu, hv⟩, hq, ?_⟩
  · intro u v ⟨hu, hv, hadj⟩
    exact hU.1 hadj.1
  · have hind_eq : (orientToRootOn U S hq).induce S = (U.induce S).orientToRoot ⟨q, hq⟩ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Digraph.induce_adj, orientToRootOn_def, liftDigraph_adj]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩
    rw [hind_eq]
    exact isEnteringTreeAt_orientToRoot hU.2.2.2 ⟨q, hq⟩

/-- **Rooted orientation-removal bijection**: entering trees of `G.toDigraph` on `S` rooted at
`q ∈ S` stand in canonical bijection with undirected trees of `G` on `S`, via forgetting and
assigning arc directions. -/
noncomputable def enteringTreeOnEquivUndirTreeOn (G : SimpleGraph V) (S : Set V) {q : V}
    (hq : q ∈ S) :
    {T : Digraph V // G.toDigraph.IsEnteringTreeOn S q T} ≃
      {U : SimpleGraph V // G.IsUndirTreeOn S U} where
  toFun T := ⟨T.val.toSimpleGraphInclusive, by
    refine ⟨?_, ?_, ⟨q, hq⟩, ?_⟩
    · intro u v huv
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with h | h
      · exact T.property.1 h
      · exact (T.property.1 h).symm
    · intro u v huv
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with h | h
      · exact T.property.2.1 h
      · exact (T.property.2.1 h).symm
    · have hind := T.property.induce_isEnteringTreeAt
      have hsg_eq : T.val.toSimpleGraphInclusive.induce S =
          (T.val.induce S).toSimpleGraphInclusive := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      rw [hsg_eq]
      exact hind.isEnteringTree.isTree_toSimpleGraphInclusive⟩
  invFun U := ⟨orientToRootOn U.val S hq, isEnteringTreeOn_orientToRootOn U.property hq⟩
  left_inv T := Subtype.ext <| by
    ext u v
    simp only [orientToRootOn_def, liftDigraph_adj]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      have hsg_eq : (T.val.induce S).toSimpleGraphInclusive =
          T.val.toSimpleGraphInclusive.induce S := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      have hadj' : ((T.val.induce S).toSimpleGraphInclusive.orientToRoot ⟨q, hq⟩).Adj
          ⟨u, hu⟩ ⟨v, hv⟩ := by
        simpa [hsg_eq] using hadj
      rw [orientToRoot_toSimpleGraphInclusive T.property.induce_isEnteringTreeAt] at hadj'
      exact Digraph.induce_adj.mp hadj'
    · intro huv
      obtain ⟨hu, hv⟩ := T.property.supportedOn huv
      refine ⟨hu, hv, ?_⟩
      have hsg_eq : (T.val.induce S).toSimpleGraphInclusive =
          T.val.toSimpleGraphInclusive.induce S := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      rw [← hsg_eq]
      have hadj' : (T.val.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := Digraph.induce_adj.mpr huv
      rwa [← orientToRoot_toSimpleGraphInclusive T.property.induce_isEnteringTreeAt] at hadj'
  right_inv U := Subtype.ext (toSimpleGraphInclusive_orientToRootOn U.property hq)

@[simp] theorem enteringTreeOnEquivUndirTreeOn_apply (G : SimpleGraph V) (S : Set V) {q : V}
    (hq : q ∈ S) (T : {T : Digraph V // G.toDigraph.IsEnteringTreeOn S q T}) :
    (enteringTreeOnEquivUndirTreeOn G S hq T).val = T.val.toSimpleGraphInclusive := rfl

@[simp] theorem enteringTreeOnEquivUndirTreeOn_symm_apply (G : SimpleGraph V) (S : Set V) {q : V}
    (hq : q ∈ S) (U : {U : SimpleGraph V // G.IsUndirTreeOn S U}) :
    ((enteringTreeOnEquivUndirTreeOn G S hq).symm U).val = orientToRootOn U.val S hq := rfl

end UndirTreesAndOrientation

end SimpleGraph

namespace Digraph

section Witnesses

/-- Three-vertex entering forest with a single arc `0 → 1`. -/
def enteringReplacementF1 : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Three-vertex entering tree with arcs `0 → 2` and `2 → 1`. -/
def enteringReplacementG1 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Three-vertex entering forest with a single arc `1 → 0`. -/
def enteringReplacementF2 : Digraph (Fin 3) where
  Adj u v := u = 1 ∧ v = 0

/-- Three-vertex entering forest with a single arc `0 → 1`. -/
def enteringReplacementG2 : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Positive witness on `Fin 3` for `IsEnteringForest.replaceOutArcs`: replacing outgoing arcs on
`D = {0, 2}` where `F.inCutSet D = ∅` preserves entering-foresthood. -/
theorem enteringForest_replaceOutArcs_fin_three :
    enteringReplacementF1.IsEnteringForest ∧ enteringReplacementG1.IsEnteringForest ∧
      enteringReplacementF1.inCutSet ({0, 2} : Set (Fin 3)) = ∅ ∧
      (enteringReplacementF1.replaceOutArcs enteringReplacementG1 {0, 2}).IsEnteringForest := by
  have hf : enteringReplacementF1.IsEnteringForest := by
    rw [isEnteringForest_iff]
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
    rcases Relation.ReflTransGen.cases_head hwv with h | ⟨_, hw, _⟩
    · simp only [enteringReplacementF1] at hvw; omega
    · simp only [enteringReplacementF1] at hvw hw; omega
  have hg : enteringReplacementG1.IsEnteringForest := by
    rw [isEnteringForest_iff]
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
      rcases Relation.ReflTransGen.cases_head hwv with rfl | ⟨z, hwz, hzv⟩
      · simp only [enteringReplacementG1] at hvw; omega
      · rcases Relation.ReflTransGen.cases_head hzv with rfl | ⟨_, hza, _⟩
        · simp only [enteringReplacementG1] at hvw hwz; omega
        · simp only [enteringReplacementG1] at hvw hwz hza; omega
    · simp only [enteringReplacementG1] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | omega
  have hin : enteringReplacementF1.inCutSet ({0, 2} : Set (Fin 3)) = ∅ := by
    ext u; simp [enteringReplacementF1]
  exact ⟨hf, hg, hin, hf.replaceOutArcs hg hin⟩

/-- Sharpness witness on `Fin 3`: when `inCutSet D ≠ ∅`, `replaceOutArcs` can create a directed
2-cycle and fail `IsEnteringForest`. -/
theorem not_isEnteringForest_replaceOutArcs_fin_three :
    enteringReplacementF2.IsEnteringForest ∧ enteringReplacementG2.IsEnteringForest ∧
      (1 : Fin 3) ∈ enteringReplacementF2.inCutSet ({0} : Set (Fin 3)) ∧
      ¬ (enteringReplacementF2.replaceOutArcs enteringReplacementG2 {0}).IsEnteringForest := by
  have hf : enteringReplacementF2.IsEnteringForest := by
    rw [isEnteringForest_iff]
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
    rcases Relation.ReflTransGen.cases_head hwv with h | ⟨_, hw, _⟩
    · simp only [enteringReplacementF2] at hvw; omega
    · simp only [enteringReplacementF2] at hvw hw; omega
  have hg : enteringReplacementG2.IsEnteringForest := by
    rw [isEnteringForest_iff]
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
    rcases Relation.ReflTransGen.cases_head hwv with rfl | ⟨_, hw, _⟩
    · exact absurd (hvw.1.symm.trans hvw.2) (by decide)
    · exact absurd (hw.1.symm.trans hvw.2) (by decide)
  have hin : (1 : Fin 3) ∈ enteringReplacementF2.inCutSet ({0} : Set (Fin 3)) := by
    refine ⟨by decide, 0, Set.mem_singleton 0, ⟨rfl, rfl⟩⟩
  have hnot :
      ¬ (enteringReplacementF2.replaceOutArcs enteringReplacementG2 {0}).IsEnteringForest := by
    intro h
    have h01 : (enteringReplacementF2.replaceOutArcs enteringReplacementG2 {0}).Adj 0 1 :=
      Or.inl ⟨Set.mem_singleton 0, rfl, rfl⟩
    have h10 : (enteringReplacementF2.replaceOutArcs enteringReplacementG2 {0}).Adj 1 0 :=
      Or.inr ⟨by decide, rfl, rfl⟩
    exact h.isOriented h01 h10
  exact ⟨hf, hg, hin, hnot⟩

end Witnesses

end Digraph
