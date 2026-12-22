/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Network.LocalConnectivity
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card

/-!
# Branchings, Arborescences, and Vertex-Set Contraction Graphic Matroids

This module develops directed branchings, head-sets, root-sets, arborescences, and vertex-subset
contraction graphic matroids for finite arrow subsets `F : Finset (Σ u v, Q u v)` of an explicit
directed arrow family `Q : V → V → Type*` (supporting parallel arrows, antiparallel arrows, and
self-loops without losing arrow identities).

For any finite arrow subset `F`, `TauCeti.underlyingMultigraph F` builds the canonical Mathlib
undirected multigraph `Graph V (Σ u v, Q u v)` on vertex set `Set.univ` and edge set `(F : Set _)`,
preserving parallel arrows, antiparallel pairs, and self-loops as distinct multigraph edges.
Given a vertex subset `S : Finset V`, collapsing `S` to `none` via `TauCeti.contractSetMap S`
yields the vertex-contracted multigraph `TauCeti.contractVertexSet F S` and its canonical Mathlib
graphic matroid `TauCeti.contractedCycleMatroid F S = (contractVertexSet F S).cycleMatroid`.

We define `TauCeti.IsBranching`, `TauCeti.headSet`, `TauCeti.rootSet`, `TauCeti.IsArborescence`,
and `TauCeti.IsRootedArborescence` (reusing `TauCeti.ArrowSubgraph.inDegree` and `cutInDegree`),
establish their foundational API (cardinality, in-degree, directed path reachability from roots,
unique directed path in a rooted arborescence, and the isolated-leaf branching augmentation lemma),
prove the cut/reachability characterizations of rooted arborescences on finite vertex sets, and
prove that contracting the complement of a branching's head-set turns the branching into a spanning
tree and a matroid base of the contracted graphic matroid.

## Main declarations

* `TauCeti.underlyingMultigraph`, `TauCeti.underlyingMultigraph_restrict`: canonical undirected
  multigraph on `Graph V (Σ u v, Q u v)` preserving parallel/antiparallel arrows and self-loops.
* `TauCeti.contractSetMap`, `TauCeti.contractVertexSet`, `TauCeti.contractedCycleMatroid`:
  vertex-subset contraction multigraph and its canonical graphic cycle matroid.
* `TauCeti.headSet`, `TauCeti.rootSet`, `TauCeti.IsBranching`, `TauCeti.IsArborescence`,
  `TauCeti.IsRootedArborescence`: branching and arborescence predicates and root/head invariants.
* `TauCeti.not_inc_of_notMem_headSet_of_notMem_rootSet`,
  `TauCeti.IsBranching.insert_of_mem_sdiff`: isolated-vertex characterization and branching
  augmentation preserving `Disjoint (rootSet B) U`.
* `TauCeti.IsBranching.exists_directed_walk_from_notMem_headSet`,
  `TauCeti.isRootedArborescence_iff_inDegree_and_reachable`,
  `TauCeti.isRootedArborescence_iff_inDegree_and_cut`: directed reachability in branchings and
  characterizations of rooted arborescences on finite vertex sets.
* `TauCeti.IsBranching.isTree_contractVertexSet`,
  `TauCeti.IsBranching.isSpanningTree_contractVertexSet`,
  `TauCeti.IsBranching.isBase_contractedCycleMatroid`: contracting `Finset.univ \ headSet B` turns
  any branching `B ⊆ F` into a spanning tree of `contractVertexSet F (univ \ headSet B)` and a
  base of `contractedCycleMatroid F (univ \ headSet B)`.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Finset Matroid
open scoped Graph

universe u v

namespace TauCeti

/-! ### Underlying Undirected Multigraph and Vertex-Subset Contraction -/

section UnderlyingMultigraph

variable {V : Type u} {Q : V → V → Type v}

/-- The canonical undirected multigraph `Graph V (Σ u v, Q u v)` underlying a finite arrow subset
`F : Finset (Σ u v, Q u v)`, with vertex set `Set.univ` and edge set `(F : Set _)`. Parallel
arrows, antiparallel arrows, and self-loops remain distinct multigraph edges. -/
def underlyingMultigraph (F : Finset (Σ u v, Q u v)) : Graph V (Σ u v, Q u v) where
  vertexSet := Set.univ
  edgeSet := (F : Set (Σ u v, Q u v))
  IsLink a x y := a ∈ F ∧ ((a.1 = x ∧ a.2.1 = y) ∨ (a.1 = y ∧ a.2.1 = x))
  isLink_symm _ _ := ⟨fun _ _ ⟨ha, hxy⟩ ↦ ⟨ha, hxy.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro a x y z w ⟨_, h1⟩ ⟨_, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink a :=
    ⟨fun ha ↦ ⟨a.1, a.2.1, ha, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp, grind =] theorem underlyingMultigraph_vertexSet (F : Finset (Σ u v, Q u v)) :
    V(underlyingMultigraph F) = Set.univ := by rw [underlyingMultigraph]

@[simp, grind =] theorem underlyingMultigraph_edgeSet (F : Finset (Σ u v, Q u v)) :
    E(underlyingMultigraph F) = (F : Set (Σ u v, Q u v)) := by rw [underlyingMultigraph]

@[simp, grind =] theorem underlyingMultigraph_isLink (F : Finset (Σ u v, Q u v))
    (a : Σ u v, Q u v) (x y : V) :
    (underlyingMultigraph F).IsLink a x y ↔
      a ∈ F ∧ ((a.1 = x ∧ a.2.1 = y) ∨ (a.1 = y ∧ a.2.1 = x)) := Iff.rfl

@[simp, grind =] theorem underlyingMultigraph_inc (F : Finset (Σ u v, Q u v)) (a : Σ u v, Q u v)
    (x : V) : (underlyingMultigraph F).Inc a x ↔ a ∈ F ∧ (a.1 = x ∨ a.2.1 = x) := by
  refine ⟨fun ⟨y, ha, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨ha, Or.inl h1⟩) (fun ⟨_, h2⟩ ↦ ⟨ha, Or.inr h2⟩),
    fun ⟨ha, h⟩ ↦ h.elim (fun h1 ↦ ⟨a.2.1, ha, Or.inl ⟨h1, rfl⟩⟩)
      (fun h2 ↦ ⟨a.1, ha, Or.inr ⟨rfl, h2⟩⟩)⟩

/-- Each arrow `a ∈ F` links its source `a.1` and target `a.2.1` in `underlyingMultigraph F`. -/
theorem underlyingMultigraph_isLink_of_mem {F : Finset (Σ u v, Q u v)} {a : Σ u v, Q u v}
    (ha : a ∈ F) : (underlyingMultigraph F).IsLink a a.1 a.2.1 := ⟨ha, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem underlyingMultigraph_empty :
    underlyingMultigraph (∅ : Finset (Σ u v, Q u v)) = Graph.noEdge Set.univ (Σ u v, Q u v) := by
  refine Graph.ext (by simp) fun a x y ↦ ?_; simp

/-- Monotonicity of `underlyingMultigraph` under arrow subset inclusion. -/
theorem underlyingMultigraph_mono {B F : Finset (Σ u v, Q u v)} (hBF : B ⊆ F) :
    underlyingMultigraph B ≤ underlyingMultigraph F where
  vertexSet_mono := by simp
  isLink_mono _ _ _ h := ⟨hBF h.1, h.2⟩

/-- Spanning-subgraph monotonicity of `underlyingMultigraph`. -/
theorem underlyingMultigraph_isSpanningSubgraph {B F : Finset (Σ u v, Q u v)} (hBF : B ⊆ F) :
    underlyingMultigraph B ≤s underlyingMultigraph F := ⟨underlyingMultigraph_mono hBF, by simp⟩

/-- Restricting `underlyingMultigraph F` to a subset `B ⊆ F` yields `underlyingMultigraph B`. -/
@[simp] theorem underlyingMultigraph_restrict {B F : Finset (Σ u v, Q u v)} (hBF : B ⊆ F) :
    (underlyingMultigraph F).restrict (B : Set (Σ u v, Q u v)) = underlyingMultigraph B := by
  refine Graph.ext (by simp) fun a x y ↦ ?_
  simp only [Graph.restrict_isLink, Finset.mem_coe, underlyingMultigraph_isLink]
  exact ⟨fun ⟨haB, _, hxy⟩ ↦ ⟨haB, hxy⟩, fun ⟨haB, hxy⟩ ↦ ⟨haB, hBF haB, hxy⟩⟩

/-- Independence in `(underlyingMultigraph F).cycleMatroid` for a `Finset` `B`. -/
theorem underlyingMultigraph_cycleMatroid_indep_iff {B F : Finset (Σ u v, Q u v)} :
    (underlyingMultigraph F).cycleMatroid.Indep (B : Set (Σ u v, Q u v)) ↔
      B ⊆ F ∧ (underlyingMultigraph B).IsForest := by
  rw [Graph.cycleMatroid_indep_iff, underlyingMultigraph_edgeSet, Finset.coe_subset]
  exact ⟨fun ⟨hBF, hF⟩ ↦ ⟨hBF, by rwa [underlyingMultigraph_restrict hBF] at hF⟩,
    fun ⟨hBF, hF⟩ ↦ ⟨hBF, by rwa [underlyingMultigraph_restrict hBF]⟩⟩

section Contraction

variable [DecidableEq V]

/-- The canonical vertex quotient map collapsing a vertex subset `S : Finset V` to `none` and
fixing every vertex `v ∉ S` as `some v`. -/
def contractSetMap (S : Finset V) (v : V) : Option V := if v ∈ S then none else some v

theorem contractSetMap_def (S : Finset V) (v : V) :
    contractSetMap S v = if v ∈ S then none else some v := by rw [contractSetMap]

@[simp, grind =] theorem contractSetMap_eq_none_iff (S : Finset V) (v : V) :
    contractSetMap S v = none ↔ v ∈ S := by simp [contractSetMap]

@[simp, grind =] theorem contractSetMap_eq_some_iff (S : Finset V) (v w : V) :
    contractSetMap S v = some w ↔ v ∉ S ∧ v = w := by
  rw [contractSetMap_def]; split_ifs with hv <;> simp [hv]

theorem contractSetMap_of_mem {S : Finset V} {v : V} (hv : v ∈ S) :
    contractSetMap S v = none := by simp [hv]

theorem contractSetMap_of_notMem {S : Finset V} {v : V} (hv : v ∉ S) :
    contractSetMap S v = some v := by simp [hv]

/-- The vertex-contracted multigraph `contractVertexSet F S` obtained from
`underlyingMultigraph F` by identifying all vertices of `S` into a single vertex `none` and
retaining all arrows of `F` (arrows with both endpoints in `S` become loops at `none`). -/
def contractVertexSet (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    Graph (Option V) (Σ u v, Q u v) :=
  (underlyingMultigraph F).map (contractSetMap S)

theorem contractVertexSet_def (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    contractVertexSet F S = (underlyingMultigraph F).map (contractSetMap S) := by
  rw [contractVertexSet]

@[simp, grind =] theorem contractVertexSet_vertexSet (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    V(contractVertexSet F S) = Set.range (contractSetMap S) := by simp [contractVertexSet]

@[simp, grind =] theorem contractVertexSet_edgeSet (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    E(contractVertexSet F S) = (F : Set (Σ u v, Q u v)) := by simp [contractVertexSet]

@[simp, grind =] theorem contractVertexSet_isLink (F : Finset (Σ u v, Q u v)) (S : Finset V)
    (a : Σ u v, Q u v) (x y : Option V) :
    (contractVertexSet F S).IsLink a x y ↔
      a ∈ F ∧ ((contractSetMap S a.1 = x ∧ contractSetMap S a.2.1 = y) ∨
        (contractSetMap S a.1 = y ∧ contractSetMap S a.2.1 = x)) := by
  simp only [contractVertexSet, Graph.map_isLink, Relation.map_apply, underlyingMultigraph_isLink]
  constructor
  · rintro ⟨u, v, ⟨ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    · exact ⟨ha, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨ha, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a.1, a.2.1, ⟨ha, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    · exact ⟨a.2.1, a.1, ⟨ha, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl⟩

@[simp] theorem contractVertexSet_restrict {B F : Finset (Σ u v, Q u v)} (hBF : B ⊆ F)
    (S : Finset V) :
    (contractVertexSet F S).restrict (B : Set (Σ u v, Q u v)) = contractVertexSet B S := by
  refine Graph.ext (by simp) fun a x y ↦ ?_
  simp only [Graph.restrict_isLink, Finset.mem_coe, contractVertexSet_isLink]
  exact ⟨fun ⟨haB, _, hxy⟩ ↦ ⟨haB, hxy⟩, fun ⟨haB, hxy⟩ ↦ ⟨haB, hBF haB, hxy⟩⟩

/-- Monotonicity of `contractVertexSet` as a spanning subgraph under arrow subset inclusion. -/
theorem contractVertexSet_isSpanningSubgraph {B F : Finset (Σ u v, Q u v)}
    (hBF : B ⊆ F) (S : Finset V) : contractVertexSet B S ≤s contractVertexSet F S :=
  (underlyingMultigraph_isSpanningSubgraph hBF).map (contractSetMap S)

/-- Vertex-set cardinality of `contractVertexSet F S` when `S` is nonempty on a finite vertex
type `V`: contracting `S` leaves `(Finset.univ \ S).card + 1` vertices. -/
theorem ncard_vertexSet_contractVertexSet [Fintype V] (F : Finset (Σ u v, Q u v))
    {S : Finset V} (hS : S.Nonempty) :
    V(contractVertexSet F S).ncard = (Finset.univ \ S).card + 1 := by
  have hrange : V(contractVertexSet F S) =
      ((insert none ((Finset.univ \ S).image some) : Finset (Option V)) : Set (Option V)) := by
    ext z
    simp only [contractVertexSet_vertexSet, Set.mem_range, Finset.coe_insert, Finset.coe_image,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    cases z with
    | none =>
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
      obtain ⟨s, hs⟩ := hS; exact ⟨s, contractSetMap_of_mem hs⟩
    | some v =>
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨hwS, rfl⟩ := (contractSetMap_eq_some_iff S w v).mp hw
        exact Or.inr ⟨w, hwS, rfl⟩
      · rintro (h | ⟨w, hwS, hwv⟩)
        · cases h
        · injection hwv with hwv; subst hwv; exact ⟨w, contractSetMap_of_notMem hwS⟩
  rw [hrange, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V)]

/-- The canonical graphic cycle matroid `(contractVertexSet F S).cycleMatroid` on ground set
`(F : Set _)`, obtained by disregarding arrow orientations and contracting all vertices of `S`
to a single vertex. -/
noncomputable def contractedCycleMatroid (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    Matroid (Σ u v, Q u v) :=
  (contractVertexSet F S).cycleMatroid

theorem contractedCycleMatroid_def (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    contractedCycleMatroid F S = (contractVertexSet F S).cycleMatroid := by
  rw [contractedCycleMatroid]

@[simp, grind =] theorem contractedCycleMatroid_ground (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    (contractedCycleMatroid F S).E = (F : Set (Σ u v, Q u v)) := by
  rw [contractedCycleMatroid_def, Graph.cycleMatroid_ground, contractVertexSet_edgeSet]

/-- `contractedCycleMatroid F S` is always a finite matroid. -/
instance instFiniteContractedCycleMatroid (F : Finset (Σ u v, Q u v)) (S : Finset V) :
    (contractedCycleMatroid F S).Finite := by
  have : Finite E(contractVertexSet F S) := by
    rw [contractVertexSet_edgeSet]; exact F.finite_toSet.to_subtype
  exact Graph.instFiniteCycleMatroid (contractVertexSet F S)

@[simp] theorem contractedCycleMatroid_indep_iff {B F : Finset (Σ u v, Q u v)} {S : Finset V} :
    (contractedCycleMatroid F S).Indep (B : Set (Σ u v, Q u v)) ↔
      B ⊆ F ∧ (contractVertexSet B S).IsForest := by
  rw [contractedCycleMatroid_def, Graph.cycleMatroid_indep_iff, contractVertexSet_edgeSet,
    Finset.coe_subset]
  exact ⟨fun ⟨hBF, hF⟩ ↦ ⟨hBF, by rwa [contractVertexSet_restrict hBF S] at hF⟩,
    fun ⟨hBF, hF⟩ ↦ ⟨hBF, by rwa [contractVertexSet_restrict hBF S]⟩⟩

end Contraction

end UnderlyingMultigraph

/-! ### Branchings, Head-Sets, Root-Sets, and Arborescences -/

section BranchingDefinitions

variable {V : Type u} {Q : V → V → Type v}

section DegreesAndSets

variable [DecidableEq V]

theorem cutInDegree_pos_iff (B : Finset (Σ u v, Q u v)) (X : Finset V) :
    0 < ArrowSubgraph.cutInDegree B X ↔ ∃ a ∈ B, a.1 ∉ X ∧ a.2.1 ∈ X := by
  simp [ArrowSubgraph.cutInDegree_def, ArrowSubgraph.cutInArcs_def, Finset.card_pos,
    Finset.Nonempty]

/-- The head-set of a finite arrow subset `B`: the set of vertices entered by at least one arrow of
`B`. For a branching, these are precisely the vertices of in-degree `1`. -/
def headSet (B : Finset (Σ u v, Q u v)) : Finset V := B.image fun a ↦ a.2.1

theorem headSet_def (B : Finset (Σ u v, Q u v)) :
    headSet B = B.image fun a ↦ a.2.1 := by rw [headSet]

@[simp, grind =] theorem mem_headSet {B : Finset (Σ u v, Q u v)} {v : V} :
    v ∈ headSet B ↔ ∃ a ∈ B, a.2.1 = v := by simp [headSet]

@[simp, grind =] theorem headSet_empty : headSet (∅ : Finset (Σ u v, Q u v)) = ∅ := by
  simp [headSet]

@[simp] theorem headSet_insert [DecidableEq (Σ u v, Q u v)] (e : Σ u v, Q u v)
    (B : Finset (Σ u v, Q u v)) : headSet (insert e B) = insert e.2.1 (headSet B) := by
  simp [headSet]

theorem mem_headSet_iff_inDegree_pos {B : Finset (Σ u v, Q u v)} {v : V} :
    v ∈ headSet B ↔ 0 < ArrowSubgraph.inDegree B v := by
  simp [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, Finset.card_pos, Finset.Nonempty]

theorem notMem_headSet_iff_inDegree_eq_zero {B : Finset (Σ u v, Q u v)} {v : V} :
    v ∉ headSet B ↔ ArrowSubgraph.inDegree B v = 0 := by
  rw [mem_headSet_iff_inDegree_pos, Nat.pos_iff_ne_zero, not_not]

/-- The root-set of a finite arrow subset `B`: the set of vertices that are left by at least one
arrow of `B` and entered by none. Isolated vertices are not roots. -/
def rootSet (B : Finset (Σ u v, Q u v)) : Finset V := (B.image fun a ↦ a.1) \ headSet B

theorem rootSet_def (B : Finset (Σ u v, Q u v)) :
    rootSet B = (B.image fun a ↦ a.1) \ headSet B := by rw [rootSet]

@[simp, grind =] theorem mem_rootSet {B : Finset (Σ u v, Q u v)} {v : V} :
    v ∈ rootSet B ↔ (∃ a ∈ B, a.1 = v) ∧ v ∉ headSet B := by simp [rootSet]

@[simp, grind =] theorem rootSet_empty : rootSet (∅ : Finset (Σ u v, Q u v)) = ∅ := by
  simp [rootSet]

/-- `rootSet B` and `headSet B` are always disjoint. -/
theorem disjoint_rootSet_headSet (B : Finset (Σ u v, Q u v)) :
    Disjoint (rootSet B) (headSet B) := Finset.sdiff_disjoint

/-- If a vertex `v` belongs to neither `headSet B` nor `rootSet B`, then no arrow of `B` is
incident to `v` (neither entering nor leaving `v`). -/
theorem not_inc_of_notMem_headSet_of_notMem_rootSet {B : Finset (Σ u v, Q u v)} {v : V}
    (hhead : v ∉ headSet B) (hroot : v ∉ rootSet B) (a : Σ u v, Q u v) :
    ¬ (underlyingMultigraph B).Inc a v := by
  rw [underlyingMultigraph_inc]
  rintro ⟨haB, hsrc | htgt⟩
  · exact hroot (mem_rootSet.mpr ⟨⟨a, haB, hsrc⟩, hhead⟩)
  · exact hhead (mem_headSet.mpr ⟨a, haB, htgt⟩)

end DegreesAndSets

/-- A finite arrow subset `B : Finset (Σ u v, Q u v)` is a *branching* if its underlying undirected
multigraph `underlyingMultigraph B` is a forest (acyclic, in particular loopless and without
parallel or antiparallel pairs) and every vertex has in-degree at most `1` in `B`. -/
def IsBranching (B : Finset (Σ u v, Q u v)) : Prop :=
  (underlyingMultigraph B).IsForest ∧
    ∀ v : V, ∀ ⦃a b : Σ u v, Q u v⦄, a ∈ B → b ∈ B → a.2.1 = v → b.2.1 = v → a = b

theorem isBranching_def (B : Finset (Σ u v, Q u v)) :
    IsBranching B =
      ((underlyingMultigraph B).IsForest ∧
        ∀ v : V, ∀ ⦃a b : Σ u v, Q u v⦄, a ∈ B → b ∈ B → a.2.1 = v → b.2.1 = v → a = b) := by
  rw [IsBranching]

@[grind =]
theorem isBranching_iff (B : Finset (Σ u v, Q u v)) :
    IsBranching B ↔
      (underlyingMultigraph B).IsForest ∧
        ∀ v : V, ∀ ⦃a b : Σ u v, Q u v⦄, a ∈ B → b ∈ B → a.2.1 = v → b.2.1 = v → a = b :=
  Iff.rfl

theorem isBranching_iff_inDegree_le_one [DecidableEq V] (B : Finset (Σ u v, Q u v)) :
    IsBranching B ↔
      (underlyingMultigraph B).IsForest ∧ ∀ v : V, ArrowSubgraph.inDegree B v ≤ 1 := by
  rw [isBranching_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, Finset.card_le_one]
  simp only [Finset.mem_filter, and_imp]
  exact ⟨fun h a haB hav b hbB hbv ↦ h haB hbB hav hbv,
    fun h a b haB hbB hav hbv ↦ h a haB hav b hbB hbv⟩

/-- A finite arrow subset `B` is an *arborescence* if it is a branching whose underlying
multigraph is connected (hence a spanning tree on `V`). -/
def IsArborescence (B : Finset (Σ u v, Q u v)) : Prop :=
  IsBranching B ∧ (underlyingMultigraph B).Connected

theorem isArborescence_def (B : Finset (Σ u v, Q u v)) :
    IsArborescence B = (IsBranching B ∧ (underlyingMultigraph B).Connected) := by
  rw [IsArborescence]

@[grind =]
theorem isArborescence_iff (B : Finset (Σ u v, Q u v)) :
    IsArborescence B ↔ IsBranching B ∧ (underlyingMultigraph B).Connected := Iff.rfl

/-- A finite arrow subset `B` is an *arborescence rooted at `r`* if it is an arborescence and no
arrow of `B` enters `r`. -/
def IsRootedArborescence (r : V) (B : Finset (Σ u v, Q u v)) : Prop :=
  IsArborescence B ∧ ∀ a ∈ B, a.2.1 ≠ r

theorem isRootedArborescence_def (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r B = (IsArborescence B ∧ ∀ a ∈ B, a.2.1 ≠ r) := by
  rw [IsRootedArborescence]

@[grind =]
theorem isRootedArborescence_iff (r : V) (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r B ↔ IsArborescence B ∧ ∀ a ∈ B, a.2.1 ≠ r := Iff.rfl

theorem isRootedArborescence_iff_inDegree_eq_zero [DecidableEq V] (r : V)
    (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r B ↔ IsArborescence B ∧ ArrowSubgraph.inDegree B r = 0 := by
  rw [isRootedArborescence_iff, ← notMem_headSet_iff_inDegree_eq_zero, mem_headSet]
  refine and_congr_right fun _ ↦ ?_
  push Not; exact Iff.rfl

end BranchingDefinitions

/-! ### Basic Properties and Branching Augmentation -/

section BranchingBasic

variable {V : Type u} {Q : V → V → Type v}

/-- The empty arrow subset is a branching. -/
@[simp]
theorem isBranching_empty : IsBranching (∅ : Finset (Σ u v, Q u v)) := by
  refine ⟨?_, fun _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  rw [underlyingMultigraph_empty]; exact Graph.isForest_noEdge Set.univ

/-- The underlying multigraph of a branching is a forest. -/
theorem IsBranching.isForest {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) :
    (underlyingMultigraph B).IsForest := hB.1

/-- Every subset of a branching is a branching. -/
theorem IsBranching.subset {B' B : Finset (Σ u v, Q u v)} (hB : IsBranching B) (hsub : B' ⊆ B) :
    IsBranching B' :=
  ⟨hB.1.anti (underlyingMultigraph_mono hsub),
    fun v _ _ ha hb hav hbv ↦ hB.2 v (hsub ha) (hsub hb) hav hbv⟩

/-- Every arrow in a branching has distinct endpoints (no self-loops). -/
theorem IsBranching.ne_endpoints {B : Finset (Σ u v, Q u v)} (hB : IsBranching B)
    {a : Σ u v, Q u v} (ha : a ∈ B) : a.1 ≠ a.2.1 := by
  intro heq
  have hlink : (underlyingMultigraph B).IsLink a a.1 a.1 := by
    simpa [heq] using underlyingMultigraph_isLink_of_mem ha
  exact hB.1.loopless.not_isLoopAt a a.1 hlink

/-- In a branching, every vertex has in-degree at most `1`. -/
theorem IsBranching.inDegree_le_one [DecidableEq V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) (v : V) : ArrowSubgraph.inDegree B v ≤ 1 :=
  ((isBranching_iff_inDegree_le_one B).mp hB).2 v

/-- In a branching, a vertex belongs to `headSet B` if and only if its in-degree equals `1`. -/
theorem IsBranching.inDegree_eq_one_iff [DecidableEq V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) {v : V} : ArrowSubgraph.inDegree B v = 1 ↔ v ∈ headSet B := by
  rw [mem_headSet_iff_inDegree_pos]
  have hle := hB.inDegree_le_one v; omega

/-- The number of arrows in a branching equals the cardinality of its head-set. -/
theorem IsBranching.card_eq_card_headSet [DecidableEq V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) : B.card = (headSet B).card := by
  rw [headSet_def, Finset.card_image_of_injOn]
  exact fun _ ha _ hb hab ↦ hB.2 _ ha hb hab rfl

private theorem isForest_insert_of_not_inc [DecidableEq (Σ u v, Q u v)]
    {B : Finset (Σ u v, Q u v)} (hF : (underlyingMultigraph B).IsForest)
    {e : Σ u v, Q u v} (hne : e.1 ≠ e.2.1)
    (hiso : ∀ a, ¬ (underlyingMultigraph B).Inc a e.2.1) :
    (underlyingMultigraph (insert e B)).IsForest := by
  have heB : e ∉ B := fun he ↦ hiso e ((underlyingMultigraph_inc B e e.2.1).mpr ⟨he, Or.inr rfl⟩)
  by_contra hnotF
  let G := underlyingMultigraph (insert e B)
  have hresB : G.restrict (B : Set (Σ u v, Q u v)) = underlyingMultigraph B :=
    underlyingMultigraph_restrict (Finset.subset_insert e B)
  have hresI : G.restrict (insert e (B : Set (Σ u v, Q u v))) = G := by
    rw [← Finset.coe_insert]; exact underlyingMultigraph_restrict (Finset.Subset.refl _)
  have hBF : (G.restrict (B : Set (Σ u v, Q u v))).IsForest := hresB ▸ hF
  have hnotI : ¬ (G.restrict (insert e (B : Set (Σ u v, Q u v)))).IsForest := by
    rw [hresI]; exact hnotF
  have hlink : G.IsLink e e.1 e.2.1 :=
    underlyingMultigraph_isLink_of_mem (Finset.mem_insert_self e B)
  have hreach : (G.restrict (B : Set (Σ u v, Q u v))).Reachable e.1 e.2.1 :=
    hBF.reachable_restrict_of_not_isForest_insert hlink (by simpa using heB) hnotI
  rw [hresB] at hreach
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  have hcases : ∀ {x y : V} (q : (underlyingMultigraph B).Walk x y),
      x ≠ y → ∃ a, (underlyingMultigraph B).Inc a x := by
    intro x y q hxy
    cases q with
    | nil => exact (hxy rfl).elim
    | cons a ha _ => exact ⟨a, ha.inc_left⟩
  obtain ⟨a, ha⟩ := hcases p.reverse hne.symm
  exact hiso a ha

/-- **Branching Augmentation Lemma**: if `B` is a branching whose root-set is disjoint from `U`,
`v ∈ U \ headSet B`, and `u ∉ U \ headSet B`, then adding any arrow `e : Q u v` yields a branching
`insert ⟨u, v, e⟩ B` whose head-set is `insert v (headSet B)` and whose root-set remains disjoint
from `U`. -/
theorem IsBranching.insert_of_mem_sdiff [DecidableEq V] [DecidableEq (Σ u v, Q u v)]
    {B : Finset (Σ u v, Q u v)} {U : Finset V} {u v : V} (e : Q u v)
    (hB : IsBranching B) (hroot : Disjoint (rootSet B) U)
    (hv : v ∈ U \ headSet B) (hu : u ∉ U \ headSet B) :
    IsBranching (insert ⟨u, v, e⟩ B) ∧
      headSet (insert ⟨u, v, e⟩ B) = insert v (headSet B) ∧
      Disjoint (rootSet (insert ⟨u, v, e⟩ B)) U := by
  have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
  have hvH : v ∉ headSet B := (Finset.mem_sdiff.mp hv).2
  have hvR : v ∉ rootSet B := fun h ↦ Finset.disjoint_left.mp hroot h hvU
  have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
  have hiso : ∀ a, ¬ (underlyingMultigraph B).Inc a v :=
    not_inc_of_notMem_headSet_of_notMem_rootSet hvH hvR
  have hF : (underlyingMultigraph (insert ⟨u, v, e⟩ B)).IsForest :=
    isForest_insert_of_not_inc hB.1 huv hiso
  have hdeg : ∀ w : V, ∀ ⦃a b : Σ x y, Q x y⦄,
      a ∈ insert ⟨u, v, e⟩ B → b ∈ insert ⟨u, v, e⟩ B → a.2.1 = w → b.2.1 = w → a = b := by
    intro w a b ha hb haw hbw
    rcases Finset.mem_insert.mp ha with rfl | haB <;>
      rcases Finset.mem_insert.mp hb with rfl | hbB
    · rfl
    · exfalso; exact hvH (mem_headSet.mpr ⟨b, hbB, hbw.trans haw.symm⟩)
    · exfalso; exact hvH (mem_headSet.mpr ⟨a, haB, haw.trans hbw.symm⟩)
    · exact hB.2 w haB hbB haw hbw
  refine ⟨⟨hF, hdeg⟩, headSet_insert ⟨u, v, e⟩ B, ?_⟩
  rw [Finset.disjoint_left]
  intro w hwR hwU
  rw [mem_rootSet] at hwR
  obtain ⟨⟨a, ha, rfl⟩, hwH⟩ := hwR
  rw [headSet_insert, Finset.mem_insert, not_or] at hwH
  rcases Finset.mem_insert.mp ha with rfl | haB
  · exact hu (Finset.mem_sdiff.mpr ⟨hwU, hwH.2⟩)
  · exact Finset.disjoint_left.mp hroot (mem_rootSet.mpr ⟨⟨a, haB, rfl⟩, hwH.2⟩) hwU

end BranchingBasic

/-! ### Directed Reachability in Branchings and Rooted Arborescences -/

section DirectedReachability

variable {V : Type u} {Q : V → V → Type v}

/-- Directed reachability along arrows belonging to `B : Finset (Σ u v, Q u v)`, defined via
`TauCeti.ReachableWithout (B : Set _)ᶜ`. -/
abbrev DirectedReachable (B : Finset (Σ u v, Q u v)) (s t : V) : Prop :=
  ReachableWithout (Q := Q) (B : Set (Σ u v, Q u v))ᶜ s t

/-- A directed walk in `B` induces a walk in `underlyingMultigraph B`. -/
theorem reachable_underlyingMultigraph_of_directedReachable {B : Finset (Σ u v, Q u v)} {s t : V}
    (h : DirectedReachable B s t) : (underlyingMultigraph B).Reachable s t := by
  obtain ⟨p, hp⟩ := reachableWithout_def.mp h
  clear h
  induction p with
  | nil => exact Graph.Reachable.refl (Set.mem_univ s)
  | @cons x y p e ih =>
    have hp' : ∀ a ∈ ArrowWalk.arrows (Q := Q) p, a ∉ (B : Set (Σ u v, Q u v))ᶜ := fun a ha ↦
      hp a (by simp [ArrowWalk.arrows_cons, ha])
    have heB : (⟨x, y, e⟩ : Σ u v, Q u v) ∈ B := by
      simpa using hp ⟨x, y, e⟩ (by simp [ArrowWalk.arrows_cons])
    exact (ih hp').trans (underlyingMultigraph_isLink_of_mem heB).reachable

/-- In any branching `B` (with no finiteness assumption on `V`), every vertex `v : V` is
directed-reachable along `B` from some vertex `r ∉ headSet B`. -/
theorem IsBranching.exists_directed_walk_from_notMem_headSet [DecidableEq V]
    {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) (v : V) :
    ∃ r : V, r ∉ headSet B ∧ DirectedReachable B r v := by
  classical
  induction hn : B.card generalizing B v with
  | zero =>
    have hB0 : B = ∅ := Finset.card_eq_zero.mp hn
    subst hB0; exact ⟨v, by simp, ReachableWithout.refl _ v⟩
  | succ n ih =>
    by_cases hvH : v ∈ headSet B
    · obtain ⟨a, haB, hav⟩ := mem_headSet.mp hvH
      let B' : Finset (Σ u v, Q u v) := B.erase a
      have hB' : IsBranching B' := hB.subset (Finset.erase_subset a B)
      have hcard' : B'.card = n := by
        have h1 : B'.card + 1 = B.card := Finset.card_erase_add_one haB; omega
      obtain ⟨r, hrH', hr_reach⟩ := ih hB' a.1 hcard'
      have hrv : r ≠ v := by
        intro hrv
        have hwalk : (underlyingMultigraph B').Reachable v a.1 :=
          hrv ▸ reachable_underlyingMultigraph_of_directedReachable hr_reach
        have hdel : (underlyingMultigraph B).deleteEdges {a} = underlyingMultigraph B' := by
          refine Graph.ext (by simp) fun c x y ↦ ?_
          simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff, underlyingMultigraph_isLink,
            B', Finset.mem_erase]
          tauto
        have hbridge : (underlyingMultigraph B).IsBridge a := hB.1.isBridge (by simpa using haB)
        have hlink : (underlyingMultigraph B).IsLink a a.1 v := by
          simpa [hav] using underlyingMultigraph_isLink_of_mem haB
        exact (hbridge.not_reachable_deleteEdges hlink.symm) (hdel ▸ hwalk)
      have hrH : r ∉ headSet B := by
        intro hrB
        obtain ⟨b, hbB, hbv⟩ := mem_headSet.mp hrB
        have hba : b ≠ a := fun h ↦ hrv (hbv.symm.trans ((congrArg (fun c ↦ c.2.1) h).trans hav))
        exact hrH' (mem_headSet.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hbB⟩, hbv⟩)
      have hr_reach_B : DirectedReachable B r a.1 :=
        hr_reach.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.erase_subset a B)))
      refine ⟨r, hrH, ?_⟩
      rcases a with ⟨u, w, e⟩; dsimp at hav hr_reach_B haB; subst hav
      exact hr_reach_B.tail e (by simpa using haB)
    · exact ⟨v, hvH, ReachableWithout.refl _ v⟩

/-- In a branching `B`, any two vertices outside `headSet B` lie in distinct connected components
of `underlyingMultigraph B` (in particular, if they are undirected-reachable then they are
equal). -/
theorem IsBranching.eq_of_notMem_headSet_of_reachable [DecidableEq V]
    {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) {r₁ r₂ : V}
    (hr₁ : r₁ ∉ headSet B) (hr₂ : r₂ ∉ headSet B)
    (hreach : (underlyingMultigraph B).Reachable r₁ r₂) : r₁ = r₂ := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  suffices ∀ {x y : V} (q : (underlyingMultigraph B).Walk x y),
      q.IsPath → x ∉ headSet B → (q.length = 0 ∨ y ∈ headSet B) by
    rcases this p hp hr₁ with h0 | hy
    · exact Graph.Walk.eq_of_length_eq_zero h0
    · exact (hr₂ hy).elim
  intro x y q hq hx
  cases q with
  | nil => exact Or.inl Graph.Walk.length_nil
  | @cons _ z _ a ha q' =>
    right
    have haz : a.2.1 = z := by
      rcases ha.2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact (hx (mem_headSet.mpr ⟨a, ha.1, h2⟩)).elim
    have hstep : ∀ {w u : V} (r : (underlyingMultigraph B).Walk w u) (e : Σ x y, Q x y),
        e ∈ B → e.2.1 = w → r.IsPath → e ∉ r.edges → u ∈ headSet B := by
      intro w u r
      induction r with
      | nil => intro e heB hew _ _; exact mem_headSet.mpr ⟨e, heB, hew⟩
      | @cons w₁ w₂ u₁ f hf r' ih =>
        intro e heB hew hr' hne
        have hfe : f ≠ e := fun h ↦ hne (by simp [h])
        have hfw₂ : f.2.1 = w₂ := by
          rcases hf.2 with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact (hfe (hB.2 w₁ hf.1 heB h2 hew)).elim
        exact ih f hf.1 hfw₂ (Graph.Walk.isPath_cons f hf r' |>.mp hr').1
          (fun hfr' ↦ (Graph.Walk.isPath_cons f hf r' |>.mp hr').2
            (r'.mem_support_of_isLink_of_mem_edges hf hfr'))
    have hq_cons := (Graph.Walk.isPath_cons a ha q').mp hq
    exact hstep q' a ha.1 haz hq_cons.1
      (fun haq' ↦ hq_cons.2 (q'.mem_support_of_isLink_of_mem_edges ha haq'))

/-- In a rooted arborescence `B` rooted at `r`, every vertex `v ≠ r` belongs to `headSet B`. -/
theorem IsRootedArborescence.mem_headSet_of_ne [DecidableEq V] {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : IsRootedArborescence r B) {v : V} (hvr : v ≠ r) :
    v ∈ headSet B := by
  by_contra hvH
  have hrH : r ∉ headSet B := fun h ↦ by
    obtain ⟨a, haB, har⟩ := mem_headSet.mp h; exact hB.2 a haB har
  exact hvr (hB.1.1.eq_of_notMem_headSet_of_reachable hvH hrH
    (hB.1.2.reachable (Set.mem_univ v) (Set.mem_univ r)))

/-- In a rooted arborescence `B` rooted at `r`, every vertex `v ≠ r` has in-degree `1`. -/
theorem IsRootedArborescence.inDegree_eq_one_of_ne [DecidableEq V] {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : IsRootedArborescence r B) {v : V} (hvr : v ≠ r) :
    ArrowSubgraph.inDegree B v = 1 :=
  hB.1.1.inDegree_eq_one_iff.mpr (hB.mem_headSet_of_ne hvr)

/-- On a finite vertex type, the head-set of an arborescence rooted at `r` is
`Finset.univ.erase r`. -/
theorem IsRootedArborescence.headSet_eq_erase [Fintype V] [DecidableEq V] {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : IsRootedArborescence r B) :
    headSet B = Finset.univ.erase r := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun hv hvr ↦ ?_, hB.mem_headSet_of_ne⟩
  obtain ⟨a, haB, har⟩ := mem_headSet.mp hv; exact hB.2 a haB (har.trans hvr)

/-- In a rooted arborescence `B` rooted at `r`, every vertex `v : V` is directed-reachable from
`r`. -/
theorem IsRootedArborescence.reachable {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) (v : V) : DirectedReachable B r v := by
  classical
  obtain ⟨r₀, hr₀H, hr₀⟩ := hB.1.1.exists_directed_walk_from_notMem_headSet v
  have hr₀_eq : r₀ = r := by_contra fun hne ↦ hr₀H (hB.mem_headSet_of_ne hne)
  exact hr₀_eq ▸ hr₀

/-- On a finite vertex type `V`, a finite arrow subset `B` is an arborescence rooted at `r` if and
only if `ArrowSubgraph.inDegree B r = 0`, every `v ≠ r` has `ArrowSubgraph.inDegree B v = 1`, and
every vertex is directed-reachable from `r` along `B`. -/
theorem isRootedArborescence_iff_inDegree_and_reachable [Finite V] [DecidableEq V] (r : V)
    (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r B ↔
      ArrowSubgraph.inDegree B r = 0 ∧ (∀ v ≠ r, ArrowSubgraph.inDegree B v = 1) ∧
        ∀ v : V, DirectedReachable B r v := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hB
    exact ⟨((isRootedArborescence_iff_inDegree_eq_zero r B).mp hB).2,
      fun v hv ↦ hB.inDegree_eq_one_of_ne hv, fun v ↦ hB.reachable v⟩
  · rintro ⟨hr0, hdeg1, hreach⟩
    have hconn : (underlyingMultigraph B).Connected := by
      rw [Graph.connected_iff_forall_reachable]
      exact ⟨⟨r, Set.mem_univ r⟩, fun x y _ _ ↦
        (reachable_underlyingMultigraph_of_directedReachable (hreach x)).symm.trans
          (reachable_underlyingMultigraph_of_directedReachable (hreach y))⟩
    have hdeg_le : ∀ v : V, ArrowSubgraph.inDegree B v ≤ 1 := fun v ↦
      if hv : v = r then by subst hv; omega else (hdeg1 v hv).le
    have hBcard : B.card = (Finset.univ.erase r).card := by
      have hpart : B.card = ∑ v : V, ArrowSubgraph.inDegree B v :=
        (ArrowSubgraph.sum_inDegree_eq_card B).symm
      rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hr0, zero_add,
        Finset.sum_congr rfl fun v hv ↦ hdeg1 v (Finset.ne_of_mem_erase hv),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hVfin : Finite V(underlyingMultigraph B) := by
      rw [underlyingMultigraph_vertexSet]; infer_instance
    have hEfin : Finite E(underlyingMultigraph B) := by
      rw [underlyingMultigraph_edgeSet]; exact B.finite_toSet.to_subtype
    have hVcard : V(underlyingMultigraph B).ncard = E(underlyingMultigraph B).ncard + 1 := by
      rw [underlyingMultigraph_vertexSet, underlyingMultigraph_edgeSet, Set.ncard_univ,
        Nat.card_eq_fintype_card, Set.ncard_coe_finset, hBcard,
        Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ]
    have htree : (underlyingMultigraph B).IsTree :=
      (@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ (underlyingMultigraph B) hVfin
        hEfin).mpr ⟨hconn, hVcard⟩
    rw [isRootedArborescence_iff_inDegree_eq_zero, isArborescence_iff,
      isBranching_iff_inDegree_le_one]
    exact ⟨⟨⟨htree.isForest, hdeg_le⟩, hconn⟩, hr0⟩

/-- On a finite vertex type `V`, a finite arrow subset `B` is an arborescence rooted at `r` if and
only if `ArrowSubgraph.inDegree B r = 0`, every `v ≠ r` has `ArrowSubgraph.inDegree B v = 1`, and
every nonempty vertex set `X` not containing `r` has positive cut in-degree
`0 < ArrowSubgraph.cutInDegree B X`. -/
theorem isRootedArborescence_iff_inDegree_and_cut [Finite V] [DecidableEq V] (r : V)
    (B : Finset (Σ u v, Q u v)) :
    IsRootedArborescence r B ↔
      ArrowSubgraph.inDegree B r = 0 ∧ (∀ v ≠ r, ArrowSubgraph.inDegree B v = 1) ∧
        ∀ X : Finset V, X.Nonempty → r ∉ X → 0 < ArrowSubgraph.cutInDegree B X := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isRootedArborescence_iff_inDegree_and_reachable]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hreach X ⟨x, hxX⟩ hrX ↦ by_contra fun h0 ↦
      (hreach x).mem_of_mem (C := (X : Set V)ᶜ) hrX
        (fun u w e huX heB hwX ↦
          h0 ((cutInDegree_pos_iff B X).mpr ⟨⟨u, w, e⟩, by simpa using heB, huX, hwX⟩)) hxX,
    fun hcut v ↦ by
      classical
      let R : Finset V := Finset.univ.filter fun w ↦ DirectedReachable B r w
      let X : Finset V := Finset.univ \ R
      by_contra hvnot
      obtain ⟨a, haB, ha1, ha2⟩ :=
        (cutInDegree_pos_iff B X).mp (hcut X ⟨v, by simp [X, R, hvnot]⟩ (by simp [X, R]))
      have ha1R : DirectedReachable B r a.1 :=
        (Finset.mem_filter.mp (by simpa [X] using ha1 : a.1 ∈ R)).2
      have ha2_reach : DirectedReachable B r a.2.1 := by
        rcases a with ⟨u, w, e⟩; exact ha1R.tail e (by simpa using haB)
      exact (by simp [X, R, ha2_reach] : a.2.1 ∉ X) ha2⟩

end DirectedReachability

/-! ### Contracted Graphic Matroid Base Theorem for Branchings -/

section ContractedMatroidBase

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- On a finite nonempty vertex type `V`, any branching `B` has strictly fewer heads than vertices,
so `Finset.univ \ headSet B` is nonempty. -/
theorem IsBranching.sdiff_headSet_nonempty [Nonempty V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) : (Finset.univ \ headSet B).Nonempty := by
  have hVfin : Finite V(underlyingMultigraph B) := by
    rw [underlyingMultigraph_vertexSet]; infer_instance
  have hident := @Graph.IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount _ _
    (underlyingMultigraph B) hVfin hB.1
  rw [underlyingMultigraph_vertexSet, underlyingMultigraph_edgeSet, Set.ncard_univ,
    Nat.card_eq_fintype_card, Set.ncard_coe_finset, hB.card_eq_card_headSet] at hident
  have hcpos : 0 < (underlyingMultigraph B).componentCount := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph] at h0
    have : Nonempty (underlyingMultigraph B).toSimpleGraph.ConnectedComponent :=
      ⟨(underlyingMultigraph B).toSimpleGraph.connectedComponentMk
        ⟨Classical.arbitrary V, Set.mem_univ _⟩⟩
    exact Nat.card_pos.ne' h0
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  have hle : Fintype.card V ≤ (headSet B).card := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  omega

/-- Contracting `S := Finset.univ \ headSet B` in a branching `B` on a finite nonempty vertex type
produces a connected multigraph `contractVertexSet B S`. -/
theorem IsBranching.connected_contractVertexSet [Nonempty V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) : (contractVertexSet B (Finset.univ \ headSet B)).Connected := by
  let S : Finset V := Finset.univ \ headSet B
  obtain ⟨s₀, hs₀⟩ := hB.sdiff_headSet_nonempty
  have hnone_mem : (none : Option V) ∈ V(contractVertexSet B S) := by
    rw [contractVertexSet_vertexSet]; exact ⟨s₀, contractSetMap_of_mem hs₀⟩
  have hreach_none : ∀ v : V, (contractVertexSet B S).Reachable none (contractSetMap S v) := by
    intro v
    obtain ⟨r, hrH, hdir⟩ := hB.exists_directed_walk_from_notMem_headSet v
    have hr_map : contractSetMap S r = none :=
      contractSetMap_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrH⟩)
    rw [← hr_map]
    obtain ⟨p, hp⟩ := reachableWithout_def.mp hdir
    clear hdir
    induction p with
    | nil => exact Graph.Reachable.refl (by rw [hr_map]; exact hnone_mem)
    | @cons x y p e ih =>
      have hp' : ∀ a ∈ ArrowWalk.arrows (Q := Q) p, a ∉ (B : Set (Σ u v, Q u v))ᶜ := fun a ha ↦
        hp a (by simp [ArrowWalk.arrows_cons, ha])
      have heB : (⟨x, y, e⟩ : Σ u v, Q u v) ∈ B := by
        simpa using hp ⟨x, y, e⟩ (by simp [ArrowWalk.arrows_cons])
      exact (ih hp').trans ((contractVertexSet_isLink B S ⟨x, y, e⟩ _ _).mpr
        ⟨heB, Or.inl ⟨rfl, rfl⟩⟩).reachable
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨none, hnone_mem⟩, fun x y hx hy ↦ ?_⟩
  rw [contractVertexSet_vertexSet] at hx hy
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  exact (hreach_none u).symm.trans (hreach_none v)

/-- **Contracted Branching Tree Theorem**: on a finite nonempty vertex type `V`, contracting
`S = Finset.univ \ headSet B` turns any branching `B` into a tree `contractVertexSet B S`. -/
theorem IsBranching.isTree_contractVertexSet [Nonempty V] {B : Finset (Σ u v, Q u v)}
    (hB : IsBranching B) : (contractVertexSet B (Finset.univ \ headSet B)).IsTree := by
  let S : Finset V := Finset.univ \ headSet B
  have hVfin : Finite V(contractVertexSet B S) := inferInstance
  have hEfin : Finite E(contractVertexSet B S) := by
    rw [contractVertexSet_edgeSet]; exact B.finite_toSet.to_subtype
  have hVcard : V(contractVertexSet B S).ncard = E(contractVertexSet B S).ncard + 1 := by
    rw [ncard_vertexSet_contractVertexSet B hB.sdiff_headSet_nonempty, contractVertexSet_edgeSet,
      Set.ncard_coe_finset, hB.card_eq_card_headSet,
      show Finset.univ \ S = headSet B by ext v; simp [S]]
  exact (@Graph.isTree_iff_connected_and_ncard_vertexSet_eq _ _ (contractVertexSet B S) hVfin
    hEfin).mpr ⟨hB.connected_contractVertexSet, hVcard⟩

/-- **Contracted Branching Spanning-Tree Theorem**: on a finite nonempty vertex type `V`, for any
branching `B ⊆ F`, `contractVertexSet B (Finset.univ \ headSet B)` is a spanning tree of
`contractVertexSet F (Finset.univ \ headSet B)`. -/
theorem IsBranching.isSpanningTree_contractVertexSet [Nonempty V]
    {B F : Finset (Σ u v, Q u v)} (hBF : B ⊆ F) (hB : IsBranching B) :
    (contractVertexSet B (Finset.univ \ headSet B)).IsSpanningTree
      (contractVertexSet F (Finset.univ \ headSet B)) :=
  (Graph.isSpanningTree_def _ _).mpr
    ⟨contractVertexSet_isSpanningSubgraph hBF _, hB.isTree_contractVertexSet⟩

/-- **Contracted Graphic Matroid Base Theorem**: on a finite vertex type `V`, for any branching
`B ⊆ F`, `(B : Set _)` is a base of `contractedCycleMatroid F (Finset.univ \ headSet B)`. -/
theorem IsBranching.isBase_contractedCycleMatroid {B F : Finset (Σ u v, Q u v)}
    (hBF : B ⊆ F) (hB : IsBranching B) :
    (contractedCycleMatroid F (Finset.univ \ headSet B)).IsBase (B : Set (Σ u v, Q u v)) := by
  by_cases hne : Nonempty V
  · have hST := hB.isSpanningTree_contractVertexSet hBF
    rw [contractedCycleMatroid_def, Graph.cycleMatroid_isBase_iff, contractVertexSet_edgeSet,
      Finset.coe_subset, contractVertexSet_restrict hBF]
    exact ⟨hBF, hST.isSpanningForest⟩
  · have hEmp : IsEmpty V := not_nonempty_iff.mp hne
    have hFempty : F = ∅ := by ext a; exact hEmp.elim a.1
    have hBempty : B = ∅ := Finset.subset_empty.mp (hFempty ▸ hBF)
    subst hFempty; subst hBempty
    rw [contractedCycleMatroid_def, Graph.cycleMatroid_isBase_iff, contractVertexSet_edgeSet]
    refine ⟨Set.Subset.rfl, (Graph.isSpanningForest_def _ _).mpr
      ⟨Graph.restrict_isSpanningSubgraph _ _, ?_, fun x y ↦ ?_⟩⟩
    · have hE : E((contractVertexSet (∅ : Finset (Σ u v, Q u v))
          (Finset.univ \ headSet (∅ : Finset (Σ u v, Q u v)))).restrict
            ((∅ : Finset (Σ u v, Q u v)) : Set (Σ u v, Q u v))) = ∅ := by simp
      rw [Graph.edgeSet_eq_empty.mp hE]; exact Graph.isForest_noEdge _
    · have hV : V(contractVertexSet (∅ : Finset (Σ u v, Q u v))
          (Finset.univ \ headSet (∅ : Finset (Σ u v, Q u v)))) = ∅ := by
        rw [contractVertexSet_vertexSet]; ext z
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun v ↦ hEmp.elim v
      constructor <;> intro hr <;> exact (by simpa [hV] using hr.left_mem : False).elim

end ContractedMatroidBase

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def witnessArrowFamily : Fin 3 → Fin 3 → Type
  | 0, 1 => Fin 2
  | 0, 2 => Unit
  | 1, 2 => Unit
  | _, _ => Empty

/-- Positive and negative non-vacuity witness on the nontrivial multigraph `witnessArrowFamily`:
a 2-arc branching `B` (one of the parallel arcs `0 → 1` together with `1 → 2`) is a rooted
arborescence at `0` and a base of `contractedCycleMatroid F (Finset.univ \ headSet B)` while
retaining parallel arcs in `F`, whereas the parallel-arc pair `B_bad` is not a branching. -/
theorem exists_nontrivial_branching_and_contractedCycleMatroid_base :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (Q : V → V → Type) (F B B_bad : Finset (Σ u v, Q u v)) (r : V),
      B ⊆ F ∧ B_bad ⊆ F ∧ B.card < F.card ∧
      IsBranching B ∧ IsRootedArborescence r B ∧ ¬ IsBranching B_bad ∧
      (contractedCycleMatroid F (Finset.univ \ headSet B)).IsBase (B : Set (Σ u v, Q u v)) := by
  classical
  let e01 : witnessArrowFamily 0 1 := (0 : Fin 2)
  let a01 : Σ u v, witnessArrowFamily u v := ⟨0, 1, e01⟩
  let a01' : Σ u v, witnessArrowFamily u v := ⟨0, 1, (1 : Fin 2)⟩
  let a12 : Σ u v, witnessArrowFamily u v := ⟨1, 2, ()⟩
  let F : Finset (Σ u v, witnessArrowFamily u v) := {a01, a01', a12}
  let B : Finset (Σ u v, witnessArrowFamily u v) := {a01, a12}
  let B_bad : Finset (Σ u v, witnessArrowFamily u v) := {a01, a01'}
  have hBF : B ⊆ F := by
    intro x hx; simp only [B, F, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hbadF : B_bad ⊆ F := by
    intro x hx; simp only [B_bad, F, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have h01_ne_01' : a01 ≠ a01' := fun h ↦ by
    have hval : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2)
    omega
  have h01'_ne_12 : a01' ≠ a12 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
  have hcard_lt : B.card < F.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hBF, fun h ↦ by
      have hmem : a01' ∈ B := h ▸ by simp [F]
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h1 ↦ h01_ne_01' h1.symm) h01'_ne_12⟩)
  have hrootArb : IsRootedArborescence (0 : Fin 3) B := by
    rw [isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by simp [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, B, a01, a12],
      fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · simp [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, B,
          Finset.filter_insert, Finset.filter_singleton, a01, a12]
      · simp [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def, B,
          Finset.filter_insert, Finset.filter_singleton, a01, a12]
    · have h01 : DirectedReachable B (0 : Fin 3) 1 :=
        (ReachableWithout.refl _ (0 : Fin 3)).tail e01 (by simp [B, a01])
      fin_cases v
      · exact ReachableWithout.refl _ 0
      · exact h01
      · exact h01.tail () (by simp [B, a12])
  have hB : IsBranching B := hrootArb.1.1
  have hbad : ¬ IsBranching B_bad := fun h ↦
    h01_ne_01' (h.2 1 (by simp [B_bad]) (by simp [B_bad]) rfl rfl)
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance, witnessArrowFamily, F, B, B_bad, 0,
    hBF, hbadF, hcard_lt, hB, hrootArb, hbad, hB.isBase_contractedCycleMatroid hBF⟩

end Witnesses

end TauCeti
