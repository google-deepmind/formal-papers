/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Trees, Spanning Forests, Leaves, and the Cyclomatic Formula

This module develops multigraph trees (`Graph.IsTree`), leaves (`Graph.IsLeaf`), spanning forests
(`Graph.IsSpanningForest`), spanning trees (`Graph.IsSpanningTree`), and the cyclomatic (first
Betti) number (`Graph.cyclomaticNumber`) for `G : Graph α β` across arbitrary and finite
vertex/edge regimes.

Without finiteness assumptions, we prove the four-way characterization of multigraph trees, show on
a single-loop bouquet that looplessness is indispensable in the path-uniqueness criterion, prove
simplicity, bipartiteness, and isomorphism invariance of trees, and establish Zorn extension of
forest edge subsets together with existence of spanning forests and spanning trees. Under
`Finite V(G)`, we prove `E(G).Finite` and `V(G).ncard = E(G).ncard + G.componentCount` for forests,
establish nonnegativity, forest vanishing, and bridge/non-bridge deletion step laws for
`G.cyclomaticNumber` when `E(G)` is also finite, deduce the six-way characterization of finite
trees, prove leaf-deletion permanence and existence of two distinct leaves when `2 ≤ V(G).ncard`,
and compute the edge and co-tree counts of spanning forests.

## Main declarations

* `Graph.IsTree`, `Graph.IsLeaf`, `Graph.IsSpanningForest`, `Graph.IsSpanningTree`,
  `Graph.cyclomaticNumber`: core definitions on `Graph α β`.
* `Graph.isLeaf_iff_eDegree_eq_one`, `Graph.isLeaf_iff_degree_eq_one`: valency characterizations of
  leaves via `Graph.eDegree` and `Graph.degree`.
* `Graph.isTree_iff_existsUnique_isTrail`, `Graph.isTree_iff_loopless_and_existsUnique_isPath`,
  `Graph.isTree_iff_connected_and_forall_not_connected_deleteEdges`, `Graph.tfae_isTree`:
  arbitrary-cardinality characterizations of multigraph trees.
* `Graph.IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount`,
  `Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one`: vertex--edge--component identities.
* `Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount`,
  `Graph.cyclomaticNumber_eq_zero_iff_isForest`, `Graph.IsBridge.cyclomaticNumber_deleteEdges`,
  `Graph.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge`: cyclomatic step laws.
* `Graph.isTree_iff_connected_and_ncard_vertexSet_eq`,
  `Graph.isTree_iff_isForest_and_ncard_vertexSet_eq`, `Graph.tfae_isTree_of_finite`: six-way
  characterization of finite multigraph trees.
* `Graph.IsTree.isTree_deleteVerts_singleton_of_isLeaf`, `Graph.IsTree.exists_ne_isLeaf`: leaf
  deletion and existence of two distinct leaves in finite trees.
* `Graph.restrict_insert_deleteEdges_singleton`,
  `Graph.IsForest.not_isBridge_insert_of_not_isForest_restrict`,
  `Graph.IsForest.reachable_restrict_of_not_isForest_insert`,
  `Graph.exists_maximal_isForest_restrict`, `Graph.maximal_isForest_restrict_iff_isSpanningForest`,
  `Graph.exists_isSpanningForest`, `Graph.connected_iff_exists_isSpanningTree`,
  `Graph.IsSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber`: forest-restriction helpers,
  Zorn spanning forests, spanning trees, and co-tree rank.

## References

* Shuchi Chawla, Kira Goldner, Anna R. Karlin, J. Benjamin Miller, *Non-Adaptive Matroid Prophet
  Inequalities*, arXiv:2011.09406 (2020) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace Graph

section Definitions

variable {α : Type u} {β : Type v} {G F T : Graph α β} {x : α}

/-! ### Trees, Leaves, Spanning Forests, Spanning Trees, and Cyclomatic Number -/

/-- A multigraph `G` is a tree if it is both connected and a forest (has no cycles). -/
def IsTree (G : Graph α β) : Prop := G.Connected ∧ G.IsForest

/-- Unfolding characterization of `Graph.IsTree`. -/
theorem isTree_def (G : Graph α β) : G.IsTree ↔ G.Connected ∧ G.IsForest := Iff.rfl

/-- Every tree is connected. -/
theorem IsTree.connected (hG : G.IsTree) : G.Connected := hG.1

/-- Every tree is a forest. -/
theorem IsTree.isForest (hG : G.IsTree) : G.IsForest := hG.2

/-- Every tree has a nonempty vertex set. -/
theorem IsTree.nonempty (hG : G.IsTree) : V(G).Nonempty := hG.connected.nonempty

/-- The empty multigraph `⊥` is not a tree. -/
@[simp]
theorem not_isTree_bot : ¬ (⊥ : Graph α β).IsTree := fun h ↦ not_connected_bot h.connected

/-- A single isolated vertex forms a tree. -/
@[simp]
theorem isTree_noEdge_singleton (x : α) : (Graph.noEdge {x} β).IsTree :=
  ⟨connected_of_vertexSet_eq_singleton (vertexSet_noEdge {x} β), isForest_noEdge {x}⟩

/-- Two distinct vertices joined by a single edge form a tree. -/
theorem isTree_banana_singleton {u w : α} (huw : u ≠ w) (e : β) : (Graph.banana u w {e}).IsTree :=
  ⟨componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty e)),
    isForest_banana_singleton huw e⟩

/-- A vertex `x` is a leaf (pendant vertex) of a multigraph `G` if `x ∈ V(G)`, `G` has no loops at
`x`, and the set of edges incident with `x` has extended cardinality `1`. -/
def IsLeaf (G : Graph α β) (x : α) : Prop :=
  x ∈ V(G) ∧ G.loopSet x = ∅ ∧ (G.incidenceSet x).encard = 1

/-- Unfolding characterization of `Graph.IsLeaf`. -/
theorem isLeaf_def (G : Graph α β) (x : α) :
    G.IsLeaf x ↔ x ∈ V(G) ∧ G.loopSet x = ∅ ∧ (G.incidenceSet x).encard = 1 := Iff.rfl

/-- Every leaf of `G` is an actual vertex of `G`. -/
theorem IsLeaf.vertex_mem (hx : G.IsLeaf x) : x ∈ V(G) := hx.1

/-- A leaf has empty loop set. -/
theorem IsLeaf.loopSet_eq_empty (hx : G.IsLeaf x) : G.loopSet x = ∅ := hx.2.1

/-- A leaf has extended incidence cardinality `1`. -/
theorem IsLeaf.encard_incidenceSet (hx : G.IsLeaf x) : (G.incidenceSet x).encard = 1 := hx.2.2

/-- No edge of `G` is a loop at a leaf `x`. -/
theorem IsLeaf.not_isLoopAt (hx : G.IsLeaf x) (e : β) : ¬ G.IsLoopAt e x := by
  rw [← mem_loopSet, hx.loopSet_eq_empty]; exact notMem_empty e

/-- A vertex `x` is a leaf of `G` if and only if `x` is incident with a unique edge of `G` and no
edge of `G` is a loop at `x`. -/
theorem isLeaf_iff_existsUnique_inc_and_not_isLoopAt :
    G.IsLeaf x ↔ (∃! e, G.Inc e x) ∧ ∀ e, ¬ G.IsLoopAt e x := by
  rw [isLeaf_def, eq_empty_iff_forall_notMem, encard_eq_one]
  refine ⟨fun ⟨_, hloop, e, he⟩ ↦ ?_, fun ⟨⟨e, he, huniq⟩, hloop⟩ ↦ ?_⟩
  · have hmem : ∀ f, G.Inc f x ↔ f = e := fun f ↦ by
      simpa only [mem_incidenceSet, mem_singleton_iff] using Set.ext_iff.mp he f
    exact ⟨⟨e, (hmem e).mpr rfl, fun f hf ↦ (hmem f).mp hf⟩, hloop⟩
  · refine ⟨he.vertex_mem, hloop, e, Set.ext fun f ↦ ?_⟩
    simp only [mem_incidenceSet, mem_singleton_iff]
    exact ⟨huniq f, fun hfe ↦ hfe ▸ he⟩

/-- On a loopless multigraph `G`, a vertex `x` is a leaf if and only if `x` is incident with a
unique nonloop edge of `G`. -/
theorem isLeaf_iff_existsUnique_isNonloopAt [G.Loopless] :
    G.IsLeaf x ↔ ∃! e, G.IsNonloopAt e x := by
  rw [isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
  exact ⟨fun ⟨⟨e, he, huniq⟩, _⟩ ↦ ⟨e, he.isNonloopAt, fun f hf ↦ huniq f hf.inc⟩,
    fun ⟨e, he, huniq⟩ ↦ ⟨⟨e, he.inc, fun f hf ↦ huniq f hf.isNonloopAt⟩,
      fun f ↦ G.not_isLoopAt f x⟩⟩

/-- A vertex `x` is a leaf of `G` if and only if its extended valency
`(G.incidenceSet x).encard + (G.loopSet x).encard` equals `1`. -/
theorem isLeaf_iff_encard_incidenceSet_add_encard_loopSet :
    G.IsLeaf x ↔ (G.incidenceSet x).encard + (G.loopSet x).encard = 1 := by
  refine ⟨fun ⟨_, hloop, hinc⟩ ↦ by simp [hloop, hinc], fun hsum ↦ ?_⟩
  have hloop_zero : (G.loopSet x).encard = 0 := by
    by_contra hne
    have h1 : 1 ≤ (G.loopSet x).encard := Order.one_le_iff_ne_zero.mpr hne
    have h2 : 1 ≤ (G.incidenceSet x).encard :=
      h1.trans (encard_le_encard (G.loopSet_subset_incidenceSet x))
    have hge := add_le_add h2 h1
    rw [hsum] at hge; norm_cast at hge
  have hinc : (G.incidenceSet x).encard = 1 := by simpa [hloop_zero] using hsum
  obtain ⟨e, he⟩ := encard_eq_one.mp hinc
  have hex : G.Inc e x := (G.mem_incidenceSet x e).mp (he ▸ mem_singleton e)
  exact ⟨hex.vertex_mem, encard_eq_zero.mp hloop_zero, hinc⟩

/-- A vertex `x` is a leaf of `G` if and only if its extended valency `G.eDegree x` equals `1`. -/
@[simp]
theorem isLeaf_iff_eDegree_eq_one : G.IsLeaf x ↔ G.eDegree x = 1 := by
  rw [isLeaf_iff_encard_incidenceSet_add_encard_loopSet, eDegree_def]

/-- Under finite incidence, a vertex `x` is a leaf of `G` if and only if `G.degree x = 1`. -/
theorem isLeaf_iff_degree_eq_one (hfin : (G.incidenceSet x).Finite) :
    G.IsLeaf x ↔ G.degree x = 1 := by
  rw [isLeaf_iff_eDegree_eq_one, ← Nat.cast_inj (R := ℕ∞), G.cast_degree_eq hfin, Nat.cast_one]

/-- A multigraph `F` is a spanning forest of `G` if `F` is a spanning subgraph of `G`, `F` is a
forest, and `F` has the same vertex reachability relation as `G`. -/
def IsSpanningForest (F G : Graph α β) : Prop :=
  F ≤s G ∧ F.IsForest ∧ ∀ ⦃x y : α⦄, F.Reachable x y ↔ G.Reachable x y

/-- Unfolding characterization of `Graph.IsSpanningForest`. -/
theorem isSpanningForest_def (F G : Graph α β) :
    F.IsSpanningForest G ↔
      F ≤s G ∧ F.IsForest ∧ ∀ ⦃x y : α⦄, F.Reachable x y ↔ G.Reachable x y := Iff.rfl

/-- A spanning forest of `G` is a spanning subgraph of `G`. -/
theorem IsSpanningForest.isSpanningSubgraph (h : F.IsSpanningForest G) : F ≤s G := h.1

/-- A spanning forest of `G` is a subgraph of `G`. -/
theorem IsSpanningForest.le (h : F.IsSpanningForest G) : F ≤ G := h.1.le

/-- A spanning forest of `G` has the same vertex set as `G`. -/
theorem IsSpanningForest.vertexSet_eq (h : F.IsSpanningForest G) : V(F) = V(G) := h.1.vertexSet_eq

/-- Every spanning forest is a forest. -/
theorem IsSpanningForest.isForest (h : F.IsSpanningForest G) : F.IsForest := h.2.1

/-- Reachability in a spanning forest agrees with reachability in the ambient multigraph. -/
theorem IsSpanningForest.reachable_iff (h : F.IsSpanningForest G) {y : α} :
    F.Reachable x y ↔ G.Reachable x y := @h.2.2 x y

/-- A spanning forest of `G` has the same number of connected components as `G`. -/
theorem IsSpanningForest.componentCount_eq (h : F.IsSpanningForest G) :
    F.componentCount = G.componentCount := by
  have hle : F ≤ G := h.le
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  refine Nat.card_congr (Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hle)) ⟨fun C D hCD ↦ ?_, fun C ↦ ?_⟩)
  · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
    induction D using SimpleGraph.ConnectedComponent.ind with | h w => ?_
    rw [toSimpleGraph_connectedComponentMk_eq_iff, h.reachable_iff]
    exact (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_map_iff hle).mp hCD
  · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
    exact ⟨F.toSimpleGraph.connectedComponentMk ⟨z.val, h.vertexSet_eq.symm ▸ z.property⟩,
      (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hle).mpr (Reachable.refl z.property)⟩

/-- A spanning forest of `G` is connected if and only if `G` is connected. -/
theorem IsSpanningForest.connected_iff (h : F.IsSpanningForest G) : F.Connected ↔ G.Connected := by
  rw [← componentCount_eq_one_iff, ← componentCount_eq_one_iff, h.componentCount_eq]

/-- A multigraph `T` is a spanning tree of `G` if `T` is a spanning subgraph of `G` and `T` is a
tree. -/
def IsSpanningTree (T G : Graph α β) : Prop := T ≤s G ∧ T.IsTree

/-- Unfolding characterization of `Graph.IsSpanningTree`. -/
theorem isSpanningTree_def (T G : Graph α β) : T.IsSpanningTree G ↔ T ≤s G ∧ T.IsTree := Iff.rfl

/-- A spanning tree of `G` is a spanning subgraph of `G`. -/
theorem IsSpanningTree.isSpanningSubgraph (h : T.IsSpanningTree G) : T ≤s G := h.1

/-- A spanning tree of `G` is a subgraph of `G`. -/
theorem IsSpanningTree.le (h : T.IsSpanningTree G) : T ≤ G := h.1.le

/-- A spanning tree of `G` has the same vertex set as `G`. -/
theorem IsSpanningTree.vertexSet_eq (h : T.IsSpanningTree G) : V(T) = V(G) := h.1.vertexSet_eq

/-- Every spanning tree is a tree. -/
theorem IsSpanningTree.isTree (h : T.IsSpanningTree G) : T.IsTree := h.2

/-- Any multigraph admitting a spanning tree is connected. -/
theorem IsSpanningTree.connected (h : T.IsSpanningTree G) : G.Connected := by
  rw [connected_iff_forall_reachable, ← h.vertexSet_eq]
  exact ⟨h.isTree.nonempty, fun x y hx hy ↦ (h.isTree.connected.reachable hx hy).mono h.le⟩

/-- Every spanning tree of `G` is a spanning forest of `G`. -/
theorem IsSpanningTree.isSpanningForest (h : T.IsSpanningTree G) : T.IsSpanningForest G := by
  refine ⟨h.isSpanningSubgraph, h.isTree.isForest, fun x y ↦ ⟨fun hr ↦ hr.mono h.le, fun hr ↦ ?_⟩⟩
  exact h.isTree.connected.reachable (h.vertexSet_eq.symm ▸ hr.left_mem)
    (h.vertexSet_eq.symm ▸ hr.right_mem)

/-- `T` is a spanning tree of `G` if and only if `T` is a spanning forest of `G` and `G` is
connected. -/
theorem isSpanningTree_iff_isSpanningForest_and_connected :
    T.IsSpanningTree G ↔ T.IsSpanningForest G ∧ G.Connected :=
  ⟨fun h ↦ ⟨h.isSpanningForest, h.connected⟩,
    fun ⟨hF, hG⟩ ↦ ⟨hF.isSpanningSubgraph, hF.connected_iff.mpr hG, hF.isForest⟩⟩

/-- The cyclomatic number (circuit rank / first Betti number) of a multigraph `G`, defined as
`E(G).ncard + G.componentCount - V(G).ncard`. When both `V(G)` and `E(G)` are finite,
`V(G).ncard ≤ E(G).ncard + G.componentCount` holds unconditionally so subtraction does not
truncate. -/
noncomputable def cyclomaticNumber (G : Graph α β) : ℕ :=
  E(G).ncard + G.componentCount - V(G).ncard

/-- Unfolding characterization of `Graph.cyclomaticNumber`. -/
theorem cyclomaticNumber_def (G : Graph α β) :
    G.cyclomaticNumber = E(G).ncard + G.componentCount - V(G).ncard := by rw [cyclomaticNumber]

/-- The empty multigraph has cyclomatic number `0`. -/
@[simp]
theorem cyclomaticNumber_bot : (⊥ : Graph α β).cyclomaticNumber = 0 := by simp [cyclomaticNumber]

end Definitions

/-! ### Arbitrary-Cardinality Characterizations and Permanence of Trees -/

section Characterizations

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Every multigraph forest is a simple graph (loopless with at most one edge between any pair of
vertices). -/
theorem IsForest.simple (hG : G.IsForest) : G.Simple where
  toLoopless := hG.loopless
  eq_of_isLink _ _ _ _ he hf := (hG.eq_of_isLink he hf).symm

/-- Every multigraph tree is loopless. -/
theorem IsTree.loopless (hG : G.IsTree) : G.Loopless := hG.isForest.loopless

/-- Every multigraph tree is simple. -/
theorem IsTree.simple (hG : G.IsTree) : G.Simple := hG.isForest.simple

/-- Every multigraph tree is bipartite. -/
theorem IsTree.isBipartite (hG : G.IsTree) : G.IsBipartite := hG.isForest.isBipartite

/-- In a tree, any two actual vertices are joined by a unique trail. -/
theorem IsTree.existsUnique_isTrail (hG : G.IsTree) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    ∃! p : G.Walk x y, p.IsTrail := by
  obtain ⟨p, hp⟩ := (hG.connected.reachable hx hy).exists_isPath
  exact ⟨p, hp.isTrail,
    fun q hq ↦ hG.isForest.eq_of_isPath ((hG.isForest.isPath_iff_isTrail q).mpr hq) hp⟩

/-- In a tree, any two actual vertices are joined by a unique path. -/
theorem IsTree.existsUnique_isPath (hG : G.IsTree) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    ∃! p : G.Walk x y, p.IsPath := by
  obtain ⟨p, hp⟩ := (hG.connected.reachable hx hy).exists_isPath
  exact ⟨p, hp, fun q hq ↦ hG.isForest.eq_of_isPath hq hp⟩

/-- On a connected multigraph `G`, an edge `e` is a bridge if and only if deleting `e` disconnects
`G`. -/
theorem Connected.isBridge_iff_not_connected_deleteEdges (hG : G.Connected) {e : β} :
    G.IsBridge e ↔ ¬ (G.deleteEdges {e}).Connected := by
  refine ⟨fun he hc ↦ ?_, fun hnc ↦ by_contra fun hnb ↦ hnc ?_⟩
  · obtain ⟨x, y, hxy, hnreach⟩ := isBridge_iff_exists_not_reachable_deleteEdges.mp he
    exact hnreach (hc.reachable (by simpa using hxy.left_mem) (by simpa using hxy.right_mem))
  · rw [connected_iff_forall_reachable]
    refine ⟨by simpa using hG.nonempty, fun x y hx hy ↦ ?_⟩
    rw [reachable_deleteEdges_iff_of_not_isBridge hnb]
    exact hG.reachable (by simpa using hx) (by simpa using hy)

/-- Deleting any actual edge from a tree disconnects it. -/
theorem IsTree.not_connected_deleteEdges (hG : G.IsTree) {e : β} (he : e ∈ E(G)) :
    ¬ (G.deleteEdges {e}).Connected :=
  hG.connected.isBridge_iff_not_connected_deleteEdges.mp (hG.isForest.isBridge he)

private theorem isTree_of_loopless_and_existsUnique_isPath (hloop : G.Loopless)
    (hne : V(G).Nonempty) (hpath : ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsPath) :
    G.IsTree := by
  refine ⟨connected_iff_forall_reachable.mpr ⟨hne, fun x y hx hy ↦ ?_⟩,
    isForest_def.mpr fun u c hc ↦ ?_⟩
  · obtain ⟨p, -, -⟩ := hpath x hx y hy; exact p.reachable hx
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ e h p =>
      obtain ⟨hp, hep⟩ := (Walk.cons_isCycle_iff e h p).mp hc
      have heq : h.toWalk = p.reverse :=
        (hpath u h.left_mem v h.right_mem).unique
          (h.isPath_toWalk_iff.mpr h.ne) ((Walk.isPath_reverse p).mpr hp)
      have he_mem : e ∈ p.reverse.edges := by rw [← heq]; simp
      rw [Walk.edges_reverse, List.mem_reverse] at he_mem
      exact hep he_mem

/-- Uniqueness of trails between all pairs of actual vertices on a nonempty multigraph is
equivalent to looplessness together with uniqueness of paths between all pairs of actual
vertices. -/
theorem existsUnique_isTrail_iff_loopless_and_existsUnique_isPath :
    (V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsTrail) ↔
      (G.Loopless ∧ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsPath) := by
  constructor
  · rintro ⟨hne, htrail⟩
    have hloop : G.Loopless := ⟨fun e u hl ↦ by
      have hu : u ∈ V(G) := hl.vertex_mem
      let hl' : G.IsLink e u u := isLink_self_iff.mpr hl
      have heq : hl'.toWalk = (Walk.nil : G.Walk u u) :=
        (htrail u hu u hu).unique hl'.isCycle_toWalk.isTrail Walk.isTrail_nil
      have hlen := congrArg Walk.length heq
      rw [hl'.length_toWalk, Walk.length_nil] at hlen; omega⟩
    refine ⟨hloop, hne, fun x hx y hy ↦ ?_⟩
    classical
    obtain ⟨p, -, huniq⟩ := htrail x hx y hy
    exact ⟨p.bypass, p.bypass_isPath, fun q hq ↦
      (huniq q hq.isTrail).trans (huniq p.bypass p.bypass_isPath.isTrail).symm⟩
  · rintro ⟨hloop, hne, hpath⟩
    have htree := isTree_of_loopless_and_existsUnique_isPath hloop hne hpath
    exact ⟨hne, fun x hx y hy ↦ htree.existsUnique_isTrail hx hy⟩

/-- A multigraph `G` is a tree if and only if `V(G)` is nonempty and every pair of actual vertices
is joined by a unique trail in `G`. -/
theorem isTree_iff_existsUnique_isTrail :
    G.IsTree ↔ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsTrail := by
  refine ⟨fun hG ↦ ⟨hG.nonempty, fun x hx y hy ↦ hG.existsUnique_isTrail hx hy⟩, fun h ↦ ?_⟩
  obtain ⟨hloop, hne, hpath⟩ := existsUnique_isTrail_iff_loopless_and_existsUnique_isPath.mp h
  exact isTree_of_loopless_and_existsUnique_isPath hloop hne hpath

/-- A multigraph `G` is a tree if and only if `G` is loopless, `V(G)` is nonempty, and every pair
of actual vertices is joined by a unique path in `G`. -/
theorem isTree_iff_loopless_and_existsUnique_isPath :
    G.IsTree ↔
      G.Loopless ∧ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsPath :=
  isTree_iff_existsUnique_isTrail.trans existsUnique_isTrail_iff_loopless_and_existsUnique_isPath

/-- A multigraph `G` is a tree if and only if `G` is connected and deleting any edge `e ∈ E(G)`
disconnects `G`. -/
theorem isTree_iff_connected_and_forall_not_connected_deleteEdges :
    G.IsTree ↔ G.Connected ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).Connected := by
  rw [isTree_def, isForest_iff_forall_isBridge]
  exact ⟨fun ⟨hc, hb⟩ ↦ ⟨hc, fun e he ↦ hc.isBridge_iff_not_connected_deleteEdges.mp (hb he)⟩,
    fun ⟨hc, hnc⟩ ↦ ⟨hc, fun e he ↦ hc.isBridge_iff_not_connected_deleteEdges.mpr (hnc e he)⟩⟩

/-- **Arbitrary-Cardinality Characterizations of Multigraph Trees (TFAE)**: equivalence of `IsTree`,
unique trails, looplessness + unique paths, and connectedness + single-edge disconnection. -/
theorem tfae_isTree (G : Graph α β) :
    List.TFAE
      [G.IsTree,
       V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsTrail,
       G.Loopless ∧ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsPath,
       G.Connected ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).Connected] := by
  tfae_have 1 ↔ 2 := G.isTree_iff_existsUnique_isTrail
  tfae_have 1 ↔ 3 := G.isTree_iff_loopless_and_existsUnique_isPath
  tfae_have 1 ↔ 4 := G.isTree_iff_connected_and_forall_not_connected_deleteEdges
  tfae_finish

/-- On the single-loop bouquet `Graph.bouquet v {e}`, `V` is nonempty and every pair of vertices in
`V` is joined by a unique path (the zero-step walk `.nil`, since a loop repeats its endpoint and is
a trail rather than a path), yet `Graph.bouquet v {e}` is not a tree. Thus `G.Loopless` is
indispensable in `Graph.isTree_iff_loopless_and_existsUnique_isPath`. -/
theorem bouquet_singleton_existsUnique_isPath_and_not_isTree (v : α) (e : β) :
    (V(Graph.bouquet v {e}).Nonempty ∧
      ∀ x ∈ V(Graph.bouquet v {e}), ∀ y ∈ V(Graph.bouquet v {e}),
        ∃! p : (Graph.bouquet v {e}).Walk x y, p.IsPath) ∧
      ¬ (Graph.bouquet v {e}).IsTree := by
  refine ⟨⟨⟨v, by simp⟩, fun x hx y hy ↦ ?_⟩, fun htree ↦ ?_⟩
  · rw [vertexSet_bouquet, mem_singleton_iff] at hx hy; subst hx; subst hy
    exact ⟨Walk.nil, by simp, fun p hp ↦ Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp)⟩
  · exact htree.loopless.not_isLoopAt e v (by simp)

end Characterizations

/-! ### Multigraph Isomorphism Invariance -/

section Isomorphism

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Transport connectedness forward along a multigraph isomorphism. -/
theorem Iso.connected (f : Iso G H) (hG : G.Connected) : H.Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  refine ⟨⟨(f.vertexEquiv ⟨x₀, hx₀⟩).val, (f.vertexEquiv ⟨x₀, hx₀⟩).property⟩, fun x y hx hy ↦ ?_⟩
  let x' : V(G) := f.vertexEquiv.symm ⟨x, hx⟩
  let y' : V(G) := f.vertexEquiv.symm ⟨y, hy⟩
  simpa [x', y'] using (f.reachable_iff x' y').mpr (hG.reachable x'.property y'.property)

/-- Being a tree is invariant under multigraph isomorphism. -/
theorem Iso.isTree_iff (f : Iso G H) : G.IsTree ↔ H.IsTree :=
  and_congr f.connected_iff.symm f.isForest_iff.symm

end Isomorphism

/-! ### Forest Vertex--Edge--Component Formula, Cyclomatic Number, and Finite Trees -/

section CyclomaticAndFiniteTrees

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An edgeless multigraph `Graph.noEdge X β` has `X.ncard` connected components. -/
@[simp]
theorem componentCount_noEdge (X : Set α) : (Graph.noEdge X β).componentCount = X.ncard := by
  let K : Graph α β := Graph.noEdge X β
  have hp_eq : ∀ {a b : α} (p : K.Walk a b), a = b := fun p ↦ by
    cases p with
    | nil => rfl
    | cons _ h _ => exact False.elim h
  rw [componentCount_eq_natCard_toSimpleGraph, Set.ncard_def]
  refine (Nat.card_congr (Equiv.ofBijective K.toSimpleGraph.connectedComponentMk
    ⟨fun u v huv ↦ ?_, fun C ↦ C.ind fun u ↦ ⟨u, rfl⟩⟩)).symm
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (toSimpleGraph_connectedComponentMk_eq_iff.mp huv)
  exact Subtype.ext (hp_eq p)

/-- In a forest, the set of bridges coincides with the entire edge set. -/
theorem IsForest.bridgeSet_eq_edgeSet (hG : G.IsForest) : G.bridgeSet = E(G) :=
  subset_antisymm G.bridgeSet_subset_edgeSet fun _ he ↦ mem_bridgeSet.mpr (hG.isBridge he)

/-- A forest with finitely many actual vertices automatically has finitely many actual edges. -/
theorem IsForest.finite_edgeSet [Finite V(G)] (hG : G.IsForest) : E(G).Finite :=
  hG.bridgeSet_eq_edgeSet ▸ G.finite_bridgeSet

/-- **Forest Vertex--Edge--Component Identity**: for any forest `G` with finitely many actual
vertices, `V(G).ncard = E(G).ncard + G.componentCount`. -/
theorem IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount [Finite V(G)]
    (hG : G.IsForest) : V(G).ncard = E(G).ncard + G.componentCount := by
  have hcnt := G.componentCount_deleteEdges_bridgeSet
  rw [hG.bridgeSet_eq_edgeSet] at hcnt
  have hdel : G.deleteEdges E(G) = Graph.noEdge V(G) β := by
    have hempty : E(G.deleteEdges E(G)) = ∅ := by simp
    simpa using edgeSet_eq_empty.mp hempty
  rw [hdel, componentCount_noEdge, add_comm] at hcnt; exact hcnt

/-- A tree with finitely many actual vertices automatically has finitely many actual edges. -/
theorem IsTree.finite_edgeSet [Finite V(G)] (hG : G.IsTree) : E(G).Finite :=
  hG.isForest.finite_edgeSet

/-- For any tree `G` with finitely many actual vertices, `V(G).ncard = E(G).ncard + 1`. -/
theorem IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one [Finite V(G)] (hG : G.IsTree) :
    V(G).ncard = E(G).ncard + 1 := by
  rw [hG.isForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount,
    componentCount_eq_one_iff.mpr hG.connected]

private theorem ncard_vertexSet_le_and_lt_of_not_isForest :
    ∀ (n : ℕ) {K : Graph α β} [Finite V(K)] [Finite E(K)], E(K).ncard = n →
      V(K).ncard ≤ E(K).ncard + K.componentCount ∧
        (¬ K.IsForest → V(K).ncard < E(K).ncard + K.componentCount)
  | 0, K, _, _, hn => by
    have hE : E(K) = ∅ := (ncard_eq_zero (Set.toFinite E(K))).mp hn
    have hF : K.IsForest := edgeSet_eq_empty.mp hE ▸ isForest_noEdge V(K)
    exact ⟨hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount.le, fun hnot ↦ (hnot hF).elim⟩
  | n + 1, K, _, _, hn => by
    by_cases hF : K.IsForest
    · exact ⟨hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount.le, fun hnot ↦ (hnot hF).elim⟩
    · have hex : ∃ e ∈ E(K), ¬ K.IsBridge e := by
        by_contra hall; push Not at hall; exact hF (isForest_iff_forall_isBridge.mpr hall)
      obtain ⟨e, heK, hnb⟩ := hex
      have hV' : Finite V(K.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
      have hE' : Finite E(K.deleteEdges {e}) :=
        Set.Finite.to_subtype ((Set.toFinite E(K)).subset deleteEdges_le.edgeSet_mono)
      have hcardE' : E(K.deleteEdges {e}).ncard = n := by
        have hstep := ncard_sdiff_singleton_add_one heK (Set.toFinite E(K))
        rw [edgeSet_deleteEdges]; omega
      have ih := @ncard_vertexSet_le_and_lt_of_not_isForest n (K.deleteEdges {e}) hV' hE' hcardE'
      have hc' := componentCount_deleteEdges_of_not_isBridge hnb
      have hv' : V(K.deleteEdges {e}).ncard = V(K).ncard := by rw [vertexSet_deleteEdges]
      have hle' := ih.1
      have hlt : V(K).ncard < E(K).ncard + K.componentCount := by omega
      exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- For any finite multigraph `G` (`Finite V(G)` and `Finite E(G)`),
`V(G).ncard ≤ E(G).ncard + G.componentCount`. -/
theorem ncard_vertexSet_le_ncard_edgeSet_add_componentCount [Finite V(G)] [Finite E(G)] :
    V(G).ncard ≤ E(G).ncard + G.componentCount :=
  (ncard_vertexSet_le_and_lt_of_not_isForest E(G).ncard rfl).1

/-- For any finite multigraph `G`, `V(G).ncard + G.cyclomaticNumber = E(G).ncard + G.componentCount`
without truncation. -/
theorem ncard_vertexSet_add_cyclomaticNumber [Finite V(G)] [Finite E(G)] :
    V(G).ncard + G.cyclomaticNumber = E(G).ncard + G.componentCount := by
  have hle := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [cyclomaticNumber_def]; omega

/-- On a finite multigraph `G`, the cyclomatic number vanishes if and only if `G` is a forest. -/
theorem cyclomaticNumber_eq_zero_iff_isForest [Finite V(G)] [Finite E(G)] :
    G.cyclomaticNumber = 0 ↔ G.IsForest := by
  refine ⟨fun hz ↦ by_contra fun hnot ↦ ?_, fun hF ↦ ?_⟩
  · have hlt := (ncard_vertexSet_le_and_lt_of_not_isForest E(G).ncard rfl).2 hnot
    have hadd := G.ncard_vertexSet_add_cyclomaticNumber; omega
  · have heq := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [cyclomaticNumber_def]; omega

private theorem cyclomaticNumber_deleteEdges_singleton_aux [Finite V(G)] [Finite E(G)] {e : β}
    (he : e ∈ E(G)) :
    V(G).ncard + (G.deleteEdges {e}).cyclomaticNumber + 1 =
      V(G).ncard + G.cyclomaticNumber + (G.deleteEdges {e}).componentCount - G.componentCount := by
  have hV' : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  have hE' : Finite E(G.deleteEdges {e}) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono)
  have hadd' := @ncard_vertexSet_add_cyclomaticNumber _ _ (G.deleteEdges {e}) hV' hE'
  rw [vertexSet_deleteEdges, edgeSet_deleteEdges] at hadd'
  have hadd := G.ncard_vertexSet_add_cyclomaticNumber
  have hEstep := ncard_sdiff_singleton_add_one he (Set.toFinite E(G))
  omega

/-- Deleting a bridge from a finite multigraph leaves its cyclomatic number unchanged. -/
theorem IsBridge.cyclomaticNumber_deleteEdges [Finite V(G)] [Finite E(G)] {e : β}
    (he : G.IsBridge e) : (G.deleteEdges {e}).cyclomaticNumber = G.cyclomaticNumber := by
  have haux := cyclomaticNumber_deleteEdges_singleton_aux he.mem_edgeSet
  have hc := he.componentCount_deleteEdges; omega

/-- Deleting a non-bridge actual edge `e ∈ E(G)` from a finite multigraph decreases its cyclomatic
number by `1`. -/
theorem cyclomaticNumber_deleteEdges_add_one_of_not_isBridge [Finite V(G)] [Finite E(G)] {e : β}
    (he : e ∈ E(G)) (hnb : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).cyclomaticNumber + 1 = G.cyclomaticNumber := by
  have haux := cyclomaticNumber_deleteEdges_singleton_aux he
  have hc := componentCount_deleteEdges_of_not_isBridge hnb; omega

/-- A finite multigraph `G` is a tree if and only if `G` is connected and
`V(G).ncard = E(G).ncard + 1`. -/
theorem isTree_iff_connected_and_ncard_vertexSet_eq [Finite V(G)] [Finite E(G)] :
    G.IsTree ↔ G.Connected ∧ V(G).ncard = E(G).ncard + 1 := by
  refine ⟨fun hG ↦ ⟨hG.connected, hG.ncard_vertexSet_eq_ncard_edgeSet_add_one⟩,
    fun ⟨hconn, hcard⟩ ↦ ⟨hconn, cyclomaticNumber_eq_zero_iff_isForest.mp ?_⟩⟩
  have hc : G.componentCount = 1 := componentCount_eq_one_iff.mpr hconn
  rw [cyclomaticNumber_def, hc, hcard]; omega

/-- A multigraph `G` with finitely many actual vertices is a tree if and only if `G` is a forest
and `V(G).ncard = E(G).ncard + 1`. -/
theorem isTree_iff_isForest_and_ncard_vertexSet_eq [Finite V(G)] :
    G.IsTree ↔ G.IsForest ∧ V(G).ncard = E(G).ncard + 1 := by
  refine ⟨fun hG ↦ ⟨hG.isForest, hG.ncard_vertexSet_eq_ncard_edgeSet_add_one⟩,
    fun ⟨hF, hcard⟩ ↦ ⟨componentCount_eq_one_iff.mp ?_, hF⟩⟩
  have hident := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount; omega

/-- **Finite Multigraph Tree Characterizations (TFAE)**: when both `V(G)` and `E(G)` are finite,
equivalence of the four general tree conditions with `Connected ∧ |V| = |E| + 1` and
`IsForest ∧ |V| = |E| + 1`. -/
theorem tfae_isTree_of_finite (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    List.TFAE
      [G.IsTree,
       V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsTrail,
       G.Loopless ∧ V(G).Nonempty ∧ ∀ x ∈ V(G), ∀ y ∈ V(G), ∃! p : G.Walk x y, p.IsPath,
       G.Connected ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).Connected,
       G.Connected ∧ V(G).ncard = E(G).ncard + 1,
       G.IsForest ∧ V(G).ncard = E(G).ncard + 1] := by
  tfae_have 1 ↔ 2 := G.isTree_iff_existsUnique_isTrail
  tfae_have 1 ↔ 3 := G.isTree_iff_loopless_and_existsUnique_isPath
  tfae_have 1 ↔ 4 := G.isTree_iff_connected_and_forall_not_connected_deleteEdges
  tfae_have 1 ↔ 5 := G.isTree_iff_connected_and_ncard_vertexSet_eq
  tfae_have 1 ↔ 6 := G.isTree_iff_isForest_and_ncard_vertexSet_eq
  tfae_finish

end CyclomaticAndFiniteTrees

/-! ### Leaf Deletion and Existence of Two Leaves in Finite Trees -/

section Leaves

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem exists_firstEdge_of_ne {a b : α} (w : G.Walk a b) (hab : a ≠ b) :
    ∃ e u, G.IsLink e a u ∧ e ∈ w.edges := by
  cases w with
  | nil => exact (hab rfl).elim
  | cons e h _ => exact ⟨e, _, h, by simp⟩

/-- Deleting a leaf `v` from a connected multigraph `G` with `(V(G) \ {v}).Nonempty` leaves a
connected multigraph `G.deleteVerts {v} = G.induce (V(G) \ {v})`. -/
theorem Connected.connected_deleteVerts_singleton_of_isLeaf {v : α} (hG : G.Connected)
    (hv : G.IsLeaf v) (hne : (V(G) \ {v}).Nonempty) : (G.deleteVerts {v}).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨by simpa using hne, fun x y hx hy ↦ ?_⟩
  rw [vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hx hy
  obtain ⟨p, hp⟩ := (hG.reachable hx.1 hy.1).exists_isPath
  refine reachable_deleteVerts_iff_exists_walk.mpr ⟨p, hx.1, fun z hz hzv ↦ ?_⟩
  rw [mem_singleton_iff] at hzv; subst hzv
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  obtain ⟨⟨e₀, -, huniq⟩, -⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hv
  obtain ⟨e₁, _, h₁, hmem₁⟩ := exists_firstEdge_of_ne q.reverse (Ne.symm hx.2)
  obtain ⟨e₂, _, h₂, hmem₂⟩ := exists_firstEdge_of_ne r (Ne.symm hy.2)
  rw [Walk.edges_reverse, List.mem_reverse] at hmem₁
  have he₁₂ : e₁ = e₂ := (huniq e₁ h₁.inc_left).trans (huniq e₂ h₂.inc_left).symm
  have htrail : (q.edges ++ r.edges).Nodup := by
    simpa only [Walk.isTrail_def, Walk.edges_append] using hp.isTrail
  exact List.disjoint_of_nodup_append htrail hmem₁ (he₁₂ ▸ hmem₂)

/-- Deleting a leaf `v` from a tree `G` with `(V(G) \ {v}).Nonempty` yields a tree
`G.deleteVerts {v}` (which is definitionally `G.induce (V(G) \ {v})`). -/
theorem IsTree.isTree_deleteVerts_singleton_of_isLeaf {v : α} (hG : G.IsTree)
    (hv : G.IsLeaf v) (hne : (V(G) \ {v}).Nonempty) : (G.deleteVerts {v}).IsTree :=
  ⟨hG.connected.connected_deleteVerts_singleton_of_isLeaf hv hne,
    hG.isForest.anti deleteVerts_le⟩

private theorem IsForest.isLeaf_start_of_isPath_maximal (hF : G.IsForest) {u w : α}
    {p : G.Walk u w} (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ ⦃x y : α⦄, x ∈ V(G) → y ∈ V(G) → ∀ q : G.Walk x y, q.IsPath →
      q.length ≤ p.length) : G.IsLeaf u := by
  cases p with
  | nil => simp at hlen
  | @cons _ x₁ _ e₁ h₁ p' =>
    rw [isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
    refine ⟨⟨e₁, h₁.inc_left, fun f hf ↦ ?_⟩, fun f ↦ hF.loopless.not_isLoopAt f u⟩
    obtain ⟨z, hfz⟩ := hf
    have ⟨_, hu_not⟩ := (Walk.isPath_cons e₁ h₁ p').mp hp
    have hz_mem : z ∈ (Walk.cons e₁ h₁ p').support := by
      by_contra hz_not
      let q : G.Walk z w := Walk.cons f hfz.symm (Walk.cons e₁ h₁ p')
      have hq : q.IsPath := (Walk.isPath_cons f hfz.symm _).mpr ⟨hp, hz_not⟩
      have hle := hmax hfz.right_mem (p'.end_mem_vertexSet h₁.right_mem) q hq
      simp only [q, Walk.length_cons] at hle; omega
    by_contra hfe
    have hf_not_edges : f ∉ (Walk.cons e₁ h₁ p').edges := by
      simp only [Walk.edges_cons, List.mem_cons, not_or]
      exact ⟨hfe, fun hfp' ↦ hu_not (p'.mem_support_of_isLink_of_mem_edges hfz hfp')⟩
    classical
    let r : G.Walk u z := (Walk.cons e₁ h₁ p').takeUntil z hz_mem
    have hf_not_r : f ∉ r.edges :=
      fun hfr ↦ hf_not_edges ((Walk.cons e₁ h₁ p').edges_takeUntil_subset_edges hz_mem hfr)
    exact isForest_def.mp hF (Walk.cons f hfz.symm r)
      ((Walk.cons_isCycle_iff f hfz.symm r).mpr ⟨hp.takeUntil hz_mem, hf_not_r⟩)

/-- Every finite tree `G` (`Finite V(G)`) with `2 ≤ V(G).ncard` contains at least two distinct
leaves `u ≠ w`. -/
theorem IsTree.exists_ne_isLeaf [Finite V(G)] (hG : G.IsTree) (hcard : 2 ≤ V(G).ncard) :
    ∃ u w, u ≠ w ∧ G.IsLeaf u ∧ G.IsLeaf w := by
  classical
  have hbound : ∀ ⦃x y : α⦄, x ∈ V(G) → ∀ q : G.Walk x y, q.IsPath →
      q.length + 1 ≤ V(G).ncard := by
    intro x y hx q hq
    have hsub : (q.support.toFinset : Set α) ⊆ V(G) :=
      fun z hz ↦ q.support_subset_vertexSet hx z (List.mem_toFinset.mp hz)
    have hle := ncard_le_ncard hsub (Set.toFinite V(G))
    rwa [ncard_coe_finset, List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support] at hle
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ V(G), ∃ b ∈ V(G), a ≠ b :=
    one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := (hG.connected.reachable ha hb).exists_isPath
  have hp₀_pos : 1 ≤ p₀.length := by
    by_contra h0
    have hzero : p₀.length = 0 := by omega
    exact hab (Walk.eq_of_length_eq_zero hzero)
  let L : Finset ℕ := (Finset.range (V(G).ncard + 1)).filter fun k ↦
    ∃ u ∈ V(G), ∃ w ∈ V(G), ∃ p : G.Walk u w, p.IsPath ∧ p.length = k
  have hmemL : ∀ ⦃x y : α⦄, x ∈ V(G) → y ∈ V(G) → ∀ q : G.Walk x y, q.IsPath → q.length ∈ L := by
    intro x y hx hy q hq
    have hbnd := @hbound x y hx q hq
    have hlt : q.length < V(G).ncard + 1 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, x, hx, y, hy, q, hq, rfl⟩
  have hLne : L.Nonempty := ⟨p₀.length, hmemL ha hb p₀ hp₀⟩
  obtain ⟨-, u, -, w, -, p, hp, hplen⟩ := Finset.mem_filter.mp (L.max'_mem hLne)
  have hmax : ∀ ⦃x y : α⦄, x ∈ V(G) → y ∈ V(G) → ∀ q : G.Walk x y, q.IsPath →
      q.length ≤ p.length := fun x y hx hy q hq ↦ hplen ▸ L.le_max' q.length (hmemL hx hy q hq)
  have hlen : 1 ≤ p.length := le_trans hp₀_pos (hmax ha hb p₀ hp₀)
  have huw : u ≠ w := by
    rintro rfl
    have : p.length = 0 := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp); omega
  exact ⟨u, w, huw, hG.isForest.isLeaf_start_of_isPath_maximal hp hlen hmax,
    hG.isForest.isLeaf_start_of_isPath_maximal (p := p.reverse)
      ((Walk.isPath_reverse p).mpr hp) (by simpa using hlen)
      (fun x y hx hy q hq ↦ by simpa using hmax hx hy q hq)⟩

end Leaves

/-! ### Zorn Extension to Maximal Forest Restrictions, Spanning Forests, and Spanning Trees -/

section SpanningForestsAndTrees

variable {α : Type u} {β : Type v} {G F : Graph α β}

/-- Restricting a multigraph `G` to any edge subset `E₀` yields a spanning subgraph of `G`. -/
@[simp]
theorem restrict_isSpanningSubgraph (G : Graph α β) (E₀ : Set β) : G.restrict E₀ ≤s G :=
  ⟨restrict_le, vertexSet_restrict G E₀⟩

private theorem exists_mem_chain_edges_subset {c : Set (Set β)} (hc : IsChain (· ⊆ ·) c)
    (hcne : c.Nonempty) : ∀ L : List β, (∀ e ∈ L, e ∈ ⋃₀ c) → ∃ B₀ ∈ c, ∀ e ∈ L, e ∈ B₀
  | [], _ => ⟨hcne.some, hcne.some_mem, by simp⟩
  | e :: L, hL => by
    obtain ⟨B₁, hB₁, heB₁⟩ := mem_sUnion.mp (hL e List.mem_cons_self)
    obtain ⟨B₂, hB₂, hLB₂⟩ :=
      exists_mem_chain_edges_subset hc hcne L (fun f hf ↦ hL f (List.mem_cons_of_mem e hf))
    obtain ⟨B₀, hB₀, h₁, h₂⟩ := hc.directedOn B₁ hB₁ B₂ hB₂
    exact ⟨B₀, hB₀, fun f hf ↦
      (List.mem_cons.mp hf).elim (fun h ↦ h ▸ h₁ heB₁) fun hf' ↦ h₂ (hLB₂ f hf')⟩

/-- Every forest edge subset `I ⊆ E(G)` (`(G.restrict I).IsForest`) extends to an
inclusion-maximal forest edge subset `B ⊆ E(G)`. -/
theorem exists_maximal_isForest_restrict {I : Set β} (hIE : I ⊆ E(G))
    (hI : (G.restrict I).IsForest) :
    ∃ B : Set β, I ⊆ B ∧ Maximal (fun B ↦ B ⊆ E(G) ∧ (G.restrict B).IsForest) B := by
  let S : Set (Set β) := {B : Set β | B ⊆ E(G) ∧ (G.restrict B).IsForest}
  refine zorn_subset_nonempty S (fun c hcs hc hcne ↦ ?_) I ⟨hIE, hI⟩
  refine ⟨⋃₀ c, ⟨sUnion_subset fun B hB ↦ (hcs hB).1, isForest_def.mpr fun u p hp ↦ ?_⟩,
    fun B hB ↦ subset_sUnion_of_mem hB⟩
  obtain ⟨B₀, hB₀, hpB₀⟩ :=
    exists_mem_chain_edges_subset hc hcne p.edges fun e he ↦ (p.edges_subset_edgeSet he).2
  have hle : G.restrict B₀ ≤ G.restrict (⋃₀ c) := G.restrict_mono_right (subset_sUnion_of_mem hB₀)
  have hpE₀ : ∀ e, e ∈ p.edges → e ∈ E(G.restrict B₀) :=
    fun e he ↦ ⟨(p.edges_subset_edgeSet he).1, hpB₀ e he⟩
  exact isForest_def.mp (hcs hB₀).2 (p.transfer hle hpE₀)
    ((Walk.isCycle_transfer hle p hpE₀).mpr hp)

/-- Deleting an edge `e ∉ B` from `G.restrict (insert e B)` recovers `G.restrict B`. -/
theorem restrict_insert_deleteEdges_singleton {B : Set β} {e : β} (heB : e ∉ B) :
    (G.restrict (insert e B)).deleteEdges {e} = G.restrict B := by
  refine Graph.ext (by simp) fun f a b ↦ ?_
  simp only [deleteEdges_isLink, restrict_isLink, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨⟨hf, hab⟩, hfe⟩ ↦ ⟨hf.resolve_left hfe, hab⟩,
    fun ⟨hfB, hab⟩ ↦ ⟨⟨Or.inr hfB, hab⟩, fun hfe ↦ heB (hfe ▸ hfB)⟩⟩

/-- If `G.restrict B` is a forest while `G.restrict (insert e B)` is not a forest, then `e` is not
a bridge of `G.restrict (insert e B)`. -/
theorem IsForest.not_isBridge_insert_of_not_isForest_restrict {B : Set β}
    (hBF : (G.restrict B).IsForest) {e : β} (hnotF : ¬ (G.restrict (insert e B)).IsForest) :
    ¬ (G.restrict (insert e B)).IsBridge e := by
  intro hb
  refine hnotF (isForest_def.mpr fun w c hc ↦ ?_)
  have he_not_c : e ∉ c.edges := hb.notMem_edges_of_isCycle hc
  have hle : G.restrict B ≤ G.restrict (insert e B) := G.restrict_mono_right (subset_insert e B)
  have hcB : ∀ f, f ∈ c.edges → f ∈ E(G.restrict B) := fun f hf ↦ by
    have hf' := c.edges_subset_edgeSet hf
    rw [edgeSet_restrict, mem_inter_iff, mem_insert_iff] at hf'
    exact ⟨hf'.1, hf'.2.resolve_left fun hfe ↦ he_not_c (hfe ▸ hf)⟩
  exact isForest_def.mp hBF (c.transfer hle hcB) ((Walk.isCycle_transfer hle c hcB).mpr hc)

/-- If `G.restrict B` is a forest, `e ∉ B` links `u` and `v` in `G`, and `G.restrict (insert e B)`
is not a forest, then `u` and `v` are already reachable in `G.restrict B`. -/
theorem IsForest.reachable_restrict_of_not_isForest_insert {B : Set β}
    (hBF : (G.restrict B).IsForest) {e : β} {u v : α} (he : G.IsLink e u v) (heB : e ∉ B)
    (hnotF : ¬ (G.restrict (insert e B)).IsForest) :
    (G.restrict B).Reachable u v := by
  have hnb : ¬ (G.restrict (insert e B)).IsBridge e :=
    hBF.not_isBridge_insert_of_not_isForest_restrict hnotF
  have he' : (G.restrict (insert e B)).IsLink e u v := ⟨mem_insert e B, he⟩
  have hr' : ((G.restrict (insert e B)).deleteEdges {e}).Reachable u v :=
    by_contra fun hnr ↦ hnb (he'.isBridge_iff_not_reachable_deleteEdges.mpr hnr)
  rwa [G.restrict_insert_deleteEdges_singleton heB] at hr'

/-- An edge subset `B` is inclusion-maximal among `{B ⊆ E(G) | (G.restrict B).IsForest}` if and
only if `B ⊆ E(G)` and `G.restrict B` is a spanning forest of `G`. -/
theorem maximal_isForest_restrict_iff_isSpanningForest {B : Set β} :
    Maximal (fun B ↦ B ⊆ E(G) ∧ (G.restrict B).IsForest) B ↔
      B ⊆ E(G) ∧ (G.restrict B).IsSpanningForest G := by
  constructor
  · intro hmax
    have hBE : B ⊆ E(G) := hmax.prop.1
    have hBF : (G.restrict B).IsForest := hmax.prop.2
    refine ⟨hBE, G.restrict_isSpanningSubgraph B, hBF, fun x y ↦ ⟨Reachable.mono restrict_le, ?_⟩⟩
    have hlink : ∀ {e u v}, G.IsLink e u v → (G.restrict B).Reachable u v := by
      intro e u v he
      by_cases heB : e ∈ B
      · exact IsLink.reachable (e := e) (by simp [heB, he])
      · have hnotF : ¬ (G.restrict (insert e B)).IsForest := fun hF' ↦
          heB (hmax.le_of_ge ⟨insert_subset he.edge_mem hBE, hF'⟩
            (subset_insert e B) (mem_insert e B))
        exact hBF.reachable_restrict_of_not_isForest_insert he heB hnotF
    intro hr; obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl (by simpa using hx)
    | cons e he p ih => exact (hlink he).trans (ih he.right_mem)
  · rintro ⟨hBE, hSF⟩
    refine ⟨⟨hBE, hSF.isForest⟩, fun B' ⟨hB'E, hB'F⟩ hBB' e heB' ↦ ?_⟩
    by_contra heB
    obtain ⟨x, y, he⟩ := G.exists_isLink_of_mem_edgeSet (hB'E heB')
    obtain ⟨p, hp⟩ := (hSF.reachable_iff.mpr he.reachable).symm.exists_isPath
    have hle : G.restrict B ≤ G.restrict B' := G.restrict_mono_right hBB'
    let q : (G.restrict B').Walk y x := p.mapLe hle
    have he_not_q : e ∉ q.edges := by
      rw [Walk.edges_mapLe_eq_edges]; exact fun hep ↦ heB (p.edges_subset_edgeSet hep).2
    have he' : (G.restrict B').IsLink e x y := ⟨heB', he⟩
    exact isForest_def.mp hB'F (Walk.cons e he' q)
      ((Walk.cons_isCycle_iff e he' q).mpr ⟨hp.mapLe hle, he_not_q⟩)

/-- Every multigraph `G` (without finiteness assumptions) admits a spanning forest. -/
theorem exists_isSpanningForest (G : Graph α β) : ∃ F : Graph α β, F.IsSpanningForest G := by
  have h0 : (G.restrict (∅ : Set β)).IsForest := by
    have heq : G.restrict (∅ : Set β) = Graph.noEdge V(G) β := by ext <;> simp
    exact heq ▸ isForest_noEdge V(G)
  obtain ⟨B, -, hmax⟩ := G.exists_maximal_isForest_restrict (empty_subset E(G)) h0
  exact ⟨G.restrict B, (maximal_isForest_restrict_iff_isSpanningForest.mp hmax).2⟩

/-- When `V(G)` is finite, every spanning forest `F` of `G` has finitely many edges. -/
theorem IsSpanningForest.finite_edgeSet [Finite V(G)] (hF : F.IsSpanningForest G) :
    E(F).Finite := by
  have : Finite V(F) := by rwa [hF.vertexSet_eq]
  exact hF.isForest.finite_edgeSet

/-- When `V(G)` is finite, every spanning forest `F` of `G` satisfies
`E(F).ncard + G.componentCount = V(G).ncard`. -/
theorem IsSpanningForest.ncard_edgeSet_add_componentCount [Finite V(G)]
    (hF : F.IsSpanningForest G) : E(F).ncard + G.componentCount = V(G).ncard := by
  have : Finite V(F) := by rwa [hF.vertexSet_eq]
  have hident := hF.isForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [hF.vertexSet_eq, hF.componentCount_eq] at hident; exact hident.symm

/-- When both `V(G)` and `E(G)` are finite, the number of co-tree (fundamental-cycle) edges
`E(G) \ E(F)` outside any spanning forest `F` of `G` equals `G.cyclomaticNumber`. -/
theorem IsSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber [Finite V(G)] [Finite E(G)]
    (hF : F.IsSpanningForest G) : (E(G) \ E(F)).ncard = G.cyclomaticNumber := by
  have hsdiff := ncard_sdiff_add_ncard_of_subset hF.le.edgeSet_mono (Set.toFinite E(G))
  have hforest := hF.ncard_edgeSet_add_componentCount
  have hcyc := G.ncard_vertexSet_add_cyclomaticNumber; omega

/-- Every connected multigraph (without finiteness assumptions) admits a spanning tree. -/
theorem Connected.exists_isSpanningTree (hG : G.Connected) :
    ∃ T : Graph α β, T.IsSpanningTree G := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  exact ⟨F, isSpanningTree_iff_isSpanningForest_and_connected.mpr ⟨hF, hG⟩⟩

/-- A multigraph `G` is connected if and only if `G` admits a spanning tree. -/
theorem connected_iff_exists_isSpanningTree :
    G.Connected ↔ ∃ T : Graph α β, T.IsSpanningTree G :=
  ⟨Connected.exists_isSpanningTree, fun ⟨_, hT⟩ ↦ hT.connected⟩

end SpanningForestsAndTrees

/-! ### Non-Vacuity and Non-Tautology Witnesses on Nontrivial Carriers -/

section Witnesses

/-- Positive witness for `IsTree` and `IsLeaf` on `Bool`: `Graph.banana false true {false}` has a
nontrivial vertex set, is a tree, and has leaves at both `false` and `true`. -/
theorem exists_nontrivial_isTree_and_isLeaf_bool :
    ∃ G : Graph Bool Bool, V(G).Nontrivial ∧ G.IsTree ∧ G.IsLeaf false ∧ G.IsLeaf true := by
  let G : Graph Bool Bool := Graph.banana false true {false}
  have hV : V(G).Nontrivial := ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩
  have hinc_f : G.incidenceSet false = {false} := by ext e; simp [G]
  have hinc_t : G.incidenceSet true = {false} := by ext e; simp [G]
  exact ⟨G, hV, isTree_banana_singleton Bool.false_ne_true false,
    ⟨by simp [G], by ext e; simp [G], hinc_f ▸ encard_singleton false⟩,
    ⟨by simp [G], by ext e; simp [G], hinc_t ▸ encard_singleton false⟩⟩

/-- Negative witness for `IsTree` and `IsLeaf` on `Bool`: the digon `Graph.banana false true univ`
is connected and loopless with `V(G).Nontrivial`, yet is not a tree and `false` is not a leaf. -/
theorem exists_connected_loopless_not_isTree_and_not_isLeaf_bool :
    ∃ G : Graph Bool Bool,
      V(G).Nontrivial ∧ G.Connected ∧ G.Loopless ∧ ¬ G.IsTree ∧ ¬ G.IsLeaf false := by
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hV : V(G).Nontrivial := ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  have hntree : ¬ G.IsTree := fun htree ↦ Bool.false_ne_true <|
    htree.simple.eq_of_isLink (x := false) (y := true) (by simp [G]) (by simp [G])
  have hnleaf : ¬ G.IsLeaf false := fun hleaf ↦ by
    obtain ⟨⟨_, -, huniq⟩, -⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hleaf
    exact Bool.false_ne_true ((huniq false (by simp [G])).trans (huniq true (by simp [G])).symm)
  exact ⟨G, hV, hconn, ⟨fun e x hx ↦ by simp [G] at hx⟩, hntree, hnleaf⟩

/-- Positive witness for `IsSpanningTree` and `IsSpanningForest` on `Bool`: the 1-edge graph
`Graph.banana false true {false}` is a strict spanning tree and spanning forest of the digon. -/
theorem exists_lt_and_isSpanningTree_and_isSpanningForest_bool :
    ∃ T G : Graph Bool Bool, T < G ∧ T.IsSpanningTree G ∧ T.IsSpanningForest G := by
  let T : Graph Bool Bool := Graph.banana false true {false}
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hspan : T ≤s G := IsSpanningSubgraph.banana_mono (subset_univ {false})
  have hT : T.IsSpanningTree G := ⟨hspan, isTree_banana_singleton Bool.false_ne_true false⟩
  have hne : T ≠ G := fun heq ↦ by
    have hmem : (true : Bool) ∈ E(G) := by simp [G]
    rw [← heq] at hmem; simp [T] at hmem
  exact ⟨T, G, lt_of_le_of_ne hspan.le hne, hT, hT.isSpanningForest⟩

/-- Negative witness for `IsSpanningForest` and `IsSpanningTree` on `Bool`: the edgeless spanning
subgraph of `Graph.banana false true {false}` is a forest, yet not a spanning forest or tree. -/
theorem exists_isForest_not_isSpanningForest_and_not_isSpanningTree_bool :
    ∃ F G : Graph Bool Bool,
      F ≤s G ∧ F.IsForest ∧ ¬ F.IsSpanningForest G ∧ ¬ F.IsSpanningTree G := by
  let F : Graph Bool Bool := Graph.noEdge {false, true} Bool
  let G : Graph Bool Bool := Graph.banana false true {false}
  have hspan : F ≤s G := ⟨noEdge_le_iff.mpr (by simp [G]), by simp [F, G]⟩
  have hnSF : ¬ F.IsSpanningForest G := fun hSF ↦ by
    have hrG : G.Reachable false true := IsLink.reachable (e := false) (by simp [G])
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hSF.reachable_iff.mpr hrG)
    cases p with
    | cons _ h _ => exact h
  exact ⟨F, G, hspan, isForest_noEdge {false, true}, hnSF, fun hST ↦ hnSF hST.isSpanningForest⟩

end Witnesses

end Graph
