module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Bridge Reachability Sets, Isometric Component Metrics, and Bridge Cuts

This module develops the metric and structural theory of bridges in `SimpleGraph V` for arbitrary
vertex types `V`, generalizing the finite-vertex `SimpleGraph.edgeSide` API of `TauCeti` to
arbitrary carriers and proving isometric preservation of graph distances on bridge components:

* **Bridge reachability sets**: defines `SimpleGraph.bridgeReachSet G x y` as the set of vertices
  reachable from `x` after deleting `s(x, y)`, identifies it with the connected-component support
  and with `(G.edgeSide x y : Set V)` when `[Fintype V]`, and establishes disjointness,
  complementation in preconnected graphs, cardinality/nontriviality dichotomy for connected finite
  graphs, and exact boundary-crossing uniqueness.
* **Induced connectivity, path avoidance, and isometric metric decomposition**: proves that
  `G.induce (G.bridgeReachSet x y)` is always connected, that every trail (hence every path)
  between vertices of `G.bridgeReachSet x y` avoids a bridge `s(x, y)` and remains inside
  `G.bridgeReachSet x y`, that `G.induce (G.bridgeReachSet x y)` is an isometric subgraph of `G`
  for both `edist` and `dist`, and that distances across a bridge decompose additively as
  `G.dist u v = G.dist u x + 1 + G.dist y v`.
* **Component eccentricity and cut-predicate bridge certificates**: proves finiteness, distance
  upper bounds, attainment, and nontriviality lower bounds (`≥ 1`) for the eccentricity of `x` in
  `G.induce (G.bridgeReachSet x y)` on finite vertex types, and introduces the cut certificate
  `SimpleGraph.IsBridgeCut G S x y` identifying bridges and their reachability sets without walk
  induction.
* **Concrete witnesses**: verifies all structural and metric statements on `pathGraph 3` (positive
  witness on `Fin 3`) and `cycleGraph 3` (negative sharpness witness on `Fin 3`).

## Main declarations

* `SimpleGraph.bridgeReachSet`, `SimpleGraph.bridgeReachSet_def`, `SimpleGraph.mem_bridgeReachSet`,
  `SimpleGraph.bridgeReachSet_eq_supp`, `SimpleGraph.coe_edgeSide_eq_bridgeReachSet`,
  `SimpleGraph.self_mem_bridgeReachSet`, `SimpleGraph.IsBridge.notMem_bridgeReachSet`,
  `SimpleGraph.IsBridge.notMem_bridgeReachSet_swap`,
  `SimpleGraph.IsBridge.disjoint_bridgeReachSet`, `SimpleGraph.IsBridge.adj_of_sym2`,
  `SimpleGraph.Preconnected.adj_of_isBridge`, `SimpleGraph.Iso.image_bridgeReachSet`,
  `SimpleGraph.Preconnected.mem_bridgeReachSet_or_swap`,
  `SimpleGraph.Preconnected.mem_bridgeReachSet_swap_iff_notMem`,
  `SimpleGraph.Preconnected.bridgeReachSet_union_swap`,
  `SimpleGraph.Connected.nontrivial_bridgeReachSet_or_iff_three_le_card`,
  `SimpleGraph.left_eq_of_mem_bridgeReachSet_of_notMem_of_adj`,
  `SimpleGraph.right_eq_of_mem_bridgeReachSet_of_notMem_of_adj`,
  `SimpleGraph.IsBridge.left_eq_of_mem_bridgeReachSet_of_adj_or_eq`,
  `SimpleGraph.IsBridge.right_eq_of_mem_bridgeReachSet_of_adj_or_eq`
* `SimpleGraph.connected_induce_bridgeReachSet`,
  `SimpleGraph.IsBridge.notMem_edges_of_isTrail_of_mem_bridgeReachSet`,
  `SimpleGraph.IsBridge.notMem_edges_of_isPath_of_mem_bridgeReachSet`,
  `SimpleGraph.IsBridge.mem_bridgeReachSet_of_mem_support_of_isPath`,
  `SimpleGraph.IsBridge.edist_induce_bridgeReachSet`,
  `SimpleGraph.IsBridge.dist_induce_bridgeReachSet`,
  `SimpleGraph.IsBridge.edist_eq_add_one_add_of_adj`,
  `SimpleGraph.IsBridge.dist_eq_add_one_add_of_adj`,
  `SimpleGraph.Connected.edist_eq_add_one_add_of_isBridge`,
  `SimpleGraph.Connected.dist_eq_add_one_add_of_isBridge`
* `SimpleGraph.eccent_induce_bridgeReachSet_ne_top`,
  `SimpleGraph.IsBridge.dist_left_le_toNat_eccent_induce_bridgeReachSet`,
  `SimpleGraph.IsBridge.exists_dist_left_eq_toNat_eccent_induce_bridgeReachSet`,
  `SimpleGraph.one_le_toNat_eccent_induce_bridgeReachSet_of_nontrivial`,
  `SimpleGraph.IsBridgeCut`, `SimpleGraph.isBridgeCut_def`, `SimpleGraph.IsBridgeCut.adj`,
  `SimpleGraph.IsBridgeCut.left_mem`, `SimpleGraph.IsBridgeCut.right_notMem`,
  `SimpleGraph.IsBridgeCut.unique_crossing`, `SimpleGraph.IsBridgeCut.compl`,
  `SimpleGraph.isBridgeCut_compl_iff`, `SimpleGraph.Iso.isBridgeCut_image_iff`,
  `SimpleGraph.IsBridgeCut.map_iso`, `SimpleGraph.IsBridgeCut.sym2_eq`,
  `SimpleGraph.IsBridgeCut.eq_endpoints`, `SimpleGraph.IsBridgeCut.isBridge`,
  `SimpleGraph.IsBridgeCut.bridgeReachSet_eq_of_preconnected`,
  `SimpleGraph.IsBridgeCut.bridgeReachSet_swap_eq_of_preconnected`,
  `SimpleGraph.IsBridgeCut.bridgeReachSet_eq`,
  `SimpleGraph.IsBridge.isBridgeCut_bridgeReachSet`,
  `SimpleGraph.isBridge_and_adj_iff_exists_isBridgeCut`,
  `SimpleGraph.IsBridgeCut.induceNegIso`, `SimpleGraph.IsBridgeCut.inducePosIso`,
  `SimpleGraph.IsBridgeCut.mem_iff_of_adj_ne`,
  `SimpleGraph.IsBridgeCut.mem_iff_of_walk_notMem_edges`,
  `SimpleGraph.IsBridgeCut.notMem_edges_of_isTrail`,
  `SimpleGraph.IsBridgeCut.mem_of_mem_support_of_isTrail`,
  `SimpleGraph.IsBridgeCut.preconnected_induce_iff`,
  `SimpleGraph.IsBridgeCut.card_add_card_compl`, `SimpleGraph.IsBridgeCut.card_lt`
* `SimpleGraph.pathGraph_three_isBridgeCut_zero_one`,
  `SimpleGraph.pathGraph_three_isBridge_zero_one`,
  `SimpleGraph.pathGraph_three_bridgeReachSet_zero_one`,
  `SimpleGraph.pathGraph_three_bridgeReachSet_one_zero`,
  `SimpleGraph.cycleGraph_three_not_isBridge_zero_one`,
  `SimpleGraph.cycleGraph_three_bridgeReachSet_zero_one`,
  `SimpleGraph.cycleGraph_three_not_exists_isBridgeCut_zero_one`

## References

* Roger Su, Bakhadyr Khoussainov, Simone Linz, *Quasi-Isometric Graph Simplification*,
  arXiv:2111.13238 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Bridge Reachability Sets -/

section BridgeReachSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y z : V}

/-- The set of vertices reachable from `x` in `G` after deleting the edge `s(x, y)`. -/
@[expose] def bridgeReachSet (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | (G.deleteEdges {s(x, y)}).Reachable x z}

/-- Definitional unfolding of `SimpleGraph.bridgeReachSet`. -/
theorem bridgeReachSet_def (G : SimpleGraph V) (x y : V) :
    G.bridgeReachSet x y = {z : V | (G.deleteEdges {s(x, y)}).Reachable x z} :=
  rfl

@[simp, grind =]
theorem mem_bridgeReachSet :
    z ∈ G.bridgeReachSet x y ↔ (G.deleteEdges {s(x, y)}).Reachable x z :=
  Iff.rfl

/-- `G.bridgeReachSet x y` equals the support of the connected component of `x` in
`G.deleteEdges {s(x, y)}`. -/
theorem bridgeReachSet_eq_supp (G : SimpleGraph V) (x y : V) :
    G.bridgeReachSet x y = ((G.deleteEdges {s(x, y)}).connectedComponentMk x).supp := by
  ext z
  simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]

/-- On a finite vertex type, the coercion of `TauCeti`'s `G.edgeSide x y` equals
`G.bridgeReachSet x y`. -/
@[simp]
theorem coe_edgeSide_eq_bridgeReachSet [Fintype V] (G : SimpleGraph V) (x y : V) :
    (G.edgeSide x y : Set V) = G.bridgeReachSet x y := by
  ext z
  simp [mem_edgeSide]

/-- The base vertex `x` always belongs to `G.bridgeReachSet x y`. -/
theorem self_mem_bridgeReachSet (G : SimpleGraph V) (x y : V) :
    x ∈ G.bridgeReachSet x y :=
  .rfl

/-- `G.bridgeReachSet x y` is always nonempty since it contains `x`. -/
theorem bridgeReachSet_nonempty (G : SimpleGraph V) (x y : V) :
    (G.bridgeReachSet x y).Nonempty :=
  ⟨x, G.self_mem_bridgeReachSet x y⟩

/-- Two vertices in `G.bridgeReachSet x y` remain reachable from each other after deleting
`s(x, y)`. -/
theorem reachable_deleteEdges_of_mem_bridgeReachSet {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet x y) :
    (G.deleteEdges {s(x, y)}).Reachable u v :=
  (mem_bridgeReachSet.mp hu).symm.trans (mem_bridgeReachSet.mp hv)

/-- Every vertex in `G.bridgeReachSet x y` is reachable from `x` in `G`. -/
theorem reachable_of_mem_bridgeReachSet {u : V} (hu : u ∈ G.bridgeReachSet x y) :
    G.Reachable x u :=
  (mem_bridgeReachSet.mp hu).mono (deleteEdges_le _)

/-- The opposite endpoint `y` lies outside `G.bridgeReachSet x y` if and only if `s(x, y)` is a
bridge of `G`. -/
theorem notMem_bridgeReachSet_iff : y ∉ G.bridgeReachSet x y ↔ G.IsBridge s(x, y) := by
  rw [mem_bridgeReachSet, isBridge_iff]

/-- If `s(x, y)` is a bridge of `G`, then `y ∉ G.bridgeReachSet x y`. -/
theorem IsBridge.notMem_bridgeReachSet (h : G.IsBridge s(x, y)) :
    y ∉ G.bridgeReachSet x y :=
  notMem_bridgeReachSet_iff.mpr h

/-- If `s(x, y)` is a bridge of `G`, then `x ∉ G.bridgeReachSet y x`. -/
theorem IsBridge.notMem_bridgeReachSet_swap (h : G.IsBridge s(x, y)) :
    x ∉ G.bridgeReachSet y x := by
  rw [Sym2.eq_swap] at h
  exact h.notMem_bridgeReachSet

/-- The two reachability sides of a bridge `s(x, y)` are disjoint. -/
theorem IsBridge.disjoint_bridgeReachSet (h : G.IsBridge s(x, y)) :
    Disjoint (G.bridgeReachSet x y) (G.bridgeReachSet y x) := by
  refine Set.disjoint_left.mpr fun z hx hy ↦ h.notMem_bridgeReachSet ?_
  rw [mem_bridgeReachSet, Sym2.eq_swap] at hy
  exact mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hx).trans hy.symm)

/-- A bridge `s(x, y)` whose endpoints are reachable in `G` is an edge of `G`. -/
theorem IsBridge.adj_of_sym2 (h : G.IsBridge s(x, y)) (hr : G.Reachable x y) :
    G.Adj x y :=
  h.reachable_iff_adj.mp hr

/-- In a preconnected graph, every bridge `s(x, y)` is an edge of `G`. -/
theorem Preconnected.adj_of_isBridge (hG : G.Preconnected) (h : G.IsBridge s(x, y)) :
    G.Adj x y :=
  h.reachable_iff_adj.mp (hG x y)

private theorem Iso.mem_bridgeReachSet_map (e : G ≃g H) {u v z : V}
    (hz : z ∈ G.bridgeReachSet u v) : e z ∈ H.bridgeReachSet (e u) (e v) := by
  obtain ⟨p⟩ := mem_bridgeReachSet.mp hz
  refine mem_bridgeReachSet.mpr ⟨((p.mapLe (deleteEdges_le _)).map e.toHom).transfer _ ?_⟩
  intro a ha
  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨Walk.edges_subset_edgeSet _ ha, ?_⟩
  rw [Walk.edges_map, Walk.edges_mapLe_eq_edges, List.mem_map] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  have hce := p.edges_subset_edgeSet hc
  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hce
  intro heq
  exact hce.2 (Sym2.map.injective e.injective heq)

/-- Graph isomorphisms preserve `bridgeReachSet`. -/
theorem Iso.image_bridgeReachSet (e : G ≃g H) (x y : V) :
    e '' G.bridgeReachSet x y = H.bridgeReachSet (e x) (e y) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact e.mem_bridgeReachSet_map hz
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simpa using e.symm.mem_bridgeReachSet_map hw

/-- An edge distinct from `s(x, y)` has either both endpoints in `G.bridgeReachSet x y` or
neither. -/
theorem Adj.mem_bridgeReachSet_iff {u v : V} (h : G.Adj u v) (he : s(u, v) ≠ s(x, y)) :
    u ∈ G.bridgeReachSet x y ↔ v ∈ G.bridgeReachSet x y := by
  have hadj : (G.deleteEdges {s(x, y)}).Adj u v := deleteEdges_adj.mpr ⟨h, he⟩
  exact ⟨fun hu ↦ mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hu).trans hadj.reachable),
    fun hv ↦ mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hv).trans hadj.reachable.symm)⟩

private theorem adj_mem_bridgeReachSet_or_swap {u v : V} (huv : G.Adj u v)
    (hu : u ∈ G.bridgeReachSet x y ∨ u ∈ G.bridgeReachSet y x) :
    v ∈ G.bridgeReachSet x y ∨ v ∈ G.bridgeReachSet y x := by
  by_cases he : s(u, v) = s(x, y)
  · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr (G.self_mem_bridgeReachSet _ _)
    · exact .inl (G.self_mem_bridgeReachSet _ _)
  · have he' : s(u, v) ≠ s(y, x) := by rw [Sym2.eq_swap (a := y)]; exact he
    exact hu.imp (huv.mem_bridgeReachSet_iff he).mp (huv.mem_bridgeReachSet_iff he').mp

/-- Every vertex reachable from `x` in `G` belongs to either `G.bridgeReachSet x y` or
`G.bridgeReachSet y x`. -/
theorem Reachable.mem_bridgeReachSet_or_swap (h : G.Reachable x z) :
    z ∈ G.bridgeReachSet x y ∨ z ∈ G.bridgeReachSet y x := by
  obtain ⟨p⟩ := h
  suffices key : ∀ {a b : V} (q : G.Walk a b),
      (a ∈ G.bridgeReachSet x y ∨ a ∈ G.bridgeReachSet y x) →
      b ∈ G.bridgeReachSet x y ∨ b ∈ G.bridgeReachSet y x from
    key p (.inl (G.self_mem_bridgeReachSet x y))
  intro a b q
  induction q with
  | nil => exact id
  | cons hab _ ih => exact fun ha ↦ ih (adj_mem_bridgeReachSet_or_swap hab ha)

/-- In a preconnected graph, every vertex belongs to `G.bridgeReachSet x y` or
`G.bridgeReachSet y x`. -/
theorem Preconnected.mem_bridgeReachSet_or_swap (hG : G.Preconnected) (x y z : V) :
    z ∈ G.bridgeReachSet x y ∨ z ∈ G.bridgeReachSet y x :=
  (hG x z).mem_bridgeReachSet_or_swap

/-- In a preconnected graph, the union of `G.bridgeReachSet x y` and `G.bridgeReachSet y x` is all
of `Set.univ`. -/
theorem Preconnected.bridgeReachSet_union_swap (hG : G.Preconnected) (x y : V) :
    G.bridgeReachSet x y ∪ G.bridgeReachSet y x = Set.univ :=
  Set.eq_univ_iff_forall.mpr (hG.mem_bridgeReachSet_or_swap x y)

/-- In a preconnected graph with bridge `s(x, y)`, membership in `G.bridgeReachSet y x` is
equivalent to non-membership in `G.bridgeReachSet x y`. -/
theorem Preconnected.mem_bridgeReachSet_swap_iff_notMem (hG : G.Preconnected)
    (h : G.IsBridge s(x, y)) (z : V) :
    z ∈ G.bridgeReachSet y x ↔ z ∉ G.bridgeReachSet x y :=
  ⟨fun hz hx ↦ Set.disjoint_left.mp h.disjoint_bridgeReachSet hx hz,
   fun hx ↦ (hG.mem_bridgeReachSet_or_swap x y z).resolve_left hx⟩

/-- In a preconnected graph with bridge `s(x, y)`, the complement of `G.bridgeReachSet x y` is
`G.bridgeReachSet y x`. -/
theorem Preconnected.compl_bridgeReachSet (hG : G.Preconnected) (h : G.IsBridge s(x, y)) :
    (G.bridgeReachSet x y)ᶜ = G.bridgeReachSet y x := by
  ext z
  exact (hG.mem_bridgeReachSet_swap_iff_notMem h z).symm

/-- In a finite connected graph with bridge `s(x, y)`, the cardinalities of the two sides sum to
`Fintype.card V`. -/
theorem Connected.card_edgeSide_add_swap [Fintype V] (hG : G.Connected)
    (h : G.IsBridge s(x, y)) :
    (G.edgeSide x y).card + (G.edgeSide y x).card = Fintype.card V := by
  classical
  have hcompl : (G.edgeSide x y)ᶜ = G.edgeSide y x := h.compl_edgeSide hG.preconnected
  rw [← hcompl, Finset.card_add_card_compl]

/-- In a finite connected graph with bridge `s(x, y)`, at least one of the two bridge reachability
sets is nontrivial if and only if `3 ≤ Fintype.card V`. -/
theorem Connected.nontrivial_bridgeReachSet_or_iff_three_le_card [Fintype V] (hG : G.Connected)
    (h : G.IsBridge s(x, y)) :
    Nontrivial (G.bridgeReachSet x y) ∨ Nontrivial (G.bridgeReachSet y x) ↔
      3 ≤ Fintype.card V := by
  have hcard := hG.card_edgeSide_add_swap h
  have hpos₁ : 1 ≤ (G.edgeSide x y).card :=
    Finset.one_le_card.mpr ⟨x, G.self_mem_edgeSide x y⟩
  have hpos₂ : 1 ≤ (G.edgeSide y x).card :=
    Finset.one_le_card.mpr ⟨y, G.self_mem_edgeSide y x⟩
  have hnt_iff : ∀ a b : V, Nontrivial (G.bridgeReachSet a b) ↔ 1 < (G.edgeSide a b).card := by
    intro a b
    rw [← coe_edgeSide_eq_bridgeReachSet, Set.nontrivial_coe_sort, Finset.one_lt_card]
    rfl
  rw [hnt_iff x y, hnt_iff y x, ← hcard]
  omega

/-- Any edge crossing from `G.bridgeReachSet x y` to its complement must be `(x, y)` in that
orientation. -/
theorem eq_of_mem_bridgeReachSet_of_notMem_of_adj {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∉ G.bridgeReachSet x y) (hadj : G.Adj u v) :
    u = x ∧ v = y := by
  have he : s(u, v) = s(x, y) := by
    by_contra hne
    exact hv ((hadj.mem_bridgeReachSet_iff hne).mp hu)
  rcases Sym2.eq_iff.mp he with hxy | hyx
  · exact hxy
  · exfalso
    exact hv (hyx.2.symm ▸ G.self_mem_bridgeReachSet x y)

/-- If an edge `G.Adj u v` exits `G.bridgeReachSet x y`, then its source `u` must equal `x`. -/
theorem left_eq_of_mem_bridgeReachSet_of_notMem_of_adj {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∉ G.bridgeReachSet x y) (hadj : G.Adj u v) :
    u = x :=
  (eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hv hadj).1

/-- If an edge `G.Adj u v` exits `G.bridgeReachSet x y`, then its target `v` must equal `y`. -/
theorem right_eq_of_mem_bridgeReachSet_of_notMem_of_adj {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∉ G.bridgeReachSet x y) (hadj : G.Adj u v) :
    v = y :=
  (eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hv hadj).2

/-- For a bridge `s(x, y)`, if `u ∈ G.bridgeReachSet x y` and `v ∈ G.bridgeReachSet y x` satisfy
`G.Adj u v ∨ u = v`, then `u = x ∧ v = y`. -/
theorem IsBridge.eq_of_mem_bridgeReachSet_of_adj_or_eq (h : G.IsBridge s(x, y)) {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x)
    (huv : G.Adj u v ∨ u = v) :
    u = x ∧ v = y := by
  have hv' : v ∉ G.bridgeReachSet x y := Set.disjoint_left.mp h.disjoint_bridgeReachSet.symm hv
  rcases huv with hadj | rfl
  · exact eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hv' hadj
  · exact (hv' hu).elim

/-- For a bridge `s(x, y)`, if `u ∈ G.bridgeReachSet x y` and `v ∈ G.bridgeReachSet y x` satisfy
`G.Adj u v ∨ u = v`, then `u = x`. -/
theorem IsBridge.left_eq_of_mem_bridgeReachSet_of_adj_or_eq (h : G.IsBridge s(x, y)) {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x)
    (huv : G.Adj u v ∨ u = v) :
    u = x :=
  (h.eq_of_mem_bridgeReachSet_of_adj_or_eq hu hv huv).1

/-- For a bridge `s(x, y)`, if `u ∈ G.bridgeReachSet x y` and `v ∈ G.bridgeReachSet y x` satisfy
`G.Adj u v ∨ u = v`, then `v = y`. -/
theorem IsBridge.right_eq_of_mem_bridgeReachSet_of_adj_or_eq (h : G.IsBridge s(x, y)) {u v : V}
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x)
    (huv : G.Adj u v ∨ u = v) :
    v = y :=
  (h.eq_of_mem_bridgeReachSet_of_adj_or_eq hu hv huv).2

end BridgeReachSet

/-! ### Induced Connectivity, Path Avoidance, and Isometric Metric Decomposition -/

section BridgeMetric

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Every vertex on a walk starting in `G.bridgeReachSet x y` and avoiding `s(x, y)` lies in
`G.bridgeReachSet x y`. -/
theorem Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges {u v z : V} {p : G.Walk u v}
    (hu : u ∈ G.bridgeReachSet x y) (he : s(x, y) ∉ p.edges) (hz : z ∈ p.support) :
    z ∈ G.bridgeReachSet x y := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    have hu' : _ ∈ G.bridgeReachSet x y := (hadj.mem_bridgeReachSet_iff (Ne.symm he.1)).mp hu
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih hu' he.2 hz

/-- The induced subgraph on `G.bridgeReachSet x y` is always connected. -/
theorem connected_induce_bridgeReachSet (G : SimpleGraph V) (x y : V) :
    (G.induce (G.bridgeReachSet x y)).Connected where
  preconnected u v := by
    obtain ⟨p⟩ := reachable_deleteEdges_of_mem_bridgeReachSet u.property v.property
    let q : G.Walk u.val v.val := p.mapLe (deleteEdges_le _)
    have hq_edges : s(x, y) ∉ q.edges := by
      intro hmem
      rw [Walk.edges_mapLe_eq_edges] at hmem
      have hsub := p.edges_subset_edgeSet hmem
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
      exact hsub.2 rfl
    have hsupp : ∀ z ∈ q.support, z ∈ G.bridgeReachSet x y :=
      fun z hz ↦ Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges u.property hq_edges hz
    exact ⟨q.induce (G.bridgeReachSet x y) hsupp⟩
  nonempty := ⟨⟨x, G.self_mem_bridgeReachSet x y⟩⟩

/-- For a bridge `s(x, y)`, no trail between two vertices of `G.bridgeReachSet x y` traverses
`s(x, y)`. -/
theorem IsBridge.notMem_edges_of_isTrail_of_mem_bridgeReachSet (h : G.IsBridge s(x, y))
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet x y) :
    s(x, y) ∉ p.edges := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rename_i u w v
    rw [Walk.isTrail_cons] at hp
    rw [Walk.edges_cons, List.mem_cons, not_or]
    have hne : s(x, y) ≠ s(u, w) := by
      intro heq
      have hq_avoid : s(x, y) ∉ q.edges := heq ▸ hp.2
      have hwv : (G.deleteEdges {s(x, y)}).Reachable w v :=
        reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hq_avoid⟩
      have hw : w ∈ G.bridgeReachSet x y :=
        mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hv).trans hwv.symm)
      rcases Sym2.eq_iff.mp heq.symm with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact h.notMem_bridgeReachSet hw
      · exact h.notMem_bridgeReachSet hu
    refine ⟨hne, ih hp.1 ((hadj.mem_bridgeReachSet_iff (Ne.symm hne)).mp hu) hv⟩

/-- For a bridge `s(x, y)`, no path between two vertices of `G.bridgeReachSet x y` traverses
`s(x, y)`. -/
theorem IsBridge.notMem_edges_of_isPath_of_mem_bridgeReachSet (h : G.IsBridge s(x, y))
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet x y) :
    s(x, y) ∉ p.edges :=
  h.notMem_edges_of_isTrail_of_mem_bridgeReachSet hp.isTrail hu hv

/-- For a bridge `s(x, y)`, every vertex on a path between two vertices of `G.bridgeReachSet x y`
lies in `G.bridgeReachSet x y`. -/
theorem IsBridge.mem_bridgeReachSet_of_mem_support_of_isPath (h : G.IsBridge s(x, y))
    {u v z : V} {p : G.Walk u v} (hp : p.IsPath)
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet x y) (hz : z ∈ p.support) :
    z ∈ G.bridgeReachSet x y :=
  Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hu
    (h.notMem_edges_of_isPath_of_mem_bridgeReachSet hp hu hv) hz

/-- For a bridge `s(x, y)`, the induced subgraph `G.induce (G.bridgeReachSet x y)` preserves
extended graph distances `edist` isometrically. -/
theorem IsBridge.edist_induce_bridgeReachSet (h : G.IsBridge s(x, y))
    (u v : G.bridgeReachSet x y) :
    (G.induce (G.bridgeReachSet x y)).edist u v = G.edist u v := by
  refine le_antisymm ?_ ((Embedding.induce (G.bridgeReachSet x y)).toHom.edist_le u v)
  have hreach : G.Reachable u.val v.val :=
    (reachable_deleteEdges_of_mem_bridgeReachSet u.property v.property).mono (deleteEdges_le _)
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  have hsupp : ∀ z ∈ p.support, z ∈ G.bridgeReachSet x y :=
    fun z hz ↦ h.mem_bridgeReachSet_of_mem_support_of_isPath hp u.property v.property hz
  let p' : (G.induce (G.bridgeReachSet x y)).Walk u v := p.induce (G.bridgeReachSet x y) hsupp
  have hp'_len : p'.length = p.length := by
    rw [← Walk.length_map (Embedding.induce (G.bridgeReachSet x y)).toHom]
    exact congrArg Walk.length (Walk.map_induce (s := G.bridgeReachSet x y) p hsupp)
  calc
    (G.induce (G.bridgeReachSet x y)).edist u v ≤ p'.length := p'.edist_le
    _ = p.length := by rw [hp'_len]
    _ = G.dist u.val v.val := by rw [hlen]
    _ = G.edist u.val v.val := hreach.coe_dist_eq_edist

/-- For a bridge `s(x, y)`, the induced subgraph `G.induce (G.bridgeReachSet x y)` preserves
natural-number graph distances `dist` isometrically. -/
theorem IsBridge.dist_induce_bridgeReachSet (h : G.IsBridge s(x, y))
    (u v : G.bridgeReachSet x y) :
    (G.induce (G.bridgeReachSet x y)).dist u v = G.dist u v :=
  congrArg ENat.toNat (h.edist_induce_bridgeReachSet u v)

/-- Any walk from `u ∈ G.bridgeReachSet x y` to `v ∉ G.bridgeReachSet x y` splits at its first
exit across `(x, y)` into walks `u ⇝ x` and `y ⇝ v` satisfying
`q₁.length + 1 + q₂.length = p.length`. -/
theorem Walk.exists_decompose_of_mem_bridgeReachSet_of_notMem {u v : V} (p : G.Walk u v)
    (hu : u ∈ G.bridgeReachSet x y) (hv : v ∉ G.bridgeReachSet x y) :
    ∃ (q₁ : G.Walk u x) (q₂ : G.Walk y v), q₁.length + 1 + q₂.length = p.length := by
  induction p with
  | nil => exact (hv hu).elim
  | cons hadj q ih =>
    rename_i a b c
    by_cases hb : b ∈ G.bridgeReachSet x y
    · obtain ⟨q₁, q₂, hlen⟩ := ih hb hv
      refine ⟨Walk.cons hadj q₁, q₂, ?_⟩
      simp only [Walk.length_cons]
      omega
    · obtain ⟨rfl, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hb hadj
      refine ⟨Walk.nil, q, ?_⟩
      simp [add_comm]

/-- Additive extended-distance decomposition across a bridge edge `s(x, y)`: for vertices on
opposite sides, `G.edist u v = G.edist u x + 1 + G.edist y v`. -/
theorem IsBridge.edist_eq_add_one_add_of_adj (h : G.IsBridge s(x, y)) (hxy : G.Adj x y)
    {u v : V} (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x) :
    G.edist u v = G.edist u x + 1 + G.edist y v := by
  refine le_antisymm ?_ ?_
  · calc
      G.edist u v ≤ G.edist u x + G.edist x v := G.edist_triangle
      _ ≤ G.edist u x + (G.edist x y + G.edist y v) := add_le_add_right G.edist_triangle _
      _ = G.edist u x + 1 + G.edist y v := by
        rw [edist_eq_one_iff_adj.mpr hxy, add_assoc]
  · have hv' : v ∉ G.bridgeReachSet x y := Set.disjoint_left.mp h.disjoint_bridgeReachSet.symm hv
    have hreach_ux : G.Reachable u x := (reachable_of_mem_bridgeReachSet hu).symm
    have hreach_yv : G.Reachable y v := reachable_of_mem_bridgeReachSet hv
    have hreach_uv : G.Reachable u v := hreach_ux.trans (hxy.reachable.trans hreach_yv)
    obtain ⟨p, hp⟩ := hreach_uv.exists_walk_length_eq_edist
    obtain ⟨q₁, q₂, hlen⟩ := p.exists_decompose_of_mem_bridgeReachSet_of_notMem hu hv'
    calc
      G.edist u x + 1 + G.edist y v
        ≤ (q₁.length : ℕ∞) + 1 + (q₂.length : ℕ∞) :=
          add_le_add (add_le_add q₁.edist_le le_rfl) q₂.edist_le
      _ = ((q₁.length + 1 + q₂.length : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (p.length : ℕ∞) := by rw [hlen]
      _ = G.edist u v := hp

/-- Additive natural-number distance decomposition across a bridge edge `s(x, y)`: for vertices on
opposite sides, `G.dist u v = G.dist u x + 1 + G.dist y v`. -/
theorem IsBridge.dist_eq_add_one_add_of_adj (h : G.IsBridge s(x, y)) (hxy : G.Adj x y)
    {u v : V} (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x) :
    G.dist u v = G.dist u x + 1 + G.dist y v := by
  have hreach_ux : G.Reachable u x := (reachable_of_mem_bridgeReachSet hu).symm
  have hreach_yv : G.Reachable y v := reachable_of_mem_bridgeReachSet hv
  have hreach_uv : G.Reachable u v := hreach_ux.trans (hxy.reachable.trans hreach_yv)
  apply Nat.cast_injective (R := ℕ∞)
  calc
    (G.dist u v : ℕ∞) = G.edist u v := hreach_uv.coe_dist_eq_edist
    _ = G.edist u x + 1 + G.edist y v := h.edist_eq_add_one_add_of_adj hxy hu hv
    _ = (G.dist u x : ℕ∞) + 1 + (G.dist y v : ℕ∞) := by
      rw [hreach_ux.coe_dist_eq_edist, hreach_yv.coe_dist_eq_edist]
    _ = ((G.dist u x + 1 + G.dist y v : ℕ) : ℕ∞) := by push_cast; rfl

/-- In a connected graph, extended distances across a bridge `s(x, y)` decompose additively as
`G.edist u v = G.edist u x + 1 + G.edist y v`. -/
theorem Connected.edist_eq_add_one_add_of_isBridge (hG : G.Connected) (h : G.IsBridge s(x, y))
    {u v : V} (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x) :
    G.edist u v = G.edist u x + 1 + G.edist y v :=
  h.edist_eq_add_one_add_of_adj (hG.preconnected.adj_of_isBridge h) hu hv

/-- In a connected graph, distances across a bridge `s(x, y)` decompose additively as
`G.dist u v = G.dist u x + 1 + G.dist y v`. -/
theorem Connected.dist_eq_add_one_add_of_isBridge (hG : G.Connected) (h : G.IsBridge s(x, y))
    {u v : V} (hu : u ∈ G.bridgeReachSet x y) (hv : v ∈ G.bridgeReachSet y x) :
    G.dist u v = G.dist u x + 1 + G.dist y v :=
  h.dist_eq_add_one_add_of_adj (hG.preconnected.adj_of_isBridge h) hu hv

end BridgeMetric

/-! ### Component Eccentricity and Bridge-Cut Certificates -/

section EccentAndBridgeCut

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}

/-- On a finite vertex type, the eccentricity of `x` in `G.induce (G.bridgeReachSet x y)` is
finite. -/
theorem eccent_induce_bridgeReachSet_ne_top [Finite V] (G : SimpleGraph V) (x y : V) :
    (G.induce (G.bridgeReachSet x y)).eccent ⟨x, G.self_mem_bridgeReachSet x y⟩ ≠ ⊤ := by
  obtain ⟨v, hv⟩ :=
    (G.induce (G.bridgeReachSet x y)).exists_edist_eq_eccent_of_finite
      ⟨x, G.self_mem_bridgeReachSet x y⟩
  rw [← hv, edist_ne_top_iff_reachable]
  exact (G.connected_induce_bridgeReachSet x y) _ _

/-- On a finite vertex type, for a bridge `s(x, y)` and any `u ∈ G.bridgeReachSet x y`, the
ambient distance `G.dist x u` is bounded above by the eccentricity of `x` in
`G.induce (G.bridgeReachSet x y)`. -/
theorem IsBridge.dist_left_le_toNat_eccent_induce_bridgeReachSet [Finite V]
    (h : G.IsBridge s(x, y)) {u : V} (hu : u ∈ G.bridgeReachSet x y) :
    G.dist x u ≤
      ((G.induce (G.bridgeReachSet x y)).eccent ⟨x, G.self_mem_bridgeReachSet x y⟩).toNat := by
  rw [← h.dist_induce_bridgeReachSet ⟨x, G.self_mem_bridgeReachSet x y⟩ ⟨u, hu⟩, dist]
  exact ENat.toNat_le_toNat edist_le_eccent (G.eccent_induce_bridgeReachSet_ne_top x y)

/-- On a finite vertex type, for a bridge `s(x, y)`, there exists `u ∈ G.bridgeReachSet x y`
attaining the eccentricity of `x` in `G.induce (G.bridgeReachSet x y)` in ambient distance. -/
theorem IsBridge.exists_dist_left_eq_toNat_eccent_induce_bridgeReachSet [Finite V]
    (h : G.IsBridge s(x, y)) :
    ∃ u ∈ G.bridgeReachSet x y,
      G.dist x u =
        ((G.induce (G.bridgeReachSet x y)).eccent
          ⟨x, G.self_mem_bridgeReachSet x y⟩).toNat := by
  obtain ⟨⟨u, hu⟩, heq⟩ :=
    (G.induce (G.bridgeReachSet x y)).exists_edist_eq_eccent_of_finite
      ⟨x, G.self_mem_bridgeReachSet x y⟩
  refine ⟨u, hu, ?_⟩
  rw [← h.dist_induce_bridgeReachSet ⟨x, G.self_mem_bridgeReachSet x y⟩ ⟨u, hu⟩,
    dist, heq]

/-- On a finite vertex type, if `G.bridgeReachSet x y` is nontrivial, then the eccentricity of `x`
in `G.induce (G.bridgeReachSet x y)` is at least `1`. -/
theorem one_le_toNat_eccent_induce_bridgeReachSet_of_nontrivial [Finite V]
    (hnt : Nontrivial (G.bridgeReachSet x y)) :
    1 ≤ ((G.induce (G.bridgeReachSet x y)).eccent
      ⟨x, G.self_mem_bridgeReachSet x y⟩).toNat := by
  have := hnt
  have hne_zero :
      (G.induce (G.bridgeReachSet x y)).eccent ⟨x, G.self_mem_bridgeReachSet x y⟩ ≠ 0 :=
    (G.induce (G.bridgeReachSet x y)).eccent_ne_zero ⟨x, G.self_mem_bridgeReachSet x y⟩
  have hne_top :
      (G.induce (G.bridgeReachSet x y)).eccent ⟨x, G.self_mem_bridgeReachSet x y⟩ ≠ ⊤ :=
    G.eccent_induce_bridgeReachSet_ne_top x y
  refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne_zero ?_
  rw [← ENat.natCast_toNat hne_top, h0, Nat.cast_zero]

/-- A set `S : Set V` is a *bridge cut* for `(x, y)` in `G` if `x` and `y` are adjacent with
`x ∈ S`, `y ∉ S`, and `(x, y)` is the unique edge of `G` from `S` to `Sᶜ`. -/
@[expose] def IsBridgeCut (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  G.Adj x y ∧ x ∈ S ∧ y ∉ S ∧
    ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S → v ∉ S → u = x ∧ v = y

/-- Definitional characterization of `SimpleGraph.IsBridgeCut`. -/
theorem isBridgeCut_def (G : SimpleGraph V) (S : Set V) (x y : V) :
    G.IsBridgeCut S x y ↔
      G.Adj x y ∧ x ∈ S ∧ y ∉ S ∧
        ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S → v ∉ S → u = x ∧ v = y :=
  Iff.rfl

/-- The crossing endpoints of a bridge cut are adjacent in `G`. -/
theorem IsBridgeCut.adj {S : Set V} (h : G.IsBridgeCut S x y) : G.Adj x y := h.1

/-- The left endpoint `x` of a bridge cut `G.IsBridgeCut S x y` lies in `S`. -/
theorem IsBridgeCut.left_mem {S : Set V} (h : G.IsBridgeCut S x y) : x ∈ S := h.2.1

/-- The right endpoint `y` of a bridge cut `G.IsBridgeCut S x y` lies outside `S`. -/
theorem IsBridgeCut.right_notMem {S : Set V} (h : G.IsBridgeCut S x y) : y ∉ S := h.2.2.1

/-- Any edge crossing a bridge cut from `S` to `Sᶜ` must be `(x, y)`. -/
theorem IsBridgeCut.unique_crossing {S : Set V} (h : G.IsBridgeCut S x y) {u v : V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) : u = x ∧ v = y :=
  h.2.2.2 huv hu hv

/-- Complementing the cut set of a bridge cut swaps its endpoints. -/
theorem IsBridgeCut.compl {S : Set V} (h : G.IsBridgeCut S x y) :
    G.IsBridgeCut Sᶜ y x := by
  refine ⟨h.1.symm, h.2.2.1, not_not.mpr h.2.1, fun u v huv hu hv ↦ ?_⟩
  have hvu := h.2.2.2 huv.symm (not_not.mp hv) hu
  exact ⟨hvu.2, hvu.1⟩

/-- `Sᶜ` is a bridge cut for `(y, x)` if and only if `S` is a bridge cut for `(x, y)`. -/
theorem isBridgeCut_compl_iff {S : Set V} :
    G.IsBridgeCut Sᶜ y x ↔ G.IsBridgeCut S x y :=
  ⟨fun h ↦ by simpa [compl_compl] using h.compl, IsBridgeCut.compl⟩

/-- Graph isomorphisms preserve `IsBridgeCut`. -/
theorem Iso.isBridgeCut_image_iff (e : G ≃g H) {S : Set V} {x y : V} :
    H.IsBridgeCut (e '' S) (e x) (e y) ↔ G.IsBridgeCut S x y := by
  constructor
  · rintro ⟨hxy, hx, hy, huniq⟩
    refine ⟨e.map_rel_iff.mp hxy, (e.injective.mem_set_image).mp hx,
      fun hy' ↦ hy (Set.mem_image_of_mem e hy'), fun u v huv hu hv ↦ ?_⟩
    have h' := huniq (e.map_rel_iff.mpr huv) (Set.mem_image_of_mem e hu)
      (fun hv' ↦ hv ((e.injective.mem_set_image).mp hv'))
    exact ⟨e.injective h'.1, e.injective h'.2⟩
  · rintro ⟨hxy, hx, hy, huniq⟩
    refine ⟨e.map_rel_iff.mpr hxy, Set.mem_image_of_mem e hx,
      fun hy' ↦ hy ((e.injective.mem_set_image).mp hy'), fun u v huv hu hv ↦ ?_⟩
    obtain ⟨u', hu', rfl⟩ := hu
    have hv' : e.symm v ∉ S := fun hmem ↦ hv ⟨e.symm v, hmem, e.apply_symm_apply v⟩
    have huv' : G.Adj u' (e.symm v) := by
      have := e.symm.map_rel_iff.mpr huv
      simpa using this
    have ⟨h1, h2⟩ := huniq huv' hu' hv'
    refine ⟨congrArg e h1, ?_⟩
    simpa using congrArg e h2

/-- Transport of a bridge cut along a graph isomorphism `e : G ≃g H`. -/
theorem IsBridgeCut.map_iso {S : Set V} (h : G.IsBridgeCut S x y) (e : G ≃g H) :
    H.IsBridgeCut (e '' S) (e x) (e y) :=
  e.isBridgeCut_image_iff.mpr h

/-- Any edge crossing a bridge cut in either direction coincides with `s(x, y)`. -/
theorem IsBridgeCut.sym2_eq {S : Set V} (h : G.IsBridgeCut S x y) {u v : V} (huv : G.Adj u v)
    (hcross : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) : s(u, v) = s(x, y) := by
  rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · obtain ⟨rfl, rfl⟩ := h.unique_crossing huv hu hv; rfl
  · obtain ⟨rfl, rfl⟩ := h.unique_crossing huv.symm hv hu; exact Sym2.eq_swap

/-- The oriented crossing edge of a given cut set `S` is unique. -/
theorem IsBridgeCut.eq_endpoints {S : Set V} {x₁ y₁ x₂ y₂ : V}
    (h₁ : G.IsBridgeCut S x₁ y₁) (h₂ : G.IsBridgeCut S x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  h₂.unique_crossing h₁.adj h₁.left_mem h₁.right_notMem

/-- The bridge reachability set `G.bridgeReachSet x y` is contained in every bridge cut `S` for
`(x, y)`. -/
theorem IsBridgeCut.bridgeReachSet_subset {S : Set V} (h : G.IsBridgeCut S x y) :
    G.bridgeReachSet x y ⊆ S := by
  intro z hz
  have hr := (reachable_iff_reflTransGen x z).mp (mem_bridgeReachSet.mp hz)
  clear hz
  induction hr with
  | refl => exact h.2.1
  | tail _ hab ih =>
    obtain ⟨hab_adj, hab_ne⟩ := deleteEdges_adj.mp hab
    by_contra hb
    obtain ⟨rfl, rfl⟩ := h.2.2.2 hab_adj ih hb
    exact hab_ne rfl

/-- Any bridge cut for `(x, y)` certifies that `s(x, y)` is a bridge of `G`. -/
theorem IsBridgeCut.isBridge {S : Set V} (h : G.IsBridgeCut S x y) :
    G.IsBridge s(x, y) :=
  notMem_bridgeReachSet_iff.mp fun hy ↦ h.2.2.1 (h.bridgeReachSet_subset hy)

/-- In a preconnected graph, any bridge cut `S` for `(x, y)` equals `G.bridgeReachSet x y`. -/
theorem IsBridgeCut.bridgeReachSet_eq_of_preconnected {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) :
    G.bridgeReachSet x y = S := by
  refine h.bridgeReachSet_subset.antisymm fun z hz ↦ ?_
  refine (hG.mem_bridgeReachSet_or_swap x y z).resolve_right fun hzy ↦ ?_
  exact h.compl.bridgeReachSet_subset hzy hz

/-- In a preconnected graph, the complement `Sᶜ` of a bridge cut equals `G.bridgeReachSet y x`. -/
theorem IsBridgeCut.bridgeReachSet_swap_eq_of_preconnected {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) : G.bridgeReachSet y x = Sᶜ :=
  h.compl.bridgeReachSet_eq_of_preconnected hG

/-- In a connected graph, any bridge cut `S` for `(x, y)` equals `G.bridgeReachSet x y`. -/
theorem IsBridgeCut.bridgeReachSet_eq {S : Set V} (h : G.IsBridgeCut S x y) (hG : G.Connected) :
    G.bridgeReachSet x y = S :=
  h.bridgeReachSet_eq_of_preconnected hG.preconnected

/-- For any bridge edge `s(x, y)`, `G.bridgeReachSet x y` itself is a bridge cut for `(x, y)`. -/
theorem IsBridge.isBridgeCut_bridgeReachSet (h : G.IsBridge s(x, y)) (hxy : G.Adj x y) :
    G.IsBridgeCut (G.bridgeReachSet x y) x y :=
  ⟨hxy, G.self_mem_bridgeReachSet x y, h.notMem_bridgeReachSet,
   fun _ _ hadj hu hv ↦ eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hv hadj⟩

/-- An edge `s(x, y)` is a bridge of `G` if and only if there exists a bridge cut `S` for
`(x, y)`. -/
theorem isBridge_and_adj_iff_exists_isBridgeCut :
    G.IsBridge s(x, y) ∧ G.Adj x y ↔ ∃ S : Set V, G.IsBridgeCut S x y :=
  ⟨fun ⟨hbr, hadj⟩ ↦ ⟨G.bridgeReachSet x y, hbr.isBridgeCut_bridgeReachSet hadj⟩,
   fun ⟨_, hcut⟩ ↦ ⟨hcut.isBridge, hcut.1⟩⟩

/-- Canonical isomorphism identifying `G.induce S` with `G.induce (G.bridgeReachSet x y)`. -/
@[expose] def IsBridgeCut.induceNegIso {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) :
    G.induce S ≃g G.induce (G.bridgeReachSet x y) :=
  ⟨⟨fun z ↦ ⟨z.val, (h.bridgeReachSet_eq_of_preconnected hG).symm ▸ z.property⟩,
    fun z ↦ ⟨z.val, (h.bridgeReachSet_eq_of_preconnected hG) ▸ z.property⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩

@[simp] theorem IsBridgeCut.induceNegIso_apply_val {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) (z : S) : (h.induceNegIso hG z).val = z.val := rfl

@[simp] theorem IsBridgeCut.induceNegIso_symm_apply_val {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) (z : G.bridgeReachSet x y) :
    ((h.induceNegIso hG).symm z).val = z.val := rfl

/-- Canonical isomorphism identifying `G.induce Sᶜ` with `G.induce (G.bridgeReachSet y x)`. -/
@[expose] def IsBridgeCut.inducePosIso {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) :
    G.induce Sᶜ ≃g G.induce (G.bridgeReachSet y x) :=
  ⟨⟨fun z ↦ ⟨z.val, (h.bridgeReachSet_swap_eq_of_preconnected hG).symm ▸ z.property⟩,
    fun z ↦ ⟨z.val, (h.bridgeReachSet_swap_eq_of_preconnected hG) ▸ z.property⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩

@[simp] theorem IsBridgeCut.inducePosIso_apply_val {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) (z : (Sᶜ : Set V)) : (h.inducePosIso hG z).val = z.val := rfl

@[simp] theorem IsBridgeCut.inducePosIso_symm_apply_val {S : Set V} (h : G.IsBridgeCut S x y)
    (hG : G.Preconnected) (z : G.bridgeReachSet y x) :
    ((h.inducePosIso hG).symm z).val = z.val := rfl

/-- Any edge other than `s(x, y)` cannot cross a bridge cut `(S, x, y)`. -/
theorem IsBridgeCut.mem_iff_of_adj_ne {S : Set V} (h : G.IsBridgeCut S x y) {u v : V}
    (huv : G.Adj u v) (hne : s(u, v) ≠ s(x, y)) : u ∈ S ↔ v ∈ S :=
  ⟨fun hu ↦ by by_contra hv; exact hne (h.sym2_eq huv (Or.inl ⟨hu, hv⟩)),
    fun hv ↦ by by_contra hu; exact hne (h.sym2_eq huv (Or.inr ⟨hv, hu⟩))⟩

/-- Any walk avoiding `s(x, y)` stays on the same side of the bridge cut `S`. -/
theorem IsBridgeCut.mem_iff_of_walk_notMem_edges {S : Set V} (h : G.IsBridgeCut S x y)
    {a b : V} {p : G.Walk a b} (he : s(x, y) ∉ p.edges) : a ∈ S ↔ b ∈ S := by
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    exact (h.mem_iff_of_adj_ne hadj (Ne.symm he.1)).trans (ih he.2)

/-- No trail starting and ending in `S` traverses the unique crossing edge `s(x, y)`. -/
theorem IsBridgeCut.notMem_edges_of_isTrail {S : Set V} (h : G.IsBridgeCut S x y)
    {a b : V} {p : G.Walk a b} (hp : p.IsTrail) (ha : a ∈ S) (hb : b ∈ S) :
    s(x, y) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons u w _ hadj _ ih =>
    rw [Walk.isTrail_cons] at hp; rw [Walk.edges_cons, List.mem_cons, not_or]
    have hne : s(x, y) ≠ s(u, w) := fun heq ↦ by
      have hwe : w ∉ S := by
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h.right_notMem, (h.right_notMem ha).elim]
      exact hwe ((h.mem_iff_of_walk_notMem_edges (heq ▸ hp.2)).mpr hb)
    exact ⟨hne, ih hp.1 ((h.mem_iff_of_adj_ne hadj (Ne.symm hne)).mp ha) hb⟩

/-- Every vertex on a trail starting and ending in `S` remains inside `S`. -/
theorem IsBridgeCut.mem_of_mem_support_of_isTrail {S : Set V} (h : G.IsBridgeCut S x y)
    {a b z : V} {p : G.Walk a b} (hp : p.IsTrail) (ha : a ∈ S) (hb : b ∈ S)
    (hz : z ∈ p.support) : z ∈ S := by
  have he : s(x, y) ∉ p.edges := h.notMem_edges_of_isTrail hp ha hb
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | cons hadj _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih hp.of_cons ((h.mem_iff_of_adj_ne hadj (Ne.symm he.1)).mp ha) hb hz he.2

private theorem IsBridgeCut.crossing_mem_support {S : Set V} (h : G.IsBridgeCut S x y)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons _ w _ hadj q ih =>
    by_cases hw : w ∈ S
    · obtain ⟨hx, hy⟩ := ih hw hb
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩
    · obtain ⟨rfl, rfl⟩ := h.unique_crossing hadj ha hw
      exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ q.start_mem_support⟩

/-- Exact characterization of preconnectedness for `G.induce F` relative to
`G.IsBridgeCut S x y`. -/
theorem IsBridgeCut.preconnected_induce_iff {S F : Set V} (h : G.IsBridgeCut S x y) :
    (G.induce F).Preconnected ↔
      (G.induce (F ∩ S)).Preconnected ∧ (G.induce (F ∩ Sᶜ)).Preconnected ∧
        ((F ∩ S).Nonempty → (F ∩ Sᶜ).Nonempty → x ∈ F ∧ y ∈ F) := by
  classical
  have memF : ∀ {u v : F} (r : (G.induce F).Walk u v) (z : V),
      z ∈ (r.map (Embedding.induce F).toHom).support → z ∈ F := fun r z hz ↦ by
    rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨w, _, rfl⟩; exact w.property
  have restrictSide : ∀ {S' : Set V} {u' v' : V}, G.IsBridgeCut S' u' v' →
      (G.induce F).Preconnected → (G.induce (F ∩ S')).Preconnected := by
    intro S' u' v' h' hF ⟨a, haF, haS⟩ ⟨b, hbF, hbS⟩
    obtain ⟨p⟩ := hF ⟨a, haF⟩ ⟨b, hbF⟩
    let q := p.toPath.val.map (Embedding.induce F).toHom
    have hq_trail : q.IsTrail := (p.toPath.property.map Subtype.coe_injective).isTrail
    exact ⟨q.induce (F ∩ S') fun z hz ↦
      ⟨memF p.toPath.val z hz, h'.mem_of_mem_support_of_isTrail hq_trail haS hbS hz⟩⟩
  constructor
  · intro hF
    refine ⟨restrictSide h hF, restrictSide h.compl hF, fun ⟨a, haF, haS⟩ ⟨b, hbF, hbS⟩ ↦ ?_⟩
    obtain ⟨p⟩ := hF ⟨a, haF⟩ ⟨b, hbF⟩
    obtain ⟨hx, hy⟩ := h.crossing_mem_support (p.map (Embedding.induce F).toHom) haS hbS
    exact ⟨memF p x hx, memF p y hy⟩
  · rintro ⟨hL, hR, hcross⟩ ⟨a, haF⟩ ⟨b, hbF⟩
    let liftL := (G.induceHomOfLE (Set.inter_subset_left : F ∩ S ⊆ F)).toHom
    let liftR := (G.induceHomOfLE (Set.inter_subset_left : F ∩ Sᶜ ⊆ F)).toHom
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact (hL ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩).map liftL
    · obtain ⟨hxF, hyF⟩ := hcross ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩
      have hxy : (G.induce F).Adj ⟨x, hxF⟩ ⟨y, hyF⟩ := h.adj
      exact ((hL ⟨a, haF, ha⟩ ⟨x, hxF, h.left_mem⟩).map liftL).trans
        (hxy.reachable.trans ((hR ⟨y, hyF, h.right_notMem⟩ ⟨b, hbF, hb⟩).map liftR))
    · obtain ⟨hxF, hyF⟩ := hcross ⟨b, hbF, hb⟩ ⟨a, haF, ha⟩
      have hyx : (G.induce F).Adj ⟨y, hyF⟩ ⟨x, hxF⟩ := h.adj.symm
      exact ((hR ⟨a, haF, ha⟩ ⟨y, hyF, h.right_notMem⟩).map liftR).trans
        (hyx.reachable.trans ((hL ⟨x, hxF, h.left_mem⟩ ⟨b, hbF, hb⟩).map liftL))
    · exact (hR ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩).map liftR

/-- On a finite vertex type, the two sides of a bridge cut sum to `Nat.card V`. -/
theorem IsBridgeCut.card_add_card_compl [Finite V] {S : Set V} (_ : G.IsBridgeCut S x y) :
    Nat.card S + Nat.card (Sᶜ : Set V) = Nat.card V := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl S)

/-- On a finite vertex type, the left side of a bridge cut has strictly fewer vertices than `V`. -/
theorem IsBridgeCut.card_lt [Finite V] {S : Set V} (h : G.IsBridgeCut S x y) :
    Nat.card S < Nat.card V := by
  have hsum := h.card_add_card_compl
  have hpos : 0 < Nat.card (Sᶜ : Set V) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨y, h.right_notMem⟩⟩, inferInstance⟩
  omega

end EccentAndBridgeCut

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In `pathGraph 3`, `{0}` is a bridge cut for `(0, 1)`. -/
theorem pathGraph_three_isBridgeCut_zero_one :
    (pathGraph 3).IsBridgeCut ({0} : Set (Fin 3)) 0 1 := by
  refine ⟨by decide, rfl, by decide, fun u v huv hu hv ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu
  fin_cases v
  · exact (hv rfl).elim
  · exact ⟨rfl, rfl⟩
  · exfalso
    revert huv
    decide

/-- In `pathGraph 3`, `s(0, 1)` is a bridge. -/
theorem pathGraph_three_isBridge_zero_one :
    (pathGraph 3).IsBridge s(0, 1) :=
  pathGraph_three_isBridgeCut_zero_one.isBridge

/-- In `pathGraph 3`, the bridge reachability set on the side of `0` for `s(0, 1)` is `{0}`. -/
theorem pathGraph_three_bridgeReachSet_zero_one :
    (pathGraph 3).bridgeReachSet 0 1 = ({0} : Set (Fin 3)) :=
  pathGraph_three_isBridgeCut_zero_one.bridgeReachSet_eq (connected_pathGraph_add_one 2)

/-- In `pathGraph 3`, the bridge reachability set on the side of `1` for `s(0, 1)` is `{1, 2}`. -/
theorem pathGraph_three_bridgeReachSet_one_zero :
    (pathGraph 3).bridgeReachSet 1 0 = ({1, 2} : Set (Fin 3)) := by
  rw [(preconnected_pathGraph 3).compl_bridgeReachSet pathGraph_three_isBridge_zero_one |>.symm,
    pathGraph_three_bridgeReachSet_zero_one]
  ext x
  fin_cases x <;> simp

/-- Concrete metric witness on `pathGraph 3`: the induced distance between `1` and `2` equals the
ambient distance `1`, the ambient distance across the bridge `s(0, 1)` from `0` to `2` is `2`,
the eccentricity of `0` in `{0}` is `0`, and the eccentricity of `1` in `{1, 2}` is `1`. -/
example :
    let G := pathGraph 3
    let h1 : (1 : Fin 3) ∈ G.bridgeReachSet 1 0 := G.self_mem_bridgeReachSet 1 0
    let h2 : (2 : Fin 3) ∈ G.bridgeReachSet 1 0 := by
      rw [pathGraph_three_bridgeReachSet_one_zero]
      simp
    (G.induce (G.bridgeReachSet 1 0)).dist ⟨1, h1⟩ ⟨2, h2⟩ = 1 ∧
      G.dist 1 2 = 1 ∧
      G.dist 0 2 = 2 ∧
      (G.induce (G.bridgeReachSet 0 1)).eccent ⟨0, G.self_mem_bridgeReachSet 0 1⟩ = 0 ∧
      (G.induce (G.bridgeReachSet 1 0)).eccent ⟨1, h1⟩ = 1 := by
  intro G h1 h2
  have hbr : G.IsBridge s(0, 1) := pathGraph_three_isBridge_zero_one
  have hbr' : G.IsBridge s(1, 0) := by rwa [Sym2.eq_swap]
  have h12_adj : G.Adj 1 2 := by decide
  have hdist12 : G.dist 1 2 = 1 := dist_eq_one_iff_adj.mpr h12_adj
  have hind12 : (G.induce (G.bridgeReachSet 1 0)).dist ⟨1, h1⟩ ⟨2, h2⟩ = 1 := by
    rw [hbr'.dist_induce_bridgeReachSet ⟨1, h1⟩ ⟨2, h2⟩, hdist12]
  have hdist02 : G.dist 0 2 = 2 := by
    rw [(connected_pathGraph_add_one 2).dist_eq_add_one_add_of_isBridge hbr
      (G.self_mem_bridgeReachSet 0 1) h2, dist_self, hdist12]
  have hecc0 :
      (G.induce (G.bridgeReachSet 0 1)).eccent ⟨0, G.self_mem_bridgeReachSet 0 1⟩ = 0 := by
    have hsub : Subsingleton (G.bridgeReachSet 0 1) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
      rw [pathGraph_three_bridgeReachSet_zero_one, Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    exact eccent_eq_zero_of_subsingleton _
  have hecc1 : (G.induce (G.bridgeReachSet 1 0)).eccent ⟨1, h1⟩ = 1 := by
    have hnt : Nontrivial (G.bridgeReachSet 1 0) :=
      ⟨⟨1, h1⟩, ⟨2, h2⟩, fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val h)⟩
    rw [eccent_eq_one_iff]
    rintro ⟨v, hv⟩ hne
    rw [pathGraph_three_bridgeReachSet_one_zero] at hv
    rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact h12_adj
  exact ⟨hind12, hdist12, hdist02, hecc0, hecc1⟩

/-- Negative sharpness witness: in `cycleGraph 3`, `s(0, 1)` is not a bridge because the walk
`0 → 2 → 1` avoids `s(0, 1)`. -/
theorem cycleGraph_three_not_isBridge_zero_one :
    ¬ (cycleGraph 3).IsBridge s(0, 1) := by
  rw [isBridge_iff, not_not]
  have h02 : ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 0 2 := by
    refine deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h21 : ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 2 1 := by
    refine deleteEdges_adj.mpr ⟨by decide, by decide⟩
  exact h02.reachable.trans h21.reachable

/-- In `cycleGraph 3`, deleting `s(0, 1)` leaves the graph connected, so
`(cycleGraph 3).bridgeReachSet 0 1 = Set.univ`. -/
theorem cycleGraph_three_bridgeReachSet_zero_one :
    (cycleGraph 3).bridgeReachSet 0 1 = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true, mem_bridgeReachSet]
  have h02 : ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 0 2 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h21 : ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 2 1 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  fin_cases z
  · exact .rfl
  · exact h02.reachable.trans h21.reachable
  · exact h02.reachable

/-- Negative non-vacuity witness for `IsBridgeCut`: no vertex set is a bridge cut for `(0, 1)` in
`cycleGraph 3`. -/
theorem cycleGraph_three_not_exists_isBridgeCut_zero_one :
    ¬ ∃ S : Set (Fin 3), (cycleGraph 3).IsBridgeCut S 0 1 := by
  rintro ⟨S, hS⟩
  exact cycleGraph_three_not_isBridge_zero_one hS.isBridge

end Witnesses

end SimpleGraph
