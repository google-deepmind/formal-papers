/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two-Edge-Connected Components and Bridge-Deleted Graphs

Foundational theory of `2`-edge-connected components of simple graphs on arbitrary vertex types
`V`, together with isometric induced distances, minimum-degree bounds, existence of nontrivial
components in cyclic graphs, and bipartite neighbor-distance dichotomies.

All declarations in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.bridgeDeletedGraph`: the spanning subgraph obtained from `G` by deleting
  all bridges.
- `PaperLib.SimpleGraph.Iso.bridgeDeletedGraphIso`: transfer of bridge-deleted graphs along a
  graph isomorphism.
- `PaperLib.SimpleGraph.IsTwoEdgeComp`: predicate stating that `C : Set V` is the vertex set of a
  connected component of `bridgeDeletedGraph G`.
- `PaperLib.SimpleGraph.lollipopFinFour`: concrete `Fin 4` lollipop witness graph (triangle plus
  a pendant edge).

## Main results

- **Bridge-deleted graph and `2`-edge-reachability**:
  `PaperLib.SimpleGraph.bridgeDeletedGraph_def`, `PaperLib.SimpleGraph.bridgeDeletedGraph_adj`,
  `PaperLib.SimpleGraph.bridgeDeletedGraph_le`,
  `PaperLib.SimpleGraph.isEdgeReachable_two_iff_reachable_bridgeDeletedGraph`.
- **Two-edge-connected components**: `PaperLib.SimpleGraph.isTwoEdgeComp_def`,
  `PaperLib.SimpleGraph.isTwoEdgeComp_iff`, `PaperLib.SimpleGraph.IsTwoEdgeComp.nonempty`,
  `PaperLib.SimpleGraph.exists_isTwoEdgeComp_mem`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.eq_of_not_disjoint`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.disjoint_of_ne`,
  `PaperLib.SimpleGraph.Iso.isTwoEdgeComp_image_iff`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.connected_induce`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.isEdgeConnected_two_induce`,
  `PaperLib.SimpleGraph.isTwoEdgeComp_iff_maximal_isEdgeConnected_two`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.not_isBridge_of_adj`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.two_le_degree_induce_of_nontrivial`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.edist_induce_eq`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.dist_induce_eq`,
  `PaperLib.SimpleGraph.exists_isTwoEdgeComp_nontrivial_of_not_isAcyclic`.
- **Bipartite distance-layer dichotomy**:
  `PaperLib.SimpleGraph.IsBipartite.dist_adj_eq_add_one_or_add_one_eq`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isTwoEdgeComp_cycleGraph_four_iff`,
  `PaperLib.SimpleGraph.isTwoEdgeComp_pathGraph_three_zero`,
  `PaperLib.SimpleGraph.lollipopFinFour_def`,
  `PaperLib.SimpleGraph.isTwoEdgeComp_lollipopFinFour_triangle`,
  `PaperLib.SimpleGraph.isTwoEdgeComp_lollipopFinFour_pendant`.

## References

- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, Berlin, 2017.
  `doi:10.1007/978-3-662-53622-3`
- B. Korte and J. Vygen, *Combinatorial Optimization*, Algorithms and Combinatorics, Springer,
  Berlin, 2012. `doi:10.1007/978-3-642-24488-9`
- H. E. Robbins, *A Theorem on Graphs, with an Application to a Problem of Traffic Control*,
  Amer. Math. Monthly 46 (1939), 281–283. `doi:10.2307/2303897`
- F. Boesch and R. Tindell, *Robbins's Theorem for Mixed Multigraphs*, Amer. Math. Monthly 87
  (1980), 716–719. `doi:10.1080/00029890.1980.11995131`
- H. Fleischner, *On spanning subgraphs of a connected bridgeless graph and their application to
  DT-graphs*, J. Combin. Theory Ser. B 16 (1974), 17–28. `doi:10.1016/0095-8956(74)90090-2`
- H. Nagamochi, *An approximation for finding a smallest 2-edge-connected subgraph containing a
  specified spanning tree*, Discrete Appl. Math. 126 (2003), 83–113.
  `doi:10.1016/s0166-218x(02)00218-4`
- A. Sebő and J. Vygen, *Shorter tours by nicer ears: 7/5-Approximation for the graph-TSP, 3/2
  for the path version, and 4/3 for two-edge-connected subgraphs*, Combinatorica 34 (2014),
  597–629. `doi:10.1007/s00493-014-2960-3`
* Aida Abiad, Carme Alvarez, Arnau Messegué, *The Diameter of Sum Basic Equilibria Games*,
  arXiv:2304.12795 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section BridgeDeleted

variable {V W : Type*} {G H : SimpleGraph V} {u v : V}

/-- The spanning subgraph obtained from `G` by deleting all bridges. -/
def bridgeDeletedGraph (G : SimpleGraph V) : SimpleGraph V :=
  G.deleteEdges {e | G.IsBridge e}

/-- Definitional expansion of `PaperLib.SimpleGraph.bridgeDeletedGraph`. -/
theorem bridgeDeletedGraph_def (G : SimpleGraph V) :
    bridgeDeletedGraph G = G.deleteEdges {e | G.IsBridge e} := by
  rfl

/-- Two vertices are adjacent in `bridgeDeletedGraph G` iff they are adjacent in `G` and the edge
between them is not a bridge of `G`. -/
@[simp, grind =]
theorem bridgeDeletedGraph_adj {u v : V} :
    (bridgeDeletedGraph G).Adj u v ↔ G.Adj u v ∧ ¬ G.IsBridge s(u, v) :=
  deleteEdges_adj

/-- `bridgeDeletedGraph G` is a spanning subgraph of `G`. -/
theorem bridgeDeletedGraph_le (G : SimpleGraph V) : bridgeDeletedGraph G ≤ G :=
  G.deleteEdges_le _

private lemma isBridge_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : Sym2 V) : H.IsBridge (Sym2.map e f) ↔ G.IsBridge f := by
  induction f using Sym2.ind with | _ x y =>
  rw [Sym2.map_mk, isBridge_iff, isBridge_iff]
  refine not_congr ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · refine ⟨(((p.mapLe (deleteEdges_le _)).map e.symm.toHom).toDeleteEdges {s(x, y)}
      fun a ha ha' ↦ ?_).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩
    rw [Walk.edges_map, Walk.edges_mapLe_eq_edges, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hbe := p.edges_subset_edgeSet hb
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hbe
    apply hbe.2
    induction b using Sym2.ind with | _ c d =>
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp ha') with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [← e.symm_apply_eq.mp hc, ← e.symm_apply_eq.mp hd]
  · refine ⟨((p.mapLe (deleteEdges_le _)).map e.toHom).toDeleteEdges {s(e x, e y)}
      fun a ha ha' ↦ ?_⟩
    rw [Walk.edges_map, Walk.edges_mapLe_eq_edges, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hbe := p.edges_subset_edgeSet hb
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hbe
    apply hbe.2
    induction b using Sym2.ind with | _ c d =>
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp ha') with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [e.injective hc, e.injective hd]

/-- A graph isomorphism induces an isomorphism between bridge-deleted graphs. -/
def Iso.bridgeDeletedGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    bridgeDeletedGraph G ≃g bridgeDeletedGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    simp only [RelIso.coe_fn_toEquiv, bridgeDeletedGraph_adj, e.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    simpa [Sym2.map_mk] using isBridge_map_iff e s(a, b)

/-- Two vertices are `2`-edge-reachable in `G` if and only if they are reachable in
`bridgeDeletedGraph G` (with no finiteness assumption on `V`). -/
theorem isEdgeReachable_two_iff_reachable_bridgeDeletedGraph :
    G.IsEdgeReachable 2 u v ↔ (bridgeDeletedGraph G).Reachable u v := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (h.reachable (by simp)).exists_isPath
    refine ⟨p.toDeleteEdges {e | G.IsBridge e} fun e he hbr ↦ ?_⟩
    induction e using Sym2.ind with | _ x y =>
    have hux : G.Reachable u x := (p.takeUntil x (p.fst_mem_support_of_mem_edges he)).reachable
    have huv2 : (G.deleteEdges {s(x, y)}).Reachable u v := isEdgeReachable_two.mp h s(x, y)
    rcases hux.symm.mem_bridgeReachSet_or_swap (x := x) (y := y) with hu | hu
    · have hux_del : (G.deleteEdges {s(x, y)}).Reachable u x :=
        (mem_bridgeReachSet.mp hu).symm
      have huy : ¬(G.deleteEdges {s(x, y)}).Reachable u y := fun h' ↦
        hbr (hux_del.symm.trans h')
      have hvy : ¬(G.deleteEdges {s(x, y)}).Reachable v y := fun h' ↦
        huy (huv2.trans h')
      exact hp.isTrail.notMem_edges_of_not_reachable huy hvy he
    · have huy_del : (G.deleteEdges {s(y, x)}).Reachable u y :=
        (mem_bridgeReachSet.mp hu).symm
      have hbr' : G.IsBridge s(y, x) := by rwa [Sym2.eq_swap]
      have hux' : ¬(G.deleteEdges {s(y, x)}).Reachable u x := fun h' ↦
        hbr' (huy_del.symm.trans h')
      have hvx' : ¬(G.deleteEdges {s(y, x)}).Reachable v x := fun h' ↦
        hux' ((by rwa [Sym2.eq_swap] : (G.deleteEdges {s(y, x)}).Reachable u v).trans h')
      exact hp.isTrail.notMem_edges_of_not_reachable hux' hvx' (Sym2.eq_swap ▸ he)
  · intro ⟨p⟩
    rw [isEdgeReachable_two]
    intro e
    have hreach : G.Reachable u v := (p.mapLe (bridgeDeletedGraph_le G)).reachable
    by_cases he : G.IsBridge e
    · refine ⟨(p.mapLe (bridgeDeletedGraph_le G)).toDeleteEdges {e} fun f hf hfe ↦ ?_⟩
      rw [Walk.edges_mapLe_eq_edges] at hf
      have hsub := p.edges_subset_edgeSet hf
      rw [bridgeDeletedGraph_def, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at hsub
      exact hsub.2 (Set.mem_singleton_iff.mp hfe ▸ he)
    · exact hreach.reachable_deleteEdges_of_not_isBridge he

end BridgeDeleted

section TwoEdgeComp

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {C D : Set V}

/-- A subset `C ⊆ V` is a **`2`-edge-connected component** of `G` when it is the vertex set of a
connected component of `bridgeDeletedGraph G`. -/
def IsTwoEdgeComp (G : SimpleGraph V) (C : Set V) : Prop :=
  ∃ u : V, C = ((bridgeDeletedGraph G).connectedComponentMk u).supp

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTwoEdgeComp`. -/
theorem isTwoEdgeComp_def (G : SimpleGraph V) (C : Set V) :
    IsTwoEdgeComp G C ↔ ∃ u : V, C = ((bridgeDeletedGraph G).connectedComponentMk u).supp :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTwoEdgeComp` in terms of
`2`-edge-reachability. -/
theorem isTwoEdgeComp_iff :
    IsTwoEdgeComp G C ↔ ∃ u : V, C = {v : V | G.IsEdgeReachable 2 u v} := by
  refine exists_congr fun u ↦ ?_
  have hsupp : ((bridgeDeletedGraph G).connectedComponentMk u).supp =
      {v : V | G.IsEdgeReachable 2 u v} := by
    ext v
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq, reachable_comm,
      ← isEdgeReachable_two_iff_reachable_bridgeDeletedGraph]
  rw [hsupp]

/-- Every `2`-edge-connected component is nonempty. -/
theorem IsTwoEdgeComp.nonempty (hC : IsTwoEdgeComp G C) : C.Nonempty := by
  obtain ⟨u, rfl⟩ := hC
  exact ⟨u, ConnectedComponent.connectedComponentMk_mem⟩

/-- Every vertex belongs to a `2`-edge-connected component of `G`. -/
theorem exists_isTwoEdgeComp_mem (G : SimpleGraph V) (u : V) :
    ∃ C : Set V, IsTwoEdgeComp G C ∧ u ∈ C :=
  ⟨((bridgeDeletedGraph G).connectedComponentMk u).supp, ⟨u, rfl⟩,
    ConnectedComponent.connectedComponentMk_mem⟩

/-- Two `2`-edge-connected components that share a vertex are equal. -/
theorem IsTwoEdgeComp.eq_of_not_disjoint (hC : IsTwoEdgeComp G C) (hD : IsTwoEdgeComp G D)
    {u : V} (huC : u ∈ C) (huD : u ∈ D) : C = D := by
  obtain ⟨a, rfl⟩ := hC
  obtain ⟨b, rfl⟩ := hD
  rw [ConnectedComponent.mem_supp_iff] at huC huD
  rw [← huC, ← huD]

/-- Distinct `2`-edge-connected components are disjoint. -/
theorem IsTwoEdgeComp.disjoint_of_ne (hC : IsTwoEdgeComp G C) (hD : IsTwoEdgeComp G D)
    (hCD : C ≠ D) : Disjoint C D :=
  Set.disjoint_left.mpr fun _ huC huD ↦ hCD (hC.eq_of_not_disjoint hD huC huD)

/-- Graph isomorphisms preserve and reflect `2`-edge-connected components. -/
@[simp]
theorem Iso.isTwoEdgeComp_image_iff (e : G ≃g H) (C : Set V) :
    IsTwoEdgeComp H (e '' C) ↔ IsTwoEdgeComp G C := by
  have himg (u : V) :
      e '' ((bridgeDeletedGraph G).connectedComponentMk u).supp =
        ((bridgeDeletedGraph H).connectedComponentMk (e u)).supp := by
    ext w
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      reachable_comm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Iso.bridgeDeletedGraphIso] using (hx.map (Iso.bridgeDeletedGraphIso e).toHom).symm
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have h' : (bridgeDeletedGraph G).Reachable (e.symm (e u)) (e.symm w) :=
        (hw.map (Iso.bridgeDeletedGraphIso e).symm.toHom).symm
      rwa [e.symm_apply_apply u] at h'
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, ?_⟩
    apply Set.image_injective.mpr e.injective
    rw [himg, e.apply_symm_apply w, hw]
  · rintro ⟨u, rfl⟩
    exact ⟨e u, himg u⟩

private lemma isTwoEdgeComp_mem_of_isPath {u₀ a b z : V}
    (ha : a ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp)
    (hb : b ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp)
    {p : G.Walk a b} (hp : p.IsPath) (hz : z ∈ p.support) :
    z ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp := by
  classical
  let c : (bridgeDeletedGraph G).ConnectedComponent :=
    (bridgeDeletedGraph G).connectedComponentMk u₀
  let C : Set V := c.supp
  by_contra hzC
  obtain ⟨d, hd, hdx, hdy⟩ := (p.takeUntil z hz).exists_boundary_dart C ha hzC
  have hbr : G.IsBridge s(d.fst, d.snd) := by
    by_contra hnbr
    exact hdy (ConnectedComponent.mem_supp_of_adj_mem_supp c hdx
      (bridgeDeletedGraph_adj.mpr ⟨d.adj, hnbr⟩))
  have toReach {w : V} (hw : w ∈ C) : w ∈ G.bridgeReachSet d.fst d.snd := by
    have hwx : (bridgeDeletedGraph G).Reachable d.fst w :=
      (ConnectedComponent.eq.mp hdx).trans (ConnectedComponent.eq.mp hw).symm
    exact mem_bridgeReachSet.mpr (hwx.mono fun _ _ hadj ↦
      deleteEdges_adj.mpr ⟨(bridgeDeletedGraph_adj.mp hadj).1,
        fun hmem ↦ (bridgeDeletedGraph_adj.mp hadj).2 (Set.mem_singleton_iff.mp hmem ▸ hbr)⟩)
  have hedge : s(d.fst, d.snd) ∈ p.edges :=
    p.edges_takeUntil_subset_edges hz (List.mem_map.mpr ⟨d, hd, rfl⟩)
  exact hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet hp (toReach ha) (toReach hb) hedge

private lemma reachable_of_bridgeDeletedGraph_walk {u₀ a b : V}
    (ha : a ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp)
    (p : (bridgeDeletedGraph G).Walk a b) :
    ∀ z ∈ p.support, z ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp := by
  classical
  intro z hz
  exact (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.eq.mpr
      ((p.takeUntil z hz).reachable.symm.trans (ConnectedComponent.eq.mp ha)))

/-- Every `2`-edge-connected component induces a connected subgraph of `G`. -/
theorem IsTwoEdgeComp.connected_induce (hC : IsTwoEdgeComp G C) : (G.induce C).Connected := by
  obtain ⟨u₀, rfl⟩ := hC
  have : Nonempty ↑((bridgeDeletedGraph G).connectedComponentMk u₀).supp :=
    ⟨⟨u₀, ConnectedComponent.connectedComponentMk_mem⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have hab : (bridgeDeletedGraph G).Reachable a b :=
    (ConnectedComponent.eq.mp ha).trans (ConnectedComponent.eq.mp hb).symm
  obtain ⟨p⟩ := hab
  have hsupp : ∀ z ∈ (p.mapLe (bridgeDeletedGraph_le G)).support,
      z ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp := fun z hz ↦ by
    rw [Walk.mapLe, Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact reachable_of_bridgeDeletedGraph_walk ha p w hw
  exact ⟨(p.mapLe (bridgeDeletedGraph_le G)).induce _ hsupp⟩

/-- Every `2`-edge-connected component induces a `2`-edge-connected subgraph of `G`. -/
theorem IsTwoEdgeComp.isEdgeConnected_two_induce (hC : IsTwoEdgeComp G C) :
    (G.induce C).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  intro f
  induction f using Sym2.ind with | _ a b =>
  intro hbr
  by_cases hab : (G.induce C).Adj a b
  · obtain ⟨u₀, rfl⟩ := hC
    have hab' : (bridgeDeletedGraph G).Reachable a.val b.val :=
      (ConnectedComponent.eq.mp a.property).trans (ConnectedComponent.eq.mp b.property).symm
    have hnbr : ¬G.IsBridge s(a.val, b.val) := by
      have h2 := isEdgeReachable_two_iff_reachable_bridgeDeletedGraph.mpr hab'
      exact (isBridge_iff_not_isEdgeReachable_two (G := G) hab).not.mpr (not_not.mpr h2)
    obtain ⟨p, hp⟩ := (not_not.mp (isBridge_iff.not.mp hnbr)).exists_isPath
    have hp_supp : ∀ z ∈ (p.mapLe (deleteEdges_le _)).support,
        z ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp := fun z hz ↦
      isTwoEdgeComp_mem_of_isPath a.property b.property (hp.mapLe (deleteEdges_le _)) hz
    let q : (G.induce ((bridgeDeletedGraph G).connectedComponentMk u₀).supp).Walk a b :=
      (p.mapLe (deleteEdges_le _)).induce _ hp_supp
    have hq_avoid : s(a, b) ∉ q.edges := by
      intro hmem
      have hmap : s(a.val, b.val) ∈ (q.map (Embedding.induce _).toHom).edges := by
        rw [Walk.edges_map]
        exact List.mem_map.mpr ⟨s(a, b), hmem, rfl⟩
      dsimp [q] at hmap
      rw [Walk.map_induce, Walk.edges_mapLe_eq_edges] at hmap
      have hsub := p.edges_subset_edgeSet hmap
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub
      exact hsub.2 rfl
    exact hbr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hq_avoid⟩)
  · have hadj := hbr.reachable_iff_adj.mp (hC.connected_induce a b)
    exact hab hadj

private lemma isEdgeReachable_two_of_subgraph {K : G.Subgraph} (hK : K.coe.IsEdgeConnected 2)
    {u x : V} (hu : u ∈ K.verts) (hx : x ∈ K.verts) : G.IsEdgeReachable 2 u x := by
  have hreach_ind : K.coe.IsEdgeReachable 2 ⟨u, hu⟩ ⟨x, hx⟩ := hK _ _
  rw [isEdgeReachable_two]
  intro e
  by_cases he : ∃ a b : K.verts, s(a.val, b.val) = e
  · obtain ⟨a, b, rfl⟩ := he
    obtain ⟨q⟩ := isEdgeReachable_two.mp hreach_ind s(a, b)
    refine ⟨((q.mapLe (deleteEdges_le _)).map K.hom).toDeleteEdges
      {s(a.val, b.val)} fun f hf hfe ↦ ?_⟩
    rw [Walk.edges_map, Walk.edges_mapLe_eq_edges, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hge := q.edges_subset_edgeSet hg
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hge
    induction g using Sym2.ind with | _ c d =>
    apply hge.2
    have hfe' : s(c.val, d.val) = s(a.val, b.val) := Set.mem_singleton_iff.mp hfe
    rcases Sym2.eq_iff.mp hfe' with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [Subtype.ext hc, Subtype.ext hd]
  · obtain ⟨q⟩ := hreach_ind.reachable (by simp)
    refine ⟨(q.map K.hom).toDeleteEdges {e} fun f hf hfe ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    induction g using Sym2.ind with | _ c d =>
    exact he ⟨c, d, Set.mem_singleton_iff.mp hfe⟩

private lemma isEdgeReachable_two_of_induce {S : Set V} (hS : (G.induce S).IsEdgeConnected 2)
    {u x : V} (hu : u ∈ S) (hx : x ∈ S) : G.IsEdgeReachable 2 u x := by
  have hreach_ind : (G.induce S).IsEdgeReachable 2 ⟨u, hu⟩ ⟨x, hx⟩ := hS _ _
  rw [isEdgeReachable_two]
  intro e
  by_cases he : ∃ a b : S, s(a.val, b.val) = e
  · obtain ⟨a, b, rfl⟩ := he
    obtain ⟨q⟩ := isEdgeReachable_two.mp hreach_ind s(a, b)
    refine ⟨((q.mapLe (deleteEdges_le _)).map (Embedding.induce S).toHom).toDeleteEdges
      {s(a.val, b.val)} fun f hf hfe ↦ ?_⟩
    rw [Walk.edges_map, Walk.edges_mapLe_eq_edges, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hge := q.edges_subset_edgeSet hg
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hge
    induction g using Sym2.ind with | _ c d =>
    apply hge.2
    have hfe' : s(c.val, d.val) = s(a.val, b.val) := Set.mem_singleton_iff.mp hfe
    rcases Sym2.eq_iff.mp hfe' with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [Subtype.ext hc, Subtype.ext hd]
  · obtain ⟨q⟩ := hreach_ind.reachable (by simp)
    refine ⟨(q.map (Embedding.induce S).toHom).toDeleteEdges {e} fun f hf hfe ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    induction g using Sym2.ind with | _ c d =>
    exact he ⟨c, d, Set.mem_singleton_iff.mp hfe⟩

/-- A vertex subset is a `2`-edge-connected component of `G` if and only if it is maximal among
nonempty subsets inducing `2`-edge-connected subgraphs. -/
theorem isTwoEdgeComp_iff_maximal_isEdgeConnected_two :
    IsTwoEdgeComp G C ↔
      Maximal (fun S : Set V ↦ S.Nonempty ∧ (G.induce S).IsEdgeConnected 2) C := by
  constructor
  · intro hC
    refine ⟨⟨hC.nonempty, hC.isEdgeConnected_two_induce⟩, fun S ⟨_, hS⟩ hCS ↦ ?_⟩
    obtain ⟨u₀, rfl⟩ := hC
    intro x hxS
    have hu₀S : u₀ ∈ S := hCS ConnectedComponent.connectedComponentMk_mem
    have hreach_G := isEdgeReachable_two_of_induce hS hu₀S hxS
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      ← isEdgeReachable_two_iff_reachable_bridgeDeletedGraph]
    exact hreach_G.symm
  · rintro ⟨⟨⟨u₀, hu₀⟩, hC2⟩, hmax⟩
    let D := ((bridgeDeletedGraph G).connectedComponentMk u₀).supp
    have hD : IsTwoEdgeComp G D := ⟨u₀, rfl⟩
    have hCD : C ⊆ D := by
      intro x hxC
      have hreach_G := isEdgeReachable_two_of_induce hC2 hu₀ hxC
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
        ← isEdgeReachable_two_iff_reachable_bridgeDeletedGraph]
      exact hreach_G.symm
    have hDC : D ⊆ C := hmax ⟨hD.nonempty, hD.isEdgeConnected_two_induce⟩ hCD
    exact (Set.Subset.antisymm hCD hDC) ▸ hD

/-- Any edge of `G` with both endpoints in the same `2`-edge-connected component is not a bridge
of `G`. -/
theorem IsTwoEdgeComp.not_isBridge_of_adj (hC : IsTwoEdgeComp G C) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hadj : G.Adj u v) : ¬ G.IsBridge s(u, v) := by
  obtain ⟨u₀, rfl⟩ := hC
  have huv : (bridgeDeletedGraph G).Reachable u v :=
    (ConnectedComponent.eq.mp hu).trans (ConnectedComponent.eq.mp hv).symm
  exact (isBridge_iff_not_isEdgeReachable_two hadj).not.mpr
    (not_not.mpr (isEdgeReachable_two_iff_reachable_bridgeDeletedGraph.mpr huv))

/-- Every vertex of a nontrivial `2`-edge-connected component has degree at least `2` inside that
component. -/
theorem IsTwoEdgeComp.two_le_degree_induce_of_nontrivial (hC : IsTwoEdgeComp G C)
    (hnt : C.Nontrivial) (u : C) [Fintype ((G.induce C).neighborSet u)] :
    2 ≤ (G.induce C).degree u := by
  have : Nontrivial C := Set.nontrivial_coe_sort.mpr hnt
  have h2 := hC.isEdgeConnected_two_induce.le_degree (u := u)
  exact ENat.natCast_le_natCast.mp h2

/-- Every `2`-edge-connected component of `G` is isometric for `edist`. -/
theorem IsTwoEdgeComp.edist_induce_eq (hC : IsTwoEdgeComp G C) (u v : C) :
    (G.induce C).edist u v = G.edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce C).toHom.edist_le u v)
  obtain ⟨u₀, rfl⟩ := hC
  have hreach : G.Reachable u.val v.val := by
    have : (bridgeDeletedGraph G).Reachable u.val v.val :=
      (ConnectedComponent.eq.mp u.property).trans (ConnectedComponent.eq.mp v.property).symm
    exact this.mono (bridgeDeletedGraph_le G)
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  have hsupp : ∀ z ∈ p.support, z ∈ ((bridgeDeletedGraph G).connectedComponentMk u₀).supp :=
    fun z hz ↦ isTwoEdgeComp_mem_of_isPath u.property v.property hp hz
  let p' : (G.induce ((bridgeDeletedGraph G).connectedComponentMk u₀).supp).Walk u v :=
    p.induce _ hsupp
  have hlen' : p'.length = p.length := by
    rw [← Walk.length_map (Embedding.induce _).toHom]
    exact congrArg Walk.length (Walk.map_induce p hsupp)
  calc
    (G.induce _).edist u v ≤ p'.length := p'.edist_le
    _ = (p.length : ℕ∞) := congrArg Nat.cast hlen'
    _ = G.dist u.val v.val := by rw [hlen]
    _ = G.edist u.val v.val := hreach.coe_dist_eq_edist

/-- Every `2`-edge-connected component of `G` is isometric for `dist`. -/
theorem IsTwoEdgeComp.dist_induce_eq (hC : IsTwoEdgeComp G C) (u v : C) :
    (G.induce C).dist u v = G.dist u.val v.val :=
  congrArg ENat.toNat (hC.edist_induce_eq u v)

/-- Every non-acyclic graph contains a nontrivial `2`-edge-connected component (with at least `3`
vertices). -/
theorem exists_isTwoEdgeComp_nontrivial_of_not_isAcyclic (hG : ¬ G.IsAcyclic) :
    ∃ C : Set V, IsTwoEdgeComp G C ∧ C.Nontrivial := by
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hG
  obtain ⟨C, hC, huC⟩ := exists_isTwoEdgeComp_mem G u
  refine ⟨C, hC, ?_⟩
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  have hv : c.getVert 1 ∈ C := by
    obtain ⟨u₀, rfl⟩ := hC
    have h2 : G.IsEdgeReachable 2 u (c.getVert 1) :=
      isEdgeReachable_two_of_subgraph hc.isEdgeConnected_two_toSubgraph
        (c.mem_verts_toSubgraph.mpr c.start_mem_support)
        (c.mem_verts_toSubgraph.mpr (c.getVert_mem_support 1))
    have hbr : (bridgeDeletedGraph G).Reachable u (c.getVert 1) :=
      isEdgeReachable_two_iff_reachable_bridgeDeletedGraph.mp h2
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.eq.mpr (hbr.symm.trans (ConnectedComponent.eq.mp huC)))
  have hne : u ≠ c.getVert 1 := by
    have hadj : G.Adj u (c.getVert 1) := by simpa using c.adj_getVert_succ hpos
    exact hadj.ne
  exact ⟨u, huC, c.getVert 1, hv, hne⟩

end TwoEdgeComp

section BipartiteMetric

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected bipartite simple graph, adjacent vertices cannot lie at the same distance from
any base vertex `w`; their distances from `w` differ by exactly `1`. -/
theorem IsBipartite.dist_adj_eq_add_one_or_add_one_eq (hbip : G.IsBipartite) (hG : G.Connected)
    (w : V) {u v : V} (hadj : G.Adj u v) :
    G.dist w v = G.dist w u + 1 ∨ G.dist w u = G.dist w v + 1 := by
  rcases hadj.diff_dist_adj (u := w) with heq | hplus | hminus
  · exfalso
    obtain ⟨pu, hpu⟩ := hG.exists_walk_length_eq_dist w u
    obtain ⟨pv, hpv⟩ := hG.exists_walk_length_eq_dist w v
    let loop : G.Walk w w := pu.append (Walk.cons hadj pv.reverse)
    have heven : Even loop.length := isBipartite_iff_forall_walk_even.mp hbip w loop
    have hlen : loop.length = G.dist w u + (1 + G.dist w v) := by
      simp only [loop, Walk.length_append, Walk.length_cons, Walk.length_reverse, hpu, hpv]
      omega
    rw [hlen, ← heq] at heven
    obtain ⟨k, hk⟩ := heven
    omega
  · exact Or.inl hplus
  · have hpos : 0 < G.dist w u := hG.pos_dist_of_ne fun hwu ↦ by
      have h0 : G.dist w v = 0 := by rw [hminus, ← hwu, dist_self]
      exact hadj.ne (hwu.symm.trans ((hG.dist_eq_zero_iff).mp h0))
    exact Or.inr (by omega)

end BipartiteMetric

section ConcreteWitnesses

/-- Every vertex subset that is a `2`-edge-connected component of `cycleGraph 4` is `Set.univ`. -/
theorem isTwoEdgeComp_cycleGraph_four_iff {C : Set (Fin 4)} :
    IsTwoEdgeComp (cycleGraph 4) C ↔ C = Set.univ := by
  have hmax : IsTwoEdgeComp (cycleGraph 4) Set.univ := by
    refine ⟨0, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_univ, true_iff, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rw [reachable_comm, ← isEdgeReachable_two_iff_reachable_bridgeDeletedGraph]
    exact isEdgeReachable_two_of_subgraph
      (cycleGraph.isCycle_cycle (n := 1)).isEdgeConnected_two_toSubgraph
      ((cycleGraph.cycle 1).mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle 0))
      ((cycleGraph.cycle 1).mem_verts_toSubgraph.mpr (cycleGraph.mem_support_cycle x))
  refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ hmax⟩
  obtain ⟨u, hu⟩ := hC.nonempty
  exact hC.eq_of_not_disjoint hmax hu (Set.mem_univ u)

/-- In `pathGraph 3`, `{0}` is a `2`-edge-connected component (every edge is a bridge). -/
theorem isTwoEdgeComp_pathGraph_three_zero :
    IsTwoEdgeComp (pathGraph 3) ({0} : Set (Fin 3)) := by
  refine ⟨0, Set.ext fun x ↦ ?_⟩
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    rfl
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      rw [bridgeDeletedGraph_adj] at hadj
      exact (hadj.2 (isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph 3) hadj.1)).elim

/-- Concrete `Fin 4` lollipop graph formed by a triangle on `{0, 1, 2}` and a pendant edge
`s(0, 3)`. -/
@[expose]
def lollipopFinFour : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `PaperLib.SimpleGraph.lollipopFinFour`. -/
theorem lollipopFinFour_def {u v : Fin 4} :
    lollipopFinFour.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) :=
  Iff.rfl

instance instDecidableRelAdjLollipopFinFour : DecidableRel lollipopFinFour.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

private lemma isBridge_lollipopFinFour_zero_three : lollipopFinFour.IsBridge s(0, 3) := by
  rw [isBridge_iff]
  intro ⟨p⟩
  obtain ⟨⟨⟨a, b⟩, hadj_d⟩, -, hdx, hdy⟩ :=
    p.exists_boundary_dart ({0, 1, 2} : Set (Fin 4)) (by simp) (by decide)
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hadj_d
  dsimp only at hdx hdy hadj hne
  revert hdx hdy hadj hne
  fin_cases a <;> fin_cases b <;> decide

private lemma not_isBridge_lollipopFinFour_zero_one : ¬lollipopFinFour.IsBridge s(0, 1) := by
  rw [isBridge_iff, not_not]
  have h02 : (lollipopFinFour.deleteEdges {s(0, 1)}).Adj 0 2 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h21 : (lollipopFinFour.deleteEdges {s(0, 1)}).Adj 2 1 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  exact h02.reachable.trans h21.reachable

private lemma not_isBridge_lollipopFinFour_zero_two : ¬lollipopFinFour.IsBridge s(0, 2) := by
  rw [isBridge_iff, not_not]
  have h01 : (lollipopFinFour.deleteEdges {s(0, 2)}).Adj 0 1 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h12 : (lollipopFinFour.deleteEdges {s(0, 2)}).Adj 1 2 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  exact h01.reachable.trans h12.reachable

/-- In `PaperLib.SimpleGraph.lollipopFinFour`, the triangle `{0, 1, 2}` is a `2`-edge-connected
component. -/
theorem isTwoEdgeComp_lollipopFinFour_triangle :
    IsTwoEdgeComp lollipopFinFour ({0, 1, 2} : Set (Fin 4)) := by
  refine ⟨0, Set.ext fun x ↦ ?_⟩
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hbr03 := isBridge_lollipopFinFour_zero_three
  constructor
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact Adj.reachable (bridgeDeletedGraph_adj.mpr
        ⟨by decide, by rw [Sym2.eq_swap]; exact not_isBridge_lollipopFinFour_zero_one⟩)
    · exact Adj.reachable (bridgeDeletedGraph_adj.mpr
        ⟨by decide, by rw [Sym2.eq_swap]; exact not_isBridge_lollipopFinFour_zero_two⟩)
  · intro ⟨p⟩
    have key : ∀ {a b : Fin 4} (q : (bridgeDeletedGraph lollipopFinFour).Walk a b),
        b = 0 → a = 0 ∨ a = 1 ∨ a = 2 := by
      intro a b q hb
      induction q with
      | nil => exact Or.inl hb
      | @cons u v w hadj _ ih =>
        rw [bridgeDeletedGraph_adj] at hadj
        rcases ih hb with rfl | rfl | rfl
        · fin_cases u
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hadj.2 (Sym2.eq_swap ▸ hbr03)).elim
        · fin_cases u
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact ((by decide : ¬lollipopFinFour.Adj 3 1) hadj.1).elim
        · fin_cases u
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact ((by decide : ¬lollipopFinFour.Adj 3 2) hadj.1).elim
    exact key p rfl

/-- In `PaperLib.SimpleGraph.lollipopFinFour`, the pendant vertex `{3}` is a singleton
`2`-edge-connected component. -/
theorem isTwoEdgeComp_lollipopFinFour_pendant :
    IsTwoEdgeComp lollipopFinFour ({3} : Set (Fin 4)) := by
  refine ⟨3, Set.ext fun x ↦ ?_⟩
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
  have hbr30 : lollipopFinFour.IsBridge s(3, 0) := by
    rw [Sym2.eq_swap]; exact isBridge_lollipopFinFour_zero_three
  constructor
  · rintro rfl
    rfl
  · intro h
    obtain ⟨p⟩ := h.symm
    cases p with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      rw [bridgeDeletedGraph_adj] at hadj
      exfalso
      fin_cases y
      · exact hadj.2 hbr30
      · exact (by decide : ¬lollipopFinFour.Adj 3 1) hadj.1
      · exact (by decide : ¬lollipopFinFour.Adj 3 2) hadj.1
      · exact (by decide : ¬lollipopFinFour.Adj 3 3) hadj.1

end ConcreteWitnesses

end PaperLib.SimpleGraph
