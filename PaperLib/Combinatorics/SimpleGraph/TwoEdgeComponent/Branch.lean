/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Branch Components and External-Bypass-Free Separations

Theory of branch components `PaperLib.SimpleGraph.branchComponent G H u` (written $W_H(u)$ in
graph decomposition theory): for a subgraph vertex set `H : Set V` and a base vertex `u : V`,
`branchComponent G H u` is the vertex set of the connected component of `u` in
`G.induce (insert u Hᶜ)`.

Under the external-bypass-free property `PaperLib.SimpleGraph.HasNoExternalBypass G H` —
satisfied both by every `2`-edge-connected component
(`PaperLib.SimpleGraph.IsTwoEdgeComp.hasNoExternalBypass`) and by every block
(`PaperLib.SimpleGraph.IsBlock.hasNoExternalBypass`) — the branch components
`{branchComponent G H u | u ∈ H}` form a pairwise disjoint partition of `V` in connected graphs,
separate vertices across `u`, induce isometric subgraphs, and decompose shortest-path distances
additively across `H`. On finite connected graphs, this yields the cut-vertex equivalence
`G.IsCutVertex u ↔ 1 < (branchComponent G H u).ncard` for every `u ∈ H` in a block `H`, and the
distinct-block containment `∃ u ∈ H, B ⊆ branchComponent G H u`.

All declarations in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.branchComponent`: the branch component $W_H(u)$ attached to `H` at `u`.
- `PaperLib.SimpleGraph.HasNoExternalBypass`: property that every simple path in `G` with both
  endpoints in `H` stays entirely inside `H`.

## Main results

- **Branch component API**: `PaperLib.SimpleGraph.branchComponent_def`,
  `PaperLib.SimpleGraph.mem_branchComponent_iff_reachable_induce`,
  `PaperLib.SimpleGraph.mem_branchComponent_iff`,
  `PaperLib.SimpleGraph.self_mem_branchComponent`,
  `PaperLib.SimpleGraph.branchComponent_nonempty`,
  `PaperLib.SimpleGraph.branchComponent_subset_insert_compl`,
  `PaperLib.SimpleGraph.mem_of_mem_branchComponent_of_mem`,
  `PaperLib.SimpleGraph.branchComponent_inter_eq`,
  `PaperLib.SimpleGraph.connected_induce_branchComponent`,
  `PaperLib.SimpleGraph.Iso.image_branchComponent`.
- **External-bypass-free vertex sets**: `PaperLib.SimpleGraph.hasNoExternalBypass_def`,
  `PaperLib.SimpleGraph.hasNoExternalBypass_iff`,
  `PaperLib.SimpleGraph.IsTwoEdgeComp.hasNoExternalBypass`,
  `PaperLib.SimpleGraph.IsBlock.hasNoExternalBypass`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.edist_induce_eq`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.dist_induce_eq`.
- **Partition, separation, and distance decomposition**:
  `PaperLib.SimpleGraph.HasNoExternalBypass.disjoint_branchComponent`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.eq_of_mem_branchComponent`,
  `PaperLib.SimpleGraph.exists_mem_branchComponent_of_connected`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.existsUnique_mem_branchComponent`,
  `PaperLib.SimpleGraph.iUnion_branchComponent_of_connected`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.mem_support_of_branchComponent_of_notMem`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.mem_branchComponent_of_adj`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.edist_induce_branchComponent`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.dist_induce_branchComponent`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.edist_eq_add_of_notMem`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.dist_eq_add_of_notMem`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.dist_eq_add_of_mem`,
  `PaperLib.SimpleGraph.HasNoExternalBypass.dist_eq_add_add_of_ne`.
- **Block containment and cut-vertex equivalence**:
  `PaperLib.SimpleGraph.IsBlock.subset_branchComponent_of_ne`,
  `PaperLib.SimpleGraph.IsBlock.subset_branchComponent_of_mem_of_ne`,
  `PaperLib.SimpleGraph.IsBlock.isCutVertex_of_branchComponent_nontrivial`,
  `PaperLib.SimpleGraph.IsBlock.isCutVertex_iff_branchComponent_nontrivial`,
  `PaperLib.SimpleGraph.IsBlock.isCutVertex_iff_one_lt_ncard_branchComponent`.
- **Concrete evaluations**:
  `PaperLib.SimpleGraph.branchComponent_lollipopFinFour_triangle_zero`,
  `PaperLib.SimpleGraph.branchComponent_lollipopFinFour_triangle_one`,
  `PaperLib.SimpleGraph.branchComponent_pathGraph_three_one`.

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer,
  London, 2008 (`doi:10.1007/978-1-84628-970-5`).
- L. Lovász and M. D. Plummer, *Matching Theory*, American Mathematical Society, 2009
  (`doi:10.1090/chel/367`).
- M. H. Carvalho, C. L. Lucchesi, and U. S. R. Murty, *Ear Decompositions of Matching Covered
  Graphs*, Combinatorica (1999) (`doi:10.1007/s004930050051`).
- H. Fleischner, *On spanning subgraphs of a connected bridgeless graph and their application to
  DT-graphs*, Journal of Combinatorial Theory, Series B (1974)
  (`doi:10.1016/0095-8956(74)90090-2`).
- H. Nagamochi, *An approximation for finding a smallest 2-edge-connected subgraph containing a
  specified spanning tree*, Discrete Applied Mathematics (2003)
  (`doi:10.1016/s0166-218x(02)00218-4`).
- A. Sebő and J. Vygen, *Shorter tours by nicer ears: 7/5-Approximation for the graph-TSP,
  3/2 for the path version, and 4/3 for two-edge-connected subgraphs*, Combinatorica (2014)
  (`doi:10.1007/s00493-014-2960-3`).
* Aida Abiad, Carme Alvarez, Arnau Messegué, *The Diameter of Sum Basic Equilibria Games*,
  arXiv:2304.12795 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section BranchComponent

variable {V W : Type*} {G : SimpleGraph V} {H' : SimpleGraph W} {H : Set V} {u v w : V}

/-- The branch component $W_H(u)$ attached to `H : Set V` at `u : V`: the vertex set of the
connected component containing `u` in the induced subgraph `G.induce (insert u Hᶜ)`. -/
def branchComponent (G : SimpleGraph V) (H : Set V) (u : V) : Set V :=
  Subtype.val '' ((G.induce (insert u Hᶜ)).connectedComponentMk ⟨u, Set.mem_insert u Hᶜ⟩).supp

/-- Definitional expansion of `PaperLib.SimpleGraph.branchComponent`. -/
theorem branchComponent_def (G : SimpleGraph V) (H : Set V) (u : V) :
    branchComponent G H u =
      Subtype.val ''
        ((G.induce (insert u Hᶜ)).connectedComponentMk ⟨u, Set.mem_insert u Hᶜ⟩).supp := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.branchComponent` via reachability in
`G.induce (insert u Hᶜ)`. -/
theorem mem_branchComponent_iff_reachable_induce :
    w ∈ branchComponent G H u ↔
      ∃ hw : w ∈ insert u Hᶜ,
        (G.induce (insert u Hᶜ)).Reachable ⟨u, Set.mem_insert u Hᶜ⟩ ⟨w, hw⟩ := by
  rw [branchComponent_def]
  constructor
  · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm] at hmem
    exact ⟨hx, hmem⟩
  · rintro ⟨hw, hreach⟩
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
    exact hreach

/-- Walk characterization of `PaperLib.SimpleGraph.branchComponent`: `w ∈ branchComponent G H u`
iff there is a walk in `G` from `u` to `w` whose vertices all lie in `insert u Hᶜ`. -/
theorem mem_branchComponent_iff :
    w ∈ branchComponent G H u ↔
      ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∈ insert u Hᶜ := by
  rw [mem_branchComponent_iff_reachable_induce]
  constructor
  · rintro ⟨hw, ⟨p⟩⟩
    refine ⟨p.map (Embedding.induce (insert u Hᶜ)).toHom, fun z hz ↦ ?_⟩
    obtain ⟨y, -, rfl⟩ :=
      List.mem_map.mp (p.support_map (Embedding.induce (insert u Hᶜ)).toHom ▸ hz)
    exact y.property
  · rintro ⟨p, hp⟩
    refine ⟨hp w p.end_mem_support, ⟨p.induce (insert u Hᶜ) hp⟩⟩

/-- The anchor vertex `u` always belongs to `branchComponent G H u`. -/
@[simp]
theorem self_mem_branchComponent (G : SimpleGraph V) (H : Set V) (u : V) :
    u ∈ branchComponent G H u :=
  mem_branchComponent_iff.mpr ⟨Walk.nil, by simp⟩

/-- Every branch component `branchComponent G H u` is nonempty. -/
theorem branchComponent_nonempty (G : SimpleGraph V) (H : Set V) (u : V) :
    (branchComponent G H u).Nonempty :=
  ⟨u, self_mem_branchComponent G H u⟩

/-- Every vertex of `branchComponent G H u` lies outside `H` or equals `u`. -/
theorem branchComponent_subset_insert_compl (G : SimpleGraph V) (H : Set V) (u : V) :
    branchComponent G H u ⊆ insert u Hᶜ := fun _ hw ↦
  (mem_branchComponent_iff_reachable_induce.mp hw).1

/-- A vertex in `branchComponent G H u ∩ H` must equal `u` whenever `u ∈ H`. -/
theorem mem_of_mem_branchComponent_of_mem (hu : u ∈ H) (hw : w ∈ branchComponent G H u)
    (hwH : w ∈ H) : w = u := by
  rcases (branchComponent_subset_insert_compl G H u hw) with rfl | hnc
  · rfl
  · exact (hnc hwH).elim

/-- When `u ∈ H`, the intersection `branchComponent G H u ∩ H` is `{u}`. -/
theorem branchComponent_inter_eq (hu : u ∈ H) : branchComponent G H u ∩ H = {u} := by
  ext w
  refine ⟨fun ⟨hw, hwH⟩ ↦ mem_of_mem_branchComponent_of_mem hu hw hwH, fun hw ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hw
  rw [hw]
  exact ⟨self_mem_branchComponent G H u, hu⟩

/-- The induced subgraph on `branchComponent G H u` is connected. -/
theorem connected_induce_branchComponent (G : SimpleGraph V) (H : Set V) (u : V) :
    (G.induce (branchComponent G H u)).Connected := by
  classical
  have hne : Nonempty (branchComponent G H u) := ⟨⟨u, self_mem_branchComponent G H u⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨pa, hpa⟩ := mem_branchComponent_iff.mp ha
  obtain ⟨pb, hpb⟩ := mem_branchComponent_iff.mp hb
  let q : G.Walk a b := pa.reverse.append pb
  have hq : ∀ z ∈ q.support, z ∈ branchComponent G H u := by
    intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hza | hzb
    · refine mem_branchComponent_iff.mpr ⟨pa.takeUntil z hza, fun y hy ↦ ?_⟩
      exact hpa y (Walk.support_takeUntil_subset_support _ hza hy)
    · refine mem_branchComponent_iff.mpr ⟨pb.takeUntil z hzb, fun y hy ↦ ?_⟩
      exact hpb y (Walk.support_takeUntil_subset_support _ hzb hy)
  exact ⟨q.induce (branchComponent G H u) hq⟩

/-- Graph isomorphisms map branch components to branch components. -/
@[simp]
theorem Iso.image_branchComponent (e : G ≃g H') (S : Set V) (u : V) :
    e '' branchComponent G S u = branchComponent H' (e '' S) (e u) := by
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := mem_branchComponent_iff.mp hx
    refine mem_branchComponent_iff.mpr ⟨p.map e.toHom, fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases hp w hw with rfl | hwS
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ fun ⟨v, hvS, hve⟩ ↦ hwS (e.injective hve ▸ hvS)
  · intro hy
    obtain ⟨q, hq⟩ := mem_branchComponent_iff.mp hy
    refine ⟨e.symm y, mem_branchComponent_iff.mpr
      ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) rfl, fun z hz ↦ ?_⟩,
      e.apply_symm_apply y⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases hq w hw with hwu | hwS
    · left
      change e.symm w = u
      rw [hwu, e.symm_apply_apply u]
    · right; exact fun hzS ↦ hwS ⟨e.symm w, hzS, e.apply_symm_apply w⟩

end BranchComponent

section HasNoExternalBypass

variable {V : Type*} {G : SimpleGraph V} {H : Set V}

/-- A vertex subset `H : Set V` has **no external bypass** in `G` if every simple path of `G` with
both endpoints in `H` stays entirely inside `H`. Both `2`-edge-connected components and blocks
satisfy this property. -/
def HasNoExternalBypass (G : SimpleGraph V) (H : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ H → y ∈ H → ∀ {p : G.Walk x y}, p.IsPath → ∀ z ∈ p.support, z ∈ H

/-- Definitional expansion of `PaperLib.SimpleGraph.HasNoExternalBypass`. -/
theorem hasNoExternalBypass_def (G : SimpleGraph V) (H : Set V) :
    HasNoExternalBypass G H =
      ∀ ⦃x y : V⦄, x ∈ H → y ∈ H → ∀ {p : G.Walk x y}, p.IsPath → ∀ z ∈ p.support, z ∈ H := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasNoExternalBypass`. -/
theorem hasNoExternalBypass_iff :
    HasNoExternalBypass G H ↔
      ∀ ⦃x y : V⦄, x ∈ H → y ∈ H → ∀ {p : G.Walk x y}, p.IsPath → ∀ z ∈ p.support, z ∈ H := by
  rfl

/-- Every `2`-edge-connected component of `G` has no external bypass. -/
theorem IsTwoEdgeComp.hasNoExternalBypass (hH : IsTwoEdgeComp G H) :
    HasNoExternalBypass G H := by
  classical
  intro x y hx hy p hp z hz
  by_contra hzH
  obtain ⟨d, hd, hdx, hdy⟩ := (p.takeUntil z hz).exists_boundary_dart H hx hzH
  have hbr : G.IsBridge s(d.fst, d.snd) := by
    by_contra hnbr
    rw [isTwoEdgeComp_def] at hH
    obtain ⟨u₀, rfl⟩ := hH
    have hadj : (bridgeDeletedGraph G).Adj d.fst d.snd :=
      bridgeDeletedGraph_adj.mpr ⟨d.adj, hnbr⟩
    exact hdy (ConnectedComponent.mem_supp_of_adj_mem_supp _ hdx hadj)
  have toReach {w : V} (hw : w ∈ H) : w ∈ G.bridgeReachSet d.fst d.snd := by
    obtain ⟨q⟩ := hH.connected_induce ⟨d.fst, hdx⟩ ⟨w, hw⟩
    rw [mem_bridgeReachSet]
    refine ⟨(q.map (Embedding.induce H).toHom).toDeleteEdges {s(d.fst, d.snd)}
      fun f hf hfe ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    induction g using Sym2.ind with | _ c d' =>
    have hfe' : s(c.val, d'.val) = s(d.fst, d.snd) := Set.mem_singleton_iff.mp hfe
    rcases Sym2.eq_iff.mp hfe' with ⟨_, hd'⟩ | ⟨hc, _⟩
    · exact hdy (hd' ▸ d'.property)
    · exact hdy (hc ▸ c.property)
  have hedge : s(d.fst, d.snd) ∈ p.edges :=
    p.edges_takeUntil_subset_edges hz (List.mem_map.mpr ⟨d, hd, rfl⟩)
  exact hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet hp (toReach hx) (toReach hy) hedge

/-- Every block of `G` has no external bypass. -/
theorem IsBlock.hasNoExternalBypass (hH : G.IsBlock H) :
    HasNoExternalBypass G H := by
  intro x y hx hy p hp z hz
  have hconn : (G.induce (H ∪ {w | w ∈ p.support})).Connected :=
    induce_union_connected hH.connected.preconnected p.connected_induce_support.preconnected
      ⟨x, hx, p.start_mem_support⟩
  have hcut : ∀ v, ¬(G.induce (H ∪ {w | w ∈ p.support})).IsCutVertex v :=
    hp.not_isCutVertex_induce_union_support hH.connected hH.not_isCutVertex hx hy
  have heq : H = H ∪ {w | w ∈ p.support} :=
    hH.eq_of_subset hconn hcut Set.subset_union_left
  exact heq ▸ Or.inr hz

/-- If `H` has no external bypass and induces a connected subgraph, then `G.induce H` preserves
`edist` isometrically. -/
theorem HasNoExternalBypass.edist_induce_eq (hH : HasNoExternalBypass G H)
    (hconn : (G.induce H).Connected) (u v : H) :
    (G.induce H).edist u v = G.edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce H).toHom.edist_le u v)
  have hreach : G.Reachable u.val v.val := (hconn u v).map (Embedding.induce H).toHom
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  have hsupp : ∀ z ∈ p.support, z ∈ H := fun z hz ↦ hH u.property v.property hp z hz
  let p' : (G.induce H).Walk u v := p.induce H hsupp
  have hlen' : p'.length = p.length := by
    rw [← Walk.length_map (Embedding.induce H).toHom]
    exact congrArg Walk.length (Walk.map_induce p hsupp)
  calc
    (G.induce H).edist u v ≤ p'.length := p'.edist_le
    _ = (p.length : ℕ∞) := congrArg Nat.cast hlen'
    _ = G.dist u.val v.val := by rw [hlen]
    _ = G.edist u.val v.val := hreach.coe_dist_eq_edist

/-- If `H` has no external bypass and induces a connected subgraph, then `G.induce H` preserves
`dist` isometrically. -/
theorem HasNoExternalBypass.dist_induce_eq (hH : HasNoExternalBypass G H)
    (hconn : (G.induce H).Connected) (u v : H) :
    (G.induce H).dist u v = G.dist u.val v.val :=
  congrArg ENat.toNat (hH.edist_induce_eq hconn u v)

end HasNoExternalBypass

section PartitionAndMetric

variable {V : Type*} {G : SimpleGraph V} {H : Set V} {u v w x : V}

/-- Under `HasNoExternalBypass`, branch components attached at distinct vertices of `H` are
disjoint. -/
theorem HasNoExternalBypass.disjoint_branchComponent (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    Disjoint (branchComponent G H u) (branchComponent G H v) := by
  classical
  refine Set.disjoint_left.mpr fun w hwu hwv ↦ ?_
  obtain ⟨p₁, hp₁⟩ := mem_branchComponent_iff.mp hwu
  obtain ⟨p₂, hp₂⟩ := mem_branchComponent_iff.mp hwv
  let r : G.Walk u v := p₁.append p₂.reverse
  obtain ⟨q, hq, hq_supp, hq_edges⟩ :
      ∃ q : G.Walk u v, q.IsPath ∧
        (∀ z ∈ q.support, z ∈ r.support) ∧ (∀ e ∈ q.edges, e ∈ r.edges) :=
    ⟨r.bypass, r.bypass_isPath, fun _ hz ↦ r.support_bypass_subset_support hz,
      fun _ he ↦ r.edges_bypass_subset_edges he⟩
  have hv_notMem_p₁ : v ∉ p₁.support := fun hmem ↦ by
    rcases hp₁ v hmem with rfl | hvH
    · exact huv rfl
    · exact hvH hv
  have hu_notMem_p₂ : u ∉ p₂.support := fun hmem ↦ by
    rcases hp₂ u hmem with rfl | huH
    · exact huv rfl
    · exact huH hu
  have hq_len : 2 ≤ q.length := by
    by_contra hlt
    cases q with
    | nil => exact huv rfl
    | cons hadj q' =>
      cases q' with
      | nil =>
        have hedge : s(u, v) ∈ r.edges := hq_edges s(u, v) (by simp)
        rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hedge
        rcases hedge with h1 | h2
        · exact hv_notMem_p₁ (p₁.snd_mem_support_of_mem_edges h1)
        · exact hu_notMem_p₂ (p₂.fst_mem_support_of_mem_edges h2)
      | cons _ _ =>
        simp only [Walk.length_cons] at hlt
        omega
  let m : V := q.getVert 1
  have hm_supp : m ∈ q.support := q.getVert_mem_support 1
  have hm_H : m ∈ H := hH hu hv hq m hm_supp
  have hm_ne_u : m ≠ u := fun heq ↦ by
    have h01 := hq.getVert_injOn (Set.mem_ofPred.mpr (by omega : 0 ≤ q.length))
      (Set.mem_ofPred.mpr (by omega : 1 ≤ q.length)) (by simpa [m] using heq.symm)
    omega
  have hm_ne_v : m ≠ v := fun heq ↦ by
    have h1n := hq.getVert_injOn (Set.mem_ofPred.mpr (by omega : 1 ≤ q.length))
      (Set.mem_ofPred.mpr (le_refl q.length)) (by simpa [m] using heq)
    omega
  have hm_r : m ∈ r.support := hq_supp m hm_supp
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm_r
  rcases hm_r with hm1 | hm2
  · rcases hp₁ m hm1 with h | h
    · exact hm_ne_u h
    · exact h hm_H
  · rcases hp₂ m hm2 with h | h
    · exact hm_ne_v h
    · exact h hm_H

/-- Under `HasNoExternalBypass`, if `w` belongs to both `branchComponent G H u` and
`branchComponent G H v` for `u, v ∈ H`, then `u = v`. -/
theorem HasNoExternalBypass.eq_of_mem_branchComponent (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (hv : v ∈ H) (hwu : w ∈ branchComponent G H u)
    (hwv : w ∈ branchComponent G H v) : u = v :=
  by_contra fun huv ↦
    Set.disjoint_left.mp (hH.disjoint_branchComponent hu hv huv) hwu hwv

private lemma walk_exists_branchComponent_or_all_notMem (H : Set V) :
    ∀ {a b : V} (p : G.Walk a b),
      (∃ u ∈ H, ∃ q : G.Walk u b, ∀ z ∈ q.support, z ∈ insert u Hᶜ) ∨
        (∀ z ∈ p.support, z ∉ H)
  | a, _, .nil => by
    by_cases ha : a ∈ H
    · exact Or.inl ⟨a, ha, .nil, by simp⟩
    · exact Or.inr (by simp [ha])
  | a, _, .cons hadj q => by
    rcases walk_exists_branchComponent_or_all_notMem H q with
      ⟨u, hu, r, hr⟩ | hq
    · exact Or.inl ⟨u, hu, r, hr⟩
    · by_cases ha : a ∈ H
      · refine Or.inl ⟨a, ha, .cons hadj q, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hq z hz)
      · refine Or.inr fun z hz ↦ ?_
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact hq z hz

/-- In a connected graph, for any nonempty subset `H`, every vertex belongs to
`branchComponent G H u` for some `u ∈ H`. -/
theorem exists_mem_branchComponent_of_connected (hG : G.Connected) (hH : H.Nonempty) (w : V) :
    ∃ u ∈ H, w ∈ branchComponent G H u := by
  obtain ⟨u₀, hu₀⟩ := hH
  obtain ⟨p⟩ := hG.preconnected u₀ w
  rcases walk_exists_branchComponent_or_all_notMem H p with ⟨u, hu, q, hq⟩ | hno
  · exact ⟨u, hu, mem_branchComponent_iff.mpr ⟨q, hq⟩⟩
  · exact (hno u₀ p.start_mem_support hu₀).elim

/-- Under `HasNoExternalBypass`, in a connected graph with `H` nonempty, every vertex belongs to a
unique branch component `branchComponent G H u` (`u ∈ H`). -/
theorem HasNoExternalBypass.existsUnique_mem_branchComponent (hH : HasNoExternalBypass G H)
    (hG : G.Connected) (hHne : H.Nonempty) (w : V) :
    ∃! u, u ∈ H ∧ w ∈ branchComponent G H u := by
  obtain ⟨u, hu, hwu⟩ := exists_mem_branchComponent_of_connected hG hHne w
  exact ⟨u, ⟨hu, hwu⟩, fun v ⟨hv, hwv⟩ ↦ hH.eq_of_mem_branchComponent hv hu hwv hwu⟩

/-- Under `HasNoExternalBypass` (or simply connectedness), the branch components partition `V`. -/
theorem iUnion_branchComponent_of_connected (hG : G.Connected) (hH : H.Nonempty) :
    (⋃ u ∈ H, branchComponent G H u) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
  exact exists_mem_branchComponent_of_connected hG hH w

private lemma walk_exists_prefix_in_compl_to_mem (H : Set V) :
    ∀ {a b : V} (p : G.Walk a b), (∃ z ∈ p.support, z ∈ H) →
      ∃ v ∈ H, v ∈ p.support ∧ ∃ q : G.Walk a v, ∀ z ∈ q.support, z ∈ insert v Hᶜ
  | a, _, .nil, ⟨z, hz, hzH⟩ => by
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz] at hzH
    exact ⟨a, hzH, Walk.nil.start_mem_support, .nil, by simp⟩
  | a, _, .cons hadj q, hmem => by
    by_cases ha : a ∈ H
    · exact ⟨a, ha, (Walk.cons hadj q).start_mem_support, .nil, by simp⟩
    · have hmem' : ∃ z ∈ q.support, z ∈ H := by
        obtain ⟨z, hz, hzH⟩ := hmem
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (ha hzH).elim
        · exact ⟨z, hz, hzH⟩
      obtain ⟨v, hvH, hvq, r, hr⟩ := walk_exists_prefix_in_compl_to_mem H q hmem'
      refine ⟨v, hvH, List.mem_cons_of_mem _ hvq, .cons hadj r, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Set.mem_insert_of_mem _ ha
      · exact hr z hz

/-- **Branch separation property.** Under `HasNoExternalBypass`, if `w ∈ branchComponent G H u`
(`u ∈ H`) and `x ∉ branchComponent G H u`, then every walk from `w` to `x` passes through `u`. -/
theorem HasNoExternalBypass.mem_support_of_branchComponent_of_notMem
    (hH : HasNoExternalBypass G H) (hu : u ∈ H) (hw : w ∈ branchComponent G H u)
    (hx : x ∉ branchComponent G H u) (p : G.Walk w x) : u ∈ p.support := by
  by_contra hup
  by_cases hhit : ∃ z ∈ p.support, z ∈ H
  · obtain ⟨v, hvH, hvp, r, hr⟩ := walk_exists_prefix_in_compl_to_mem H p hhit
    have hvu : v ≠ u := fun heq ↦ hup (heq ▸ hvp)
    have hwv : w ∈ branchComponent G H v :=
      mem_branchComponent_iff.mpr ⟨r.reverse, fun z hz ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hr z hz⟩
    exact Set.disjoint_left.mp (hH.disjoint_branchComponent hu hvH hvu.symm) hw hwv
  · push Not at hhit
    obtain ⟨q, hq⟩ := mem_branchComponent_iff.mp hw
    refine hx (mem_branchComponent_iff.mpr ⟨q.append p, fun z hz ↦ ?_⟩)
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzq | hzp
    · exact hq z hzq
    · exact Set.mem_insert_of_mem _ (hhit z hzp)

/-- Under `HasNoExternalBypass`, any neighbor in `G` of a non-anchor vertex
`w ∈ branchComponent G H u` (`w ≠ u`) also lies in `branchComponent G H u`. -/
theorem HasNoExternalBypass.mem_branchComponent_of_adj (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (hw : w ∈ branchComponent G H u) (hwu : w ≠ u) (hadj : G.Adj w x) :
    x ∈ branchComponent G H u := by
  by_contra hx
  have hmem := hH.mem_support_of_branchComponent_of_notMem hu hw hx (Walk.cons hadj .nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hwu rfl
  · exact hx (self_mem_branchComponent G H u)

/-- Under `HasNoExternalBypass`, the induced subgraph on `branchComponent G H u` (`u ∈ H`) is
isometric for `edist`. -/
theorem HasNoExternalBypass.edist_induce_branchComponent (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (a b : branchComponent G H u) :
    (G.induce (branchComponent G H u)).edist a b = G.edist a.val b.val := by
  classical
  refine le_antisymm ?_ ((Embedding.induce (branchComponent G H u)).toHom.edist_le a b)
  have hreach : G.Reachable a.val b.val :=
    ((connected_induce_branchComponent G H u) a b).map
      (Embedding.induce (branchComponent G H u)).toHom
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  have hsupp : ∀ z ∈ p.support, z ∈ branchComponent G H u := by
    intro z hz
    by_contra hz_not
    have hsplit_u : u ∈ (p.takeUntil z hz).support :=
      hH.mem_support_of_branchComponent_of_notMem hu a.property hz_not (p.takeUntil z hz)
    have hsplit_v : u ∈ (p.dropUntil z hz).support := by
      have := hH.mem_support_of_branchComponent_of_notMem hu b.property hz_not
          (p.dropUntil z hz).reverse
      simpa [Walk.support_reverse] using this
    have hz_eq : u = z := by
      by_contra huz
      exact (p.take_spec hz ▸ hp).ne_of_mem_support_of_append huz hsplit_u hsplit_v rfl
    exact hz_not (hz_eq ▸ self_mem_branchComponent G H u)
  let p' : (G.induce (branchComponent G H u)).Walk a b := p.induce _ hsupp
  have hlen' : p'.length = p.length := by
    rw [← Walk.length_map (Embedding.induce _).toHom]
    exact congrArg Walk.length (Walk.map_induce p hsupp)
  calc
    (G.induce (branchComponent G H u)).edist a b ≤ p'.length := p'.edist_le
    _ = (p.length : ℕ∞) := congrArg Nat.cast hlen'
    _ = G.dist a.val b.val := by rw [hlen]
    _ = G.edist a.val b.val := hreach.coe_dist_eq_edist

/-- Under `HasNoExternalBypass`, the induced subgraph on `branchComponent G H u` (`u ∈ H`) is
isometric for `dist`. -/
theorem HasNoExternalBypass.dist_induce_branchComponent (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (a b : branchComponent G H u) :
    (G.induce (branchComponent G H u)).dist a b = G.dist a.val b.val :=
  congrArg ENat.toNat (hH.edist_induce_branchComponent hu a b)

/-- Additive `edist` decomposition across a branch anchor `u ∈ H`: for `w ∈ branchComponent G H u`
and `x ∉ branchComponent G H u`, `G.edist w x = G.edist w u + G.edist u x`. -/
theorem HasNoExternalBypass.edist_eq_add_of_notMem (hH : HasNoExternalBypass G H)
    (hu : u ∈ H) (hw : w ∈ branchComponent G H u) (hx : x ∉ branchComponent G H u) :
    G.edist w x = G.edist w u + G.edist u x := by
  classical
  refine le_antisymm G.edist_triangle ?_
  by_cases hreach : G.Reachable w x
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    have hu_mem : u ∈ p.support := hH.mem_support_of_branchComponent_of_notMem hu hw hx p
    let p₁ := p.takeUntil u hu_mem
    let p₂ := p.dropUntil u hu_mem
    have hlen : p₁.length + p₂.length = p.length := by
      rw [← Walk.length_append, p.take_spec hu_mem]
    calc
      G.edist w u + G.edist u x ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) :=
        add_le_add p₁.edist_le p₂.edist_le
      _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (p.length : ℕ∞) := by rw [hlen]
      _ = G.edist w x := hp
  · simp [edist_eq_top_of_not_reachable hreach]

/-- Additive `dist` decomposition across a branch anchor `u ∈ H` in a connected graph: for
`w ∈ branchComponent G H u` and `x ∉ branchComponent G H u`,
`G.dist w x = G.dist w u + G.dist u x`. -/
theorem HasNoExternalBypass.dist_eq_add_of_notMem (hH : HasNoExternalBypass G H)
    (hG : G.Connected) (hu : u ∈ H) (hw : w ∈ branchComponent G H u)
    (hx : x ∉ branchComponent G H u) :
    G.dist w x = G.dist w u + G.dist u x := by
  apply Nat.cast_injective (R := ℕ∞)
  calc
    (G.dist w x : ℕ∞) = G.edist w x := (hG.preconnected w x).coe_dist_eq_edist
    _ = G.edist w u + G.edist u x := hH.edist_eq_add_of_notMem hu hw hx
    _ = (G.dist w u : ℕ∞) + (G.dist u x : ℕ∞) := by
      rw [(hG.preconnected w u).coe_dist_eq_edist, (hG.preconnected u x).coe_dist_eq_edist]
    _ = ((G.dist w u + G.dist u x : ℕ) : ℕ∞) := by push_cast; rfl

/-- In a connected graph with `HasNoExternalBypass G H`, for any `w ∈ branchComponent G H u` and
any `v ∈ H`, `G.dist w v = G.dist w u + G.dist u v`. -/
theorem HasNoExternalBypass.dist_eq_add_of_mem (hH : HasNoExternalBypass G H) (hG : G.Connected)
    (hu : u ∈ H) (hw : w ∈ branchComponent G H u) (hv : v ∈ H) :
    G.dist w v = G.dist w u + G.dist u v := by
  by_cases hvu : v = u
  · subst hvu; simp
  · have hv_not : v ∉ branchComponent G H u := fun hv_mem ↦
      hvu (mem_of_mem_branchComponent_of_mem hu hv_mem hv)
    exact hH.dist_eq_add_of_notMem hG hu hw hv_not

/-- In a connected graph with `HasNoExternalBypass G H`, distances between vertices in distinct
branch components `branchComponent G H u₁` and `branchComponent G H u₂` (`u₁ ≠ u₂`) decompose
additively as `G.dist v₁ v₂ = G.dist v₁ u₁ + G.dist u₁ u₂ + G.dist u₂ v₂`. -/
theorem HasNoExternalBypass.dist_eq_add_add_of_ne (hH : HasNoExternalBypass G H)
    (hG : G.Connected) {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ H) (hu₂ : u₂ ∈ H) (hne : u₁ ≠ u₂)
    (hv₁ : v₁ ∈ branchComponent G H u₁) (hv₂ : v₂ ∈ branchComponent G H u₂) :
    G.dist v₁ v₂ = G.dist v₁ u₁ + G.dist u₁ u₂ + G.dist u₂ v₂ := by
  have hv₂_not : v₂ ∉ branchComponent G H u₁ :=
    Set.disjoint_left.mp (hH.disjoint_branchComponent hu₁ hu₂ hne).symm hv₂
  have h1 := hH.dist_eq_add_of_notMem hG hu₁ hv₁ hv₂_not
  have h2 := hH.dist_eq_add_of_mem hG hu₂ hv₂ hu₁
  rw [_root_.SimpleGraph.dist_comm (G := G) (u := u₁) (v := v₂), h2,
    _root_.SimpleGraph.dist_comm (G := G) (u := v₂) (v := u₂),
    _root_.SimpleGraph.dist_comm (G := G) (u := u₂) (v := u₁)] at h1
  omega

end PartitionAndMetric

section BlockAndCutVertex

variable {V : Type*} {G : SimpleGraph V} {H B : Set V} {u : V}

private lemma exists_mem_notMem_of_isBlock_ne (hH : G.IsBlock H) (hB : G.IsBlock B)
    (hBH : B ≠ H) : ∃ x ∈ B, x ∉ H := by
  by_contra! hsub
  by_cases hnt : B.Nontrivial
  · exact hBH (by_contra fun hne ↦
      (hnt.mono (Set.subset_inter Subset.rfl hsub)).not_subsingleton
        (hB.inter_subsingleton hH hne))
  · obtain ⟨b, hbB⟩ := hB.nonempty
    have hBb : B = {b} := Set.not_nontrivial_iff.mp hnt |>.eq_singleton_of_mem hbB
    have hiso : G.IsIsolated b := (G.isBlock_singleton_iff_isIsolated b).mp (hBb ▸ hB)
    have hHb : H = {b} := Set.eq_singleton_iff_unique_mem.mpr ⟨hsub b hbB, fun y hyH ↦
      by_contra fun hyb ↦ by
        obtain ⟨w, -, hbw⟩ := hH.exists_adj_of_mem_of_ne (hsub b hbB) hyH (Ne.symm hyb)
        exact hiso w hbw⟩
    exact hBH (hBb.trans hHb.symm)

/-- In a connected simple graph, any block `B` distinct from a block `H` is contained in a single
branch component `branchComponent G H u` for some `u ∈ H`. -/
theorem IsBlock.subset_branchComponent_of_ne (hG : G.Connected) (hH : G.IsBlock H)
    (hB : G.IsBlock B) (hBH : B ≠ H) :
    ∃ u ∈ H, B ⊆ branchComponent G H u := by
  obtain ⟨x₀, hx₀B, hx₀H⟩ := exists_mem_notMem_of_isBlock_ne hH hB hBH
  obtain ⟨u, huH, hx₀u⟩ := exists_mem_branchComponent_of_connected hG hH.nonempty x₀
  refine ⟨u, huH, fun y hyB ↦ ?_⟩
  by_cases hyu : y = u
  · exact hyu ▸ self_mem_branchComponent G H u
  · have hx₀u' : x₀ ≠ u := fun heq ↦ hx₀H (heq ▸ huH)
    obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      hx₀B hyB hx₀u' hyu
    by_contra hy_not
    have hmem := (IsBlock.hasNoExternalBypass hH).mem_support_of_branchComponent_of_notMem
      huH hx₀u hy_not r
    exact (hr u hmem).2 rfl

/-- If two distinct blocks `B ≠ H` share a vertex `u`, then `B ⊆ branchComponent G H u`. -/
theorem IsBlock.subset_branchComponent_of_mem_of_ne (hH : G.IsBlock H) (hB : G.IsBlock B)
    (hBH : B ≠ H) (huH : u ∈ H) (huB : u ∈ B) : B ⊆ branchComponent G H u := by
  intro y hyB
  by_cases hyu : y = u
  · exact hyu ▸ self_mem_branchComponent G H u
  · obtain ⟨w, hwB, huw⟩ := hB.exists_adj_of_mem_of_ne huB hyB (Ne.symm hyu)
    obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      hwB hyB huw.ne' hyu
    refine mem_branchComponent_iff.mpr ⟨Walk.cons huw r, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Set.mem_insert _ _
    · have hzB : z ∈ B := (hr z hz).1
      have hzu : z ≠ u := (hr z hz).2
      exact Set.mem_insert_of_mem _ fun hzH ↦
        hzu (hB.inter_subsingleton hH hBH ⟨hzB, hzH⟩ ⟨huB, huH⟩)

/-- If a nontrivial block `H` has a nontrivial branch component at `u ∈ H`, then `u` is a cut
vertex of `G`. -/
theorem IsBlock.isCutVertex_of_branchComponent_nontrivial (hH : G.IsBlock H) (hHnt : H.Nontrivial)
    (hu : u ∈ H) (hnt : (branchComponent G H u).Nontrivial) : G.IsCutVertex u := by
  obtain ⟨w, hw, hwu⟩ := hnt.exists_ne u
  obtain ⟨v, hv, hvu⟩ := hHnt.exists_ne u
  have hv_not : v ∉ branchComponent G H u := fun hv_mem ↦
    hvu (mem_of_mem_branchComponent_of_mem hu hv_mem hv)
  have hreach : G.Reachable w v := by
    obtain ⟨p⟩ :=
      (connected_induce_branchComponent G H u) ⟨w, hw⟩ ⟨u, self_mem_branchComponent G H u⟩
    obtain ⟨q⟩ := hH.connected ⟨u, hu⟩ ⟨v, hv⟩
    exact (p.map (Embedding.induce _).toHom).reachable.trans
      (q.map (Embedding.induce _).toHom).reachable
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨w, v, hwu, hvu, hreach,
    (IsBlock.hasNoExternalBypass hH).mem_support_of_branchComponent_of_notMem hu hw hv_not⟩

/-- In a nontrivial connected graph, a vertex `u ∈ H` of a block `H` is a cut vertex of `G` if and
only if `branchComponent G H u` is nontrivial. -/
theorem IsBlock.isCutVertex_iff_branchComponent_nontrivial [Nontrivial V]
    (hG : G.Connected) (hH : G.IsBlock H) (hu : u ∈ H) :
    G.IsCutVertex u ↔ (branchComponent G H u).Nontrivial := by
  constructor
  · intro hcut
    obtain ⟨B, C, hB, hC, hBC, huB, huC⟩ := hcut.exists_isBlock_ne
    have hne : ∃ D, G.IsBlock D ∧ D ≠ H ∧ u ∈ D := by
      by_cases hBH : B = H
      · subst hBH; exact ⟨C, hC, hBC.symm, huC⟩
      · exact ⟨B, hB, hBH, huB⟩
    obtain ⟨D, hD, hDH, huD⟩ := hne
    exact (hD.nontrivial_of_not_isIsolated huD (hG.preconnected.not_isIsolated u)).mono
      (IsBlock.subset_branchComponent_of_mem_of_ne hH hD hDH hu huD)
  · exact IsBlock.isCutVertex_of_branchComponent_nontrivial hH
      (hH.nontrivial_of_not_isIsolated hu (hG.preconnected.not_isIsolated u)) hu

/-- In a finite nontrivial connected graph, a vertex `u ∈ H` of a block `H` is a cut vertex of `G`
if and only if `1 < (branchComponent G H u).ncard`. -/
theorem IsBlock.isCutVertex_iff_one_lt_ncard_branchComponent [Finite V] [Nontrivial V]
    (hG : G.Connected) (hH : G.IsBlock H) (hu : u ∈ H) :
    G.IsCutVertex u ↔ 1 < (branchComponent G H u).ncard := by
  rw [IsBlock.isCutVertex_iff_branchComponent_nontrivial hG hH hu]
  exact (Set.one_lt_ncard_iff_nontrivial).symm

end BlockAndCutVertex

section ConcreteWitnesses

/-- In `lollipopFinFour`, the branch component of the triangle `{0, 1, 2}` at `0` is `{0, 3}`. -/
theorem branchComponent_lollipopFinFour_triangle_zero :
    branchComponent lollipopFinFour ({0, 1, 2} : Set (Fin 4)) 0 = ({0, 3} : Set (Fin 4)) := by
  ext x
  rw [mem_branchComponent_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hx := hp x p.end_mem_support
    fin_cases x <;> simp_all
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨Walk.nil, by simp⟩
    · refine ⟨Walk.cons (by decide : lollipopFinFour.Adj 0 3) Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;> simp

/-- In `lollipopFinFour`, the branch component of the triangle `{0, 1, 2}` at `1` is `{1}`. -/
theorem branchComponent_lollipopFinFour_triangle_one :
    branchComponent lollipopFinFour ({0, 1, 2} : Set (Fin 4)) 1 = ({1} : Set (Fin 4)) := by
  ext x
  rw [mem_branchComponent_iff]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp
    | @cons _ y _ hadj q =>
      have hy : y ∈ insert (1 : Fin 4) ({0, 1, 2} : Set (Fin 4))ᶜ :=
        hp y (List.mem_cons_of_mem _ q.start_mem_support)
      simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      exfalso
      fin_cases y
      · simp at hy
      · exact lollipopFinFour.irrefl hadj
      · simp at hy
      · exact (by decide : ¬lollipopFinFour.Adj 1 3) hadj
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Walk.nil, by simp⟩

/-- Distance decomposition witness on `lollipopFinFour`: `dist 3 1 = dist 3 0 + dist 0 1 = 2`. -/
private theorem dist_lollipopFinFour_branch_witness :
    lollipopFinFour.dist 3 1 = lollipopFinFour.dist 3 0 + lollipopFinFour.dist 0 1 := by
  have hcomp : IsTwoEdgeComp lollipopFinFour ({0, 1, 2} : Set (Fin 4)) :=
    isTwoEdgeComp_lollipopFinFour_triangle
  have hconn : lollipopFinFour.Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨0, fun x ↦ by
      fin_cases x
      · rfl
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)⟩
  have h3 : (3 : Fin 4) ∈ branchComponent lollipopFinFour ({0, 1, 2} : Set (Fin 4)) 0 := by
    rw [branchComponent_lollipopFinFour_triangle_zero]; simp
  exact hcomp.hasNoExternalBypass.dist_eq_add_of_mem hconn (by simp) h3 (by simp)

/-- In `pathGraph 3`, the branch component of the edge block `{0, 1}` at `1` is `{1, 2}`. -/
theorem branchComponent_pathGraph_three_one :
    branchComponent (pathGraph 3) ({0, 1} : Set (Fin 3)) 1 = ({1, 2} : Set (Fin 3)) := by
  ext x
  rw [mem_branchComponent_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hx := hp x p.end_mem_support
    fin_cases x <;> simp_all
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨Walk.nil, by simp⟩
    · refine ⟨Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;> simp

end ConcreteWitnesses

end PaperLib.SimpleGraph
