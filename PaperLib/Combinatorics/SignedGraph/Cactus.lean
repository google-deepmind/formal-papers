/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import TauCeti.Combinatorics.Graph.Connectivity.Block
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Paths

/-!
# Multigraph Circles, Bridge-Forest Subgraphs, and Cactus Graphs

This module develops foundational theory of multigraph circles (`Graph.IsCircle`,
`Graph.circleVertexSet`), the bridge-forest spanning subgraph (`Graph.bridgeSubgraph`), subgraph
blocks (`Graph.IsBlockSubgraph`), and multigraph cactus graphs (`Graph.IsCactus`) on arbitrary
multigraphs `G : Graph α β` without finiteness assumptions.

## Main declarations

* **Multigraph circles and circle splitting**:
  `Graph.IsCircle`, `Graph.isCircle_def`, `Graph.isCircle_iff_exists_isCycle`,
  `Graph.IsCircle.subset_edgeSet`, `Graph.IsCircle.finite`, `Graph.IsCircle.nonempty`,
  `Graph.IsCircle.two_le_ncard`, `Graph.IsCircle.nontrivial`, `Graph.IsCircle.mono`,
  `Graph.IsCircle.of_subset_edgeSet`, `Graph.IsCircle.eq_of_subset`,
  `Graph.IsCircle.not_isBridge_mem`, `Graph.IsCircle.not_isLoopAt_of_nontrivial`,
  `Graph.IsCircle.not_isLoopAt`, `Graph.circleVertexSet`, `Graph.mem_circleVertexSet_iff`,
  `Graph.circleVertexSet_subset_vertexSet`, `Graph.circleVertexSet_eq_support_of_isCycle`,
  `Graph.IsCircle.exists_isCycle_of_mem_circleVertexSet`,
  `Graph.IsCircle.exists_isPath_split_of_mem`, `Graph.IsCircle.exists_two_isPath_split`,
  `Graph.Walk.IsPath.disjoint_edges_of_two_le_length`,
  `Graph.IsCircle.exists_theta_circles_of_chord`,
  `Graph.IsCircle.exists_two_isCircle_of_isPath_chord`.
* **Bridge-forest spanning subgraph**:
  `Graph.bridgeSubgraph`, `Graph.vertexSet_bridgeSubgraph`, `Graph.edgeSet_bridgeSubgraph`,
  `Graph.bridgeSubgraph_isLink`, `Graph.bridgeSubgraph_le`, `Graph.isForest_bridgeSubgraph`,
  `Graph.ConnectedComponent.isTree_of_isForest`,
  `Graph.bridgeSubgraph_reachable_iff_unique_isPath`,
  `Graph.Walk.edges_subset_bridgeSubgraph_of_isPath`,
  `Graph.Walk.support_subset_bridgeSubgraph_of_isPath`,
  `Graph.bridgeSubgraph_connectedComponent_le_of_mem`.
* **Subgraph blocks and multigraph cactus graphs**:
  `Graph.IsBlockSubgraph`, `Graph.isBlockSubgraph_def`, `Graph.IsBlockSubgraph.le`,
  `Graph.IsBlockSubgraph.connected`, `Graph.IsBlockSubgraph.not_isCutVertex`,
  `Graph.IsBlockSubgraph.isInducedSubgraph`, `Graph.isBlockSubgraph_iff_exists_isBlock`,
  `Graph.exists_isBlockSubgraph_superset`, `Graph.IsBlockSubgraph.inter_vertexSet_subsingleton`,
  `Graph.IsBlockSubgraph.disjoint_edgeSet`, `Graph.IsIsthmusSubgraph`,
  `Graph.isIsthmusSubgraph_def`, `Graph.isIsthmusSubgraph_banana_singleton`,
  `Graph.IsCircleSubgraph`, `Graph.isCircleSubgraph_def`,
  `Graph.IsCircleSubgraph.connected`, `Graph.IsCircleSubgraph.isCircle`,
  `Graph.IsCircleSubgraph.not_isCutVertex`, `Graph.IsCircleSubgraph.not_isBridge`,
  `Graph.IsCactus`, `Graph.isCactus_def`,
  `Graph.isCactus_iff_connected_and_pairwise_disjoint_isCircle`,
  `Graph.IsTree.isCactus`, `Graph.IsCircleSubgraph.isCactus`,
  `Graph.isCircle_eq_insert_edges_of_tree_addEdges_disjoint_paths`,
  `Graph.isCactus_of_tree_addEdges_disjoint_paths`.
* **Concrete witnesses**:
  `Graph.isCactus_noEdge_singleton`, `Graph.isCircleSubgraph_banana_two`,
  `Graph.isCactus_banana_two`, `Graph.not_isCactus_banana_three`,
  `Graph.not_isCactus_ofSimpleGraph_completeGraph_four`.

## References

* Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky, *Weakly Negative Circles Versus
  Best Clustering in Signed Graphs*, arXiv:2405.03114 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Matroid
open scoped Graph

universe u v

namespace Graph

/-! ### Multigraph Circles and Chord Splitting -/

section Circles

variable {α : Type u} {β : Type v} {G H : Graph α β} {C C₁ C₂ : Set β} {e : β} {u v x : α}

/-- A set of edges `C` is a circle of a multigraph `G` if `C` is a circuit of `G.cycleMatroid`. -/
def IsCircle (G : Graph α β) (C : Set β) : Prop := G.cycleMatroid.IsCircuit C

/-- Definitional unfolding of `Graph.IsCircle`. -/
theorem isCircle_def (G : Graph α β) (C : Set β) :
    G.IsCircle C ↔ G.cycleMatroid.IsCircuit C := Iff.rfl

/-- A set `C` is a circle of `G` if and only if `C` is the edge set of a cycle in `G` based at
some actual vertex `u ∈ V(G)`. -/
theorem isCircle_iff_exists_isCycle :
    G.IsCircle C ↔ ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsCycle ∧ {e | e ∈ p.edges} = C :=
  G.cycleMatroid_isCircuit_iff

/-- Every circle of `G` is contained in `E(G)`. -/
theorem IsCircle.subset_edgeSet (hC : G.IsCircle C) : C ⊆ E(G) :=
  G.cycleMatroid_ground ▸ hC.subset_ground

/-- Every circle of `G` is finite, even when `V(G)` and `E(G)` are infinite. -/
theorem IsCircle.finite (hC : G.IsCircle C) : C.Finite :=
  Matroid.IsCircuit.finite hC

/-- Every circle of `G` is nonempty. -/
theorem IsCircle.nonempty (hC : G.IsCircle C) : C.Nonempty :=
  Matroid.IsCircuit.nonempty hC

/-- Every circle of a loopless multigraph contains at least two edges. -/
theorem IsCircle.two_le_ncard [G.Loopless] (hC : G.IsCircle C) : 2 ≤ C.ncard := by
  by_contra hlt
  have hpos : 0 < C.ncard := hC.nonempty.ncard_pos hC.finite
  have h1 : C.ncard = 1 := by omega
  obtain ⟨e, rfl⟩ := ncard_eq_one.mp h1
  obtain ⟨x, hx⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp (singleton_isCircuit.mp hC)
  exact G.not_isLoopAt e x hx

/-- Every circle of a loopless multigraph has at least two edges (`C.Nontrivial`). -/
theorem IsCircle.nontrivial [G.Loopless] (hC : G.IsCircle C) : C.Nontrivial := by
  by_contra hnt
  rw [Set.not_nontrivial_iff] at hnt
  obtain ⟨e, he⟩ := hC.nonempty
  have hcard := hC.two_le_ncard
  rw [hnt.eq_singleton_of_mem he, ncard_singleton] at hcard
  omega

/-- A circle in a subgraph `H ≤ G` remains a circle in `G`. -/
theorem IsCircle.mono (hle : H ≤ G) (hC : H.IsCircle C) : G.IsCircle C := by
  obtain ⟨u, hu, p, hp, rfl⟩ := isCircle_iff_exists_isCycle.mp hC
  exact isCircle_iff_exists_isCycle.mpr
    ⟨u, hle.vertexSet_mono hu, p.mapLe hle, hp.mapLe hle, by simp⟩

/-- A circle of `G` whose edges all lie in a subgraph `H ≤ G` is a circle of `H`. -/
theorem IsCircle.of_subset_edgeSet (hle : H ≤ G) (hC : G.IsCircle C) (hCE : C ⊆ E(H)) :
    H.IsCircle C := by
  obtain ⟨u, _, p, hp, rfl⟩ := isCircle_iff_exists_isCycle.mp hC
  let q : H.Walk u u := p.transfer hle (fun _ he ↦ hCE he)
  have hq : q.IsCycle := (Walk.isCycle_transfer hle p _).mpr hp
  have hpos : 0 < q.length :=
    Nat.pos_of_ne_zero fun hz ↦ hq.not_nil (Walk.length_eq_zero_iff.mp hz)
  exact isCircle_iff_exists_isCycle.mpr
    ⟨u, q.support_subset_vertexSet_of_pos hpos u q.start_mem_support, q, hq, by simp [q]⟩

/-- Two circles with one contained in the other are equal. -/
theorem IsCircle.eq_of_subset (hC₁ : G.IsCircle C₁) (hC₂ : G.IsCircle C₂) (hsub : C₁ ⊆ C₂) :
    C₁ = C₂ :=
  Matroid.IsCircuit.eq_of_subset_isCircuit hC₁ hC₂ hsub

/-- No edge of a circle is a bridge of `G`. -/
theorem IsCircle.not_isBridge_mem (hC : G.IsCircle C) (he : e ∈ C) : ¬ G.IsBridge e := by
  rw [← G.cycleMatroid_isColoop_iff]
  exact Matroid.IsCircuit.not_isColoop_of_mem hC he

/-- An edge of a nontrivial circle cannot be a loop of `G`. -/
theorem IsCircle.not_isLoopAt_of_nontrivial (hC : G.IsCircle C) (hnt : C.Nontrivial)
    (he : e ∈ C) (x : α) : ¬ G.IsLoopAt e x := fun hloop ↦
  (Matroid.IsCircuit.isNonloop_of_mem hC hnt he).not_isLoop
    (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hloop⟩)

/-- No edge of a circle in a loopless multigraph is a loop. -/
theorem IsCircle.not_isLoopAt [G.Loopless] (hC : G.IsCircle C) (he : e ∈ C) (x : α) :
    ¬ G.IsLoopAt e x :=
  hC.not_isLoopAt_of_nontrivial hC.nontrivial he x

/-- The set of vertices incident to at least one edge of `C`. -/
def circleVertexSet (G : Graph α β) (C : Set β) : Set α := {x | ∃ e ∈ C, G.Inc e x}

/-- Membership characterization for `Graph.circleVertexSet`. -/
@[simp]
theorem mem_circleVertexSet_iff (G : Graph α β) (C : Set β) (x : α) :
    x ∈ G.circleVertexSet C ↔ ∃ e ∈ C, G.Inc e x := Iff.rfl

/-- Every vertex of `G.circleVertexSet C` is an actual vertex of `G`. -/
theorem circleVertexSet_subset_vertexSet (G : Graph α β) (C : Set β) :
    G.circleVertexSet C ⊆ V(G) :=
  fun _ ⟨_, _, hx⟩ ↦ hx.vertex_mem

private theorem exists_mem_edges_inc_of_mem_support {a b z : α} {p : G.Walk a b}
    (hpos : 0 < p.length) (hz : z ∈ p.support) : ∃ e ∈ p.edges, G.Inc e z := by
  induction p with
  | nil => simp at hpos
  | @cons a y b e h p ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨e, by simp, h.inc_left⟩
    · cases p with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact ⟨e, by simp, hz ▸ h.inc_right⟩
      | cons f hf p' =>
        obtain ⟨g, hg, hgz⟩ := ih (by simp) hz
        rw [Walk.edges_cons]
        exact ⟨g, List.mem_cons_of_mem e hg, hgz⟩

/-- When a cycle `p` has edge set `C`, `G.circleVertexSet C` equals the support of `p`. -/
theorem circleVertexSet_eq_support_of_isCycle {p : G.Walk u u} (hp : p.IsCycle)
    (hC : {e | e ∈ p.edges} = C) : G.circleVertexSet C = {x | x ∈ p.support} := by
  ext z
  simp only [mem_circleVertexSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨e, heC, _, hzy⟩ ↦
    p.mem_support_of_isLink_of_mem_edges hzy ((Set.ext_iff.mp hC e).mpr heC), fun hz ↦ ?_⟩
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hp.not_nil (Walk.length_eq_zero_iff.mp h0)
  obtain ⟨e, hep, hez⟩ := exists_mem_edges_inc_of_mem_support hpos hz
  exact ⟨e, hC ▸ hep, hez⟩

private theorem mem_support_append_iff_walk {x y z a : α} (p : G.Walk x y) (q : G.Walk y z) :
    a ∈ (p.append q).support ↔ a ∈ p.support ∨ a ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  refine ⟨Or.imp_right List.mem_of_mem_tail, ?_⟩
  rintro (ha | ha)
  · exact Or.inl ha
  · rcases (q.mem_support_iff).mp ha with rfl | ha
    · exact Or.inl p.end_mem_support
    · exact Or.inr ha

private theorem walk_rotate_isCycle {w : α} {p : G.Walk w w} (hp : p.IsCycle)
    {a : G.Walk w u} {b : G.Walk u w} (hpa : p = a.append b) :
    (b.append a).IsCycle ∧ {e | e ∈ (b.append a).edges} = {e | e ∈ p.edges} := by
  subst hpa
  refine ⟨(Walk.isCycle_def _).mpr ⟨fun hnil ↦ ?_, ?_, ?_⟩, ?_⟩
  · have hlen := congrArg Walk.length hnil
    rw [Walk.length_append, Walk.length_nil] at hlen
    have hlenp : (a.append b).length = 0 := by rw [Walk.length_append]; omega
    exact hp.not_nil (Walk.length_eq_zero_iff.mp hlenp)
  · exact (by simpa only [Walk.edges_append] using List.perm_append_comm :
      (b.append a).edges.Perm (a.append b).edges).nodup_iff.mpr ((Walk.isTrail_def _).mp hp.isTrail)
  · have hdrop1 : (b.append a).support.dropLast = b.support.dropLast ++ a.support.dropLast := by
      rw [Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil a.support_ne_nil]
    have hdrop2 : (a.append b).support.dropLast = a.support.dropLast ++ b.support.dropLast := by
      rw [Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil b.support_ne_nil]
    have hperm : (b.append a).support.tail.Perm (a.append b).support.tail :=
      ((b.append a).tail_support_perm_dropLast_support.trans
        (by rw [hdrop1, hdrop2]; exact List.perm_append_comm)).trans
        (a.append b).tail_support_perm_dropLast_support.symm
    exact hperm.nodup_iff.mpr hp.support_tail_nodup
  · ext e; simp [Walk.edges_append, or_comm]

/-- A circle `C` is represented by a cycle based at any vertex `x ∈ G.circleVertexSet C`. -/
theorem IsCircle.exists_isCycle_of_mem_circleVertexSet (hC : G.IsCircle C)
    (hx : x ∈ G.circleVertexSet C) :
    ∃ p : G.Walk x x, p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  obtain ⟨w, _, c, hc, rfl⟩ := isCircle_iff_exists_isCycle.mp hC
  have hxs : x ∈ c.support := by simpa [circleVertexSet_eq_support_of_isCycle hc rfl] using hx
  obtain ⟨a, b, hcab⟩ := Walk.mem_support_iff_exists_append.mp hxs
  obtain ⟨hrot, hrotedges⟩ := walk_rotate_isCycle hc hcab
  exact ⟨b.append a, hrot, hrotedges⟩

/-- Splitting a circle `C` at an edge `e ∈ C` linking `u` and `v` yields a `u`–`v` path avoiding
`e` whose edge set is `C \ {e}` and whose support is `G.circleVertexSet C`. -/
theorem IsCircle.exists_isPath_split_of_mem (hC : G.IsCircle C) (he : e ∈ C)
    (huv : G.IsLink e u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ e ∉ p.edges ∧
      {f | f ∈ p.edges} = C \ {e} ∧ {x | x ∈ p.support} = G.circleVertexSet C := by
  obtain ⟨w, _, c, hc, rfl⟩ := isCircle_iff_exists_isCycle.mp hC
  obtain ⟨a, b, h, q, r, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he
  let s : G.Walk b a := r.append q
  have hnodup_edges : (q.edges ++ e :: r.edges).Nodup := by
    simpa only [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] using hc.isTrail
  have he_not_q : e ∉ q.edges :=
    fun hfq ↦ List.disjoint_of_nodup_append hnodup_edges hfq List.mem_cons_self
  have he_not_r : e ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
  have he_not_s : e ∉ s.edges := by simp [s, Walk.edges_append, he_not_r, he_not_q]
  have hs_edges : {f | f ∈ s.edges} = {f | f ∈ (q.append (.cons e h r)).edges} \ {e} := by
    ext d
    simp only [s, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
      mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hdrq ↦ hdrq.elim (fun hdr ↦ ⟨Or.inr (Or.inr hdr), fun hde ↦ he_not_r (hde ▸ hdr)⟩)
      (fun hdq ↦ ⟨Or.inl hdq, fun hde ↦ he_not_q (hde ▸ hdq)⟩),
      fun ⟨hd, hde⟩ ↦ hd.elim Or.inr (fun h1 ↦ h1.elim (fun h2 ↦ (hde h2).elim) Or.inl)⟩
  have hc_drop : (q.support ++ r.support.dropLast).Nodup := by
    have h1 := (((q.append (.cons e h r)).tail_support_perm_dropLast_support).nodup_iff).mp
      hc.support_tail_nodup
    rwa [Walk.support_append, Walk.support_cons, List.tail_cons,
      List.dropLast_append_of_ne_nil r.support_ne_nil] at h1
  have hs_path : s.IsPath := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
    exact (List.perm_append_comm.nodup_iff).mp hc_drop
  have hs_sup :
      {x | x ∈ s.support} = G.circleVertexSet {f | f ∈ (q.append (.cons e h r)).edges} := by
    rw [circleVertexSet_eq_support_of_isCycle hc rfl]
    ext z
    simp only [s, mem_ofPred_eq, mem_support_append_iff_walk, Walk.support_cons, List.mem_cons]
    constructor
    · rintro (hz | hz)
      · exact Or.inr (Or.inr hz)
      · exact Or.inl hz
    · rintro (hz | hza | hz)
      · exact Or.inr hz
      · exact Or.inr (hza ▸ q.end_mem_support)
      · exact Or.inl hz
  rcases h.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s.reverse, (Walk.isPath_reverse s).mpr hs_path,
      by simpa [Walk.edges_reverse] using he_not_s,
      by simpa [Walk.edges_reverse] using hs_edges,
      by simpa [Walk.support_reverse] using hs_sup⟩
  · exact ⟨s, hs_path, he_not_s, hs_edges, hs_sup⟩

/-- Splitting a circle `C` at two distinct vertices `u ≠ v` in `G.circleVertexSet C` produces two
internally vertex-disjoint, edge-disjoint `u`–`v` paths whose union is `C`. -/
theorem IsCircle.exists_two_isPath_split (hC : G.IsCircle C) (hu : u ∈ G.circleVertexSet C)
    (hv : v ∈ G.circleVertexSet C) (huv : u ≠ v) :
    ∃ q₁ q₂ : G.Walk u v, q₁.IsPath ∧ q₂.IsPath ∧
      Disjoint {f | f ∈ q₁.edges} {f | f ∈ q₂.edges} ∧
      {f | f ∈ q₁.edges} ∪ {f | f ∈ q₂.edges} = C ∧
      (∀ w ∈ q₁.support, ∀ z ∈ q₂.support, w = z → w = u ∨ w = v) ∧
      {x | x ∈ q₁.support} ∪ {x | x ∈ q₂.support} = G.circleVertexSet C := by
  obtain ⟨c, hc, hcE⟩ := hC.exists_isCycle_of_mem_circleVertexSet hu
  have hvc : v ∈ c.support := by simpa [circleVertexSet_eq_support_of_isCycle hc hcE] using hv
  obtain ⟨q₁, r, hcr⟩ := Walk.mem_support_iff_exists_append.mp hvc
  cases q₁ with
  | nil => exact (huv rfl).elim
  | @cons _ x₁ _ e₁ h₁ q₁' =>
    cases r with
    | nil => exact (huv rfl).elim
    | @cons _ y₁ _ e₂ h₂ r' =>
      let q₁ : G.Walk u v := Walk.cons e₁ h₁ q₁'
      let r : G.Walk v u := Walk.cons e₂ h₂ r'
      have hctail : c.support.tail = q₁'.support ++ r'.support := by
        rw [hcr, Walk.cons_append, Walk.support_cons, List.tail_cons, Walk.support_append,
          Walk.support_cons, List.tail_cons]
      have hctail_nodup : (q₁'.support ++ r'.support).Nodup := hctail ▸ hc.support_tail_nodup
      have hdisj_tail : q₁'.support.Disjoint r'.support :=
        List.disjoint_of_nodup_append hctail_nodup
      have hq₁_path : q₁.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun huq ↦ hdisj_tail huq r'.end_mem_support, (List.nodup_append.mp hctail_nodup).1⟩
      have hcdrop_nodup : (q₁.support.dropLast ++ r.support.dropLast).Nodup := by
        have h1 := (c.tail_support_perm_dropLast_support.nodup_iff).mp hc.support_tail_nodup
        rwa [hcr, Walk.support_append_eq_support_dropLast_append,
          List.dropLast_append_of_ne_nil r.support_ne_nil] at h1
      have hu_mem_q₁drop : u ∈ q₁.support.dropLast := by
        simp [q₁, List.dropLast_cons_of_ne_nil q₁'.support_ne_nil]
      have hu_not_rdrop : u ∉ r.support.dropLast :=
        fun hur ↦ List.disjoint_of_nodup_append hcdrop_nodup hu_mem_q₁drop hur
      have hr_path : r.IsPath := by
        rw [Walk.isPath_def]
        have heq : r.support.dropLast ++ [u] = r.support := by
          simpa only [Walk.getLast_support] using List.dropLast_append_getLast r.support_ne_nil
        rw [← heq]
        exact List.Nodup.append (List.nodup_append.mp hcdrop_nodup).2.1 (List.nodup_singleton u)
          (by simp [hu_not_rdrop])
      let q₂ : G.Walk u v := r.reverse
      have hedge_nodup : (q₁.edges ++ r.edges).Nodup := by
        have heq : c.edges = q₁.edges ++ r.edges := by rw [hcr, Walk.edges_append]
        exact heq ▸ (Walk.isTrail_def c).mp hc.isTrail
      have hdisj_edges : Disjoint {f | f ∈ q₁.edges} {f | f ∈ q₂.edges} := by
        rw [disjoint_left]
        intro f hfq₁ hfq₂
        exact List.disjoint_of_nodup_append hedge_nodup hfq₁ (by simpa [q₂] using hfq₂)
      have hunion_edges : {f | f ∈ q₁.edges} ∪ {f | f ∈ q₂.edges} = C := by
        ext f
        simp only [mem_union, mem_ofPred_eq, q₂, Walk.edges_reverse, List.mem_reverse]
        rw [← hcE, hcr]
        simp [q₁, r, Walk.edges_append, or_assoc]
      have hinter_sup : ∀ w ∈ q₁.support, ∀ z ∈ q₂.support, w = z → w = u ∨ w = v := by
        rintro w hw z hz rfl
        simp only [q₁, Walk.support_cons, List.mem_cons] at hw
        simp only [q₂, Walk.support_reverse, List.mem_reverse, r, Walk.support_cons,
          List.mem_cons] at hz
        rcases hw with rfl | hw; · exact Or.inl rfl
        rcases hz with rfl | hz; · exact Or.inr rfl
        exact (hdisj_tail hw hz).elim
      have hunion_sup : {x | x ∈ q₁.support} ∪ {x | x ∈ q₂.support} = G.circleVertexSet C := by
        rw [circleVertexSet_eq_support_of_isCycle hc hcE]
        ext z
        simp only [mem_union, mem_ofPred_eq, q₂, Walk.support_reverse, List.mem_reverse]
        dsimp [q₁, r]
        rw [hcr, mem_support_append_iff_walk]
      exact ⟨q₁, q₂, hq₁_path, (Walk.isPath_reverse r).mpr hr_path,
        hdisj_edges, hunion_edges, hinter_sup, hunion_sup⟩

/-- Any path `p : G.Walk u v` of length at least `2` whose internal vertices lie outside
`G.circleVertexSet C` has edge set disjoint from `C`. -/
theorem Walk.IsPath.disjoint_edges_of_two_le_length {p : G.Walk u v} (hp : p.IsPath)
    (hlen : 2 ≤ p.length)
    (hinter : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ G.circleVertexSet C) :
    Disjoint {f | f ∈ p.edges} C := by
  rw [disjoint_left]
  intro f hf hfC
  obtain ⟨a, b, hab, r₁, r₂, hpeq⟩ := Walk.mem_edges_iff_exists_append.mp hf
  have hab_ne : a ≠ b := fun heq ↦ hp.not_isLoopAt_of_mem_edges hf a (heq ▸ hab)
  have ha_mem : a ∈ p.support := by
    rw [hpeq, mem_support_append_iff_walk]; exact Or.inl r₁.end_mem_support
  have hb_mem : b ∈ p.support := by
    rw [hpeq, mem_support_append_iff_walk, Walk.support_cons]
    exact Or.inr (List.mem_cons_of_mem a r₂.start_mem_support)
  by_cases ha_end : a = u ∨ a = v
  · by_cases hb_end : b = u ∨ b = v
    · have hlink : G.IsLink f u v := by
        rcases ha_end with rfl | rfl <;> rcases hb_end with rfl | rfl
        · exact (hab_ne rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hab_ne rfl).elim
      have hpeq_walk := hp.eq_toWalk_of_isLink_mem_edges hlink hf
      have hlen1 : p.length = 1 := by rw [hpeq_walk, hlink.length_toWalk]
      omega
    · rw [not_or] at hb_end
      exact hinter b hb_mem hb_end.1 hb_end.2 ⟨f, hfC, hab.inc_right⟩
  · rw [not_or] at ha_end
    exact hinter a ha_mem ha_end.1 ha_end.2 ⟨f, hfC, hab.inc_left⟩

/-- **Theta-circle lemma (path form)**: adding an internally vertex-disjoint chord path `p`
between two distinct vertices `u ≠ v` of a circle `C` splits `C` into two internally disjoint paths
`q₁, q₂` forming two circles with `p`. -/
theorem IsCircle.exists_theta_circles_of_chord (hC : G.IsCircle C)
    (hu : u ∈ G.circleVertexSet C) (hv : v ∈ G.circleVertexSet C) (huv : u ≠ v)
    {p : G.Walk u v} (hp : p.IsPath)
    (hinter : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ G.circleVertexSet C)
    (hdisj : Disjoint {f | f ∈ p.edges} C) :
    ∃ q₁ q₂ : G.Walk u v, q₁.IsPath ∧ q₂.IsPath ∧
      Disjoint {f | f ∈ q₁.edges} {f | f ∈ q₂.edges} ∧
      {f | f ∈ q₁.edges} ∪ {f | f ∈ q₂.edges} = C ∧
      (∀ w ∈ q₁.support, ∀ z ∈ q₂.support, w = z → w = u ∨ w = v) ∧
      G.IsCircle ({f | f ∈ q₁.edges} ∪ {f | f ∈ p.edges}) ∧
      G.IsCircle ({f | f ∈ q₂.edges} ∪ {f | f ∈ p.edges}) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hdisjq, hunionq, hinterq, hsupq⟩ :=
    hC.exists_two_isPath_split hu hv huv
  have makeCircle : ∀ {q : G.Walk u v}, q.IsPath → {f | f ∈ q.support} ⊆ G.circleVertexSet C →
      {f | f ∈ q.edges} ⊆ C → G.IsCircle ({f | f ∈ q.edges} ∪ {f | f ∈ p.edges}) := by
    intro q hq hqsup hqedges
    have hv_tail : q.support.tail.Disjoint p.reverse.support.tail := by
      rw [List.disjoint_iff_ne]
      rintro a ha b hb rfl
      have hau : a ≠ u := fun h ↦ by
        have hnodup := hq.support_nodup
        rw [← q.cons_tail_support, List.nodup_cons] at hnodup
        exact hnodup.1 (h ▸ ha)
      have hav : a ≠ v := fun h ↦ by
        have hnodup := ((Walk.isPath_reverse p).mpr hp).support_nodup
        rw [← p.reverse.cons_tail_support, List.nodup_cons] at hnodup
        exact hnodup.1 (h ▸ hb)
      have hap : a ∈ p.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse]
        exact List.mem_of_mem_tail hb
      exact hinter a hap hau hav (hqsup (List.mem_of_mem_tail ha))
    have he_disj : q.edges.Disjoint p.reverse.edges := by
      rw [List.disjoint_iff_ne]
      rintro e₁ he₁ e₂ he₂ rfl
      exact disjoint_left.mp hdisj (by simpa [Walk.edges_reverse] using he₂) (hqedges he₁)
    have hpos : 0 < q.length ∨ 0 < p.reverse.length :=
      Or.inl (Nat.pos_of_ne_zero fun hz ↦ huv (Walk.eq_of_length_eq_zero hz))
    have hcyc : (q.append p.reverse).IsCycle :=
      hq.isCycle_append ((Walk.isPath_reverse p).mpr hp) hv_tail he_disj hpos
    refine isCircle_iff_exists_isCycle.mpr ⟨u, circleVertexSet_subset_vertexSet G C hu,
      q.append p.reverse, hcyc, ?_⟩
    ext f; simp [Walk.edges_append, Walk.edges_reverse]
  exact ⟨q₁, q₂, hq₁, hq₂, hdisjq, hunionq, hinterq,
    makeCircle hq₁ (hsupq ▸ subset_union_left) (hunionq ▸ subset_union_left),
    makeCircle hq₂ (hsupq ▸ subset_union_right) (hunionq ▸ subset_union_right)⟩

/-- **Theta-circle lemma (circle form)**: adding an internally vertex-disjoint chord path `p`
between two distinct vertices `u ≠ v` of a circle `C` yields two distinct circles `C₁ ≠ C₂`
both containing `{f | f ∈ p.edges}`, both meeting `C`, and whose union is `C ∪ {f | f ∈ p.edges}`.
-/
theorem IsCircle.exists_two_isCircle_of_isPath_chord (hC : G.IsCircle C)
    (hu : u ∈ G.circleVertexSet C) (hv : v ∈ G.circleVertexSet C) (huv : u ≠ v)
    {p : G.Walk u v} (hp : p.IsPath)
    (hinter : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ G.circleVertexSet C)
    (hdisj : Disjoint {f | f ∈ p.edges} C) :
    ∃ C₁ C₂ : Set β, C₁ ≠ C₂ ∧ G.IsCircle C₁ ∧ G.IsCircle C₂ ∧
      C₁ ⊆ C ∪ {f | f ∈ p.edges} ∧ C₂ ⊆ C ∪ {f | f ∈ p.edges} ∧
      {f | f ∈ p.edges} ⊆ C₁ ∧ {f | f ∈ p.edges} ⊆ C₂ ∧
      (C ∩ C₁).Nonempty ∧ (C ∩ C₂).Nonempty ∧ C₁ ∪ C₂ = C ∪ {f | f ∈ p.edges} := by
  obtain ⟨q₁, q₂, _, _, hdisjq, hunionq, _, hC₁, hC₂⟩ :=
    hC.exists_theta_circles_of_chord hu hv huv hp hinter hdisj
  obtain ⟨e₁, he₁⟩ := List.exists_mem_of_ne_nil q₁.edges
    (by simp only [ne_eq, Walk.edges_eq_nil]; exact fun h ↦ huv h.eq)
  obtain ⟨e₂, he₂⟩ := List.exists_mem_of_ne_nil q₂.edges
    (by simp only [ne_eq, Walk.edges_eq_nil]; exact fun h ↦ huv h.eq)
  have he₁C : e₁ ∈ C := hunionq ▸ Or.inl he₁
  have he₂C : e₂ ∈ C := hunionq ▸ Or.inr he₂
  have hne : {f | f ∈ q₁.edges} ∪ {f | f ∈ p.edges} ≠ {f | f ∈ q₂.edges} ∪ {f | f ∈ p.edges} := by
    intro heq
    rcases (heq ▸ Or.inl he₁ : e₁ ∈ {f | f ∈ q₂.edges} ∪ {f | f ∈ p.edges}) with hq₂ | hp'
    · exact disjoint_left.mp hdisjq he₁ hq₂
    · exact disjoint_left.mp hdisj hp' he₁C
  refine ⟨_, _, hne, hC₁, hC₂, union_subset_union_left _ (hunionq ▸ subset_union_left),
    union_subset_union_left _ (hunionq ▸ subset_union_right), subset_union_right,
    subset_union_right, ⟨e₁, he₁C, Or.inl he₁⟩, ⟨e₂, he₂C, Or.inl he₂⟩, ?_⟩
  rw [← hunionq]
  ext f; simp only [mem_union, mem_ofPred_eq]; tauto

end Circles

/-! ### Bridge-Forest Spanning Subgraph -/

section BridgeSubgraph

variable {α : Type u} {β : Type v} {G : Graph α β} {e : β} {x y : α}

/-- The spanning subgraph of `G` obtained by restricting to the bridge set `G.bridgeSet`. -/
def bridgeSubgraph (G : Graph α β) : Graph α β := G.restrict G.bridgeSet

/-- The vertex set of `G.bridgeSubgraph` is `V(G)`. -/
@[simp]
theorem vertexSet_bridgeSubgraph (G : Graph α β) : V(G.bridgeSubgraph) = V(G) := rfl

/-- The edge set of `G.bridgeSubgraph` is `G.bridgeSet`. -/
@[simp]
theorem edgeSet_bridgeSubgraph (G : Graph α β) : E(G.bridgeSubgraph) = G.bridgeSet := by
  rw [bridgeSubgraph, edgeSet_restrict, inter_eq_right.mpr G.bridgeSet_subset_edgeSet]

/-- Link characterization of `G.bridgeSubgraph`. -/
@[simp]
theorem bridgeSubgraph_isLink (G : Graph α β) (e : β) (x y : α) :
    G.bridgeSubgraph.IsLink e x y ↔ G.IsBridge e ∧ G.IsLink e x y := by
  simp [bridgeSubgraph]

/-- `G.bridgeSubgraph` is a subgraph of `G`. -/
theorem bridgeSubgraph_le (G : Graph α β) : G.bridgeSubgraph ≤ G := by
  rw [bridgeSubgraph]; exact restrict_le

/-- `G.bridgeSubgraph` is a forest. -/
theorem isForest_bridgeSubgraph (G : Graph α β) : G.bridgeSubgraph.IsForest := by
  rw [isForest_def]
  intro u p hp
  have hedges : p.edges ≠ [] := by
    simpa only [ne_eq, Walk.edges_eq_nil, ← Walk.eq_nil_iff_nil] using hp.ne_nil
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hedges
  have heB : G.IsBridge e := by
    have heE := p.edges_subset_edgeSet he
    rwa [edgeSet_bridgeSubgraph, mem_bridgeSet] at heE
  exact heB.notMem_edges_of_isCycle (hp.mapLe G.bridgeSubgraph_le) (by simpa using he)

/-- Every connected component subgraph of a forest is a tree. -/
theorem ConnectedComponent.isTree_of_isForest {F : Graph α β} (hF : F.IsForest)
    (T : F.ConnectedComponent) : T.val.IsTree :=
  (isTree_def _).mpr ⟨T.property.connected, hF.anti T.property.le⟩

private theorem eq_of_isPath_of_forall_isBridge {x y : α} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hpbr : ∀ e ∈ p.edges, G.IsBridge e) : p = q := by
  have hedges_sub : p.edges ⊆ q.edges := by
    intro e he
    obtain ⟨a, b, h, r, s, hpr⟩ := Walk.mem_edges_iff_exists_append.mp he
    have htrail : (r.edges ++ e :: s.edges).Nodup := by
      have hp' := hp.isTrail
      rwa [Walk.isTrail_def, hpr, Walk.edges_append, Walk.edges_cons] at hp'
    have her : e ∉ r.edges :=
      fun hmem ↦ List.disjoint_of_nodup_append htrail hmem List.mem_cons_self
    have hes : e ∉ s.edges := (List.nodup_cons.mp (List.nodup_append.mp htrail).2.1).1
    have hmem := (h.isBridge_iff_forall_walk_mem_edges.mp (hpbr e he))
      (r.reverse.append (q.append s.reverse))
    simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact (her hmem).elim
    · exact hmem
    · exact (hes hmem).elim
  clear hpbr
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons e h q => exact (((Walk.isPath_cons e h q).mp hq).2 q.end_mem_support).elim
  | @cons x z y e h p ih =>
    cases q with
    | nil => exact (((Walk.isPath_cons e h p).mp hp).2 p.end_mem_support).elim
    | @cons _ w _ f hf q =>
      have heq : e ∈ (Walk.cons f hf q).edges := hedges_sub (by simp)
      simp only [Walk.edges_cons, List.mem_cons] at heq
      have hef : e = f := heq.resolve_right fun hmem ↦
        ((Walk.isPath_cons f hf q).mp hq).2 (q.mem_support_of_isLink_of_mem_edges h hmem)
      subst f
      obtain rfl := h.right_unique hf
      have hsub' : p.edges ⊆ q.edges := fun g hg ↦ by
        have hg_mem : g ∈ (Walk.cons e hf q).edges := hedges_sub (by simp [hg])
        simp only [Walk.edges_cons, List.mem_cons] at hg_mem
        exact hg_mem.resolve_left fun hge ↦ ((Walk.isTrail_cons e h p).mp hp.isTrail).2 (hge ▸ hg)
      exact congrArg (Walk.cons e h)
        (ih ((Walk.isPath_cons e h p).mp hp).1 ((Walk.isPath_cons e hf q).mp hq).1 hsub')

/-- For reachable vertices `x` and `y` in `G`, they remain reachable in `G.bridgeSubgraph` if and
only if there is a unique path in `G` from `x` to `y`. -/
theorem bridgeSubgraph_reachable_iff_unique_isPath (hxy : G.Reachable x y) :
    G.bridgeSubgraph.Reachable x y ↔ ∃! p : G.Walk x y, p.IsPath := by
  classical
  constructor
  · intro hr
    obtain ⟨p₀, hp₀⟩ := hr.exists_isPath
    let p : G.Walk x y := p₀.mapLe G.bridgeSubgraph_le
    refine ⟨p, hp₀.mapLe G.bridgeSubgraph_le, fun q hq ↦ ?_⟩
    refine (eq_of_isPath_of_forall_isBridge (hp₀.mapLe G.bridgeSubgraph_le) hq fun e he ↦ ?_).symm
    have heB : e ∈ E(G.bridgeSubgraph) := p₀.edges_subset_edgeSet (by simpa [p] using he)
    rwa [edgeSet_bridgeSubgraph, mem_bridgeSet] at heB
  · rintro ⟨p, hp, huniq⟩
    refine (p.transfer G.bridgeSubgraph_le fun e he ↦ ?_).reachable (by simpa using hxy.left_mem)
    rw [edgeSet_bridgeSubgraph, mem_bridgeSet]
    by_contra hnb
    obtain ⟨a, b, h, q, r, hpqr⟩ := Walk.mem_edges_iff_exists_append.mp he
    have htrail : (q.edges ++ e :: r.edges).Nodup := by
      have hp' := hp.isTrail
      rwa [Walk.isTrail_def, hpqr, Walk.edges_append, Walk.edges_cons] at hp'
    have heq : e ∉ q.edges := fun hm ↦ List.disjoint_of_nodup_append htrail hm List.mem_cons_self
    have her : e ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp htrail).2.1).1
    have hrab : (G.deleteEdges {e}).Reachable a b := by
      simpa [h.isBridge_iff_not_reachable_deleteEdges] using hnb
    obtain ⟨s₀, _⟩ := hrab.exists_isPath
    let s : G.Walk a b := s₀.mapLe deleteEdges_le
    have hes : e ∉ s.edges := fun hmem ↦
      (s₀.edges_subset_edgeSet (by simpa [s] using hmem)).2 rfl
    let w : G.Walk x y := (q.append (s.append r)).bypass
    have hew : e ∉ w.edges := fun hmem ↦ by
      have hmem' := (q.append (s.append r)).edges_bypass_subset_edges hmem
      simp only [Walk.edges_append, List.mem_append] at hmem'
      rcases hmem' with hm | hm | hm <;> [exact heq hm; exact hes hm; exact her hm]
    exact hew (huniq w (Walk.bypass_isPath _) ▸ he)

/-- Any path in `G` between two vertices of a connected component `T` of `G.bridgeSubgraph` has all
its edges in `E(T.1)`. -/
theorem Walk.edges_subset_bridgeSubgraph_of_isPath {T : G.bridgeSubgraph.ConnectedComponent}
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ V(T.val)) (hy : y ∈ V(T.val)) :
    ∀ e ∈ p.edges, e ∈ E(T.val) := by
  have hrT : T.val.Reachable x y := T.property.connected.reachable hx hy
  obtain ⟨q₀, hq₀⟩ := hrT.exists_isPath
  let q : G.Walk x y := (q₀.mapLe T.property.le).mapLe G.bridgeSubgraph_le
  have hrB : G.bridgeSubgraph.Reachable x y := hrT.mono T.property.le
  obtain ⟨_, _, huniq⟩ :=
    (bridgeSubgraph_reachable_iff_unique_isPath (hrB.mono G.bridgeSubgraph_le)).mp hrB
  have hpq : p = q :=
    (huniq p hp).trans (huniq q ((hq₀.mapLe T.property.le).mapLe G.bridgeSubgraph_le)).symm
  intro e he
  rw [hpq] at he
  exact q₀.edges_subset_edgeSet (by simpa [q] using he)

/-- Any path in `G` between two vertices of a connected component `T` of `G.bridgeSubgraph` has all
its visited vertices in `V(T.1)`. -/
theorem Walk.support_subset_bridgeSubgraph_of_isPath {T : G.bridgeSubgraph.ConnectedComponent}
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ V(T.val)) (hy : y ∈ V(T.val)) :
    ∀ z ∈ p.support, z ∈ V(T.val) := by
  let q : T.val.Walk x y :=
    p.transfer (T.property.le.trans G.bridgeSubgraph_le)
        (p.edges_subset_bridgeSubgraph_of_isPath hp hx hy)
  exact fun z hz ↦ q.support_subset_vertexSet hx z (by simpa [q] using hz)

/-- If a bridge-forest component `T` meets a connected component `Ψ` of `G`, then `T.1 ≤ Ψ.1`. -/
theorem bridgeSubgraph_connectedComponent_le_of_mem
    {T : G.bridgeSubgraph.ConnectedComponent} {Ψ : G.ConnectedComponent}
    (hxT : x ∈ V(T.val)) (hxΨ : x ∈ V(Ψ.val)) : T.val ≤ Ψ.val := by
  let M : G.ConnectedComponent := ConnectedComponent.mapOfLE G.bridgeSubgraph_le T
  have hMΨ : M = Ψ := ConnectedComponent.eq_of_mem_of_mem
    (ConnectedComponent.mem_vertexSet_mapOfLE G.bridgeSubgraph_le T hxT) hxΨ
  exact Ψ.property.isInducedSubgraph.le_of_le_subset (T.property.le.trans G.bridgeSubgraph_le)
    ((ConnectedComponent.mapOfLE_eq_iff G.bridgeSubgraph_le).mp hMΨ)

end BridgeSubgraph

/-! ### Subgraph Blocks, Isthmi, Circle Subgraphs, and Cactus Graphs -/

section BlockSubgraphsAndCactus

variable {α : Type u} {β : Type v} {G H B B₁ B₂ : Graph α β} {C C₁ C₂ : Set β} {v : α}

/-- A subgraph block of `G` is a maximal connected subgraph `B ≤ G` having no cut vertex. -/
def IsBlockSubgraph (G B : Graph α β) : Prop :=
  Maximal (fun H : Graph α β ↦ H ≤ G ∧ H.Connected ∧ ∀ v, ¬ H.IsCutVertex v) B

/-- Definitional unfolding of `Graph.IsBlockSubgraph`. -/
theorem isBlockSubgraph_def (G B : Graph α β) :
    G.IsBlockSubgraph B ↔
      Maximal (fun H : Graph α β ↦ H ≤ G ∧ H.Connected ∧ ∀ v, ¬ H.IsCutVertex v) B := Iff.rfl

/-- Every subgraph block of `G` is a subgraph of `G`. -/
theorem IsBlockSubgraph.le (hB : G.IsBlockSubgraph B) : B ≤ G := hB.prop.1

/-- Every subgraph block of `G` is connected. -/
theorem IsBlockSubgraph.connected (hB : G.IsBlockSubgraph B) : B.Connected := hB.prop.2.1

/-- No vertex is a cut vertex of a subgraph block. -/
theorem IsBlockSubgraph.not_isCutVertex (hB : G.IsBlockSubgraph B) (v : α) :
    ¬ B.IsCutVertex v := hB.prop.2.2 v

private theorem connected_and_not_isCutVertex_of_le_of_vertexSet_eq (hBH : B ≤ H)
    (hV : V(B) = V(H)) (hconn : B.Connected) (hcut : ∀ v, ¬ B.IsCutVertex v) :
    H.Connected ∧ ∀ v, ¬ H.IsCutVertex v := by
  refine ⟨connected_iff_forall_reachable.mpr ⟨hV ▸ hconn.nonempty, fun x y hx hy ↦
    (hconn.reachable (hV ▸ hx) (hV ▸ hy)).mono hBH⟩, fun v hv ↦ ?_⟩
  rw [isCutVertex_def] at hv
  obtain ⟨u, w, huv, hwv, huw, hdel⟩ := hv
  have hB_del : (B.deleteVerts {v}).Reachable u w := by
    by_contra hndel
    exact hcut v (isCutVertex_def.mpr
      ⟨u, w, huv, hwv, hconn.reachable (hV ▸ huw.left_mem) (hV ▸ huw.right_mem), hndel⟩)
  exact hdel (hB_del.mono (deleteVerts_mono_left hBH {v}))

/-- Every subgraph block of `G` is an induced subgraph of `G`. -/
theorem IsBlockSubgraph.isInducedSubgraph (hB : G.IsBlockSubgraph B) : B ≤i G := by
  let H : Graph α β := G.induce V(B)
  have hBH : B ≤ H := ⟨le_rfl, fun _ _ _ h ↦ ⟨h.mono hB.le, h.left_mem, h.right_mem⟩⟩
  have hHG : H ≤ G := G.induce_le hB.le.vertexSet_mono
  obtain ⟨hHconn, hHcut⟩ :=
    connected_and_not_isCutVertex_of_le_of_vertexSet_eq hBH rfl hB.connected hB.not_isCutVertex
  have hB_eq := hB.eq_of_le ⟨hHG, hHconn, hHcut⟩ hBH
  exact ⟨hB.le, fun _ _ _ he hx hy ↦ by
    have hlink : H.IsLink _ _ _ := ⟨he, hx, hy⟩
    rwa [← hB_eq] at hlink⟩

private noncomputable def induceToSimpleGraphIso (G : Graph α β) (B₀ : Set V(G)) :
    G.toSimpleGraph.induce B₀ ≃g (G.induce (Subtype.val '' B₀)).toSimpleGraph where
  toFun v := ⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩
  invFun w :=
    let v : V(G) := ⟨w.val, w.property.choose_spec.2 ▸ w.property.choose.property⟩
    ⟨v, by
      rw [show v = w.property.choose from Subtype.ext w.property.choose_spec.2.symm]
      exact w.property.choose_spec.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {u v} := by
    simp only [toSimpleGraph_adj, ne_eq, SimpleGraph.induce_adj, Graph.Adj, induce_isLink]
    exact ⟨fun ⟨huv, e, he⟩ ↦
        ⟨fun h ↦ huv (Subtype.ext (congrArg (Subtype.val : V(G) → α) h)), e, he.1⟩,
      fun ⟨huv, e, he⟩ ↦
        ⟨fun h ↦ huv (Subtype.ext (congrArg
          (Subtype.val : V(G.induce (Subtype.val '' B₀)) → α) h)),
        e, he, ⟨u.val, u.property, rfl⟩, ⟨v.val, v.property, rfl⟩⟩⟩

private theorem induce_connected_and_not_cut_iff (G : Graph α β) (B₀ : Set V(G)) :
    ((G.induce (Subtype.val '' B₀)).Connected ∧
      ∀ v, ¬ (G.induce (Subtype.val '' B₀)).IsCutVertex v) ↔
    ((G.toSimpleGraph.induce B₀).Connected ∧
      ∀ v, ¬ (G.toSimpleGraph.induce B₀).IsCutVertex v) := by
  let φ := induceToSimpleGraphIso G B₀
  constructor
  · rintro ⟨hconn, hcut⟩
    refine ⟨φ.connected_iff.mpr (connected_iff_toSimpleGraph_connected.mp hconn), fun v hv ↦ ?_⟩
    rw [← φ.isCutVertex_iff] at hv
    exact hcut (φ v).val ((isCutVertex_iff_toSimpleGraph_isCutVertex (φ v).property).mpr hv)
  · rintro ⟨hconn, hcut⟩
    refine ⟨connected_iff_toSimpleGraph_connected.mpr (φ.connected_iff.mp hconn), fun v hv ↦ ?_⟩
    have hvV := hv.mem_vertexSet
    obtain ⟨w, hw⟩ := φ.surjective ⟨v, hvV⟩
    have hv_eq : (φ w).val = v := congrArg Subtype.val hw
    have hv' := (isCutVertex_iff_toSimpleGraph_isCutVertex (φ w).property).mp (hv_eq ▸ hv)
    rw [φ.isCutVertex_iff] at hv'
    exact hcut w hv'

/-- Subgraph blocks of `G` correspond bijectively to vertex blocks `G.IsBlock B₀` via taking
induced subgraphs `G.induce (Subtype.val '' B₀)`. -/
theorem isBlockSubgraph_iff_exists_isBlock :
    G.IsBlockSubgraph B ↔ ∃ B₀ : Set V(G), G.IsBlock B₀ ∧ B = G.induce (Subtype.val '' B₀) := by
  constructor
  · intro hB
    have hBV : V(B) ⊆ V(G) := hB.le.vertexSet_mono
    let B₀ : Set V(G) := {v : V(G) | (v : α) ∈ V(B)}
    have himg : Subtype.val '' B₀ = V(B) := by
      ext x
      simp only [B₀, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hBV hx, hx⟩⟩
    have hB_eq : B = G.induce (Subtype.val '' B₀) := by
      refine Graph.ext himg.symm fun e x y ↦ ?_
      rw [induce_isLink, himg]
      exact ⟨fun h ↦ ⟨h.mono hB.le, h.left_mem, h.right_mem⟩,
        fun ⟨h, hx, hy⟩ ↦ hB.isInducedSubgraph.isLink_of_mem_mem h hx hy⟩
    refine ⟨B₀, ?_, hB_eq⟩
    change G.toSimpleGraph.IsBlock B₀
    rw [SimpleGraph.isBlock_iff]
    have hcond :=
      (induce_connected_and_not_cut_iff G B₀).mp (hB_eq ▸ ⟨hB.connected, hB.not_isCutVertex⟩)
    refine ⟨hcond.1, hcond.2, fun C₀ hC₀conn hC₀cut hBC₀ ↦ ?_⟩
    have hCcond := (induce_connected_and_not_cut_iff G C₀).mpr ⟨hC₀conn, hC₀cut⟩
    let K : Graph α β := G.induce (Subtype.val '' C₀)
    have hBK : B ≤ K := hB_eq ▸ ⟨image_mono hBC₀,
      fun _ _ _ ⟨h, hx, hy⟩ ↦ ⟨h, image_mono hBC₀ hx, image_mono hBC₀ hy⟩⟩
    have hVeq : V(B) = V(K) := congrArg Graph.vertexSet
      (hB.eq_of_le ⟨G.induce_le
          (by rintro _ ⟨v, _, rfl⟩; exact v.property), hCcond.1, hCcond.2⟩ hBK)
    ext v
    change (v : α) ∈ V(B) ↔ v ∈ C₀
    rw [hVeq]
    simp [K]
  · rintro ⟨B₀, hB₀, rfl⟩
    change G.toSimpleGraph.IsBlock B₀ at hB₀
    rw [SimpleGraph.isBlock_iff] at hB₀
    have hcond := (induce_connected_and_not_cut_iff G B₀).mpr ⟨hB₀.1, hB₀.2.1⟩
    refine ⟨⟨G.induce_le (by rintro _ ⟨v, _, rfl⟩; exact v.property), hcond.1, hcond.2⟩,
      fun K ⟨hKG, hKconn, hKcut⟩ hBK ↦ ?_⟩
    let C₀ : Set V(G) := {v : V(G) | (v : α) ∈ V(K)}
    have himg : Subtype.val '' C₀ = V(K) := by
      ext x
      simp only [C₀, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hKG.vertexSet_mono hx, hx⟩⟩
    let K' : Graph α β := G.induce (Subtype.val '' C₀)
    have hKK' : K ≤ K' := by
      rw [show K' = G.induce V(K) by simp [K', himg]]
      exact ⟨le_rfl, fun _ _ _ h ↦ ⟨h.mono hKG, h.left_mem, h.right_mem⟩⟩
    have hK'simple := (induce_connected_and_not_cut_iff G C₀).mp
      (connected_and_not_isCutVertex_of_le_of_vertexSet_eq hKK' (by simp [himg]) hKconn hKcut)
    have hBeq := hB₀.2.2 hK'simple.1 hK'simple.2 (fun v hv ↦ hBK.vertexSet_mono ⟨v, hv, rfl⟩)
    exact (show K' = G.induce (Subtype.val '' B₀) by simp [K', ← hBeq]) ▸ hKK'

/-- Every connected subgraph `H ≤ G` without cut vertices extends to a subgraph block `B` of `G`
with `H ≤ B`, with no finiteness assumptions. -/
theorem exists_isBlockSubgraph_superset (hHG : H ≤ G) (hconn : H.Connected)
    (hcut : ∀ v, ¬ H.IsCutVertex v) : ∃ B, G.IsBlockSubgraph B ∧ H ≤ B := by
  let S : Set (Graph α β) := {K : Graph α β | K ≤ G ∧ K.Connected ∧ ∀ v, ¬ K.IsCutVertex v}
  have hzorn : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hyc
    let U : Graph α β := G.induce (⋃ K ∈ c, V(K))
    have hUG : U ≤ G := G.induce_le (iUnion₂_subset fun K hK ↦ (hcs hK).1.vertexSet_mono)
    have hsub : ∀ K ∈ c, K ≤ U := fun K hKc ↦ ⟨subset_biUnion_of_mem hKc, fun _ _ _ hab ↦
      ⟨hab.mono (hcs hKc).1, subset_biUnion_of_mem hKc hab.left_mem,
        subset_biUnion_of_mem hKc hab.right_mem⟩⟩
    have hUconn : U.Connected := by
      rw [connected_iff_forall_reachable]
      obtain ⟨y₀, hy₀⟩ := (hcs hyc).2.1.nonempty
      refine ⟨⟨y₀, mem_biUnion hyc hy₀⟩, fun a b ha hb ↦ ?_⟩
      simp only [U, vertexSet_induce, mem_iUnion, exists_prop] at ha hb
      obtain ⟨K₁, hK₁, haK₁⟩ := ha
      obtain ⟨K₂, hK₂, hbK₂⟩ := hb
      rcases hc.total hK₁ hK₂ with h12 | h21
      · exact ((hcs hK₂).2.1.reachable (h12.vertexSet_mono haK₁) hbK₂).mono (hsub K₂ hK₂)
      · exact ((hcs hK₁).2.1.reachable haK₁ (h21.vertexSet_mono hbK₂)).mono (hsub K₁ hK₁)
    have hUcut : ∀ v, ¬ U.IsCutVertex v := by
      intro v hv
      rw [isCutVertex_def] at hv
      obtain ⟨a, b, hav, hbv, hab, hdel⟩ := hv
      have haU := hab.left_mem
      have hbU := hab.right_mem
      simp only [U, vertexSet_induce, mem_iUnion, exists_prop] at haU hbU
      obtain ⟨K₁, hK₁, haK₁⟩ := haU
      obtain ⟨K₂, hK₂, hbK₂⟩ := hbU
      obtain ⟨K, hKc, haK, hbK⟩ : ∃ K ∈ c, a ∈ V(K) ∧ b ∈ V(K) := by
        rcases hc.total hK₁ hK₂ with h12 | h21
        · exact ⟨K₂, hK₂, h12.vertexSet_mono haK₁, hbK₂⟩
        · exact ⟨K₁, hK₁, haK₁, h21.vertexSet_mono hbK₂⟩
      have hK_del : (K.deleteVerts {v}).Reachable a b := by
        by_contra hndel
        exact (hcs hKc).2.2 v
          (isCutVertex_def.mpr ⟨a, b, hav, hbv, (hcs hKc).2.1.reachable haK hbK, hndel⟩)
      exact hdel (hK_del.mono (deleteVerts_mono_left (hsub K hKc) {v}))
    exact ⟨U, ⟨hUG, hUconn, hUcut⟩, hsub⟩
  obtain ⟨B, hHB, hBmax⟩ := zorn_le_nonempty₀ S hzorn H ⟨hHG, hconn, hcut⟩
  exact ⟨B, by simpa only [IsBlockSubgraph, S, mem_ofPred_eq] using hBmax, hHB⟩

/-- Distinct subgraph blocks meet in at most one vertex. -/
theorem IsBlockSubgraph.inter_vertexSet_subsingleton (hB₁ : G.IsBlockSubgraph B₁)
    (hB₂ : G.IsBlockSubgraph B₂) (hne : B₁ ≠ B₂) : (V(B₁) ∩ V(B₂)).Subsingleton := by
  obtain ⟨B₀₁, hB₀₁, rfl⟩ := isBlockSubgraph_iff_exists_isBlock.mp hB₁
  obtain ⟨B₀₂, hB₀₂, rfl⟩ := isBlockSubgraph_iff_exists_isBlock.mp hB₂
  have hsub := SimpleGraph.IsBlock.inter_subsingleton hB₀₁ hB₀₂ (fun heq ↦ hne (by rw [heq]))
  intro x hx y hy
  simp only [vertexSet_induce, mem_inter_iff, mem_image] at hx hy
  obtain ⟨⟨vx₁, hvx₁, rfl⟩, ⟨vx₂, hvx₂, hvx⟩⟩ := hx
  obtain ⟨⟨vy₁, hvy₁, rfl⟩, ⟨vy₂, hvy₂, hvy⟩⟩ := hy
  obtain rfl : vx₁ = vx₂ := Subtype.ext hvx.symm
  obtain rfl : vy₁ = vy₂ := Subtype.ext hvy.symm
  exact congrArg Subtype.val (hsub ⟨hvx₁, hvx₂⟩ ⟨hvy₁, hvy₂⟩)

/-- In a loopless multigraph, distinct subgraph blocks are edge-disjoint. -/
theorem IsBlockSubgraph.disjoint_edgeSet [G.Loopless] (hB₁ : G.IsBlockSubgraph B₁)
    (hB₂ : G.IsBlockSubgraph B₂) (hne : B₁ ≠ B₂) : Disjoint E(B₁) E(B₂) := by
  rw [disjoint_left]
  intro e he₁ he₂
  obtain ⟨u, v, huv₁⟩ := exists_isLink_of_mem_edgeSet he₁
  obtain ⟨x, y, hxy₂⟩ := exists_isLink_of_mem_edgeSet he₂
  have huvG : G.IsLink e u v := huv₁.mono hB₁.le
  have hsub := hB₁.inter_vertexSet_subsingleton hB₂ hne
  rcases huvG.eq_and_eq_or_eq_and_eq (hxy₂.mono hB₂.le) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huvG.ne (hsub ⟨huv₁.left_mem, hxy₂.left_mem⟩ ⟨huv₁.right_mem, hxy₂.right_mem⟩)
  · exact huvG.ne (hsub ⟨huv₁.left_mem, hxy₂.right_mem⟩ ⟨huv₁.right_mem, hxy₂.left_mem⟩)

/-- A subgraph is an isthmus subgraph (bridge block `K₂`) if it is connected, has two distinct
vertices `{u, v}`, and has a single edge `e` linking `u` and `v`. -/
def IsIsthmusSubgraph (B : Graph α β) : Prop :=
  B.Connected ∧ ∃ e u v, u ≠ v ∧ V(B) = {u, v} ∧ E(B) = {e} ∧ B.IsLink e u v

/-- Definitional unfolding of `Graph.IsIsthmusSubgraph`. -/
theorem isIsthmusSubgraph_def (B : Graph α β) :
    B.IsIsthmusSubgraph ↔
      B.Connected ∧ ∃ e u v, u ≠ v ∧ V(B) = {u, v} ∧ E(B) = {e} ∧ B.IsLink e u v := Iff.rfl

/-- Two distinct vertices joined by a single edge form an isthmus subgraph. -/
theorem isIsthmusSubgraph_banana_singleton {u v : α} (huv : u ≠ v) (e : β) :
    (Graph.banana u v {e}).IsIsthmusSubgraph :=
  ⟨componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty e)),
    e, u, v, huv, vertexSet_banana u v {e}, edgeSet_banana u v {e}, by simp⟩

/-- A subgraph is a circle subgraph if it is connected and its entire edge set forms a circle. -/
def IsCircleSubgraph (B : Graph α β) : Prop := B.Connected ∧ B.IsCircle E(B)

/-- Definitional unfolding of `Graph.IsCircleSubgraph`. -/
theorem isCircleSubgraph_def (B : Graph α β) :
    B.IsCircleSubgraph ↔ B.Connected ∧ B.IsCircle E(B) := Iff.rfl

/-- Every circle subgraph is connected. -/
theorem IsCircleSubgraph.connected (hB : B.IsCircleSubgraph) : B.Connected := hB.1

/-- The edge set of a circle subgraph is a circle of that subgraph. -/
theorem IsCircleSubgraph.isCircle (hB : B.IsCircleSubgraph) : B.IsCircle E(B) := hB.2

private theorem walkGraph_isCycle_not_isCutVertex {w : α} {c : G.Walk w w} (hc : c.IsCycle)
    (v : α) : ¬ (G.walkGraph c).IsCutVertex v := by
  intro hv
  let H : Graph α β := G.walkGraph c
  have hvc : v ∈ c.support := by simpa [H] using hv.mem_vertexSet
  obtain ⟨a, b, hcab⟩ := Walk.mem_support_iff_exists_append.mp hvc
  let c' : G.Walk v v := b.append a
  obtain ⟨hc', hcedg⟩ := walk_rotate_isCycle hc hcab
  have hH_eq : G.walkGraph c' = H := by
    refine Graph.ext ?_ (fun e x y ↦ ?_)
    · have hs1 := circleVertexSet_eq_support_of_isCycle hc rfl
      have hs2 := circleVertexSet_eq_support_of_isCycle hc' hcedg
      rw [Walk.vertexSet_walkGraph, Walk.vertexSet_walkGraph]
      exact hs2.symm.trans hs1
    · simp only [H, Walk.walkGraph_isLink]
      have he_iff : e ∈ c'.edges ↔ e ∈ c.edges := Set.ext_iff.mp hcedg e
      rw [he_iff]
  have hHG : H ≤ G := c.walkGraph_le_of_pos
    (Nat.pos_of_ne_zero fun hz ↦ hc.not_nil (Walk.length_eq_zero_iff.mp hz))
  cases hc'case : c' with
  | nil => exact hc'.ne_nil hc'case
  | @cons _ y _ e h p =>
    obtain ⟨hp, -⟩ := (Walk.cons_isCycle_iff e h p).mp (hc'case ▸ hc')
    cases hpcase : p with
    | nil =>
      have hV_sub : V(H) = {v} := by
        rw [← hH_eq, Walk.vertexSet_walkGraph, hc'case, hpcase]
        ext z; simp
      refine not_isCutVertex_of_compl_subsingleton H v ?_ hv
      rw [hV_sub, Set.sdiff_self]
      exact subsingleton_empty
    | @cons _ y₁ _ f hf p' =>
      have hp_full : (Walk.cons f hf p').IsPath := hpcase ▸ hp
      have hyv : y ≠ v := fun heq ↦
        ((Walk.isPath_cons f hf p').mp hp_full).2 (heq ▸ p'.end_mem_support)
      rw [← hpcase] at hp_full
      have hyH : y ∈ V(H) := by
        rw [← hH_eq, Walk.vertexSet_walkGraph, hc'case, Walk.support_cons]
        exact List.mem_cons_of_mem v p.start_mem_support
      have hreach_all : ∀ z ∈ V(H), z ≠ v → (H.deleteVerts {v}).Reachable y z := by
        intro z hzH hzv
        have hzc' : z ∈ c'.support := by simpa [← hH_eq] using hzH
        rw [hc'case, Walk.support_cons, List.mem_cons] at hzc'
        have hzp : z ∈ p.support := hzc'.resolve_left hzv
        classical
        let q : G.Walk y z := p.takeUntil z hzp
        have hv_not_q : v ∉ q.support := by
          have hv_drop : v ∈ (p.dropUntil z hzp).support.tail := by
            cases hdrop : p.dropUntil z hzp with
            | nil => exact (hzv rfl).elim
            | cons _ _ r' => rw [Walk.support_cons, List.tail_cons]; exact r'.end_mem_support
          have hp_sup : p.support = q.support ++ (p.dropUntil z hzp).support.tail := by
            rw [← Walk.support_append, p.takeUntil_append_dropUntil hzp]
          have hnodup := hp.support_nodup
          rw [hp_sup] at hnodup
          exact fun hvq ↦ List.disjoint_of_nodup_append hnodup hvq hv_drop
        have hq_edges : ∀ f ∈ q.edges, f ∈ E(H) := fun f hf ↦ by
          rw [← hH_eq, Walk.mem_edgeSet_walkGraph, hc'case, Walk.edges_cons]
          exact List.mem_cons_of_mem e (p.edges_takeUntil_subset_edges hzp hf)
        refine reachable_deleteVerts_iff_exists_walk.mpr ⟨q.transfer hHG hq_edges, hyH, ?_⟩
        intro w hw hws
        rw [mem_singleton_iff] at hws
        exact hv_not_q (hws ▸ (by simpa using hw))
      rw [isCutVertex_def] at hv
      obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hdel⟩ := hv
      exact hdel ((hreach_all a₀ hab₀.left_mem ha₀).symm.trans
        (hreach_all b₀ hab₀.right_mem hb₀))

private theorem IsCircleSubgraph.eq_walkGraph (hB : B.IsCircleSubgraph) :
    ∃ u, ∃ p : B.Walk u u, p.IsCycle ∧ {e | e ∈ p.edges} = E(B) ∧
      V(B) = {x | x ∈ p.support} ∧ B = B.walkGraph p := by
  obtain ⟨u, hu, p, hp, hpE⟩ := isCircle_iff_exists_isCycle.mp hB.isCircle
  have hBV_sub : V(B) ⊆ {x | x ∈ p.support} := fun w hw ↦ by
    by_contra hwnot
    obtain ⟨q, -⟩ := (hB.connected.reachable hu hw).exists_isPath
    have hstep : ∀ {a b : α} (r : B.Walk a b), a ∈ p.support → b ∉ p.support → False := by
      intro a b r ha hb
      induction r with
      | nil => exact hb ha
      | @cons _ _ _ f hf r' ih =>
        exact ih (p.mem_support_of_isLink_of_mem_edges hf.symm
          ((Set.ext_iff.mp hpE f).mpr hf.edge_mem)) hb
    exact hstep q p.start_mem_support hwnot
  have hV : V(B) = {x | x ∈ p.support} :=
    subset_antisymm hBV_sub (fun x hx ↦ p.support_subset_vertexSet hu x hx)
  have hle : B.walkGraph p ≤ B := p.walkGraph_le_of_pos
    (Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Walk.length_eq_zero_iff.mp hz))
  exact ⟨u, p, hp, hpE, hV, hle.compatible.ext (by simp [hV]) (by simp [hpE]) |>.symm⟩

/-- A circle subgraph has no cut vertex. -/
theorem IsCircleSubgraph.not_isCutVertex (hB : B.IsCircleSubgraph) (v : α) :
    ¬ B.IsCutVertex v := by
  obtain ⟨u, p, hp, -, -, hBeq⟩ := hB.eq_walkGraph
  exact (congrArg (fun K : Graph α β ↦ ¬ K.IsCutVertex v) hBeq).mpr
    (walkGraph_isCycle_not_isCutVertex hp v)

/-- A circle subgraph has no bridge. -/
theorem IsCircleSubgraph.not_isBridge (hB : B.IsCircleSubgraph) (e : β) : ¬ B.IsBridge e :=
  fun he ↦ hB.isCircle.not_isBridge_mem he.mem_edgeSet he

/-- A multigraph `G` is a cactus graph if it is connected and every subgraph block `B` of `G` has
at most one vertex, is an isthmus subgraph, or is a circle subgraph. -/
def IsCactus (G : Graph α β) : Prop :=
  G.Connected ∧ ∀ B, G.IsBlockSubgraph B →
    V(B).Subsingleton ∨ B.IsIsthmusSubgraph ∨ B.IsCircleSubgraph

/-- Definitional unfolding of `Graph.IsCactus`. -/
theorem isCactus_def (G : Graph α β) :
    G.IsCactus ↔ G.Connected ∧ ∀ B, G.IsBlockSubgraph B →
      V(B).Subsingleton ∨ B.IsIsthmusSubgraph ∨ B.IsCircleSubgraph := Iff.rfl

private theorem isBlockSubgraph_superset_circle {C : Set β} (hC : G.IsCircle C) :
    ∃ B, G.IsBlockSubgraph B ∧ C ⊆ E(B) ∧ G.circleVertexSet C ⊆ V(B) := by
  obtain ⟨u, hu, p, hp, rfl⟩ := isCircle_iff_exists_isCycle.mp hC
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Walk.length_eq_zero_iff.mp hz)
  obtain ⟨B, hB, hHB⟩ := exists_isBlockSubgraph_superset
    (p.walkGraph_le_of_pos hpos) p.connected_walkGraph (walkGraph_isCycle_not_isCutVertex hp)
  refine ⟨B, hB, fun e he ↦ hHB.edgeSet_mono (by simpa using he), ?_⟩
  rw [circleVertexSet_eq_support_of_isCycle hp rfl]
  exact fun x hx ↦ hHB.vertexSet_mono (by simpa using hx)

private theorem eq_banana_of_isForest_of_forall_not_isCutVertex {B : Graph α β}
    (hBconn : B.Connected) (hBfor : B.IsForest) (hBcut : ∀ v, ¬ B.IsCutVertex v)
    (hBnt : V(B).Nontrivial) : B.IsIsthmusSubgraph := by
  obtain ⟨u, hu, v, hv, huv⟩ := hBnt
  obtain ⟨p, -⟩ := (hBconn.reachable hu hv).exists_isPath
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ e h p' =>
    have hw_ne : u ≠ w := fun heq ↦ hBfor.loopless.not_isLoopAt e u (heq ▸ h)
    have hebr : B.IsBridge e := hBfor.isBridge h.edge_mem
    have hle_end : ∀ {a b : α}, B.IsLink e a b → a ≠ b → B.deleteVerts {a} ≤ B.deleteEdges {e} :=
      fun {a b} hab hne ↦ ⟨by rw [vertexSet_deleteVerts, vertexSet_deleteEdges]; exact sdiff_subset,
        fun f c d hf ↦ by
          rw [deleteVerts_isLink, mem_singleton_iff] at hf
          rw [deleteEdges_isLink, mem_singleton_iff]
          refine ⟨hf.1, fun hfe ↦ ?_⟩
          subst hfe
          rcases hf.1.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hf.2.1 rfl
          · exact hf.2.2 rfl⟩
    have hV_eq : V(B) = {u, w} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hzw ↦ hzw.elim (· ▸ h.left_mem) (· ▸ h.right_mem)⟩
      by_contra hz_not
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz_not
      rcases h.reachable_iff_reachable_deleteEdges_or.mp (hBconn.reachable hu hz)
        with hdel_u | hdel_w
      · have hnr : ¬ (B.deleteVerts {u}).Reachable z w := fun hzw_v ↦
          hebr.not_reachable_deleteEdges h (hdel_u.trans (hzw_v.mono (hle_end h hw_ne)))
        exact hBcut u (isCutVertex_def.mpr
          ⟨z, w, hz_not.1, hw_ne.symm, hBconn.reachable hz h.right_mem, hnr⟩)
      · have hnr : ¬ (B.deleteVerts {w}).Reachable z u := fun hzu_v ↦
          hebr.not_reachable_deleteEdges h
            (hdel_w.trans (hzu_v.mono (hle_end h.symm hw_ne.symm))).symm
        exact hBcut w (isCutVertex_def.mpr
          ⟨z, u, hz_not.2, hw_ne, hBconn.reachable hz h.left_mem, hnr⟩)
    have hE_eq : E(B) = {e} := by
      ext f
      refine ⟨fun hf ↦ ?_, fun hf ↦ (mem_singleton_iff.mp hf) ▸ h.edge_mem⟩
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf
      have ha : a = u ∨ a = w := by simpa [hV_eq] using hab.left_mem
      have hb : b = u ∨ b = w := by simpa [hV_eq] using hab.right_mem
      have hab_ne : a ≠ b := fun heq ↦ hBfor.loopless.not_isLoopAt f a (heq ▸ hab)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab_ne rfl).elim
      · exact hBfor.eq_of_isLink h hab
      · exact hBfor.eq_of_isLink h hab.symm
      · exact (hab_ne rfl).elim
    exact ⟨hBconn, e, u, w, hw_ne, hV_eq, hE_eq, h⟩

private theorem edges_disjoint_of_initialSegment [B.Loopless] {z x : α}
    (hzC : z ∉ B.circleVertexSet C) (q : B.Walk z x)
    (hq_int : ∀ a ∈ q.support, a ≠ z → a ≠ x → a ∉ B.circleVertexSet C) :
    ∀ f ∈ q.edges, f ∉ C := by
  intro f hf hfC
  obtain ⟨c, d, hcd, r₁, r₂, hqeq⟩ := Walk.mem_edges_iff_exists_append.mp hf
  have hc_mem : c ∈ q.support := by
    rw [hqeq, mem_support_append_iff_walk]; exact Or.inl r₁.end_mem_support
  have hd_mem : d ∈ q.support := by
    rw [hqeq, mem_support_append_iff_walk, Walk.support_cons]
    exact Or.inr (List.mem_cons_of_mem c r₂.start_mem_support)
  by_cases hcx : c = x
  · have hdx : d ≠ x := fun h ↦ hcd.ne (hcx.trans h.symm)
    have hdz : d ≠ z := fun h ↦ hzC (h ▸ ⟨f, hfC, hcd.inc_right⟩)
    exact hq_int d hd_mem hdz hdx ⟨f, hfC, hcd.inc_right⟩
  · have hcz : c ≠ z := fun h ↦ hzC (h ▸ ⟨f, hfC, hcd.inc_left⟩)
    exact hq_int c hc_mem hcz hcx ⟨f, hfC, hcd.inc_left⟩

private theorem edgeSet_eq_circle_of_pairwise_disjoint_isCircle {B : Graph α β} [B.Loopless]
    (hBconn : B.Connected) (hBcut : ∀ v, ¬ B.IsCutVertex v)
    (hdisj : ∀ C₁ C₂, B.IsCircle C₁ → B.IsCircle C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂)
    {C : Set β} (hC : B.IsCircle C) : E(B) = C := by
  classical
  by_contra hne
  have hCE : C ⊆ E(B) := hC.subset_edgeSet
  have hsub : ∃ e, e ∈ E(B) \ C := by
    by_contra! hall
    exact hne (subset_antisymm (fun e he ↦ by_contra fun heC ↦ hall e ⟨he, heC⟩) hCE)
  by_cases hVsub : V(B) ⊆ B.circleVertexSet C
  · obtain ⟨e, heE, heC⟩ := hsub
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet heE
    let p : B.Walk x y := hxy.toWalk
    have hinter : ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∉ B.circleVertexSet C := by
      intro w hw hwx hwy
      simp only [p, IsLink.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact (hwx rfl).elim
      · exact (hwy rfl).elim
    have hpdisj : Disjoint {f | f ∈ p.edges} C := disjoint_left.mpr fun f hf hfC ↦
      heC ((by simpa [p] using hf : f = e) ▸ hfC)
    obtain ⟨C₁, C₂, hCne, hC₁, hC₂, _, _, hpC₁, hpC₂, _, _, _⟩ :=
      hC.exists_two_isCircle_of_isPath_chord (hVsub hxy.left_mem) (hVsub hxy.right_mem) hxy.ne
        (hxy.isPath_toWalk_iff.mpr hxy.ne) hinter hpdisj
    exact disjoint_left.mp (hdisj C₁ C₂ hC₁ hC₂ hCne)
      (hpC₁ (show e ∈ p.edges by simp [p])) (hpC₂ (show e ∈ p.edges by simp [p]))
  · obtain ⟨z, hzB, hzC⟩ : ∃ z ∈ V(B), z ∉ B.circleVertexSet C := by
      rw [subset_def] at hVsub; push Not at hVsub; exact hVsub
    obtain ⟨u₀, hu₀⟩ := hC.nonempty
    obtain ⟨a₀, b₀, ha₀b₀⟩ := exists_isLink_of_mem_edgeSet (hCE hu₀)
    have ha₀C : a₀ ∈ B.circleVertexSet C := ⟨u₀, hu₀, ha₀b₀.inc_left⟩
    have hb₀C : b₀ ∈ B.circleVertexSet C := ⟨u₀, hu₀, ha₀b₀.inc_right⟩
    obtain ⟨p₁, hp₁⟩ :=
      (hBconn.reachable hzB (circleVertexSet_subset_vertexSet B C ha₀C)).exists_isPath
    obtain ⟨x, q₁, _, hxC, hq₁_int, _, _⟩ := hp₁.exists_initialSegment_to_set ha₀C
    have hzx : z ≠ x := fun heq ↦ hzC (heq ▸ hxC)
    obtain ⟨y₀, hy₀C, hy₀x⟩ : ∃ y₀ ∈ B.circleVertexSet C, y₀ ≠ x :=
      if hax : a₀ = x then ⟨b₀, hb₀C, hax ▸ ha₀b₀.ne.symm⟩ else ⟨a₀, ha₀C, hax⟩
    have hdel_reach : (B.deleteVerts {x}).Reachable z y₀ := by
      by_contra hndel
      exact hBcut x (isCutVertex_def.mpr ⟨z, y₀, hzx, hy₀x,
        hBconn.reachable hzB (circleVertexSet_subset_vertexSet B C hy₀C), hndel⟩)
    obtain ⟨p₂_del, hp₂_del⟩ := hdel_reach.exists_isPath
    let p₂ : B.Walk z y₀ := p₂_del.mapLe deleteVerts_le
    have hx_not_p₂ : x ∉ p₂.support := fun hmem ↦ by
      have hxV :=
        p₂_del.support_subset_vertexSet (by simp [hzB, hzx]) x (by simpa [p₂] using hmem)
      simp at hxV
    obtain ⟨y, q₂, _, hyC, hq₂_int, hq₂_sub, _⟩ :=
      (hp₂_del.mapLe deleteVerts_le).exists_initialSegment_to_set hy₀C
    have hxy : x ≠ y := fun heq ↦ hx_not_p₂ (hq₂_sub (heq ▸ q₂.end_mem_support))
    classical
    let w : B.Walk x y := (q₁.reverse.append q₂).bypass
    have hinter : ∀ a ∈ w.support, a ≠ x → a ≠ y → a ∉ B.circleVertexSet C := by
      intro a ha hax hay
      have ha' := (q₁.reverse.append q₂).support_bypass_subset_support ha
      rw [mem_support_append_iff_walk, Walk.support_reverse, List.mem_reverse] at ha'
      rcases ha' with ha₁ | ha₂
      · exact if haz : a = z then haz ▸ hzC else hq₁_int a ha₁ haz hax
      · exact if haz : a = z then haz ▸ hzC else hq₂_int a ha₂ haz hay
    have hw_disj : Disjoint {f | f ∈ w.edges} C := by
      rw [disjoint_left]
      intro f hf
      have hf' := (q₁.reverse.append q₂).edges_bypass_subset_edges hf
      simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hf'
      exact hf'.elim (edges_disjoint_of_initialSegment hzC q₁ hq₁_int f)
        (edges_disjoint_of_initialSegment hzC q₂ hq₂_int f)
    obtain ⟨C₁, C₂, hCne, hC₁, hC₂, _, _, hwC₁, hwC₂, _, _, _⟩ :=
      hC.exists_two_isCircle_of_isPath_chord hxC hyC hxy (Walk.bypass_isPath _) hinter hw_disj
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil w.edges
      (by simp only [ne_eq, Walk.edges_eq_nil]; exact fun h ↦ hxy h.eq)
    exact disjoint_left.mp (hdisj C₁ C₂ hC₁ hC₂ hCne) (hwC₁ hf₀) (hwC₂ hf₀)

/-- **Characterization of loopless cactus graphs**: a loopless multigraph is a cactus graph if and
only if it is connected and any two distinct circles are edge-disjoint. -/
theorem isCactus_iff_connected_and_pairwise_disjoint_isCircle [G.Loopless] :
    G.IsCactus ↔
      G.Connected ∧ ∀ C₁ C₂, G.IsCircle C₁ → G.IsCircle C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  constructor
  · intro hG
    refine ⟨hG.1, fun C₁ C₂ hC₁ hC₂ hCne ↦ ?_⟩
    obtain ⟨B₁, hB₁, hC₁B₁, -⟩ := isBlockSubgraph_superset_circle hC₁
    obtain ⟨B₂, hB₂, hC₂B₂, -⟩ := isBlockSubgraph_superset_circle hC₂
    by_cases hBne : B₁ = B₂
    · subst hBne
      have hC₁' := hC₁.of_subset_edgeSet hB₁.le hC₁B₁
      have hC₂' := hC₂.of_subset_edgeSet hB₁.le hC₂B₂
      rcases hG.2 B₁ hB₁ with hsub | histh | hcirc
      · obtain ⟨e, he⟩ := hC₁.nonempty
        obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet (hC₁B₁ he)
        exact ((hxy.mono hB₁.le).ne (hsub hxy.left_mem hxy.right_mem)).elim
      · obtain ⟨-, e, _, _, -, -, hEB, -⟩ := histh
        obtain ⟨f, hf⟩ := hC₁.nonempty
        have hC₁_sub : C₁ ⊆ {e} := hEB ▸ hC₁B₁
        have hfe : f = e := mem_singleton_iff.mp (hC₁_sub hf)
        have hC₁_eq : C₁ = {e} :=
          subset_antisymm hC₁_sub (singleton_subset_iff.mpr (hfe ▸ hf))
        have hcard := hC₁.two_le_ncard
        rw [hC₁_eq, ncard_singleton] at hcard; omega
      · exact (hCne ((hC₁'.eq_of_subset hcirc.isCircle hC₁B₁).trans
          (hC₂'.eq_of_subset hcirc.isCircle hC₂B₂).symm)).elim
    · exact (hB₁.disjoint_edgeSet hB₂ hBne).mono hC₁B₁ hC₂B₂
  · rintro ⟨hconn, hdisj⟩
    refine ⟨hconn, fun B hB ↦ ?_⟩
    by_cases hsub : V(B).Subsingleton
    · exact Or.inl hsub
    · have hB_loop : B.Loopless := ‹G.Loopless›.anti hB.le
      by_cases hfor : B.IsForest
      · exact Or.inr (Or.inl (eq_banana_of_isForest_of_forall_not_isCutVertex
          hB.connected hfor hB.not_isCutVertex (not_subsingleton_iff.mp hsub)))
      · right; right
        rw [isForest_def] at hfor; push Not at hfor
        obtain ⟨u, p, hp⟩ := hfor
        have hpos : 0 < p.length :=
          Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Walk.length_eq_zero_iff.mp hz)
        have hCB : B.IsCircle {e | e ∈ p.edges} := isCircle_iff_exists_isCycle.mpr
          ⟨u, p.support_subset_vertexSet_of_pos hpos u p.start_mem_support, p, hp, rfl⟩
        have hEB : E(B) = {e | e ∈ p.edges} := edgeSet_eq_circle_of_pairwise_disjoint_isCircle
          hB.connected hB.not_isCutVertex
          (fun C₁ C₂ h₁ h₂ ↦ hdisj C₁ C₂ (h₁.mono hB.le) (h₂.mono hB.le)) hCB
        exact ⟨hB.connected, hEB ▸ hCB⟩

/-- Every multigraph tree is a cactus graph. -/
theorem IsTree.isCactus (hG : G.IsTree) : G.IsCactus := by
  have : G.Loopless := hG.loopless
  rw [isCactus_iff_connected_and_pairwise_disjoint_isCircle]
  refine ⟨hG.connected, fun C₁ _ hC₁ _ _ ↦ ?_⟩
  obtain ⟨_, _, p, hp, -⟩ := isCircle_iff_exists_isCycle.mp hC₁
  exact (isForest_def.mp hG.isForest p hp).elim

/-- Every circle subgraph is a cactus graph. -/
theorem IsCircleSubgraph.isCactus (hG : G.IsCircleSubgraph) : G.IsCactus := by
  refine ⟨hG.connected, fun B hB ↦ ?_⟩
  exact Or.inr (Or.inr ((hB.eq_of_le ⟨le_rfl, hG.connected, hG.not_isCutVertex⟩ hB.le) ▸ hG))

private theorem exists_tree_walk_edges_mem_of_mem_edges_of_notMem {T G : Graph α β}
    (hTG : T ≤ G) (hT : T.IsTree) (hV : V(G) = V(T))
    {e₀ : β} {u₀ v₀ : α} (he₀ : G.IsLink e₀ u₀ v₀) (he₀E : e₀ ∈ E(G) \ E(T))
    {p₀ : T.Walk u₀ v₀} (hp₀ : p₀.IsPath)
    (hdisj : ∀ ⦃e₁ e₂ : β⦄ ⦃u₁ v₁ u₂ v₂ : α⦄,
      e₁ ∈ E(G) \ E(T) → e₂ ∈ E(G) \ E(T) → e₁ ≠ e₂ →
      G.IsLink e₁ u₁ v₁ → G.IsLink e₂ u₂ v₂ →
      ∀ (p₁ : T.Walk u₁ v₁) (p₂ : T.Walk u₂ v₂),
        p₁.IsPath → p₂.IsPath → Disjoint {f | f ∈ p₁.edges} {f | f ∈ p₂.edges})
    {a b : α} (q : G.Walk a b) (he₀q : e₀ ∉ q.edges) :
    ∃ w : T.Walk a b, ∀ h ∈ w.edges, h ∈ p₀.edges → h ∈ q.edges := by
  induction q with
  | nil => exact ⟨.nil, fun _ hh ↦ by simp at hh⟩
  | @cons x y b f hf q' ih =>
    have hf_ne : f ≠ e₀ := fun hfe ↦ he₀q (by simp [hfe])
    obtain ⟨w', hw'⟩ := ih (fun hm ↦ he₀q (by simp [hm]))
    by_cases hfT : f ∈ E(T)
    · refine ⟨.cons f ((hTG.isLink_iff hfT).mpr hf) w', fun h hh hhp₀ ↦ ?_⟩
      simp only [Walk.edges_cons, List.mem_cons] at hh ⊢
      exact hh.elim Or.inl fun hmem ↦ Or.inr (hw' h hmem hhp₀)
    · obtain ⟨pf, hpf, -⟩ := hT.existsUnique_isPath (hV ▸ hf.left_mem) (hV ▸ hf.right_mem)
      refine ⟨pf.append w', fun h hh hhp₀ ↦ ?_⟩
      rw [Walk.edges_append, List.mem_append] at hh
      rcases hh with hhpf | hhw'
      · exact (disjoint_left.mp (hdisj ⟨hf.edge_mem, hfT⟩ he₀E hf_ne hf he₀ pf p₀ hpf hp₀)
          hhpf hhp₀).elim
      · rw [Walk.edges_cons]
        exact List.mem_cons_of_mem f (hw' h hhw' hhp₀)

/-- Under spanning-tree edge-addition with edge-disjoint fundamental paths, every circle of `G` is
the fundamental cycle of a unique chord `e ∈ E(G) \ E(T)` with its `T`-path. -/
theorem isCircle_eq_insert_edges_of_tree_addEdges_disjoint_paths {T G : Graph α β}
    (hTG : T ≤ G) (hT : T.IsTree) (hV : V(G) = V(T))
    (hdisj : ∀ ⦃e₁ e₂ : β⦄ ⦃u₁ v₁ u₂ v₂ : α⦄,
      e₁ ∈ E(G) \ E(T) → e₂ ∈ E(G) \ E(T) → e₁ ≠ e₂ →
      G.IsLink e₁ u₁ v₁ → G.IsLink e₂ u₂ v₂ →
      ∀ (p₁ : T.Walk u₁ v₁) (p₂ : T.Walk u₂ v₂),
        p₁.IsPath → p₂.IsPath → Disjoint {f | f ∈ p₁.edges} {f | f ∈ p₂.edges}) :
    ∀ C, G.IsCircle C →
      ∃ e ∈ E(G) \ E(T), ∃ u v, G.IsLink e u v ∧
        ∃ p : T.Walk u v, p.IsPath ∧ C = insert e {f | f ∈ p.edges} := by
  intro C hC
  have hnotSub : ¬ C ⊆ E(T) := fun hCT ↦ by
    obtain ⟨u, _, c, hc, -⟩ := isCircle_iff_exists_isCycle.mp (hC.of_subset_edgeSet hTG hCT)
    exact isForest_def.mp hT.isForest c hc
  obtain ⟨e, heC, heT⟩ : ∃ e ∈ C, e ∉ E(T) := by by_contra! hall; exact hnotSub hall
  have heE : e ∈ E(G) \ E(T) := ⟨hC.subset_edgeSet heC, heT⟩
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet heE.1
  obtain ⟨p, hp, -⟩ := hT.existsUnique_isPath (hV ▸ huv.left_mem) (hV ▸ huv.right_mem)
  obtain ⟨q, -, heq, hq_edges, -⟩ := hC.exists_isPath_split_of_mem heC huv
  obtain ⟨w, hw⟩ :=
    exists_tree_walk_edges_mem_of_mem_edges_of_notMem hTG hT hV huv heE hp hdisj q heq
  have hp_sub_C : {f | f ∈ p.edges} ⊆ C := fun f hf ↦
    ((Set.ext_iff.mp hq_edges f).mp (hw f (hT.isForest.edges_subset_of_isPath hp w hf) hf)).1
  have hCe_circle : G.IsCircle (insert e {f | f ∈ p.edges}) := by
    let pG : G.Walk u v := p.mapLe hTG
    have he_not_pG : e ∉ pG.reverse.edges := fun hmem ↦
      heT (p.edges_subset_edgeSet (by simpa [pG, Walk.edges_reverse] using hmem))
    have hcyc : (Walk.cons e huv pG.reverse).IsCycle :=
      (Walk.cons_isCycle_iff e huv pG.reverse).mpr
        ⟨(Walk.isPath_reverse pG).mpr (hp.mapLe hTG), he_not_pG⟩
    refine isCircle_iff_exists_isCycle.mpr ⟨u, huv.left_mem, Walk.cons e huv pG.reverse, hcyc, ?_⟩
    ext f; simp [pG, Walk.edges_reverse]
  exact ⟨e, heE, u, v, huv, p, hp,
    (hCe_circle.eq_of_subset hC (insert_subset heC hp_sub_C)).symm⟩

/-- Adding edges to a spanning tree `T` whose fundamental `T`-paths are pairwise edge-disjoint
yields a cactus graph. -/
theorem isCactus_of_tree_addEdges_disjoint_paths {T G : Graph α β}
    (hTG : T ≤ G) (hT : T.IsTree) [G.Loopless] (hV : V(G) = V(T))
    (hdisj : ∀ ⦃e₁ e₂ : β⦄ ⦃u₁ v₁ u₂ v₂ : α⦄,
      e₁ ∈ E(G) \ E(T) → e₂ ∈ E(G) \ E(T) → e₁ ≠ e₂ →
      G.IsLink e₁ u₁ v₁ → G.IsLink e₂ u₂ v₂ →
      ∀ (p₁ : T.Walk u₁ v₁) (p₂ : T.Walk u₂ v₂),
        p₁.IsPath → p₂.IsPath → Disjoint {f | f ∈ p₁.edges} {f | f ∈ p₂.edges}) :
    G.IsCactus := by
  rw [isCactus_iff_connected_and_pairwise_disjoint_isCircle]
  have hconn : G.Connected := connected_iff_forall_reachable.mpr
    ⟨hV ▸ hT.nonempty, fun x y hx hy ↦ (hT.connected.reachable (hV ▸ hx) (hV ▸ hy)).mono hTG⟩
  refine ⟨hconn, fun C₁ C₂ hC₁ hC₂ hCne ↦ ?_⟩
  obtain ⟨e₁, he₁E, u₁, v₁, huv₁, p₁, hp₁, rfl⟩ :=
    isCircle_eq_insert_edges_of_tree_addEdges_disjoint_paths hTG hT hV hdisj C₁ hC₁
  obtain ⟨e₂, he₂E, u₂, v₂, huv₂, p₂, hp₂, rfl⟩ :=
    isCircle_eq_insert_edges_of_tree_addEdges_disjoint_paths hTG hT hV hdisj C₂ hC₂
  have hene : e₁ ≠ e₂ := by
    rintro rfl
    rcases huv₁.eq_and_eq_or_eq_and_eq huv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨_, _, huniq⟩ := hT.existsUnique_isPath (hV ▸ huv₁.left_mem) (hV ▸ huv₁.right_mem)
      exact hCne (by rw [(huniq p₁ hp₁).trans (huniq p₂ hp₂).symm])
    · obtain ⟨_, _, huniq⟩ := hT.existsUnique_isPath (hV ▸ huv₁.left_mem) (hV ▸ huv₁.right_mem)
      have hp_eq := (huniq p₁ hp₁).trans (huniq p₂.reverse ((Walk.isPath_reverse p₂).mpr hp₂)).symm
      have hedg : {f | f ∈ p₁.edges} = {f | f ∈ p₂.edges} := by
        rw [hp_eq]; ext f; simp [Walk.edges_reverse]
      exact hCne (by rw [hedg])
  rw [disjoint_left]
  rintro f (rfl | hf₁) (rfl | hf₂)
  · exact hene rfl
  · exact he₁E.2 (p₂.edges_subset_edgeSet hf₂)
  · exact he₂E.2 (p₁.edges_subset_edgeSet hf₁)
  · exact disjoint_left.mp (hdisj he₁E he₂E hene huv₁ huv₂ p₁ p₂ hp₁ hp₂) hf₁ hf₂

end BlockSubgraphsAndCactus

/-! ### Concrete Positive and Negative Cactus Witnesses -/

section ConcreteWitnesses

/-- A singleton edgeless multigraph `Graph.noEdge {x} β` is a cactus graph. -/
theorem isCactus_noEdge_singleton {α : Type u} {β : Type v} (x : α) :
    (Graph.noEdge {x} β).IsCactus :=
  (isTree_noEdge_singleton x).isCactus

/-- The 2-vertex, 2-edge banana multigraph `Graph.banana (0 : Fin 2) 1 {0, 1}` is a circle
subgraph. -/
theorem isCircleSubgraph_banana_two :
    (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).IsCircleSubgraph := by
  let G : Graph (Fin 2) (Fin 2) := Graph.banana 0 1 {0, 1}
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hl0 : G.IsLink 0 0 1 := by simp [G]
  have hl1 : G.IsLink 1 1 0 := by simp [G]
  let c : G.Walk 0 0 := Walk.cons 0 hl0 hl1.toWalk
  have hc : c.IsCycle := (Walk.cons_isCycle_iff 0 hl0 hl1.toWalk).mpr
    ⟨hl1.isPath_toWalk_iff.mpr h01.symm, by simp⟩
  have hCE : {e | e ∈ c.edges} = E(G) := by
    ext e
    fin_cases e <;> simp [G, c]
  exact ⟨componentCount_eq_one_iff.mp (componentCount_banana (by simp)),
    isCircle_iff_exists_isCycle.mpr ⟨0, by simp, c, hc, hCE⟩⟩

/-- The 2-vertex, 2-edge banana multigraph `Graph.banana (0 : Fin 2) 1 {0, 1}` is a cactus graph
(a single 2-circle subgraph). -/
theorem isCactus_banana_two :
    (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).IsCactus :=
  isCircleSubgraph_banana_two.isCactus

/-- The 2-vertex, 3-edge banana multigraph `Graph.banana (0 : Fin 2) 1 {0, 1, 2}` is not a cactus
graph: it contains two distinct circles sharing edge `0`. -/
theorem not_isCactus_banana_three :
    ¬ (Graph.banana (0 : Fin 2) 1 ({0, 1, 2} : Set (Fin 3))).IsCactus := by
  let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 {0, 1, 2}
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [G, banana_isLoopAt] at hx
    exact h01 hx.2.2⟩
  rw [isCactus_iff_connected_and_pairwise_disjoint_isCircle]
  rintro ⟨-, hdisj⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hl0 : G.IsLink 0 0 1 := by simp [G]
  have hl1 : G.IsLink 1 1 0 := by simp [G]
  have hl2 : G.IsLink 2 1 0 := by simp [G]
  let c₁ : G.Walk 0 0 := Walk.cons 0 hl0 hl1.toWalk
  let c₂ : G.Walk 0 0 := Walk.cons 0 hl0 hl2.toWalk
  have hC₁ : G.IsCircle {e | e ∈ c₁.edges} := isCircle_iff_exists_isCycle.mpr
    ⟨0, by simp [G], c₁, (Walk.cons_isCycle_iff 0 hl0 hl1.toWalk).mpr
      ⟨hl1.isPath_toWalk_iff.mpr h01.symm, by simp⟩, rfl⟩
  have hC₂ : G.IsCircle {e | e ∈ c₂.edges} := isCircle_iff_exists_isCycle.mpr
    ⟨0, by simp [G], c₂, (Walk.cons_isCycle_iff 0 hl0 hl2.toWalk).mpr
      ⟨hl2.isPath_toWalk_iff.mpr h01.symm, by simp⟩, rfl⟩
  have hne : {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} := fun heq ↦ by
    have h2 : (2 : Fin 3) ∈ {e | e ∈ c₁.edges} := heq ▸ (by simp [c₂])
    simp [c₁] at h2
  exact disjoint_left.mp (hdisj _ _ hC₁ hC₂ hne)
    (show (0 : Fin 3) ∈ {e | e ∈ c₁.edges} by simp [c₁]) (by simp [c₂])

/-- The multigraph `Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))` corresponding to
`K₄` is not a cactus graph: it contains two distinct triangles sharing an edge. -/
theorem not_isCactus_ofSimpleGraph_completeGraph_four :
    ¬ (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).IsCactus := by
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    rw [← isLink_self_iff] at hx
    simp only [G, ofSimpleGraph_isLink] at hx
    have hadj : (SimpleGraph.completeGraph (Fin 4)).Adj x x := by simpa [hx.1] using hx.2
    exact (SimpleGraph.completeGraph (Fin 4)).irrefl hadj⟩
  rw [isCactus_iff_connected_and_pairwise_disjoint_isCircle]
  rintro ⟨-, hdisj⟩
  have hl01 : G.IsLink s(0, 1) 0 1 := by simp [G, ofSimpleGraph_isLink]
  have hl12 : G.IsLink s(1, 2) 1 2 := by simp [G, ofSimpleGraph_isLink]
  have hl20 : G.IsLink s(2, 0) 2 0 := by simp [G, ofSimpleGraph_isLink]
  have hl13 : G.IsLink s(1, 3) 1 3 := by simp [G, ofSimpleGraph_isLink]
  have hl30 : G.IsLink s(3, 0) 3 0 := by simp [G, ofSimpleGraph_isLink]
  let p₁ : G.Walk 1 0 := Walk.cons s(1, 2) hl12 hl20.toWalk
  let p₂ : G.Walk 1 0 := Walk.cons s(1, 3) hl13 hl30.toWalk
  let c₁ : G.Walk 0 0 := Walk.cons s(0, 1) hl01 p₁
  let c₂ : G.Walk 0 0 := Walk.cons s(0, 1) hl01 p₂
  have hC₁ : G.IsCircle {e | e ∈ c₁.edges} := isCircle_iff_exists_isCycle.mpr
    ⟨0, by simp [G], c₁, (Walk.cons_isCycle_iff s(0, 1) hl01 p₁).mpr
      ⟨by simp [p₁], by simp [p₁]⟩, rfl⟩
  have hC₂ : G.IsCircle {e | e ∈ c₂.edges} := isCircle_iff_exists_isCycle.mpr
    ⟨0, by simp [G], c₂, (Walk.cons_isCycle_iff s(0, 1) hl01 p₂).mpr
      ⟨by simp [p₂], by simp [p₂]⟩, rfl⟩
  have hne : {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} := fun heq ↦ by
    have hmem : s((1 : Fin 4), (3 : Fin 4)) ∈ {e | e ∈ c₁.edges} := heq ▸ (by simp [c₂, p₂])
    simp [c₁, p₁] at hmem
  exact disjoint_left.mp (hdisj _ _ hC₁ hC₂ hne)
    (show s((0 : Fin 4), (1 : Fin 4)) ∈ {e | e ∈ c₁.edges} by simp [c₁]) (by simp [c₂])

end ConcreteWitnesses

end Graph
