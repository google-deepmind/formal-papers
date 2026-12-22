/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.Graph.Connectivity.Bond
import TauCeti.Combinatorics.Graph.Connectivity.Menger.SetToSet

/-!
# Whitney's $3$-Connected Graphic Uniqueness Theorem

This module develops the graphic-connectivity bridge between multigraph vertex connectivity and
Tutte matroid connectivity, culminating in Whitney's uniqueness theorem for $3$-vertex-connected
loopless multigraphs: two loopless multigraphs without isolated vertices that have the same cycle
matroid, one of which is $3$-vertex-connected on at least four vertices, are isomorphic via a
vertex bijection preserving the link relation of every edge.

## Main declarations

- `Graph.IsLooplessThreeConn`, `Graph.isLooplessThreeConn_def`, `Graph.isLooplessThreeConn_iff`,
  `Graph.IsLooplessThreeConn.loopless`, `Graph.IsLooplessThreeConn.four_le_ncard_vertexSet`,
  `Graph.IsLooplessThreeConn.isVertexConnected_three`, `Graph.IsLooplessThreeConn.connected`,
  `Graph.IsLooplessThreeConn.three_le_degree`, `Graph.IsLooplessThreeConn.incidenceSet_nonempty`,
  `Graph.IsLooplessThreeConn.incidenceSet_ne_of_ne`: loopless $3$-vertex-connected multigraphs on
  at least four vertices and their minimum-degree and vertex-star separation properties.
- `Graph.connected_cycleMatroid_of_isVertexConnected_two`: every finite loopless
  $2$-vertex-connected multigraph has a connected (`2`-connected) cycle matroid.
- `Graph.IsLooplessThreeConn.isCocircuit_and_connected_delete_iff`: non-separating cocircuits of
  the cycle matroid of a finite loopless $3$-vertex-connected multigraph are precisely the vertex
  incidence stars `G.incidenceSet v`.
- `Graph.threeConnected_cycleMatroid_of_simple_threeConn`: the cycle matroid of a finite simple
  $3$-vertex-connected graph on at least four vertices is Tutte $3$-connected.
- `Graph.IsLooplessThreeConn.graph_iso_of_cycleMatroid_eq`: Whitney's uniqueness theorem for
  loopless $3$-vertex-connected multigraphs (allowing parallel edges).
-/

@[expose] public section

open Set Function
open scoped Graph Matroid

namespace Graph

/-! ### 1. Loopless $3$-Vertex-Connected Multigraphs and Vertex Stars -/

section LooplessThreeConn

variable {α β : Type*} {G : Graph α β}

private lemma le_encard_neighborSet_of_isVertexConnected {k : ℕ} (hk : G.IsVertexConnected k)
    {v : α} (hv : v ∈ V(G)) :
    (k : ℕ∞) ≤ {w : V(G) | G.toSimpleGraph.Adj ⟨v, hv⟩ w}.encard := by
  by_contra hlt
  push Not at hlt
  set N : Set V(G) := {w : V(G) | G.toSimpleGraph.Adj ⟨v, hv⟩ w}
  have hlt_card : (insert (⟨v, hv⟩ : V(G)) N).encard < ENat.card V(G) := by
    have h1 : (insert (⟨v, hv⟩ : V(G)) N).encard ≤ N.encard + 1 := encard_insert_le _ _
    have h2 : N.encard + 1 ≤ (k : ℕ∞) := Order.add_one_le_of_lt hlt
    have h3 : (k : ℕ∞) < (k : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self k
    exact (h1.trans h2).trans_lt (h3.trans_le hk.add_one_le_card)
  have hne_univ : insert (⟨v, hv⟩ : V(G)) N ≠ univ := fun hEq ↦ by
    rw [hEq, encard_univ] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨u, hu⟩ := (ne_univ_iff_exists_notMem _).mp hne_univ
  simp only [mem_insert_iff, not_or] at hu
  have hvN : (⟨v, hv⟩ : V(G)) ∉ N := fun h ↦ G.toSimpleGraph.irrefl h
  obtain ⟨p⟩ := SimpleGraph.isVertexReachable_def.mp (hk.isVertexReachable ⟨v, hv⟩ u) hlt hvN hu.2
  cases p with
  | nil => exact hu.1 rfl
  | @cons _ w _ hadj _ =>
    exact w.property hadj

private lemma le_encard_incidenceSet_of_isVertexConnected {k : ℕ} (hk : G.IsVertexConnected k)
    {v : α} (hv : v ∈ V(G)) : (k : ℕ∞) ≤ (G.incidenceSet v).encard := by
  set N : Set V(G) := {w : V(G) | G.toSimpleGraph.Adj ⟨v, hv⟩ w}
  have hN : (k : ℕ∞) ≤ N.encard := le_encard_neighborSet_of_isVertexConnected hk hv
  have hex : ∀ w : N, ∃ e : β, G.IsLink e v w.val.val := fun w ↦
    ((G.toSimpleGraph_adj ⟨v, hv⟩ w.val).mp w.property).2
  choose f hf using hex
  let g : N → G.incidenceSet v := fun w ↦ ⟨f w, (hf w).inc_left⟩
  have hginj : Injective g := fun w₁ w₂ hEq ↦ by
    have hfEq : f w₁ = f w₂ := congrArg Subtype.val hEq
    have h1 := hf w₁
    rw [hfEq] at h1
    exact Subtype.ext (Subtype.ext (h1.right_unique (hf w₂)))
  calc
    (k : ℕ∞) ≤ N.encard := hN
    _ = ENat.card N := (ENat.card_coe_set_eq N).symm
    _ ≤ ENat.card (G.incidenceSet v) := ENat.card_le_card_of_injective hginj
    _ = (G.incidenceSet v).encard := ENat.card_coe_set_eq (G.incidenceSet v)

/-- A multigraph `G` is loopless and `3`-vertex-connected on at least `4` vertices. -/
def IsLooplessThreeConn (G : Graph α β) : Prop :=
  G.Loopless ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3

/-- Unfolded definition of `Graph.IsLooplessThreeConn`. -/
theorem isLooplessThreeConn_def (G : Graph α β) :
    G.IsLooplessThreeConn = (G.Loopless ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3) := rfl

/-- Characterization of `Graph.IsLooplessThreeConn`. -/
@[simp] theorem isLooplessThreeConn_iff :
    G.IsLooplessThreeConn ↔ G.Loopless ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3 := Iff.rfl

/-- Every loopless `3`-vertex-connected multigraph is loopless. -/
lemma IsLooplessThreeConn.loopless (hG : G.IsLooplessThreeConn) : G.Loopless := hG.1

/-- Every loopless `3`-vertex-connected multigraph has at least `4` actual vertices. -/
lemma IsLooplessThreeConn.four_le_ncard_vertexSet (hG : G.IsLooplessThreeConn) :
    4 ≤ V(G).ncard := hG.2.1

/-- Every loopless `3`-vertex-connected multigraph is `3`-vertex-connected. -/
lemma IsLooplessThreeConn.isVertexConnected_three (hG : G.IsLooplessThreeConn) :
    G.IsVertexConnected 3 := hG.2.2

/-- Every loopless `3`-vertex-connected multigraph is connected. -/
lemma IsLooplessThreeConn.connected (hG : G.IsLooplessThreeConn) : G.Connected :=
  hG.isVertexConnected_three.connected (by decide)

/-- Every vertex of a finite-edge loopless `3`-vertex-connected multigraph has degree at least
`3`. -/
lemma IsLooplessThreeConn.three_le_degree [Finite E(G)] (hG : G.IsLooplessThreeConn)
    {v : α} (hv : v ∈ V(G)) : 3 ≤ G.degree v := by
  have := hG.loopless
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have h3 := le_encard_incidenceSet_of_isVertexConnected hG.isVertexConnected_three hv
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
  rw [← hfin.cast_ncard_eq] at h3
  exact_mod_cast h3

/-- Every actual vertex of a loopless `3`-vertex-connected multigraph has a nonempty incidence
star. -/
lemma IsLooplessThreeConn.incidenceSet_nonempty (hG : G.IsLooplessThreeConn)
    {v : α} (hv : v ∈ V(G)) : (G.incidenceSet v).Nonempty := by
  have h3 := le_encard_incidenceSet_of_isVertexConnected hG.isVertexConnected_three hv
  refine ne_empty_iff_nonempty.mp fun hemp ↦ ?_
  rw [hemp, encard_empty] at h3
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 0)) h3

/-- Distinct actual vertices of a loopless `3`-vertex-connected multigraph have distinct incidence
stars. -/
lemma IsLooplessThreeConn.incidenceSet_ne_of_ne (hG : G.IsLooplessThreeConn)
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (huv : u ≠ v) :
    G.incidenceSet u ≠ G.incidenceSet v := by
  intro hEq
  have hsub : {w : V(G) | G.toSimpleGraph.Adj ⟨u, hu⟩ w} ⊆ ({⟨v, hv⟩} : Set V(G)) := by
    intro w hw
    obtain ⟨_, e, he⟩ := (G.toSimpleGraph_adj ⟨u, hu⟩ w).mp hw
    have hev : G.Inc e v := by
      have : e ∈ G.incidenceSet v := hEq ▸ (G.mem_incidenceSet u e).mpr he.inc_left
      exact (G.mem_incidenceSet v e).mp this
    rcases hev.eq_or_eq_of_isLink he with hvu | hvw
    · exact (huv hvu.symm).elim
    · exact mem_singleton_iff.mpr (Subtype.ext hvw.symm)
  have h3 := le_encard_neighborSet_of_isVertexConnected hG.isVertexConnected_three hu
  have hle : ({w : V(G) | G.toSimpleGraph.Adj ⟨u, hu⟩ w}).encard ≤ 1 :=
    (encard_le_encard hsub).trans (by rw [encard_singleton])
  have h31 : (3 : ℕ∞) ≤ 1 := h3.trans hle
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 1)) h31

end LooplessThreeConn

/-! ### 2. Connectedness of the Cycle Matroid for $2$-Vertex-Connected Graphs -/

section TwoConnectedCycleMatroid

/-- Every finite loopless `2`-vertex-connected multigraph has a connected (`2`-connected) cycle
matroid. -/
theorem connected_cycleMatroid_of_isVertexConnected_two {α β : Type*} {G : Graph α β}
    [Finite V(G)] (hl : G.Loopless) (h2 : G.IsVertexConnected 2) :
    G.cycleMatroid.Connected := by
  classical
  refine Matroid.connected_of_forall_circuitRel fun e heE f hfE ↦ ?_
  by_cases hef : e = f
  · subst hef; exact Matroid.circuitRel_refl heE
  rw [Graph.cycleMatroid_ground] at heE hfE
  obtain ⟨u₁, v₁, he⟩ := G.exists_isLink_of_mem_edgeSet heE
  obtain ⟨u₂, v₂, hf⟩ := G.exists_isLink_of_mem_edgeSet hfE
  have huv₁ : u₁ ≠ v₁ := he.ne
  have huv₂ : u₂ ≠ v₂ := hf.ne
  let A : Finset α := {u₁, v₁}
  let B : Finset α := {u₂, v₂}
  have hAV : (A : Set α) ⊆ V(G) := by
    intro x hx
    simp only [A, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    exact hx.elim (fun h ↦ h ▸ he.left_mem) (fun h ↦ h ▸ he.right_mem)
  have hBV : (B : Set α) ⊆ V(G) := by
    intro x hx
    simp only [B, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    exact hx.elim (fun h ↦ h ▸ hf.left_mem) (fun h ↦ h ▸ hf.right_mem)
  have hmenger : ∀ X : Finset α, X.card < 2 →
      ∃ a ∈ A, ∃ b ∈ B, (G.deleteVerts (X : Set α)).Reachable a b := by
    intro X hX
    have hA_not : ¬ A ⊆ X := fun hsub ↦ by
      have hcard : 2 ≤ X.card := by
        calc
          2 = A.card := (Finset.card_pair huv₁).symm
          _ ≤ X.card := Finset.card_le_card hsub
      omega
    have hB_not : ¬ B ⊆ X := fun hsub ↦ by
      have hcard : 2 ≤ X.card := by
        calc
          2 = B.card := (Finset.card_pair huv₂).symm
          _ ≤ X.card := Finset.card_le_card hsub
      omega
    obtain ⟨a, haA, haX⟩ := Finset.not_subset.mp hA_not
    obtain ⟨b, hbB, hbX⟩ := Finset.not_subset.mp hB_not
    refine ⟨a, haA, b, hbB, ?_⟩
    have hreach := Graph.isVertexReachable_iff.mp
      (h2.isVertexReachable ⟨a, hAV haA⟩ ⟨b, hBV hbB⟩)
    have hXenc : ((X : Set α)).encard < (2 : ℕ) := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast hX
    exact hreach hXenc (by simpa using haX) (by simpa using hbX)
  obtain ⟨a, b, P, ha, hb, hpath, -, hdisj⟩ :=
    (G.forall_exists_reachable_deleteVerts_iff_exists_paths A B hAV hBV 2).mp hmenger
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsupp : (P 0).support.Disjoint (P 1).support := hdisj h01
  have ha_ne : a 0 ≠ a 1 := fun hEq ↦
    hsupp (P 0).start_mem_support (by rw [hEq]; exact (P 1).start_mem_support)
  have hb_ne : b 0 ≠ b 1 := fun hEq ↦
    hsupp (P 0).end_mem_support (by rw [hEq]; exact (P 1).end_mem_support)
  have he' : G.IsLink e (a 0) (a 1) := by
    have h0 := ha 0; have h1 := ha 1
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (ha_ne (h0.trans h1.symm)).elim
    · rwa [h0, h1]
    · rwa [h0, h1, isLink_comm]
    · exact (ha_ne (h0.trans h1.symm)).elim
  have hf' : G.IsLink f (b 0) (b 1) := by
    have h0 := hb 0; have h1 := hb 1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hb_ne (h0.trans h1.symm)).elim
    · rwa [h0, h1]
    · rwa [h0, h1, isLink_comm]
    · exact (hb_ne (h0.trans h1.symm)).elim
  let w₁ : G.Walk (a 0) (b 1) := Walk.cons e he' (P 1)
  let w₂ : G.Walk (b 1) (a 0) := Walk.cons f hf'.symm (P 0).reverse
  have hw₁ : w₁.IsPath := (Walk.isPath_cons e he' (P 1)).mpr
    ⟨hpath 1, fun hmem ↦ hsupp (P 0).start_mem_support hmem⟩
  have hw₂ : w₂.IsPath := (Walk.isPath_cons f hf'.symm (P 0).reverse).mpr
    ⟨(Walk.isPath_reverse (P 0)).mpr (hpath 0), fun hmem ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hsupp hmem (P 1).end_mem_support⟩
  have htail : w₁.support.tail.Disjoint w₂.support.tail := by
    intro x hx1 hx2
    simp only [w₁, w₂, Walk.support_cons, List.tail_cons, Walk.support_reverse,
      List.mem_reverse] at hx1 hx2
    exact hsupp hx2 hx1
  have hedges : w₁.edges.Disjoint w₂.edges := by
    intro g hg1 hg2
    simp only [w₁, w₂, Walk.edges_cons, Walk.edges_reverse, List.mem_cons,
      List.mem_reverse] at hg1 hg2
    rcases hg1 with rfl | hg1 <;> rcases hg2 with rfl | hg2
    · exact hef rfl
    · exact hsupp ((P 0).mem_support_of_isLink_of_mem_edges he'.symm hg2) (P 1).start_mem_support
    · exact hsupp (P 0).end_mem_support ((P 1).mem_support_of_isLink_of_mem_edges hf' hg1)
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet ((P 1).edges_subset_edgeSet hg1)
      exact hsupp ((P 0).mem_support_of_isLink_of_mem_edges hxy hg2)
        ((P 1).mem_support_of_isLink_of_mem_edges hxy hg1)
  have hcyc : (w₁.append w₂).IsCycle :=
    hw₁.isCycle_append hw₂ htail hedges (Or.inl (by simp [w₁]))
  have hcirc : G.cycleMatroid.IsCircuit {g | g ∈ (w₁.append w₂).edges} :=
    G.cycleMatroid_isCircuit_iff.mpr ⟨a 0, he'.left_mem, w₁.append w₂, hcyc, rfl⟩
  exact hcirc.circuitRel (by simp [w₁]) (by simp [w₂])

end TwoConnectedCycleMatroid

/-! ### 3. Non-Separating Cocircuits as Vertex Incidence Stars -/

section NonSeparatingCocircuits

variable {α β : Type*} {G H : Graph α β}

private lemma edgeCut_singleton_eq_incidenceSet [G.Loopless] (v : α) :
    G.edgeCut {v} = G.incidenceSet v := by
  ext e
  simp only [mem_edgeCut_iff, mem_singleton_iff, mem_incidenceSet]
  constructor
  · rintro ⟨x, y, hxy, rfl, -⟩
    exact hxy.inc_left
  · rintro ⟨y, hvy⟩
    exact ⟨v, y, hvy, rfl, hvy.ne.symm⟩

private lemma cycleMatroid_eq_of_le_of_edgeSet_eq (hHG : H ≤ G) (hE : E(H) = E(G)) :
    H.cycleMatroid = G.cycleMatroid := by
  refine Matroid.ext_indep (by simp [hE]) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground] at hIE
  have hIG : I ⊆ E(G) := hE ▸ hIE
  rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, and_iff_right hIE,
    and_iff_right hIG]
  have hle : H.restrict I ≤ G.restrict I := restrict_mono_left hHG I
  refine ⟨fun hFH ↦ isForest_def.mpr fun u p hp ↦ ?_, fun hFG ↦ hFG.anti hle⟩
  have hpH : ∀ e, e ∈ p.edges → e ∈ E(H.restrict I) := fun e he ↦ by
    have hmem := p.edges_subset_edgeSet he
    rw [edgeSet_restrict] at hmem ⊢
    exact ⟨hE.symm ▸ hmem.1, hmem.2⟩
  exact isForest_def.mp hFH (p.transfer hle hpH) ((Walk.isCycle_transfer hle p hpH).mpr hp)

private lemma deleteVerts_deleteVerts_eq (G : Graph α β) (X Y : Set α) :
    (G.deleteVerts X).deleteVerts Y = G.deleteVerts (X ∪ Y) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [deleteVerts_isLink, mem_union, not_or]
  tauto

private lemma deleteVerts_singleton_isVertexConnected_two [Finite V(G)]
    (hG : G.IsLooplessThreeConn) {v : α} (hv : v ∈ V(G)) :
    (G.deleteVerts {v}).IsVertexConnected 2 := by
  refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩
  · have hVfin : V(G).Finite := Set.toFinite V(G)
    have hcard : (V(G) \ {v}).ncard + 1 = V(G).ncard := by
      have h1 := ncard_insert_of_notMem (by simp : v ∉ V(G) \ {v}) hVfin.sdiff
      rw [insert_sdiff_singleton, insert_eq_of_mem hv] at h1
      exact h1.symm
    have h3 : 3 ≤ V(G.deleteVerts {v}).ncard := by
      rw [vertexSet_deleteVerts]
      have h4 := hG.four_le_ncard_vertexSet
      omega
    have hfin' : Finite V(G.deleteVerts {v}) := by
      rw [vertexSet_deleteVerts]; exact hVfin.sdiff.to_subtype
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast h3
  · change (G.deleteVerts {v}).IsVertexReachable 2 s t
    rw [Graph.isVertexReachable_iff]
    intro X hX hs ht
    rw [deleteVerts_deleteVerts_eq, singleton_union]
    have hXins : (insert v X).encard < (3 : ℕ) := by
      have hle : (insert v X).encard ≤ X.encard + 1 := encard_insert_le X v
      have hlt : X.encard + 1 < (2 : ℕ∞) + 1 :=
        (ENat.add_lt_add_iff_right ENat.one_ne_top).mpr (by simpa using hX)
      have h23 : (2 : ℕ∞) + 1 = (3 : ℕ) := by norm_num
      exact hle.trans_lt (h23 ▸ hlt)
    have hsG : s.val ∈ V(G) ∧ s.val ≠ v := by simpa [vertexSet_deleteVerts] using s.property
    have htG : t.val ∈ V(G) ∧ t.val ≠ v := by simpa [vertexSet_deleteVerts] using t.property
    exact Graph.isVertexReachable_iff.mp
      (hG.isVertexConnected_three.isVertexReachable ⟨s.val, hsG.1⟩ ⟨t.val, htG.1⟩)
      hXins (by simp [hsG.2, hs]) (by simp [htG.2, ht])

private lemma deleteVerts_singleton_cycleMatroid_eq (G : Graph α β) (v : α) :
    (G.deleteVerts {v}).cycleMatroid = G.cycleMatroid ＼ G.incidenceSet v := by
  rw [← G.cycleMatroid_deleteEdges (G.incidenceSet v)]
  refine cycleMatroid_eq_of_le_of_edgeSet_eq ?_ ?_
  · refine ⟨by simp, fun e x y hxy ↦ ?_⟩
    rw [deleteVerts_isLink, mem_singleton_iff, mem_singleton_iff] at hxy
    rw [deleteEdges_isLink, mem_incidenceSet]
    exact ⟨hxy.1, fun hinc ↦ (hinc.eq_or_eq_of_isLink hxy.1).elim
      (fun h ↦ hxy.2.1 h.symm) (fun h ↦ hxy.2.2 h.symm)⟩
  · ext e
    simp only [edgeSet_deleteVerts, mem_singleton_iff, mem_ofPred_eq, edgeSet_deleteEdges,
      mem_sdiff, mem_incidenceSet]
    constructor
    · rintro ⟨x, y, hxy, hxv, hyv⟩
      exact ⟨hxy.edge_mem, fun hinc ↦ (hinc.eq_or_eq_of_isLink hxy).elim
        (fun h ↦ hxv h.symm) (fun h ↦ hyv h.symm)⟩
    · rintro ⟨heE, hnot⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
      exact ⟨x, y, hxy, fun hxv ↦ hnot (hxv ▸ hxy.inc_left),
        fun hyv ↦ hnot (hyv ▸ hxy.inc_right)⟩

private lemma edgeSet_induce_nonempty_of_connected_two_le {S : Set α}
    (hSc : (G.induce S).Connected) (hSfin : S.Finite) (h2 : 2 ≤ S.ncard) :
    E(G.induce S).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hSfin).mp (by omega : 1 < S.ncard)
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hSc.reachable (by simpa using ha) (by simpa using hb))
  cases p with
  | nil => exact (hab rfl).elim
  | cons e he _ => exact ⟨e, he.edge_mem⟩

private lemma isSeparator_edgeSet_induce_of_delete_edgeCut {S : Set α} :
    ((G.deleteEdges (G.edgeCut S)).cycleMatroid).IsSeparator E(G.induce S) := by
  let H := G.deleteEdges (G.edgeCut S)
  have hsub : E(G.induce S) ⊆ E(H) := by
    rintro e ⟨x, y, hxy, hxS, hyS⟩
    refine ⟨hxy.edge_mem, fun hcut ↦ ?_⟩
    rcases hxy.mem_edgeCut_iff.mp hcut with ⟨_, hy⟩ | ⟨_, hx⟩
    · exact hy hyS
    · exact hx hxS
  have hcutH : H.edgeCut S = ∅ := by simp [H]
  have hcutHc : H.edgeCut (V(H) \ S) = ∅ := by rw [edgeCut_vertexSet_diff, hcutH]
  refine Matroid.isSeparator_iff_forall_isCircuit.mpr
    ⟨by rwa [Graph.cycleMatroid_ground], fun C hC ↦ ?_⟩
  obtain ⟨u, huH, p, -, rfl⟩ := H.cycleMatroid_isCircuit_iff.mp hC
  by_cases huS : u ∈ S
  · refine Or.inl fun e he ↦ ?_
    obtain ⟨a, b, hab, q, -, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he
    have haS : a ∈ S := (q.reachable huH).mem_of_edgeCut_eq_empty hcutH huS
    have hbS : b ∈ S := ((q.reachable huH).trans hab.reachable).mem_of_edgeCut_eq_empty hcutH huS
    exact ⟨a, b, (deleteEdges_isLink ..).mp hab |>.1, haS, hbS⟩
  · refine Or.inr (disjoint_left.mpr fun e he heS ↦ ?_)
    obtain ⟨a, b, hab, q, -, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he
    have haT : a ∈ V(H) \ S := (q.reachable huH).mem_of_edgeCut_eq_empty hcutHc ⟨huH, huS⟩
    obtain ⟨x, y, hxy, hxS, hyS⟩ := heS
    have habG : G.IsLink e a b := ((deleteEdges_isLink ..).mp hab).1
    rcases habG.left_eq_or_eq hxy with rfl | rfl
    · exact haT.2 hxS
    · exact haT.2 hyS

/-- **Non-separating cocircuits of a loopless $3$-vertex-connected multigraph**: a subset `K` is
a cocircuit of `G.cycleMatroid` whose deletion remains connected if and only if `K` is the
incidence star `G.incidenceSet v` of some actual vertex `v ∈ V(G)`. -/
theorem IsLooplessThreeConn.isCocircuit_and_connected_delete_iff {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.IsLooplessThreeConn) {K : Set β} :
    G.cycleMatroid.IsCocircuit K ∧ (G.cycleMatroid ＼ K).Connected ↔
      ∃ v ∈ V(G), K = G.incidenceSet v := by
  have := hG.loopless
  constructor
  · rintro ⟨hK, hconn⟩
    have hB : G.IsBond K := G.cycleMatroid_isCocircuit_iff.mp hK
    obtain ⟨S₀, rfl⟩ := isEdgeCut_iff.mp hB.isEdgeCut
    let S : Set α := S₀ ∩ V(G)
    have hcut_eq : G.edgeCut S = G.edgeCut S₀ := by
      ext e
      simp only [mem_edgeCut_iff, S, mem_inter_iff]
      constructor
      · rintro ⟨x, y, hxy, ⟨hx, _⟩, hy⟩
        exact ⟨x, y, hxy, hx, fun hy0 ↦ hy ⟨hy0, hxy.right_mem⟩⟩
      · rintro ⟨x, y, hxy, hx, hy⟩
        exact ⟨x, y, hxy, ⟨hx, hxy.left_mem⟩, fun ⟨hy0, _⟩ ↦ hy hy0⟩
    rw [← hcut_eq] at hB hconn ⊢
    have hSV : S ⊆ V(G) := inter_subset_right
    obtain ⟨hSc, hTc⟩ := (hG.connected.isBond_edgeCut_iff hSV).mp hB
    let T : Set α := V(G) \ S
    have hVfin : V(G).Finite := Set.toFinite V(G)
    have hSfin : S.Finite := hVfin.subset hSV
    have hTfin : T.Finite := hVfin.sdiff
    have hSpos : 1 ≤ S.ncard :=
      Nat.one_le_iff_ne_zero.mpr ((ncard_pos hSfin).mpr hSc.nonempty).ne'
    have hTpos : 1 ≤ T.ncard :=
      Nat.one_le_iff_ne_zero.mpr ((ncard_pos hTfin).mpr hTc.nonempty).ne'
    have h1 : S.ncard = 1 ∨ T.ncard = 1 := by
      by_contra hnot
      push Not at hnot
      have hS2 : 2 ≤ S.ncard := by omega
      have hT2 : 2 ≤ T.ncard := by omega
      have hXne : E(G.induce S).Nonempty :=
        edgeSet_induce_nonempty_of_connected_two_le hSc hSfin hS2
      have hYne : E(G.induce T).Nonempty :=
        edgeSet_induce_nonempty_of_connected_two_le hTc hTfin hT2
      have hHconn : (G.deleteEdges (G.edgeCut S)).cycleMatroid.Connected := by
        rwa [G.cycleMatroid_deleteEdges]
      have hsep : (G.deleteEdges (G.edgeCut S)).cycleMatroid.IsSeparator E(G.induce S) :=
        isSeparator_edgeSet_induce_of_delete_edgeCut
      rcases hsep.eq_empty_or_eq_ground with hemp | hgr
      · exact hXne.ne_empty hemp
      · obtain ⟨e, heT⟩ := hYne
        obtain ⟨x, y, hxy, hxT, hyT⟩ := heT
        have heH : e ∈ (G.deleteEdges (G.edgeCut S)).cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground, edgeSet_deleteEdges]
          refine ⟨hxy.edge_mem, fun hcut ↦ ?_⟩
          rcases hxy.mem_edgeCut_iff.mp hcut with ⟨hxS, _⟩ | ⟨hyS, _⟩
          · exact hxT.2 hxS
          · exact hyT.2 hyS
        rw [← hgr] at heH
        obtain ⟨a, b, hab, haS, hbS⟩ := heH
        rcases hxy.left_eq_or_eq hab with rfl | rfl
        · exact hxT.2 haS
        · exact hxT.2 hbS
    rcases h1 with hS1 | hT1
    · obtain ⟨v, hvEq⟩ := ncard_eq_one.mp hS1
      refine ⟨v, hSV (hvEq ▸ mem_singleton v), ?_⟩
      rw [hvEq, edgeCut_singleton_eq_incidenceSet]
    · obtain ⟨v, hvEq⟩ := ncard_eq_one.mp hT1
      have hvT : v ∈ T := hvEq ▸ mem_singleton v
      refine ⟨v, hvT.1, ?_⟩
      rw [← G.edgeCut_vertexSet_diff (S := S), show V(G) \ S = T from rfl, hvEq,
        edgeCut_singleton_eq_incidenceSet]
  · rintro ⟨v, hv, rfl⟩
    have hdel2 : (G.deleteVerts {v}).IsVertexConnected 2 :=
      deleteVerts_singleton_isVertexConnected_two hG hv
    have hdel_finV : Finite V(G.deleteVerts {v}) :=
      ((Set.toFinite V(G)).subset deleteVerts_le.vertexSet_mono).to_subtype
    have hdel_finE : Finite E(G.deleteVerts {v}) :=
      ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
    have hind_eq : G.induce (V(G) \ {v}) = G.deleteVerts {v} := by
      refine Graph.ext (by simp) fun e x y ↦ ?_
      simp only [induce_isLink, deleteVerts_isLink, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨h, ⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ ⟨h, hx, hy⟩,
        fun ⟨h, hx, hy⟩ ↦ ⟨h, ⟨h.left_mem, hx⟩, ⟨h.right_mem, hy⟩⟩⟩
    refine ⟨?_, ?_⟩
    · rw [G.cycleMatroid_isCocircuit_iff, ← edgeCut_singleton_eq_incidenceSet v]
      refine (hG.connected.isBond_edgeCut_iff (singleton_subset_iff.mpr hv)).mpr ?_
      refine ⟨connected_of_vertexSet_eq_singleton (vertexSet_induce G {v}), ?_⟩
      rw [hind_eq]
      exact hdel2.connected (by decide)
    · rw [← deleteVerts_singleton_cycleMatroid_eq G v]
      exact connected_cycleMatroid_of_isVertexConnected_two (hG.loopless.anti deleteVerts_le) hdel2

end NonSeparatingCocircuits

/-! ### 4. Tutte $3$-Connectivity of Simple $3$-Vertex-Connected Graphs -/

section SimpleThreeConnected

variable {α β : Type*} {G : Graph α β}

private lemma rk_cycleMatroid_add_componentCount_induce [Finite V(G)] {X : Set β} (hXE : X ⊆ E(G))
    {W : Set α} (hWV : W ⊆ V(G))
    (hinc : ∀ e ∈ X, ∀ v : α, G.Inc e v → v ∈ W) :
    G.cycleMatroid.rk X + ((G.restrict X).induce W).componentCount = W.ncard := by
  let H := (G.restrict X).induce W
  have hle : H ≤ G.restrict X := (G.restrict X).induce_le (by simpa using hWV)
  have hEH : E(H) = E(G.restrict X) := by
    ext e
    simp only [H, edgeSet_induce, restrict_isLink, mem_ofPred_eq, edgeSet_restrict, mem_inter_iff]
    constructor
    · rintro ⟨x, y, ⟨heX, hxy⟩, -, -⟩; exact ⟨hxy.edge_mem, heX⟩
    · rintro ⟨heE, heX⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
      exact ⟨x, y, ⟨heX, hxy⟩, hinc e heX x hxy.inc_left, hinc e heX y hxy.inc_right⟩
  have hmat : H.cycleMatroid = G.cycleMatroid ↾ X :=
    (cycleMatroid_eq_of_le_of_edgeSet_eq hle hEH).trans (G.cycleMatroid_restrict hXE)
  have hfinV : Finite V(H) := ((Set.toFinite V(G)).subset hWV).to_subtype
  have hcard := H.cycleMatroid_rank_add_componentCount
  have hrk : H.cycleMatroid.rank = G.cycleMatroid.rk X := by
    rw [hmat, ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl]
  rw [hrk, vertexSet_induce] at hcard
  exact hcard

private lemma ncard_le_one_of_simple_endpoints_subset_two [G.Simple] {Y : Set β} (hYE : Y ⊆ E(G))
    {W : Set α} (hW2 : W.ncard = 2) (hinc : ∀ e ∈ Y, ∀ v, G.Inc e v → v ∈ W) :
    Y.ncard ≤ 1 := by
  obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hW2
  have hsub : Y.Subsingleton := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨x₁, y₁, h₁⟩ := G.exists_isLink_of_mem_edgeSet (hYE he₁)
    obtain ⟨x₂, y₂, h₂⟩ := G.exists_isLink_of_mem_edgeSet (hYE he₂)
    have hlink₁ : G.IsLink e₁ u v := by
      have hx₁ := hinc e₁ he₁ x₁ h₁.inc_left
      have hy₁ := hinc e₁ he₁ y₁ h₁.inc_right
      simp only [mem_insert_iff, mem_singleton_iff] at hx₁ hy₁
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
      · exact (h₁.ne rfl).elim
      · exact h₁
      · exact h₁.symm
      · exact (h₁.ne rfl).elim
    have hlink₂ : G.IsLink e₂ u v := by
      have hx₂ := hinc e₂ he₂ x₂ h₂.inc_left
      have hy₂ := hinc e₂ he₂ y₂ h₂.inc_right
      simp only [mem_insert_iff, mem_singleton_iff] at hx₂ hy₂
      rcases hx₂ with rfl | rfl <;> rcases hy₂ with rfl | rfl
      · exact (h₂.ne rfl).elim
      · exact h₂
      · exact h₂.symm
      · exact (h₂.ne rfl).elim
    exact hlink₁.eq hlink₂
  rcases hsub.eq_empty_or_singleton with rfl | ⟨e, rfl⟩ <;> simp

private lemma component_inter_ge_two_and_eq_two [Finite V(G)] [G.Simple]
    (h3 : G.IsVertexConnected 3) {X : Set β} (hY2 : 2 ≤ (E(G) \ X).ncard) :
    let Y := E(G) \ X
    let VX := {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}
    let VY := {v ∈ V(G) | ∃ e ∈ Y, G.Inc e v}
    let HX := (G.restrict X).induce VX
    (∀ C : HX.ConnectedComponent, 2 ≤ (V(C.val) ∩ VY).ncard) ∧
    (∀ C : HX.ConnectedComponent, (V(C.val) ∩ VY).ncard = 2 → V(C.val).ncard = 2) := by
  intro Y VX VY HX
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hC_ge_two : ∀ C : HX.ConnectedComponent, 2 ≤ V(C.val).ncard := fun C ↦ by
    obtain ⟨u, huC⟩ := C.property.nonempty
    have huVX : u ∈ VX := C.property.le.vertexSet_mono huC
    have huVX' := huVX
    obtain ⟨-, e, heX, w, huw⟩ := huVX'
    have hwVX : w ∈ VX := ⟨huw.right_mem, e, heX, huw.inc_right⟩
    have hlinkHX : HX.IsLink e u w :=
      (induce_isLink ..).mpr ⟨(restrict_isLink ..).mpr ⟨heX, huw⟩, huVX, hwVX⟩
    have hwC : w ∈ V(C.val) := (C.property.isClosedSubgraph.mem_iff_of_isLink hlinkHX).mp huC
    have hsub : ({u, w} : Set α) ⊆ V(C.val) := pair_subset huC hwC
    rw [← ncard_pair huw.ne]
    exact ncard_le_ncard hsub
      (hVfin.subset (C.property.le.vertexSet_mono.trans fun _ (h : _ ∈ VX) ↦ h.1))
  have hsep_ge_three : ∀ C : HX.ConnectedComponent,
      (V(C.val) \ VY).Nonempty → (V(G) \ V(C.val)).Nonempty → 3 ≤ (V(C.val) ∩ VY).ncard := by
    intro C ⟨a, haC, haVY⟩ ⟨b, hbG, hbC⟩
    let T : Set α := V(C.val) ∩ VY
    have hTfin : T.Finite := hVfin.subset (inter_subset_right.trans fun _ (h : _ ∈ VY) ↦ h.1)
    have hno_step : ∀ {x y : α} {e : β}, x ∈ V(C.val) \ VY → (G.deleteVerts T).IsLink e x y →
        y ∈ V(C.val) \ VY := by
      intro x y e ⟨hxC, hxVY⟩ hxy
      rw [deleteVerts_isLink] at hxy
      obtain ⟨hxyG, -, hyT⟩ := hxy
      have heX : e ∈ X := by
        by_contra heX
        exact hxVY ⟨hxyG.left_mem, e, ⟨hxyG.edge_mem, heX⟩, hxyG.inc_left⟩
      have hxVX : x ∈ VX := C.property.le.vertexSet_mono hxC
      have hyVX : y ∈ VX := ⟨hxyG.right_mem, e, heX, hxyG.inc_right⟩
      have hlinkHX : HX.IsLink e x y :=
        (induce_isLink ..).mpr ⟨(restrict_isLink ..).mpr ⟨heX, hxyG⟩, hxVX, hyVX⟩
      have hyC : y ∈ V(C.val) := (C.property.isClosedSubgraph.mem_iff_of_isLink hlinkHX).mp hxC
      exact ⟨hyC, fun hyVY ↦ hyT ⟨hyC, hyVY⟩⟩
    have hnot_reach : ¬ (G.deleteVerts T).Reachable a b := by
      intro hr
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
      have hmem : ∀ {x y : α} (q : (G.deleteVerts T).Walk x y),
          x ∈ V(C.val) \ VY → y ∈ V(C.val) \ VY := by
        intro x y q
        induction q with
        | nil => exact id
        | cons e he _ ih => exact fun hx ↦ ih (hno_step hx he)
      exact hbC (hmem p ⟨haC, haVY⟩).1
    by_contra hlt
    push Not at hlt
    have hTenc : T.encard < (3 : ℕ) := by
      rw [← hTfin.cast_ncard_eq]
      exact_mod_cast hlt
    have haG : a ∈ V(G) := (C.property.le.vertexSet_mono haC).1
    exact hnot_reach (Graph.isVertexReachable_iff.mp
      (h3.isVertexReachable ⟨a, haG⟩ ⟨b, hbG⟩) hTenc (fun h ↦ haVY h.2) (fun h ↦ hbC h.1))
  have hY2' : 2 ≤ Y.ncard := hY2
  have hYne : Y.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hVY_ge_two : 2 ≤ VY.ncard := by
    obtain ⟨e, heY⟩ := hYne
    obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet heY.1
    have hsub : ({u, w} : Set α) ⊆ VY :=
      pair_subset ⟨huw.left_mem, e, heY, huw.inc_left⟩ ⟨huw.right_mem, e, heY, huw.inc_right⟩
    rw [← ncard_pair huw.ne]
    exact ncard_le_ncard hsub (hVfin.subset fun _ (h : _ ∈ VY) ↦ h.1)
  refine ⟨fun C ↦ ?_, fun C hC2 ↦ ?_⟩
  · by_cases hsubVY : V(C.val) ⊆ VY
    · rw [inter_eq_left.mpr hsubVY]; exact hC_ge_two C
    · by_cases hsubVG : V(G) ⊆ V(C.val)
      · have hEq : V(C.val) = V(G) :=
          Subset.antisymm (C.property.le.vertexSet_mono.trans fun _ (h : _ ∈ VX) ↦ h.1) hsubVG
        rw [hEq, inter_eq_right.mpr (fun _ (h : _ ∈ VY) ↦ h.1)]
        exact hVY_ge_two
      · have h3le := hsep_ge_three C (sdiff_nonempty.mpr hsubVY) (sdiff_nonempty.mpr hsubVG)
        omega
  · by_cases hsubVY : V(C.val) ⊆ VY
    · rwa [inter_eq_left.mpr hsubVY] at hC2
    · by_cases hsubVG : V(G) ⊆ V(C.val)
      · have hEq : V(C.val) = V(G) :=
          Subset.antisymm (C.property.le.vertexSet_mono.trans fun _ (h : _ ∈ VX) ↦ h.1) hsubVG
        rw [hEq, inter_eq_right.mpr (fun _ (h : _ ∈ VY) ↦ h.1)] at hC2
        have hY1 : Y.ncard ≤ 1 :=
          ncard_le_one_of_simple_endpoints_subset_two sdiff_subset hC2
            fun e heY v hinc ↦ ⟨hinc.vertex_mem, e, heY, hinc⟩
        omega
      · have h3le := hsep_ge_three C (sdiff_nonempty.mpr hsubVY) (sdiff_nonempty.mpr hsubVG)
        omega

private lemma sum_ncard_component_inter_eq [Finite V(G)] (X : Set β) (W : Set α)
    [Fintype ((G.restrict X).induce {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}).ConnectedComponent] :
    let VX := {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}
    let HX := (G.restrict X).induce VX
    ∑ C : HX.ConnectedComponent, (V(C.val) ∩ W).ncard = (VX ∩ W).ncard := by
  classical
  intro VX HX
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hSfin : (VX ∩ W).Finite := hVfin.subset (inter_subset_left.trans fun _ h ↦ h.1)
  have hCfin : ∀ C : HX.ConnectedComponent, (V(C.val) ∩ W).Finite := fun C ↦
    hVfin.subset (inter_subset_left.trans (C.property.le.vertexSet_mono.trans fun _ h ↦ h.1))
  have hbi : (Finset.univ : Finset HX.ConnectedComponent).biUnion (fun C ↦ (hCfin C).toFinset) =
      hSfin.toFinset := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      mem_inter_iff]
    constructor
    · rintro ⟨C, hvC, hvW⟩
      exact ⟨C.property.le.vertexSet_mono hvC, hvW⟩
    · rintro ⟨hvX, hvW⟩
      exact ⟨HX.connectedComponentOf v hvX, HX.mem_vertexSet_connectedComponentOf_self hvX, hvW⟩
  have hcard : ((Finset.univ : Finset HX.ConnectedComponent).biUnion
      fun C ↦ (hCfin C).toFinset).card =
      ∑ C : HX.ConnectedComponent, (hCfin C).toFinset.card :=
    Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rw [Set.Finite.mem_toFinset] at hv₁ hv₂
      exact hne (ConnectedComponent.eq_of_mem_of_mem hv₁.1 hv₂.1)
  rw [Set.ncard_eq_toFinset_card _ hSfin, ← hbi, hcard]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (hCfin C)]

private lemma ncard_incidenceSet_inter_le_one_of_two_verts [G.Simple]
    {X : Set β}
    (h2 : ∀ C : ((G.restrict X).induce {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}).ConnectedComponent,
      V(C.val).ncard = 2) (v : α) :
    (G.incidenceSet v ∩ X).ncard ≤ 1 := by
  let VX := {u ∈ V(G) | ∃ e ∈ X, G.Inc e u}
  let HX := (G.restrict X).induce VX
  by_cases hvX : v ∈ VX
  · let C := HX.connectedComponentOf v hvX
    have hvC : v ∈ V(C.val) := HX.mem_vertexSet_connectedComponentOf_self hvX
    obtain ⟨a, b, hab, hCab⟩ := Set.ncard_eq_two.mp (h2 C)
    have hsub : (G.incidenceSet v ∩ X).Subsingleton := by
      intro e₁ ⟨hinc₁, he₁X⟩ e₂ ⟨hinc₂, he₂X⟩
      obtain ⟨w₁, hvw₁⟩ := hinc₁
      obtain ⟨w₂, hvw₂⟩ := hinc₂
      have hlink₁ : HX.IsLink e₁ v w₁ :=
        (induce_isLink ..).mpr ⟨(restrict_isLink ..).mpr ⟨he₁X, hvw₁⟩, hvX,
          ⟨hvw₁.right_mem, e₁, he₁X, hvw₁.inc_right⟩⟩
      have hlink₂ : HX.IsLink e₂ v w₂ :=
        (induce_isLink ..).mpr ⟨(restrict_isLink ..).mpr ⟨he₂X, hvw₂⟩, hvX,
          ⟨hvw₂.right_mem, e₂, he₂X, hvw₂.inc_right⟩⟩
      have hw₁C : w₁ ∈ V(C.val) := (C.property.isClosedSubgraph.mem_iff_of_isLink hlink₁).mp hvC
      have hw₂C : w₂ ∈ V(C.val) := (C.property.isClosedSubgraph.mem_iff_of_isLink hlink₂).mp hvC
      have hw_eq : w₁ = w₂ := by
        rw [hCab] at hvC hw₁C hw₂C
        simp only [mem_insert_iff, mem_singleton_iff] at hvC hw₁C hw₂C
        have hne₁ : v ≠ w₁ := hvw₁.ne
        have hne₂ : v ≠ w₂ := hvw₂.ne
        rcases hvC with rfl | rfl <;> rcases hw₁C with rfl | rfl <;> rcases hw₂C with rfl | rfl <;>
          first | rfl | exact (hne₁ rfl).elim | exact (hne₂ rfl).elim
      exact hvw₁.eq (hw_eq ▸ hvw₂)
    rcases hsub.eq_empty_or_singleton with hEq | ⟨e, hEq⟩ <;> simp [hEq]
  · have hemp : G.incidenceSet v ∩ X = ∅ := eq_empty_of_forall_notMem fun e ⟨hinc, heX⟩ ↦
      hvX ⟨hinc.vertex_mem, e, heX, hinc⟩
    rw [hemp, ncard_empty]
    exact Nat.zero_le 1

/-- **Tutte $3$-connectivity of simple $3$-vertex-connected graphs**: if `G` is a finite simple
`3`-vertex-connected graph with at least `4` vertices, then `G.cycleMatroid` is Tutte
`3`-connected. -/
theorem threeConnected_cycleMatroid_of_simple_threeConn {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hS : G.Simple) (h4 : 4 ≤ V(G).ncard)
    (h3 : G.IsVertexConnected 3) : G.cycleMatroid.ThreeConnected := by
  classical
  have hG : G.IsLooplessThreeConn := ⟨hS.toLoopless, h4, h3⟩
  have hconnM : G.cycleMatroid.Connected :=
    connected_cycleMatroid_of_isVertexConnected_two hS.toLoopless (h3.anti (by decide))
  refine Matroid.threeConnected_iff.mpr fun X ↦
    ⟨Matroid.connected_iff_forall_not_isTutteSeparation_one.mp hconnM X, fun h2 ↦ ?_⟩
  have hXE : X ⊆ E(G) := by simpa only [Graph.cycleMatroid_ground] using h2.subset_ground
  set Y : Set β := E(G) \ X
  have hYE : Y ⊆ E(G) := sdiff_subset
  have hX2 : 2 ≤ X.ncard := h2.le_ncard
  have hY2 : 2 ≤ Y.ncard := by simpa only [Graph.cycleMatroid_ground] using h2.le_ncard_compl
  have htc : G.cycleMatroid.rk X + G.cycleMatroid.rk Y ≤ G.cycleMatroid.rank + 1 := by
    have hsum := G.cycleMatroid.tutteConn_add_rank X
    have hle := h2.tutteConn_le
    rw [Graph.cycleMatroid_ground, show E(G) \ X = Y from rfl] at hsum
    omega
  set VX : Set α := {v ∈ V(G) | ∃ e ∈ X, G.Inc e v}
  set VY : Set α := {v ∈ V(G) | ∃ e ∈ Y, G.Inc e v}
  set S : Set α := VX ∩ VY
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hVX_sub : VX ⊆ V(G) := fun _ h ↦ h.1
  have hVY_sub : VY ⊆ V(G) := fun _ h ↦ h.1
  have hunion : VX ∪ VY = V(G) := by
    refine Subset.antisymm (union_subset hVX_sub hVY_sub) fun v hv ↦ ?_
    obtain ⟨e, hev⟩ := hG.incidenceSet_nonempty hv
    by_cases heX : e ∈ X
    · exact Or.inl ⟨hv, e, heX, hev⟩
    · exact Or.inr ⟨hv, e, ⟨G.incidenceSet_subset_edgeSet v hev, heX⟩, hev⟩
  have hVcard : VX.ncard + VY.ncard = V(G).ncard + S.ncard := by
    rw [← ncard_union_add_ncard_inter VX VY (hVfin.subset hVX_sub) (hVfin.subset hVY_sub), hunion]
  set HX := (G.restrict X).induce VX
  set HY := (G.restrict Y).induce VY
  have hrkX : G.cycleMatroid.rk X + HX.componentCount = VX.ncard :=
    rk_cycleMatroid_add_componentCount_induce hXE hVX_sub fun e heX v hinc ↦
      ⟨hinc.vertex_mem, e, heX, hinc⟩
  have hrkY : G.cycleMatroid.rk Y + HY.componentCount = VY.ncard :=
    rk_cycleMatroid_add_componentCount_induce hYE hVY_sub fun e heY v hinc ↦
      ⟨hinc.vertex_mem, e, heY, hinc⟩
  have hrkG : G.cycleMatroid.rank + 1 = V(G).ncard := by
    have h := G.cycleMatroid_rank_add_componentCount
    rwa [componentCount_eq_one_iff.mpr hG.connected] at h
  have hS_le : S.ncard ≤ HX.componentCount + HY.componentCount := by omega
  have hHX_finV : Finite V(HX) := (hVfin.subset hVX_sub).to_subtype
  have hHY_finV : Finite V(HY) := (hVfin.subset hVY_sub).to_subtype
  let _ : Fintype HX.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype HY.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hCX_ge, hCX_eq2⟩ := component_inter_ge_two_and_eq_two h3 hY2
  have hX_sdiff : E(G) \ Y = X := sdiff_sdiff_cancel_left hXE
  obtain ⟨hCY_ge, hCY_eq2⟩ := component_inter_ge_two_and_eq_two h3 (by rwa [hX_sdiff])
  have hsumX : ∑ C : HX.ConnectedComponent, (V(C.val) ∩ VY).ncard = S.ncard :=
    sum_ncard_component_inter_eq X VY
  have hsumY : ∑ D : HY.ConnectedComponent, (V(D.val) ∩ VX).ncard = S.ncard := by
    have h := sum_ncard_component_inter_eq (G := G) Y VX
    dsimp only at h
    rwa [inter_comm] at h
  have h2cX : 2 * HX.componentCount ≤ S.ncard := by
    rw [← hsumX, componentCount_def, Nat.card_eq_fintype_card]
    calc
      2 * Fintype.card HX.ConnectedComponent
        = ∑ _C : HX.ConnectedComponent, 2 := by simp [mul_comm]
      _ ≤ ∑ C : HX.ConnectedComponent, (V(C.val) ∩ VY).ncard :=
        Finset.sum_le_sum fun C _ ↦ hCX_ge C
  have h2cY : 2 * HY.componentCount ≤ S.ncard := by
    rw [← hsumY, componentCount_def, Nat.card_eq_fintype_card]
    calc
      2 * Fintype.card HY.ConnectedComponent
        = ∑ _D : HY.ConnectedComponent, 2 := by simp [mul_comm]
      _ ≤ ∑ D : HY.ConnectedComponent, (V(D.val) ∩ VX).ncard :=
        Finset.sum_le_sum fun D _ ↦ by simpa only [hX_sdiff] using hCY_ge D
  have hCX_all2 : ∀ C : HX.ConnectedComponent, V(C.val).ncard = 2 := fun C ↦ by
    apply hCX_eq2 C
    have hsum_eq : ∑ C' : HX.ConnectedComponent, (V(C'.val) ∩ VY).ncard =
        ∑ _C' : HX.ConnectedComponent, 2 := by
      rw [hsumX, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, ← componentCount_def]
      omega
    exact (Finset.sum_eq_sum_iff_of_le (fun C' _ ↦ hCX_ge C')).mp hsum_eq.symm C (Finset.mem_univ C)
      |>.symm
  have hCY_all2 : ∀ D : HY.ConnectedComponent, V(D.val).ncard = 2 := fun D ↦ by
    apply hCY_eq2 D
    have hsum_eq : ∑ D' : HY.ConnectedComponent, (V(D'.val) ∩ VX).ncard =
        ∑ _D' : HY.ConnectedComponent, 2 := by
      rw [hsumY, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, ← componentCount_def]
      omega
    have hEq := (Finset.sum_eq_sum_iff_of_le (fun D' _ ↦ by
      simpa only [hX_sdiff] using hCY_ge D')).mp hsum_eq.symm D (Finset.mem_univ D)
    simpa only [hX_sdiff] using hEq.symm
  obtain ⟨v, hv⟩ := hG.connected.nonempty
  have hdegX : (G.incidenceSet v ∩ X).ncard ≤ 1 :=
    ncard_incidenceSet_inter_le_one_of_two_verts hCX_all2 v
  have hdegY : (G.incidenceSet v ∩ Y).ncard ≤ 1 :=
    ncard_incidenceSet_inter_le_one_of_two_verts hCY_all2 v
  have hinc_union : G.incidenceSet v = (G.incidenceSet v ∩ X) ∪ (G.incidenceSet v ∩ Y) := by
    ext e
    simp only [mem_union, mem_inter_iff, Y, mem_sdiff]
    exact ⟨fun h ↦ by by_cases heX : e ∈ X <;> simp [h, heX, G.incidenceSet_subset_edgeSet v h],
      fun h ↦ h.elim And.left And.left⟩
  have hdeg_le : G.degree v ≤ 2 := by
    have hfin := G.finite_incidenceSet v
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def, hinc_union]
    exact (ncard_union_le _ _).trans (by omega)
  have hdeg_ge : 3 ≤ G.degree v := hG.three_le_degree hv
  omega

end SimpleThreeConnected

/-! ### 5. Whitney's $3$-Connected Graphic Uniqueness Theorem -/

section WhitneyUniqueness

private lemma exists_simple_spanning_restrict {α β : Type*} (G : Graph α β) [G.Loopless] :
    ∃ E₀ : Set β, E₀ ⊆ E(G) ∧ (G.restrict E₀).Simple ∧
      (G.restrict E₀).toSimpleGraph = G.toSimpleGraph ∧
      ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → ∃ e' ∈ E₀, G.IsLink e' u v := by
  classical
  have hex : ∀ p : G.toSimpleGraph.edgeSet, ∃ e : β, G.IsLink e p.val.out.1.val p.val.out.2.val :=
      by
    intro p
    have hadj : G.toSimpleGraph.Adj p.val.out.1 p.val.out.2 := by
      rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
      exact p.property
    exact (toSimpleGraph_adj .. ▸ hadj).2
  choose f hf using hex
  let E₀ : Set β := range f
  have hE₀ : E₀ ⊆ E(G) := by rintro _ ⟨p, rfl⟩; exact (hf p).edge_mem
  have hsimp : (G.restrict E₀).Simple :=
    { not_isLoopAt := (‹G.Loopless›.anti restrict_le).not_isLoopAt
      eq_of_isLink := fun e₁ e₂ u v h₁ h₂ ↦ by
        obtain ⟨⟨p₁, rfl⟩, h₁G⟩ := h₁
        obtain ⟨⟨p₂, rfl⟩, h₂G⟩ := h₂
        have hp₁ : p₁.val = s(⟨u, h₁G.left_mem⟩, ⟨v, h₁G.right_mem⟩) := by
          rw [← Sym2.mk_fst_out_snd_out p₁.val, Sym2.eq_iff]
          rcases (hf p₁).eq_and_eq_or_eq_and_eq h₁G with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        have hp₂ : p₂.val = s(⟨u, h₁G.left_mem⟩, ⟨v, h₁G.right_mem⟩) := by
          rw [← Sym2.mk_fst_out_snd_out p₂.val, Sym2.eq_iff]
          rcases (hf p₂).eq_and_eq_or_eq_and_eq h₂G with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        exact congrArg f (Subtype.ext (hp₁.trans hp₂.symm)) }
  have hpar : ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → ∃ e' ∈ E₀, G.IsLink e' u v := by
    intro e u v he
    have hadj : G.toSimpleGraph.Adj ⟨u, he.left_mem⟩ ⟨v, he.right_mem⟩ :=
      ⟨fun h ↦ he.ne (congrArg Subtype.val h), e, he⟩
    let p : G.toSimpleGraph.edgeSet := ⟨s(⟨u, he.left_mem⟩, ⟨v, he.right_mem⟩), hadj⟩
    refine ⟨f p, ⟨p, rfl⟩, ?_⟩
    have hout : s(p.val.out.1, p.val.out.2) = s(⟨u, he.left_mem⟩, ⟨v, he.right_mem⟩) :=
      Sym2.mk_fst_out_snd_out p.val
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : p.val.out.1.val = u := congrArg Subtype.val h1
      have h2' : p.val.out.2.val = v := congrArg Subtype.val h2
      simpa [h1', h2'] using hf p
    · have h1' : p.val.out.1.val = v := congrArg Subtype.val h1
      have h2' : p.val.out.2.val = u := congrArg Subtype.val h2
      exact (by simpa [h1', h2'] using hf p : G.IsLink (f p) v u).symm
  have htoS : (G.restrict E₀).toSimpleGraph = G.toSimpleGraph := by
    ext u v
    simp only [toSimpleGraph_adj, Graph.Adj, restrict_isLink]
    constructor
    · rintro ⟨hne, e, -, he⟩; exact ⟨hne, e, he⟩
    · rintro ⟨hne, e, he⟩
      obtain ⟨e', he'E, he'⟩ := hpar he
      exact ⟨hne, e', he'E, he'⟩
  exact ⟨E₀, hE₀, hsimp, htoS, hpar⟩

private lemma isLink_iff_of_cycleMatroid_isCircuit_pair {α β : Type*} {G : Graph α β} [G.Loopless]
    {e f : β} (hef : e ≠ f) (hC : G.cycleMatroid.IsCircuit {e, f}) {u v : α} :
    G.IsLink e u v ↔ G.IsLink f u v := by
  obtain ⟨x, -, p, hp, hpedges⟩ := G.cycleMatroid_isCircuit_iff.mp hC
  have hpair : ∃ a b, G.IsLink e a b ∧ G.IsLink f a b := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ y _ a ha r =>
      cases r with
      | nil => exact (G.not_isLoopAt a x ha).elim
      | @cons _ z _ b hb r' =>
        cases r' with
        | nil =>
          have hab : a ≠ b := by
            have hnod := hp.isTrail
            rw [Walk.isTrail_def] at hnod
            simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false] at hnod
            exact hnod.1
          have ha_mem : a ∈ ({e, f} : Set β) := hpedges ▸ by simp
          have hb_mem : b ∈ ({e, f} : Set β) := hpedges ▸ by simp
          simp only [mem_insert_iff, mem_singleton_iff] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨x, y, ha, hb.symm⟩
          · exact ⟨x, y, hb.symm, ha⟩
          · exact (hab rfl).elim
        | @cons _ w _ c hc r'' =>
          have hnod : [a, b, c].Nodup := by
            have h1 := hp.isTrail
            rw [Walk.isTrail_def] at h1
            simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at h1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              List.nodup_nil, and_true]
            exact ⟨not_or.mpr ⟨h1.1.1, h1.1.2.1⟩, ⟨h1.2.1.1, not_false⟩⟩
          have ha_mem : a ∈ ({e, f} : Set β) := hpedges ▸ by simp
          have hb_mem : b ∈ ({e, f} : Set β) := hpedges ▸ by simp
          have hc_mem : c ∈ ({e, f} : Set β) := hpedges ▸ by simp
          simp only [mem_insert_iff, mem_singleton_iff] at ha_mem hb_mem hc_mem
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnod
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl <;>
            rcases hc_mem with rfl | rfl <;> simp_all
  obtain ⟨a, b, hea, hfa⟩ := hpair
  constructor
  · intro heuv
    rcases hea.eq_and_eq_or_eq_and_eq heuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfa
    · exact hfa.symm
  · intro hfuv
    rcases hfa.eq_and_eq_or_eq_and_eq hfuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hea
    · exact hea.symm

private lemma simple_of_cycleMatroid_eq_simple {α₁ α₂ β : Type*}
    {H₁ : Graph α₁ β} {H₂ : Graph α₂ β} [H₁.Simple] [H₂.Loopless]
    (hM : H₁.cycleMatroid = H₂.cycleMatroid) : H₂.Simple where
  not_isLoopAt := ‹H₂.Loopless›.not_isLoopAt
  eq_of_isLink e₁ e₂ u v h₁ h₂ := by
    by_contra hne
    have hcirc₂ : H₂.cycleMatroid.IsCircuit {e₁, e₂} := H₂.cycleMatroid_isCircuit_iff.mpr
      ⟨u, h₁.left_mem, Walk.cons e₁ h₁ h₂.symm.toWalk,
        (Walk.cons_isCycle_iff _ _ _).mpr
          ⟨h₂.symm.isPath_toWalk_iff.mpr h₂.ne.symm, by simp [hne]⟩,
        by ext d; simp [or_comm]⟩
    have hcirc₁ : H₁.cycleMatroid.IsCircuit {e₁, e₂} := hM ▸ hcirc₂
    have he₁E : e₁ ∈ E(H₁) := by
      have : e₁ ∈ H₁.cycleMatroid.E := hcirc₁.subset_ground (mem_insert e₁ {e₂})
      rwa [Graph.cycleMatroid_ground] at this
    obtain ⟨a, b, ha⟩ := H₁.exists_isLink_of_mem_edgeSet he₁E
    have hb : H₁.IsLink e₂ a b :=
      (isLink_iff_of_cycleMatroid_isCircuit_pair hne hcirc₁).mp ha
    exact hne (ha.eq hb)

private lemma connected_of_cycleMatroid_connected {α β : Type*} {H : Graph α β}
    (hconn : H.cycleMatroid.Connected) (hne : V(H).Nonempty)
    (hnoiso : ∀ v ∈ V(H), (H.incidenceSet v).Nonempty) : H.Connected := by
  obtain ⟨v₀, hv₀⟩ := hne
  let C := H.connectedComponentOf v₀ hv₀
  have hsep : H.cycleMatroid.IsSeparator E(C.val) := by
    refine Matroid.isSeparator_iff_forall_isCircuit.mpr
      ⟨by rw [Graph.cycleMatroid_ground]; exact C.property.le.edgeSet_mono, fun K hK ↦ ?_⟩
    obtain ⟨u, huH, p, -, rfl⟩ := H.cycleMatroid_isCircuit_iff.mp hK
    by_cases huC : u ∈ V(C.val)
    · refine Or.inl fun e he ↦ ?_
      obtain ⟨a, b, hab, q, -, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he
      have haC : a ∈ V(C.val) := C.property.isClosedSubgraph.mem_vertexSet_of_reachable huC
        (q.reachable huH)
      exact ((C.property.isClosedSubgraph.isLink_congr haC).mpr hab).edge_mem
    · refine Or.inr (disjoint_left.mpr fun e he heC ↦ ?_)
      obtain ⟨a, b, hab, q, -, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he
      obtain ⟨x, y, hxyC⟩ := C.val.exists_isLink_of_mem_edgeSet heC
      have hxyH : H.IsLink e x y := hxyC.mono C.property.le
      have haC : a ∈ V(C.val) := by
        rcases hab.left_eq_or_eq hxyH with rfl | rfl
        · exact hxyC.left_mem
        · exact hxyC.right_mem
      exact huC (C.property.isClosedSubgraph.mem_vertexSet_of_reachable haC (q.reachable huH).symm)
  have hEC_ne : E(C.val).Nonempty := by
    obtain ⟨e, hev₀⟩ := hnoiso v₀ hv₀
    obtain ⟨w, hvw⟩ := hev₀
    have hv₀C : v₀ ∈ V(C.val) := H.mem_vertexSet_connectedComponentOf_self hv₀
    exact ⟨e, ((C.property.isClosedSubgraph.isLink_congr hv₀C).mpr hvw).edge_mem⟩
  have hEC_eq : E(C.val) = E(H) := by
    rcases hsep.eq_empty_or_eq_ground with hemp | hgr
    · exact (hEC_ne.ne_empty hemp).elim
    · rwa [Graph.cycleMatroid_ground] at hgr
  have hVC_eq : V(C.val) = V(H) := by
    refine Subset.antisymm C.property.le.vertexSet_mono fun v hv ↦ ?_
    obtain ⟨e, hev⟩ := hnoiso v hv
    obtain ⟨w, hvw⟩ := hev
    have heC : e ∈ E(C.val) := hEC_eq.symm ▸ hvw.edge_mem
    obtain ⟨x, y, hxyC⟩ := C.val.exists_isLink_of_mem_edgeSet heC
    rcases hvw.left_eq_or_eq (hxyC.mono C.property.le) with rfl | rfl
    · exact hxyC.left_mem
    · exact hxyC.right_mem
  have hC_eq : C.val = H := by
    refine (Compatible.of_le C.property.le).ext hVC_eq hEC_eq
  rw [← hC_eq]
  exact C.property.connected

private lemma three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid {α β : Type*}
    {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (hHconn : H.Connected) (h4 : 4 ≤ V(H).ncard) (h6 : 6 ≤ E(H).ncard)
    (h3M : H.cycleMatroid.ThreeConnected) {v : α} (hv : v ∈ V(H)) :
    3 ≤ (H.incidenceSet v).ncard := by
  by_contra hlt
  push Not at hlt
  set X : Set β := H.incidenceSet v
  set Y : Set β := E(H) \ X
  have hXE : X ⊆ E(H) := H.incidenceSet_subset_edgeSet v
  have hEfin : E(H).Finite := Set.toFinite E(H)
  have hXfin : X.Finite := hEfin.subset hXE
  have hX_pos : 1 ≤ X.ncard := by
    have hne : X.Nonempty := by
      obtain ⟨u, hu, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < V(H).ncard) v
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hHconn.reachable hv hu)
      cases p with
      | nil => exact (huv rfl).elim
      | cons e he _ => exact ⟨e, he.inc_left⟩
    exact Nat.one_le_iff_ne_zero.mpr ((ncard_pos hXfin).mpr hne).ne'
  have hcardE : X.ncard + Y.ncard = E(H).ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hXfin hEfin.sdiff, union_sdiff_cancel hXE]
  have hY4 : 4 ≤ Y.ncard := by omega
  have hrk_del : H.cycleMatroid.rk Y + 1 ≤ H.cycleMatroid.rank := by
    let D := H.deleteEdges X
    have hD_finV : Finite V(D) := by rw [vertexSet_deleteEdges]; infer_instance
    have hD_comp : 2 ≤ D.componentCount := by
      obtain ⟨u, hu, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < V(H).ncard) v
      have hvD : v ∈ V(D) := by simpa [D] using hv
      have huD : u ∈ V(D) := by simpa [D] using hu
      have hne_comp : D.connectedComponentOf v hvD ≠ D.connectedComponentOf u huD := by
        intro hEq
        have hreach := (D.connectedComponentOf_eq_connectedComponentOf_iff hvD huD).mp hEq
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hreach
        cases p with
        | nil => exact huv rfl
        | cons e he _ => exact he.2 he.1.inc_left
      rw [componentCount_def]
      have h2pair : 2 ≤ ({D.connectedComponentOf v hvD, D.connectedComponentOf u huD} :
          Set D.ConnectedComponent).ncard := by
        rw [ncard_pair hne_comp]
      exact h2pair.trans (by
        rw [← ncard_univ]
        exact ncard_le_ncard (subset_univ _) (Set.toFinite _))
    have hDrank := D.cycleMatroid_rank_add_componentCount
    have hHrank := H.cycleMatroid_rank_add_componentCount
    rw [componentCount_eq_one_iff.mpr hHconn] at hHrank
    have hrkY_eq : H.cycleMatroid.rk Y = D.cycleMatroid.rank := by
      rw [show D.cycleMatroid = H.cycleMatroid ＼ X from H.cycleMatroid_deleteEdges X,
        ← Matroid.rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq,
        Graph.cycleMatroid_ground, sdiff_idem]
    rw [vertexSet_deleteEdges] at hDrank
    omega
  have hrkX : H.cycleMatroid.rk X ≤ X.ncard := H.cycleMatroid.rk_le_ncard hXfin
  have htc_sum := H.cycleMatroid.tutteConn_add_rank X
  rw [Graph.cycleMatroid_ground, show E(H) \ X = Y from rfl] at htc_sum
  have hX12 : X.ncard = 1 ∨ X.ncard = 2 := by omega
  rcases hX12 with h1 | h2
  · exact (h3M X).1 ⟨le_rfl, by simpa only [Graph.cycleMatroid_ground] using hXE,
      by omega, by simpa only [Graph.cycleMatroid_ground] using (by omega : 1 ≤ Y.ncard),
      by omega⟩
  · exact (h3M X).2 ⟨by omega, by simpa only [Graph.cycleMatroid_ground] using hXE,
      by omega, by simpa only [Graph.cycleMatroid_ground] using (by omega : 2 ≤ Y.ncard),
      by omega⟩

private lemma isVertexConnected_three_of_threeConnected_cycleMatroid {α β : Type*}
    {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (hHconn : H.Connected) (h4 : 4 ≤ V(H).ncard) (h6 : 6 ≤ E(H).ncard)
    (h3M : H.cycleMatroid.ThreeConnected) : H.IsVertexConnected 3 := by
  classical
  have hVfin : V(H).Finite := Set.toFinite V(H)
  refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast h4
  · change H.IsVertexReachable 3 u v
    rw [Graph.isVertexReachable_iff]
    intro S₀ hS₀ huS₀ hvS₀
    by_contra hnot_reach
    let S : Set α := S₀ ∩ V(H)
    have hSV : S ⊆ V(H) := inter_subset_right
    have hSfin : S.Finite := hVfin.subset hSV
    have hS_eq : H.deleteVerts S = H.deleteVerts S₀ := by
      refine Graph.ext (by ext x; simp [S]) fun e x y ↦ ?_
      simp only [deleteVerts_isLink, S, mem_inter_iff]
      exact ⟨fun ⟨hxy, hx, hy⟩ ↦ ⟨hxy, fun hx0 ↦ hx ⟨hx0, hxy.left_mem⟩,
        fun hy0 ↦ hy ⟨hy0, hxy.right_mem⟩⟩,
        fun ⟨hxy, hx, hy⟩ ↦ ⟨hxy, fun ⟨hx0, _⟩ ↦ hx hx0, fun ⟨hy0, _⟩ ↦ hy hy0⟩⟩
    rw [← hS_eq] at hnot_reach
    have hS_le2 : S.ncard ≤ 2 := by
      have h1 : S.encard < (3 : ℕ) := (encard_le_encard inter_subset_left).trans_lt hS₀
      rw [← hSfin.cast_ncard_eq] at h1
      have h2 : S.ncard < 3 := by exact_mod_cast h1
      omega
    have huS : u.val ∉ S := fun h ↦ huS₀ h.1
    have hvS : v.val ∉ S := fun h ↦ hvS₀ h.1
    let A : Set α := {w ∈ V(H) \ S | (H.deleteVerts S).Reachable u.val w}
    let B : Set α := (V(H) \ S) \ A
    have huA : u.val ∈ A := ⟨⟨u.property, huS⟩, Reachable.refl (by simp [u.property, huS])⟩
    have hvB : v.val ∈ B := ⟨⟨v.property, hvS⟩, fun h ↦ hnot_reach h.2⟩
    have hAV : A ⊆ V(H) := fun _ h ↦ h.1.1
    have hBV : B ⊆ V(H) := fun _ h ↦ h.1.1
    have hnoAB : ∀ ⦃e x y⦄, H.IsLink e x y → x ∈ A → y ∉ B := by
      intro e x y hxy hxA hyB
      have hlinkD : (H.deleteVerts S).IsLink e x y := by
        rw [deleteVerts_isLink]; exact ⟨hxy, hxA.1.2, hyB.1.2⟩
      exact hyB.2 ⟨hyB.1, hxA.2.trans hlinkD.reachable⟩
    let X : Set β := {e ∈ E(H) | ∃ x ∈ A, H.Inc e x}
    let Y : Set β := E(H) \ X
    have hXE : X ⊆ E(H) := fun _ h ↦ h.1
    have hYE : Y ⊆ E(H) := sdiff_subset
    have hX_ge3 : 3 ≤ X.ncard := by
      have hsub : H.incidenceSet u.val ⊆ X := fun e he ↦
        ⟨H.incidenceSet_subset_edgeSet u.val he, u.val, huA, he⟩
      exact (three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid hHconn h4 h6 h3M
          u.property).trans
        (ncard_le_ncard hsub ((Set.toFinite E(H)).subset hXE))
    have hY_ge3 : 3 ≤ Y.ncard := by
      have hsub : H.incidenceSet v.val ⊆ Y := fun e he ↦ by
        refine ⟨H.incidenceSet_subset_edgeSet v.val he, fun ⟨_, x, hxA, hxinc⟩ ↦ ?_⟩
        obtain ⟨z, hvz⟩ := he
        rcases hxinc.eq_or_eq_of_isLink hvz with rfl | rfl
        · exact hvB.2 hxA
        · exact hnoAB hvz.symm hxA hvB
      exact (three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid hHconn h4 h6 h3M
          v.property).trans
        (ncard_le_ncard hsub ((Set.toFinite E(H)).subset hYE))
    have hAS_sub : A ∪ S ⊆ V(H) := union_subset hAV hSV
    have hBS_sub : B ∪ S ⊆ V(H) := union_subset hBV hSV
    have hincX : ∀ e ∈ X, ∀ z, H.Inc e z → z ∈ A ∪ S := by
      intro e ⟨_, x, hxA, hxinc⟩ z hzinc
      by_cases hzS : z ∈ S
      · exact Or.inr hzS
      · by_cases hzx : z = x
        · exact Or.inl (hzx ▸ hxA)
        · obtain ⟨w, hzw⟩ := hzinc
          have hlink : H.IsLink e x z := by
            rcases hxinc.eq_or_eq_of_isLink hzw with h | h
            · exact (hzx h.symm).elim
            · exact h ▸ hzw.symm
          by_contra hznot
          have hzB : z ∈ B := ⟨⟨hzw.left_mem, hzS⟩, fun h ↦ hznot (Or.inl h)⟩
          exact hnoAB hlink hxA hzB
    have hincY : ∀ e ∈ Y, ∀ z, H.Inc e z → z ∈ B ∪ S := by
      intro e ⟨heE, heX⟩ z hzinc
      by_cases hzS : z ∈ S
      · exact Or.inr hzS
      · exact Or.inl ⟨⟨hzinc.vertex_mem, hzS⟩, fun hzA ↦ heX ⟨heE, z, hzA, hzinc⟩⟩
    have hrkX := rk_cycleMatroid_add_componentCount_induce hXE hAS_sub hincX
    have hrkY := rk_cycleMatroid_add_componentCount_induce hYE hBS_sub hincY
    have hcX_pos : 1 ≤ ((H.restrict X).induce (A ∪ S)).componentCount := by
      have hfinK : Finite V((H.restrict X).induce (A ∪ S)) :=
        (hVfin.subset hAS_sub).to_subtype
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      have hemp := componentCount_eq_zero_iff.mp h0
      rw [vertexSet_induce] at hemp
      exact notMem_empty u.val (hemp ▸ Or.inl huA)
    have hcY_pos : 1 ≤ ((H.restrict Y).induce (B ∪ S)).componentCount := by
      have hfinK : Finite V((H.restrict Y).induce (B ∪ S)) :=
        (hVfin.subset hBS_sub).to_subtype
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      have hemp := componentCount_eq_zero_iff.mp h0
      rw [vertexSet_induce] at hemp
      exact notMem_empty v.val (hemp ▸ Or.inl hvB)
    have hAS_card : (A ∪ S).ncard = A.ncard + S.ncard :=
      ncard_union_eq (disjoint_left.mpr fun _ hxA hxS ↦ hxA.1.2 hxS) (hVfin.subset hAV) hSfin
    have hBS_card : (B ∪ S).ncard = B.ncard + S.ncard :=
      ncard_union_eq (disjoint_left.mpr fun _ hxB hxS ↦ hxB.1.2 hxS) (hVfin.subset hBV) hSfin
    have hV_split : A.ncard + B.ncard + S.ncard = V(H).ncard := by
      have hAB_disj : Disjoint A B := disjoint_left.mpr fun _ hxA hxB ↦ hxB.2 hxA
      have hAB_eq : A ∪ B = V(H) \ S := union_sdiff_cancel fun _ h ↦ h.1
      have h1 : A.ncard + B.ncard = (V(H) \ S).ncard := by
        rw [← ncard_union_eq hAB_disj (hVfin.subset hAV) (hVfin.subset hBV), hAB_eq]
      have h2 : (V(H) \ S).ncard + S.ncard = V(H).ncard := by
        rw [← ncard_union_eq disjoint_sdiff_left hVfin.sdiff hSfin, sdiff_union_of_subset hSV]
      omega
    have hHrank : H.cycleMatroid.rank + 1 = V(H).ncard := by
      have h := H.cycleMatroid_rank_add_componentCount
      rwa [componentCount_eq_one_iff.mpr hHconn] at h
    have htc_sum := H.cycleMatroid.tutteConn_add_rank X
    rw [Graph.cycleMatroid_ground, show E(H) \ X = Y from rfl] at htc_sum
    have hsep2 : H.cycleMatroid.IsTutteSeparation 2 X :=
      ⟨by omega, by simpa only [Graph.cycleMatroid_ground] using hXE, by omega,
        by simpa only [Graph.cycleMatroid_ground] using (by omega : 2 ≤ Y.ncard), by omega⟩
    exact (h3M X).2 hsep2

private lemma isLink_iff_mem_incidenceSet_of_ne {α β : Type*} (G : Graph α β) {e : β}
    {x y : α} (hxy : x ≠ y) :
    G.IsLink e x y ↔ e ∈ G.incidenceSet x ∧ e ∈ G.incidenceSet y := by
  simp only [mem_incidenceSet]
  refine ⟨fun h ↦ ⟨h.inc_left, h.inc_right⟩, fun ⟨⟨z, hxz⟩, hyinc⟩ ↦ ?_⟩
  rcases hyinc.eq_or_eq_of_isLink hxz with rfl | rfl
  · exact (hxy rfl).elim
  · exact hxz

/-- **Whitney's $3$-Connected Graphic Uniqueness Theorem**: if `G₁` is a finite loopless
`3`-vertex-connected multigraph on at least `4` vertices and `G₂` is a finite loopless multigraph
without isolated vertices having the same cycle matroid `G₁.cycleMatroid = G₂.cycleMatroid`, then
there is a vertex bijection `φ : V(G₁) ≃ V(G₂)` preserving the link relation of every edge. -/
theorem IsLooplessThreeConn.graph_iso_of_cycleMatroid_eq {α₁ α₂ β : Type*}
    {G₁ : Graph α₁ β} {G₂ : Graph α₂ β} [Finite V(G₁)] [Finite V(G₂)] [Finite E(G₁)]
    (hG₁ : G₁.IsLooplessThreeConn) (hl₂ : G₂.Loopless)
    (hnoiso₂ : ∀ v ∈ V(G₂), (G₂.incidenceSet v).Nonempty)
    (hM : G₁.cycleMatroid = G₂.cycleMatroid) :
    ∃ φ : V(G₁) ≃ V(G₂),
      ∀ (e : β) (u v : V(G₁)), G₁.IsLink e u.val v.val ↔ G₂.IsLink e (φ u).val (φ v).val := by
  classical
  have := hG₁.loopless
  have hE_eq : E(G₁) = E(G₂) := by
    have h := congrArg Matroid.E hM
    simpa only [Graph.cycleMatroid_ground] using h
  have hfinE₂ : Finite E(G₂) := by rw [← hE_eq]; infer_instance
  obtain ⟨E₀, hE₀, hH₁_simp, hH₁_toS, hpar⟩ := exists_simple_spanning_restrict G₁
  let H₁ : Graph α₁ β := G₁.restrict E₀
  let H₂ : Graph α₂ β := G₂.restrict E₀
  have hE₀₂ : E₀ ⊆ E(G₂) := hE_eq ▸ hE₀
  have hH₁_finV : Finite V(H₁) := by simpa [H₁] using ‹Finite V(G₁)›
  have hH₁_finE : Finite E(H₁) :=
    ((Set.toFinite E(G₁)).subset restrict_le.edgeSet_mono).to_subtype
  have hH₂_finV : Finite V(H₂) := by simpa [H₂] using ‹Finite V(G₂)›
  have hH₂_finE : Finite E(H₂) :=
    ((Set.toFinite E(G₂)).subset restrict_le.edgeSet_mono).to_subtype
  have hH₁_3v : H₁.IsVertexConnected 3 := by
    change H₁.toSimpleGraph.IsVertexConnected 3
    rw [hH₁_toS]
    exact hG₁.isVertexConnected_three
  have hH₁_4 : 4 ≤ V(H₁).ncard := by simpa [H₁] using hG₁.four_le_ncard_vertexSet
  have hH₁_3conn : H₁.cycleMatroid.ThreeConnected :=
    threeConnected_cycleMatroid_of_simple_threeConn hH₁_simp hH₁_4 hH₁_3v
  have hHM : H₁.cycleMatroid = H₂.cycleMatroid := by
    rw [G₁.cycleMatroid_restrict hE₀, G₂.cycleMatroid_restrict hE₀₂, hM]
  have hH₂_3conn : H₂.cycleMatroid.ThreeConnected := hHM ▸ hH₁_3conn
  have hH₂_loopless : H₂.Loopless := hl₂.anti restrict_le
  have hH₂_simp : H₂.Simple := simple_of_cycleMatroid_eq_simple hHM
  have hH₂_noiso : ∀ v ∈ V(H₂), (H₂.incidenceSet v).Nonempty := by
    intro v hv
    have hvG₂ : v ∈ V(G₂) := by simpa [H₂] using hv
    obtain ⟨e, hev⟩ := hnoiso₂ v hvG₂
    obtain ⟨w, hvw⟩ := hev
    have heG₁ : e ∈ E(G₁) := hE_eq.symm ▸ hvw.edge_mem
    obtain ⟨x, y, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet heG₁
    obtain ⟨e', he'E₀, hxy'⟩ := hpar hxy
    by_cases hee' : e = e'
    · subst hee'
      exact ⟨e, w, he'E₀, hvw⟩
    · have hcirc₁ : G₁.cycleMatroid.IsCircuit {e, e'} := G₁.cycleMatroid_isCircuit_iff.mpr
        ⟨x, hxy.left_mem, Walk.cons e hxy hxy'.symm.toWalk,
          (Walk.cons_isCycle_iff _ _ _).mpr
            ⟨hxy'.symm.isPath_toWalk_iff.mpr hxy'.ne.symm, by simp [hee']⟩,
          by ext d; simp [or_comm]⟩
      have hcirc₂ : G₂.cycleMatroid.IsCircuit {e, e'} := hM ▸ hcirc₁
      have hvw' : G₂.IsLink e' v w :=
        (isLink_iff_of_cycleMatroid_isCircuit_pair hee' hcirc₂).mp hvw
      exact ⟨e', w, he'E₀, hvw'⟩
  have hH₁_3 : H₁.IsLooplessThreeConn := ⟨hH₁_simp.toLoopless, hH₁_4, hH₁_3v⟩
  have hE_H₁_6 : 6 ≤ E(H₁).ncard := by
    have hsum := H₁.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    have h3sum : 3 * V(H₁).ncard ≤ ∑ x ∈ (Set.toFinite V(H₁)).toFinset, H₁.degree x := by
      calc
        3 * V(H₁).ncard = ∑ _x ∈ (Set.toFinite V(H₁)).toFinset, 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm,
            Set.ncard_eq_toFinset_card V(H₁) (Set.toFinite V(H₁))]
        _ ≤ ∑ x ∈ (Set.toFinite V(H₁)).toFinset, H₁.degree x :=
          Finset.sum_le_sum fun x hx ↦ hH₁_3.three_le_degree ((Set.Finite.mem_toFinset _).mp hx)
    omega
  have hE_H₂_eq : E(H₁) = E(H₂) := by
    have h := congrArg Matroid.E hHM
    simpa only [Graph.cycleMatroid_ground] using h
  have hE_H₂_6 : 6 ≤ E(H₂).ncard := hE_H₂_eq ▸ hE_H₁_6
  have hH₂_Vne : V(H₂).Nonempty := by
    have hEne : E(H₂).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := hEne
    obtain ⟨x, _, hxy⟩ := H₂.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem⟩
  have hH₂_conn : H₂.Connected :=
    connected_of_cycleMatroid_connected hH₂_3conn.connected hH₂_Vne hH₂_noiso
  have hH₂_4 : 4 ≤ V(H₂).ncard := by
    have h1 := H₁.cycleMatroid_rank_add_componentCount
    have h2 := H₂.cycleMatroid_rank_add_componentCount
    rw [componentCount_eq_one_iff.mpr hH₁_3.connected] at h1
    rw [componentCount_eq_one_iff.mpr hH₂_conn, ← hHM] at h2
    omega
  have hH₂_3v : H₂.IsVertexConnected 3 :=
    isVertexConnected_three_of_threeConnected_cycleMatroid hH₂_conn hH₂_4 hE_H₂_6 hH₂_3conn
  have hG₂_3v : G₂.IsVertexConnected 3 :=
    hH₂_3v.mono restrict_le (vertexSet_restrict G₂ E₀)
  have hG₂ : G₂.IsLooplessThreeConn := ⟨hl₂, by simpa [H₂] using hH₂_4, hG₂_3v⟩
  have hfwd : ∀ u : V(G₁), ∃ w ∈ V(G₂), G₁.incidenceSet u.val = G₂.incidenceSet w := fun u ↦ by
    have h1 := hG₁.isCocircuit_and_connected_delete_iff.mpr ⟨u.val, u.property, rfl⟩
    rw [hM] at h1
    exact hG₂.isCocircuit_and_connected_delete_iff.mp h1
  have hbwd : ∀ w : V(G₂), ∃ u ∈ V(G₁), G₂.incidenceSet w.val = G₁.incidenceSet u := fun w ↦ by
    have h2 := hG₂.isCocircuit_and_connected_delete_iff.mpr ⟨w.val, w.property, rfl⟩
    rw [← hM] at h2
    exact hG₁.isCocircuit_and_connected_delete_iff.mp h2
  choose g hgV hgEq using hfwd
  let toFun : V(G₁) → V(G₂) := fun u ↦ ⟨g u, hgV u⟩
  have hbij : Bijective toFun := by
    refine ⟨fun u₁ u₂ hEq ↦ ?_, fun w ↦ ?_⟩
    · have hinc : G₁.incidenceSet u₁.val = G₁.incidenceSet u₂.val :=
        (hgEq u₁).trans ((congrArg (fun x : V(G₂) ↦ G₂.incidenceSet x.val) hEq).trans
          (hgEq u₂).symm)
      by_contra hne
      exact hG₁.incidenceSet_ne_of_ne u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)) hinc
    · obtain ⟨u, huV, huEq⟩ := hbwd w
      refine ⟨⟨u, huV⟩, ?_⟩
      have hinc : G₂.incidenceSet (toFun ⟨u, huV⟩).val = G₂.incidenceSet w.val :=
        (hgEq ⟨u, huV⟩).symm.trans huEq.symm
      by_contra hne
      exact hG₂.incidenceSet_ne_of_ne (toFun ⟨u, huV⟩).property w.property (fun h ↦ hne
          (Subtype.ext h)) hinc
  let φ : V(G₁) ≃ V(G₂) := Equiv.ofBijective toFun hbij
  have hφ_inc : ∀ u : V(G₁), G₁.incidenceSet u.val = G₂.incidenceSet (φ u).val := fun u ↦ hgEq u
  refine ⟨φ, fun e u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    simp only [isLink_self_iff, G₁.not_isLoopAt e u.val, G₂.not_isLoopAt e (φ u).val]
  · have huv1 : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    have huv2 : (φ u).val ≠ (φ v).val := fun h ↦ huv (φ.injective (Subtype.ext h))
    rw [isLink_iff_mem_incidenceSet_of_ne G₁ huv1, isLink_iff_mem_incidenceSet_of_ne G₂ huv2,
      hφ_inc u, hφ_inc v]

end WhitneyUniqueness

end Graph
