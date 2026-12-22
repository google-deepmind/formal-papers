/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.Graph.Connectivity.Menger.SetToSet

/-!
# Contractible Edges in 3-Connected Simple Graphs and Halin's Theorem

This module develops the theory of contractible edges in `3`-vertex-connected simple multigraphs
and the degree-`3` structure of minimally `3`-vertex-connected simple multigraphs:

1. Core predicates `Graph.IsThreeConnSimple`, `Graph.IsContractibleEdge`, and
   `Graph.IsMinThreeConnSimple` with basic degree and connectivity API.
2. Equivalence between contractibility of an edge `e = uv` (on `|V(G)| ≥ 5`), connectedness after
   deleting every vertex triple `{u, v, z}`, and preservation of loopless `3`-vertex-connectivity
   under single-edge contraction `G.contractEdges {e}`.
3. Thomassen's contractible edge theorem: every finite `3`-connected simple graph with at least `5`
   vertices has a contractible edge.
4. Degree-`3` contractible edge lemmas: at a degree-`3` vertex `v` with neighbors `a, b, c`,
   adjacency `b ~ c` forces `va` to be contractible, non-adjacency `a ≁ b` forces `va` or `vb`
   to be contractible, and hence at least one edge incident to `v` is contractible.
5. Triangle degree-`3` lemma and Halin's theorem: in a minimally `3`-connected simple graph, every
   triangle containing a degree-`3` vertex contains another degree-`3` vertex, and the vertices of
   degree at least `4` induce a forest.

## Main declarations

- `Graph.IsThreeConnSimple`, `Graph.IsContractibleEdge`, `Graph.IsMinThreeConnSimple`
- `Graph.IsThreeConnSimple.isContractibleEdge_iff_forall_connected_deleteVerts_triple`
- `Graph.IsThreeConnSimple.contractEdges_singleton_threeConn`
- `Graph.IsThreeConnSimple.exists_isContractibleEdge`
- `Graph.IsThreeConnSimple.isContractibleEdge_of_deg_three_of_adj`
- `Graph.IsThreeConnSimple.isContractibleEdge_or_of_deg_three_of_not_adj`
- `Graph.IsThreeConnSimple.adj_of_deg_three_of_not_isContractibleEdge`
- `Graph.IsThreeConnSimple.exists_isContractibleEdge_inc_of_deg_three`
- `Graph.IsMinThreeConnSimple.exists_deg_three_of_triangle`
- `Graph.IsMinThreeConnSimple.isForest_induce_deg_ge_four`
-/

@[expose] public section

open Set Function
open scoped Graph

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### 1. Definitions and Basic API -/

section BasicDefs

/-- A multigraph `G` is `3`-connected and simple if it is simple, has at least `4` actual vertices,
and is `3`-vertex-connected. -/
def IsThreeConnSimple (G : Graph α β) : Prop :=
  G.Simple ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3

/-- Unfolding characterization of `Graph.IsThreeConnSimple`. -/
theorem isThreeConnSimple_def (G : Graph α β) :
    G.IsThreeConnSimple ↔ G.Simple ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3 := Iff.rfl

/-- Simp characterization of `Graph.IsThreeConnSimple`. -/
@[simp]
theorem isThreeConnSimple_iff :
    G.IsThreeConnSimple ↔ G.Simple ∧ 4 ≤ V(G).ncard ∧ G.IsVertexConnected 3 := Iff.rfl

/-- A `3`-connected simple multigraph is simple. -/
theorem IsThreeConnSimple.simple (hG : G.IsThreeConnSimple) : G.Simple := hG.1

/-- A `3`-connected simple multigraph is loopless. -/
theorem IsThreeConnSimple.loopless (hG : G.IsThreeConnSimple) : G.Loopless := hG.1.toLoopless

/-- A `3`-connected simple multigraph has at least `4` actual vertices. -/
theorem IsThreeConnSimple.four_le_ncard_vertexSet (hG : G.IsThreeConnSimple) :
    4 ≤ V(G).ncard := hG.2.1

/-- A `3`-connected simple multigraph is `3`-vertex-connected. -/
theorem IsThreeConnSimple.isVertexConnected_three (hG : G.IsThreeConnSimple) :
    G.IsVertexConnected 3 := hG.2.2

/-- A `3`-connected simple multigraph is connected. -/
theorem IsThreeConnSimple.connected (hG : G.IsThreeConnSimple) : G.Connected :=
  hG.2.2.connected (by decide)

/-- A `3`-connected simple multigraph has finite vertex set (since `4 ≤ V(G).ncard`). -/
theorem IsThreeConnSimple.finite_vertexSet (hG : G.IsThreeConnSimple) : V(G).Finite :=
  Set.finite_of_ncard_pos (by have := hG.four_le_ncard_vertexSet; omega)

/-- An edge `e` of `G` is contractible if `e ∈ E(G)` and deleting its endpoints leaves a
`2`-vertex-connected graph. -/
def IsContractibleEdge (G : Graph α β) (e : β) : Prop :=
  e ∈ E(G) ∧ ∀ u v, G.IsLink e u v → (G.deleteVerts {u, v}).IsVertexConnected 2

/-- Unfolding characterization of `Graph.IsContractibleEdge`. -/
theorem isContractibleEdge_def (G : Graph α β) (e : β) :
    G.IsContractibleEdge e ↔
      e ∈ E(G) ∧ ∀ u v, G.IsLink e u v → (G.deleteVerts {u, v}).IsVertexConnected 2 := Iff.rfl

/-- Simp characterization of `Graph.IsContractibleEdge`. -/
@[simp]
theorem isContractibleEdge_iff {e : β} :
    G.IsContractibleEdge e ↔
      e ∈ E(G) ∧ ∀ u v, G.IsLink e u v → (G.deleteVerts {u, v}).IsVertexConnected 2 := Iff.rfl

/-- A multigraph `G` is minimally `3`-connected and simple if it is `3`-connected and simple, and
deleting any single edge destroys `3`-vertex-connectivity. -/
def IsMinThreeConnSimple (G : Graph α β) : Prop :=
  G.IsThreeConnSimple ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).IsVertexConnected 3

/-- Unfolding characterization of `Graph.IsMinThreeConnSimple`. -/
theorem isMinThreeConnSimple_def (G : Graph α β) :
    G.IsMinThreeConnSimple ↔
      G.IsThreeConnSimple ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).IsVertexConnected 3 := Iff.rfl

/-- Simp characterization of `Graph.IsMinThreeConnSimple`. -/
@[simp]
theorem isMinThreeConnSimple_iff :
    G.IsMinThreeConnSimple ↔
      G.IsThreeConnSimple ∧ ∀ e ∈ E(G), ¬ (G.deleteEdges {e}).IsVertexConnected 3 := Iff.rfl

/-! ### Private Separator and Degree Helpers -/

private lemma reachable_mem_of_closed {S A : Set α} {a b : α}
    (hreach : (G.deleteVerts S).Reachable a b) (ha : a ∈ A)
    (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∪ S) : b ∈ A := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hreach; clear hreach
  induction p with
  | nil => exact ha
  | @cons x y z e he r ih =>
    have h := (deleteVerts_isLink G S).mp he
    exact ih ((hclosed x ha y ⟨e, h.1⟩).resolve_right h.2.2)

private lemma eq_empty_of_closed_of_isVertexConnected {k : ℕ} (hconn : G.IsVertexConnected k)
    {S A : Set α} (hS : S.encard < k) (hA : A ⊆ V(G) \ S)
    (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∪ S)
    {b : α} (hb : b ∈ V(G) \ S) (hbA : b ∉ A) : A = ∅ := by
  by_contra hAne
  obtain ⟨a, haA⟩ := Set.ne_empty_iff_nonempty.mp hAne
  have hreach := (isVertexReachable_iff.mp
    (hconn.isVertexReachable ⟨a, (hA haA).1⟩ ⟨b, hb.1⟩)) hS (hA haA).2 hb.2
  exact hbA (reachable_mem_of_closed hreach haA hclosed)

private lemma exists_adj_of_closed_fail {k : ℕ} (hconn : G.IsVertexConnected k)
    {S A : Set α} (hS : S.encard < k) (hA : A ⊆ V(G) \ S) (hAne : A.Nonempty)
    {b : α} (hb : b ∈ V(G) \ S) (hbA : b ∉ A) :
    ∃ x ∈ A, ∃ y, G.Adj x y ∧ y ∉ A ∧ y ∉ S := by
  by_contra h; push Not at h
  exact hAne.ne_empty (eq_empty_of_closed_of_isVertexConnected hconn hS hA
    (fun x hx y hxy ↦ by
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr (h x hx y hxy hyA))
    hb hbA)

private lemma not_connected_deleteVerts_iff {S : Set α} (hne : (V(G) \ S).Nonempty) :
    ¬ (G.deleteVerts S).Connected ↔
      ∃ A B : Set α, A ⊆ V(G) \ S ∧ B ⊆ V(G) \ S ∧ A.Nonempty ∧ B.Nonempty ∧
        Disjoint A B ∧ A ∪ B = V(G) \ S ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  constructor
  · intro hnc; obtain ⟨a, ha⟩ := hne
    let A : Set α := {x ∈ V(G) \ S | (G.deleteVerts S).Reachable a x}
    have hAsub : A ⊆ V(G) \ S := fun _ hx ↦ hx.1
    have hBne : ((V(G) \ S) \ A).Nonempty := by
      by_contra hBe; rw [Set.not_nonempty_iff_eq_empty] at hBe
      refine hnc (connected_iff_forall_reachable.mpr ⟨by simpa using ⟨a, ha⟩, fun x y hx hy ↦ ?_⟩)
      simp only [vertexSet_deleteVerts] at hx hy
      have hxA : x ∈ A := by by_contra h; exact Set.notMem_empty x (hBe ▸ ⟨hx, h⟩)
      have hyA : y ∈ A := by by_contra h; exact Set.notMem_empty y (hBe ▸ ⟨hy, h⟩)
      exact hxA.2.symm.trans hyA.2
    refine ⟨A, (V(G) \ S) \ A, hAsub, sdiff_subset, ⟨a, ha, Reachable.refl (by simpa using ha)⟩,
      hBne, disjoint_sdiff_self_right, union_sdiff_cancel hAsub, fun x hxA y hyB ⟨e, hxy⟩ ↦ ?_⟩
    exact hyB.2 ⟨hyB.1, hxA.2.trans (IsLink.reachable (e := e)
      ((deleteVerts_isLink G S).mpr ⟨hxy, hxA.1.2, hyB.1.2⟩))⟩
  · rintro ⟨A, B, hAsub, hBsub, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hAB, hno⟩ hc
    have hreach := hc.reachable (by simpa using hAsub ha) (by simpa using hBsub hb)
    have hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∪ S := fun x hx y hxy ↦ by
      by_cases hyS : y ∈ S
      · exact Or.inr hyS
      · have hyVS : y ∈ V(G) \ S := ⟨hxy.right_mem, hyS⟩
        rw [← hAB] at hyVS
        exact Or.inl (hyVS.resolve_right fun hyB ↦ hno x hx y hyB hxy)
    exact disjoint_left.mp hdisj (reachable_mem_of_closed hreach ha hclosed) hb

private lemma degree_eq_ncard_neighborSet (hS : G.Simple) (v : α) :
    G.degree v = {w : α | G.Adj v w}.ncard := by
  let _ := hS; let _ := hS.toLoopless
  have hex : ∀ e : G.incidenceSet v, ∃ w, G.IsLink e.val v w := fun e ↦ e.property
  choose f hf using hex
  have hbij : Function.Bijective
      (fun e : G.incidenceSet v ↦ (⟨f e, ⟨e.val, hf e⟩⟩ : {w | G.Adj v w})) :=
    ⟨fun e₁ e₂ hEq ↦ by
        have hfw : f e₁ = f e₂ := congrArg Subtype.val hEq
        exact Subtype.ext ((hf e₁).eq (hfw ▸ hf e₂)),
      fun ⟨w, e, hvw⟩ ↦ ⟨⟨e, hvw.inc_left⟩, Subtype.ext
        (((hf ⟨e, hvw.inc_left⟩).right_eq_or_eq hvw).resolve_left fun h ↦
          (hf ⟨e, hvw.inc_left⟩).ne h.symm)⟩⟩
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

/-- Every vertex of a `3`-connected simple multigraph has degree at least `3`. -/
theorem IsThreeConnSimple.three_le_degree (hG : G.IsThreeConnSimple) {v : α} (hv : v ∈ V(G)) :
    3 ≤ G.degree v := by
  have hVfin : V(G).Finite := hG.finite_vertexSet
  rw [degree_eq_ncard_neighborSet hG.simple v]
  let N : Set α := {w : α | G.Adj v w}
  change 3 ≤ N.ncard
  have hNfin : N.Finite := hVfin.subset fun _ hw ↦ hw.right_mem
  by_contra hlt; push Not at hlt
  have hNenc : N.encard < 3 := by rw [← hNfin.cast_ncard_eq]; exact_mod_cast hlt
  have hvN : v ∉ N := fun h ↦ let _ := hG.loopless; G.not_adj_self v h
  have hsub_card : (insert v N).ncard ≤ 3 := by rw [Set.ncard_insert_of_notMem hvN hNfin]; omega
  have hne : (V(G) \ insert v N).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have := Set.ncard_le_ncard hempty (hNfin.insert v); have := hG.four_le_ncard_vertexSet; omega
  obtain ⟨b, hbV, hbnot⟩ := hne
  have hreach := (isVertexReachable_iff.mp
    (hG.isVertexConnected_three.isVertexReachable ⟨v, hv⟩ ⟨b, hbV⟩))
    hNenc hvN fun h ↦ hbnot (Or.inr h)
  exact hbnot (Or.inl (reachable_mem_of_closed hreach rfl fun x hx y hxy ↦
    Or.inr (by rw [mem_singleton_iff.mp hx] at hxy; exact hxy)))

end BasicDefs

/-! ### 2. Contractibility Equivalences and Single-Edge Contraction -/

section ContractibleEquiv

private lemma deleteVerts_triple_eq (u v z : α) :
    G.deleteVerts ({u, v, z} : Set α) = (G.deleteVerts {u, v}).deleteVerts {z} := by
  refine Graph.ext ?_ fun _ _ _ ↦ by
    simp only [deleteVerts_isLink, mem_insert_iff, mem_singleton_iff]; tauto
  ext w; simp only [vertexSet_deleteVerts, mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto

/-- On a `3`-connected simple graph with at least `5` vertices, an edge `e = uv` is contractible
if and only if deleting every vertex triple `{u, v, z}` leaves a connected graph. -/
theorem IsThreeConnSimple.isContractibleEdge_iff_forall_connected_deleteVerts_triple
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {e : β} {u v : α} (huv : G.IsLink e u v) :
    G.IsContractibleEdge e ↔ ∀ z : α, (G.deleteVerts ({u, v, z} : Set α)).Connected := by
  let _ : G.Loopless := hG.loopless
  have hVfin : V(G).Finite := hG.finite_vertexSet
  have hcard_del : 3 ≤ V(G.deleteVerts {u, v}).ncard := by
    rw [vertexSet_deleteVerts]
    have hEq : V(G) \ ({u, v} : Set α) = (V(G) \ {u}) \ {v} := by
      ext w; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
    have hv_in : v ∈ V(G) \ {u} := ⟨huv.right_mem, huv.ne.symm⟩
    rw [hEq, Set.ncard_sdiff_singleton_of_mem hv_in, Set.ncard_sdiff_singleton_of_mem huv.left_mem]
    omega
  constructor
  · intro he z
    have h2 : (G.deleteVerts {u, v}).IsVertexConnected 2 := he.2 u v huv
    rw [deleteVerts_triple_eq, connected_iff_forall_reachable]
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · rw [vertexSet_deleteVerts]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := Set.ncard_le_ncard hempty (Set.finite_singleton z)
      rw [Set.ncard_singleton] at hle; omega
    · rw [vertexSet_deleteVerts] at hx hy
      exact (isVertexReachable_iff.mp (h2.isVertexReachable ⟨x, hx.1⟩ ⟨y, hy.1⟩))
        (by simp) hx.2 hy.2
  · intro hall
    refine ⟨huv.edge_mem, fun u' v' huv' ↦ ?_⟩
    have hpair_eq : ({u', v'} : Set α) = {u, v} := by
      rcases huv'.left_eq_or_eq huv with h1 | h1 <;> rcases huv'.right_eq_or_eq huv with h2 | h2
      exacts [(huv'.ne (h1.trans h2.symm)).elim, by rw [h1, h2],
        by rw [h1, h2, Set.pair_comm], (huv'.ne (h1.trans h2.symm)).elim]
    rw [hpair_eq]
    refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩
    · have : Finite V(G.deleteVerts {u, v}) := by
        rw [vertexSet_deleteVerts]; exact hVfin.sdiff.to_subtype
      rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; exact_mod_cast hcard_del
    · change (G.deleteVerts {u, v}).IsVertexReachable 2 s t
      rw [isVertexReachable_iff]
      intro X hX hs ht
      have hXsub : X.Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp (by simpa using hX))
      by_cases hXe : X = ∅
      · subst hXe; rw [deleteVerts_empty]
        have hconn_u := hall u
        rw [show ({u, v, u} : Set α) = {u, v} by ext w; simp; tauto] at hconn_u
        exact hconn_u.reachable s.property t.property
      · obtain ⟨z, hzX⟩ := Set.ne_empty_iff_nonempty.mp hXe
        rw [hXsub.eq_singleton_of_mem hzX, ← deleteVerts_triple_eq]
        have hmem : ∀ w : V(G.deleteVerts {u, v}), (w : α) ∉ X →
            (w : α) ∈ V(G.deleteVerts ({u, v, z} : Set α)) := fun w hw ↦ by
          have hw2 := w.property; rw [hXsub.eq_singleton_of_mem hzX] at hw
          simp only [vertexSet_deleteVerts, mem_sdiff, mem_insert_iff,
            mem_singleton_iff] at hw2 hw ⊢
          tauto
        exact (hall z).reachable (hmem s hs) (hmem t ht)

private lemma contractProj_singleton_eq_iff {e : β} {u v x y : α}
    (huv : G.IsLink e u v) (hx : x ∈ V(G)) :
    G.contractProj {e} x = G.contractProj {e} y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c f hf r ih =>
      have hfab : G.IsLink e a b := (mem_singleton_iff.mp hf.1) ▸ hf.2
      have hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨ a = b := by
        rcases hfab.left_eq_or_eq huv with rfl | rfl <;>
          rcases hfab.right_eq_or_eq huv with rfl | rfl <;> tauto
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | hab <;>
        rcases ih with hbc | ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩ <;> grind
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [Reachable.refl hx, IsLink.reachable (e := e) ⟨mem_singleton e, huv⟩,
      IsLink.reachable (e := e) ⟨mem_singleton e, huv.symm⟩]

private lemma contractEdges_deleteVerts_reachable_of_deleteVerts {e : β} {u v : α}
    (huv : G.IsLink e u v) {X : Set (Quotient (G.contractSetoid {e}))}
    {S : Set α} (hS : ∀ a ∈ V(G), G.contractProj {e} a ∈ X → a ∈ S)
    {x y : α} (hr : (G.deleteVerts S).Reachable x y) :
    ((G.contractEdges {e}).deleteVerts X).Reachable
      (G.contractProj {e} x) (G.contractProj {e} y) := by
  obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
  induction p with
  | nil =>
    simp only [vertexSet_deleteVerts, mem_sdiff] at hx
    refine Reachable.refl ?_
    simp only [vertexSet_deleteVerts, vertexSet_contractEdges, mem_sdiff]
    exact ⟨mem_image_of_mem _ hx.1, fun hX ↦ hx.2 (hS _ hx.1 hX)⟩
  | @cons a b c f hf r ih =>
    have hfab := (deleteVerts_isLink G S).mp hf
    have hbc := ih (by rw [vertexSet_deleteVerts]; exact ⟨hfab.1.right_mem, hfab.2.2⟩)
    by_cases hfe : f = e
    · have heab : G.IsLink e a b := hfe ▸ hfab.1
      have heq : G.contractProj {e} a = G.contractProj {e} b := by
        rw [contractProj_singleton_eq_iff huv heab.left_mem]
        rcases heab.left_eq_or_eq huv with rfl | rfl <;>
          rcases heab.right_eq_or_eq huv with rfl | rfl <;> tauto
      rwa [heq]
    · have hlink : ((G.contractEdges {e}).deleteVerts X).IsLink f
          (G.contractProj {e} a) (G.contractProj {e} b) := by
        rw [deleteVerts_isLink, contractEdges_isLink]
        exact ⟨⟨a, b, hfab.1, hfe, rfl, rfl⟩,
          fun hX ↦ hfab.2.1 (hS a hfab.1.left_mem hX),
          fun hX ↦ hfab.2.2 (hS b hfab.1.right_mem hX)⟩
      exact hlink.reachable.trans hbc

/-- Contracting a contractible edge of a finite `3`-connected simple graph with at least `5`
vertices yields a loopless `3`-vertex-connected graph with at least `4` vertices. -/
theorem IsThreeConnSimple.contractEdges_singleton_threeConn [Finite V(G)]
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {e : β} (he : G.IsContractibleEdge e) :
    (G.contractEdges {e}).Loopless ∧
      4 ≤ V(G.contractEdges {e}).ncard ∧
      (G.contractEdges {e}).IsVertexConnected 3 := by
  let _ : G.Simple := hG.simple
  let _ : G.Loopless := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he.1
  have hproj_uv : G.contractProj {e} u = G.contractProj {e} v :=
    (contractProj_singleton_eq_iff huv huv.left_mem).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hloopless : (G.contractEdges {e}).Loopless := ⟨fun f w hloop ↦ by
    rw [← isLink_self_iff, contractEdges_isLink] at hloop
    obtain ⟨x, y, hfxy, hfe, hxw, hyw⟩ := hloop
    rcases (contractProj_singleton_eq_iff huv hfxy.left_mem).mp (hxw.trans hyw.symm) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hfxy.ne rfl, hfe (hfxy.eq huv), hfe (hfxy.eq huv.symm)]⟩
  have hVcard : 4 ≤ V(G.contractEdges {e}).ncard := by
    rw [vertexSet_contractEdges]
    have himg : G.contractProj {e} '' V(G) = G.contractProj {e} '' (V(G) \ {v}) := by
      refine subset_antisymm ?_ (image_mono sdiff_subset)
      rintro w ⟨x, hxV, rfl⟩
      by_cases hxv : x = v
      · exact ⟨u, ⟨huv.left_mem, huv.ne⟩, hxv ▸ hproj_uv⟩
      · exact ⟨x, ⟨hxV, hxv⟩, rfl⟩
    have hinj : InjOn (G.contractProj {e}) (V(G) \ {v}) := fun x hx y hy hxy ↦ by
      rcases (contractProj_singleton_eq_iff huv hx.1).mp hxy with h | ⟨_, rfl⟩ | ⟨rfl, _⟩
      exacts [h, (hy.2 rfl).elim, (hx.2 rfl).elim]
    have hnc_img : (G.contractProj {e} '' (V(G) \ {v})).ncard = (V(G) \ {v}).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (Equiv.Set.imageOfInjOn (G.contractProj {e}) (V(G) \ {v}) hinj)).symm
    rw [himg, hnc_img, Set.ncard_sdiff_singleton_of_mem huv.right_mem]; omega
  refine ⟨hloopless, hVcard, SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩⟩
  · have : Finite V(G.contractEdges {e}) := by
      rw [vertexSet_contractEdges]; exact (hVfin.image _).to_subtype
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; exact_mod_cast hVcard
  · change (G.contractEdges {e}).IsVertexReachable 3 s t
    rw [isVertexReachable_iff]
    intro X hX hs ht
    obtain ⟨x, hxV, hxs⟩ : ∃ x ∈ V(G), G.contractProj {e} x = s.val := by
      simpa [vertexSet_contractEdges] using s.property
    obtain ⟨y, hyV, hyt⟩ : ∃ y ∈ V(G), G.contractProj {e} y = t.val := by
      simpa [vertexSet_contractEdges] using t.property
    rw [← hxs, ← hyt]
    let S : Set α := {a ∈ V(G) | G.contractProj {e} a ∈ X}
    have hxS : x ∉ S := fun h ↦ hs (hxs ▸ h.2)
    have hyS : y ∉ S := fun h ↦ ht (hyt ▸ h.2)
    by_cases hwe : G.contractProj {e} u ∈ X
    · have hXdiff_sub : (X \ {G.contractProj {e} u}).Subsingleton := by
        have hlt : X.encard < (3 : ℕ∞) := by simpa using hX
        have hXle : X.encard ≤ 2 := Order.le_of_lt_add_one hlt
        have hXfin : X.Finite := Set.finite_of_encard_le_coe hXle
        have hXnc : X.ncard ≤ 2 := by
          rw [← Nat.cast_le (α := ℕ∞), hXfin.cast_ncard_eq]; exact hXle
        have hcard_le : (X \ {G.contractProj {e} u}).ncard ≤ 1 := by
          rw [Set.ncard_sdiff_singleton_of_mem hwe]; omega
        exact Set.encard_le_one_iff_subsingleton.mp (by
          rw [← hXfin.sdiff.cast_ncard_eq]; exact_mod_cast hcard_le)
      have hne_proj : ∀ a ∈ V(G), a ≠ u → a ≠ v →
          G.contractProj {e} a ≠ G.contractProj {e} u := fun a ha hau hav hEq ↦ by
        rcases (contractProj_singleton_eq_iff huv ha).mp hEq with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [hau rfl, hau rfl, hav rfl]
      have hS_sub : ∃ z : α, S ⊆ ({u, v, z} : Set α) ∧ z ∉ ({x, y} : Set α) := by
        by_cases hother : ∃ z ∈ S, z ≠ u ∧ z ≠ v
        · obtain ⟨z, hzS, hzu, hzv⟩ := hother
          refine ⟨z, fun a haS ↦ ?_, by rintro (rfl | rfl); exacts [hxS hzS, hyS hzS]⟩
          by_cases hau : a = u
          · exact Or.inl hau
          · by_cases hav : a = v
            · exact Or.inr (Or.inl hav)
            · refine Or.inr (Or.inr ?_)
              have hpeq := hXdiff_sub ⟨haS.2, hne_proj a haS.1 hau hav⟩
                ⟨hzS.2, hne_proj z hzS.1 hzu hzv⟩
              rcases (contractProj_singleton_eq_iff huv haS.1).mp hpeq with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
              exacts [h, (hau rfl).elim, (hav rfl).elim]
        · push Not at hother
          refine ⟨u, fun a haS ↦ by
            by_cases hau : a = u
            · exact Or.inl hau
            · exact Or.inr (Or.inl (hother a haS hau)),
            by rintro (rfl | rfl)
               exacts [hxS ⟨huv.left_mem, hwe⟩, hyS ⟨huv.left_mem, hwe⟩]⟩
      obtain ⟨z, hSsub, hzxy⟩ := hS_sub
      have hmem_tr : ∀ w ∈ V(G), w ∉ S → w ≠ z → w ∈ V(G.deleteVerts ({u, v, z} : Set α)) :=
        fun w hwV hwS hwz ↦ by
          rw [vertexSet_deleteVerts]
          refine ⟨hwV, ?_⟩
          rintro (rfl | rfl | rfl)
          exacts [hwS ⟨huv.left_mem, hwe⟩, hwS ⟨huv.right_mem, hproj_uv ▸ hwe⟩, hwz rfl]
      have hr_tr :=
        ((hG.isContractibleEdge_iff_forall_connected_deleteVerts_triple hV huv).mp he z).reachable
          (hmem_tr x hxV hxS fun h ↦ hzxy (Or.inl h.symm))
          (hmem_tr y hyV hyS fun h ↦ hzxy (Or.inr h.symm))
      exact contractEdges_deleteVerts_reachable_of_deleteVerts huv
        (fun a ha hXa ↦ hSsub ⟨ha, hXa⟩) hr_tr
    · have hSinj : InjOn (G.contractProj {e}) S := fun a haS b hbS hab ↦ by
        rcases (contractProj_singleton_eq_iff huv haS.1).mp hab with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [h, (hwe haS.2).elim, (hwe (hproj_uv ▸ haS.2)).elim]
      have hSenc : S.encard < 3 :=
        (Set.encard_le_encard_of_injOn (s := S) (t := X) (fun _ ha ↦ ha.2) hSinj).trans_lt hX
      exact contractEdges_deleteVerts_reachable_of_deleteVerts huv (S := S)
        (fun _ ha hXa ↦ ⟨ha, hXa⟩)
        ((isVertexReachable_iff.mp
          (hG.isVertexConnected_three.isVertexReachable ⟨x, hxV⟩ ⟨y, hyV⟩)) hSenc hxS hyS)

end ContractibleEquiv

/-! ### 3. Thomassen's Contractible Edge Theorem -/

section Thomassen

private lemma encard_pair_lt_three (p q : α) : ({p, q} : Set α).encard < 3 := by
  calc ({p, q} : Set α).encard ≤ ({q} : Set α).encard + 1 := Set.encard_insert_le {q} p
    _ = 2 := by rw [Set.encard_singleton]; norm_num
    _ < 3 := by decide

private lemma encard_singleton_lt_three (p : α) : ({p} : Set α).encard < 3 := by
  rw [Set.encard_singleton]; decide

private def IsTripleSep (G : Graph α β) (u v z : α) (A B : Set α) : Prop :=
  A ⊆ V(G) \ {u, v, z} ∧ B ⊆ V(G) \ {u, v, z} ∧ A.Nonempty ∧ B.Nonempty ∧
    Disjoint A B ∧ A ∪ B = V(G) \ {u, v, z} ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

private lemma IsTripleSep.symm {u v z : α} {A B : Set α} (h : IsTripleSep G u v z A B) :
    IsTripleSep G u v z B A :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, by rw [union_comm, h.2.2.2.2.2.1],
    fun x hx y hy hxy ↦ h.2.2.2.2.2.2 y hy x hx hxy.symm⟩

private lemma IsTripleSep.adj_mem {u v z : α} {A B : Set α} (h : IsTripleSep G u v z A B)
    {x y : α} (hx : x ∈ A) (hxy : G.Adj x y) : y ∈ A ∪ ({u, v, z} : Set α) := by
  by_cases hyS : y ∈ ({u, v, z} : Set α)
  · exact Or.inr hyS
  · have hyVS : y ∈ V(G) \ {u, v, z} := ⟨hxy.right_mem, hyS⟩
    rw [← h.2.2.2.2.2.1] at hyVS
    exact Or.inl (hyVS.resolve_right fun hyB ↦ h.2.2.2.2.2.2 x hx y hyB hxy)

private lemma IsTripleSep.not_mem_left_union {u v z : α} {A B : Set α}
    (h : IsTripleSep G u v z A B) {w : α} (hw : w ∈ B) : w ∉ A ∪ ({u, v, z} : Set α) :=
  fun hm ↦ hm.elim (fun hA ↦ disjoint_left.mp h.2.2.2.2.1 hA hw) (h.2.1 hw).2

private lemma IsTripleSep.exists_adj_of_mem_triple (hconn : G.IsVertexConnected 3)
    {u v z : α} {A B : Set α} (h : IsTripleSep G u v z A B) :
    (∃ a ∈ A, G.Adj u a) ∧ (∃ a ∈ A, G.Adj v a) ∧ (∃ a ∈ A, G.Adj z a) := by
  have haux : ∀ p q r : α, ({u, v, z} : Set α) = {p, q, r} → ∃ a ∈ A, G.Adj r a := by
    intro p q r heq
    have hAsub : A ⊆ V(G) \ {p, q} := fun a ha ↦ by
      have ha' := h.1 ha; rw [heq] at ha'
      exact ⟨ha'.1, fun hm ↦
        ha'.2 (by simp only [mem_insert_iff, mem_singleton_iff] at hm ⊢; tauto)⟩
    obtain ⟨b, hbB⟩ := h.2.2.2.1
    have hbVS : b ∈ V(G) \ {p, q} := by
      have hb' := h.2.1 hbB; rw [heq] at hb'
      exact ⟨hb'.1, fun hm ↦
        hb'.2 (by simp only [mem_insert_iff, mem_singleton_iff] at hm ⊢; tauto)⟩
    obtain ⟨a, haA, y, hay, hyA, hyS⟩ := exists_adj_of_closed_fail hconn
      (encard_pair_lt_three p q) hAsub h.2.2.1 hbVS (disjoint_right.mp h.2.2.2.2.1 hbB)
    have hyT := h.adj_mem haA hay; rw [heq] at hyT
    rcases hyT with hyA' | h1 | h2 | h3
    · exact (hyA hyA').elim
    · exact (hyS (Or.inl h1)).elim
    · exact (hyS (Or.inr h2)).elim
    · exact ⟨a, haA, h3 ▸ hay.symm⟩
  exact ⟨haux v z u (by ext w; simp; tauto), haux u z v (by ext w; simp; tauto), haux u v z rfl⟩

private lemma IsTripleSep.third_mem_and_ne (hconn : G.IsVertexConnected 3)
    {u v z : α} {A B : Set α} (h : IsTripleSep G u v z A B) :
    z ∈ V(G) ∧ z ≠ u ∧ z ≠ v := by
  obtain ⟨_, -, hza⟩ := (h.exists_adj_of_mem_triple hconn).2.2
  have hne : ∀ hpair : ({u, v, z} : Set α) = {u, v}, False := fun hpair ↦ by
    obtain ⟨b, hbB⟩ := h.2.2.2.1
    exact h.2.2.1.ne_empty (eq_empty_of_closed_of_isVertexConnected hconn
      (encard_pair_lt_three u v) (hpair ▸ h.1) (fun x hx y hxy ↦ hpair ▸ h.adj_mem hx hxy)
      (hpair ▸ h.2.1 hbB) (disjoint_right.mp h.2.2.2.2.1 hbB))
  refine ⟨hza.left_mem, fun hz ↦ hne ?_, fun hz ↦ hne ?_⟩
  · subst hz; ext w; simp [or_comm]
  · subst hz; ext w; simp

private lemma not_isContractibleEdge_iff_exists_tripleSep (hG : G.IsThreeConnSimple)
    (hV : 5 ≤ V(G).ncard) {e : β} {u v : α} (huv : G.IsLink e u v) :
    ¬ G.IsContractibleEdge e ↔ ∃ z A B, IsTripleSep G u v z A B := by
  rw [hG.isContractibleEdge_iff_forall_connected_deleteVerts_triple hV huv]
  push Not
  refine exists_congr fun z ↦ not_connected_deleteVerts_iff ?_
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hle := Set.ncard_le_ncard hempty (((Set.finite_singleton z).insert v).insert u)
  have h3 : ({u, v, z} : Set α).ncard ≤ 3 := by
    calc ({u, v, z} : Set α).ncard ≤ ({v, z} : Set α).ncard + 1 := Set.ncard_insert_le u {v, z}
      _ ≤ ({z} : Set α).ncard + 1 + 1 := by grw [Set.ncard_insert_le v {z}]
      _ = 3 := by rw [Set.ncard_singleton]
  omega

/-- **Thomassen's Contractible Edge Theorem**: every finite `3`-connected simple multigraph with
at least `5` vertices contains a contractible edge. -/
theorem IsThreeConnSimple.exists_isContractibleEdge {G : Graph α β} [Finite V(G)]
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) : ∃ e, G.IsContractibleEdge e := by
  classical
  have hVfin : V(G).Finite := Set.toFinite V(G)
  by_contra hno; push Not at hno
  let P : ℕ → Prop := fun n ↦
    ∃ e x y z A B, G.IsLink e x y ∧ IsTripleSep G x y z A B ∧ A.ncard = n
  have hPne : ∃ n, P n := by
    obtain ⟨x₀, hx₀⟩ := hG.connected.nonempty
    have hdeg := hG.three_le_degree hx₀
    rw [degree_eq_ncard_neighborSet hG.simple x₀] at hdeg
    obtain ⟨y₀, e₀, he₀⟩ : ({w : α | G.Adj x₀ w}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨z₀, A₀, B₀, hsep₀⟩ :=
      (not_isContractibleEdge_iff_exists_tripleSep hG hV he₀).mp (hno e₀)
    exact ⟨A₀.ncard, e₀, x₀, y₀, z₀, A₀, B₀, he₀, hsep₀, rfl⟩
  obtain ⟨e, x, y, z, A, B, hxy, hsep, hAcard⟩ := Nat.find_spec hPne
  obtain ⟨u, huA, hzu⟩ := (hsep.exists_adj_of_mem_triple hG.isVertexConnected_three).2.2
  obtain ⟨e', he'⟩ := hzu
  obtain ⟨w, A'₀, B'₀, hsep'₀⟩ :=
    (not_isContractibleEdge_iff_exists_tripleSep hG hV he').mp (hno e')
  have hswap : ∃ A' B', IsTripleSep G z u w A' B' ∧ x ∉ A' ∧ y ∉ A' := by
    by_cases hxA' : x ∈ A'₀
    · exact ⟨B'₀, A'₀, hsep'₀.symm, disjoint_left.mp hsep'₀.2.2.2.2.1 hxA',
        fun hyB' ↦ hsep'₀.2.2.2.2.2.2 x hxA' y hyB' hxy.adj⟩
    · by_cases hyA' : y ∈ A'₀
      · exact ⟨B'₀, A'₀, hsep'₀.symm, fun hxB' ↦ hsep'₀.2.2.2.2.2.2 y hyA' x hxB' hxy.adj.symm,
          disjoint_left.mp hsep'₀.2.2.2.2.1 hyA'⟩
      · exact ⟨A'₀, B'₀, hsep'₀, hxA', hyA'⟩
  obtain ⟨A', B', hsep', hxA', hyA'⟩ := hswap
  obtain ⟨v, hvA', huv⟩ := (hsep'.exists_adj_of_mem_triple hG.isVertexConnected_three).2.1
  have hvA : v ∈ A := (hsep.adj_mem huA huv).resolve_right (by
    rintro (rfl | rfl | rfl)
    exacts [hxA' hvA', hyA' hvA', (hsep'.1 hvA').2 (Or.inl rfl)])
  have hAA'_sub : A ∩ A' ⊆ V(G) \ {z, u, w} := inter_subset_right.trans hsep'.1
  let B'' : Set α := (V(G) \ {z, u, w}) \ (A ∩ A')
  have hB''_ne : B''.Nonempty := by
    obtain ⟨b', hb'⟩ := hsep'.2.2.2.1
    exact ⟨b', hsep'.2.1 hb', fun h ↦ disjoint_right.mp hsep'.2.2.2.2.1 hb' h.2⟩
  have hsep'' : IsTripleSep G z u w (A ∩ A') B'' := by
    refine ⟨hAA'_sub, sdiff_subset, ⟨v, hvA, hvA'⟩, hB''_ne, disjoint_sdiff_self_right,
      union_sdiff_cancel hAA'_sub, fun a ha b hb hab ↦ ?_⟩
    have hbA' : b ∈ A' := (hsep'.adj_mem ha.2 hab).resolve_right hb.1.2
    have hbA : b ∈ A := (hsep.adj_mem ha.1 hab).resolve_right (by
      rintro (rfl | rfl | rfl)
      exacts [hxA' hbA', hyA' hbA', hb.1.2 (Or.inl rfl)])
    exact hb.2 ⟨hbA, hbA'⟩
  have hlt : (A ∩ A').ncard < Nat.find hPne := by
    rw [← hAcard]
    refine Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
      (hsep'.1 (hEq.symm.subset huA).2).2 (Or.inr (Or.inl rfl))⟩)
      (hVfin.subset (hsep.1.trans sdiff_subset))
  exact Nat.find_min hPne hlt ⟨e', z, u, w, A ∩ A', B'', he', hsep'', rfl⟩

end Thomassen

/-! ### 4. Degree-3 Contractible Edge Lemmas -/

section DegreeThree

private lemma adj_iff_of_deg_three (hG : G.IsThreeConnSimple) {v a b c : α}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3) (w : α) :
    G.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
  have hVfin : V(G).Finite := hG.finite_vertexSet
  have hNcard : ({w : α | G.Adj v w}).ncard = 3 := by
    rw [← degree_eq_ncard_neighborSet hG.simple v, hv3]
  have hNfin : ({w : α | G.Adj v w}).Finite := hVfin.subset fun _ h ↦ h.right_mem
  have hsub : ({a, b, c} : Set α) ⊆ {w : α | G.Adj v w} := by
    rintro x (rfl | rfl | rfl); exacts [hva, hvb, hvc]
  have hcard3 : ({a, b, c} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
  have hmem := Set.ext_iff.mp (Set.eq_of_subset_of_ncard_le hsub (by omega) hNfin) w
  simpa [mem_insert_iff, mem_singleton_iff] using hmem.symm

private lemma tripleSep_deg_three_split (hG : G.IsThreeConnSimple) {v a b c z : α}
    {A₁ A₂ : Set α} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hsep : IsTripleSep G v a z A₁ A₂) :
    (b ∈ A₁ ∧ c ∈ A₂) ∨ (c ∈ A₁ ∧ b ∈ A₂) := by
  obtain ⟨x₁, hx₁, hvx₁⟩ := (hsep.exists_adj_of_mem_triple hG.isVertexConnected_three).1
  obtain ⟨x₂, hx₂, hvx₂⟩ := (hsep.symm.exists_adj_of_mem_triple hG.isVertexConnected_three).1
  have hx₁_bc : x₁ = b ∨ x₁ = c :=
    ((adj_iff_of_deg_three hG hva hvb hvc hab hac hbc hv3 x₁).mp hvx₁).resolve_left
      fun h ↦ (hsep.1 hx₁).2 (Or.inr (Or.inl h))
  have hx₂_bc : x₂ = b ∨ x₂ = c :=
    ((adj_iff_of_deg_three hG hva hvb hvc hab hac hbc hv3 x₂).mp hvx₂).resolve_left
      fun h ↦ (hsep.2.1 hx₂).2 (Or.inr (Or.inl h))
  rcases hx₁_bc with rfl | rfl <;> rcases hx₂_bc with rfl | rfl
  · exact (disjoint_left.mp hsep.2.2.2.2.1 hx₁ hx₂).elim
  · exact Or.inl ⟨hx₁, hx₂⟩
  · exact Or.inr ⟨hx₁, hx₂⟩
  · exact (disjoint_left.mp hsep.2.2.2.2.1 hx₁ hx₂).elim

/-- **Triangle Contractible Edge Lemma**: at a degree-`3` vertex `v` with distinct neighbors
`a, b, c` in a `3`-connected simple graph on at least `5` vertices, if `b` and `c` are adjacent,
then the edge `va` is contractible. -/
theorem IsThreeConnSimple.isContractibleEdge_of_deg_three_of_adj
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {v a b c : α} {ea eb ec : β}
    (hva : G.IsLink ea v a) (hvb : G.IsLink eb v b) (hvc : G.IsLink ec v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hadj : G.Adj b c) : G.IsContractibleEdge ea := by
  by_contra hnc
  obtain ⟨z, A₁, A₂, hsep⟩ :=
    (not_isContractibleEdge_iff_exists_tripleSep hG hV hva).mp hnc
  rcases tripleSep_deg_three_split hG hva.adj hvb.adj hvc.adj hab hac hbc hv3 hsep with
    ⟨hb, hc⟩ | ⟨hc, hb⟩
  · exact hsep.2.2.2.2.2.2 b hb c hc hadj
  · exact hsep.2.2.2.2.2.2 c hc b hb hadj.symm

private lemma inter_empty_of_third_mem_right (hG : G.IsThreeConnSimple)
    {v a b c za zb : α} {A₁ A₂ B₁ B₂ : Set α}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hsepA : IsTripleSep G v a za A₁ A₂) (hsepB : IsTripleSep G v b zb B₁ B₂)
    (hbA₁ : b ∈ A₁) (hcA₂ : c ∈ A₂) (haB₁ : a ∈ B₁) (hcB₂ : c ∈ B₂)
    (hzaB₂ : za ∈ B₂) : A₂ ∩ B₁ = ∅ := by
  have hsub : A₂ ∩ B₁ ⊆ V(G) \ {a, zb} := fun w hw ↦ ⟨(hsepA.2.1 hw.1).1, by
    rintro (rfl | rfl)
    exacts [(hsepA.2.1 hw.1).2 (Or.inr (Or.inl rfl)), (hsepB.1 hw.2).2 (Or.inr (Or.inr rfl))]⟩
  have hclosed : ∀ w ∈ A₂ ∩ B₁, ∀ y, G.Adj w y → y ∈ (A₂ ∩ B₁) ∪ {a, zb} := fun w hw y hwy ↦ by
    have hyA := hsepA.symm.adj_mem hw.1 hwy
    have hyB := hsepB.adj_mem hw.2 hwy
    have hyv : y ≠ v := fun h ↦ by
      rcases (adj_iff_of_deg_three hG hva hvb hvc hab hac hbc hv3 w).mp (h ▸ hwy.symm) with
        rfl | rfl | rfl
      exacts [(hsepA.2.1 hw.1).2 (Or.inr (Or.inl rfl)),
        (hsepB.1 hw.2).2 (Or.inr (Or.inl rfl)), disjoint_left.mp hsepB.2.2.2.2.1 hw.2 hcB₂]
    by_cases hyS : y ∈ ({a, zb} : Set α)
    · exact Or.inr hyS
    · refine Or.inl ⟨?_, ?_⟩
      · rcases hyA with h1 | h2 | h3 | h4
        exacts [h1, (hyv h2).elim, (hyS (Or.inl h3)).elim,
          (hsepB.not_mem_left_union hzaB₂ (h4 ▸ hyB)).elim]
      · rcases hyB with h1 | h2 | h3 | h4
        exacts [h1, (hyv h2).elim, (hsepA.symm.not_mem_left_union hbA₁ (h3 ▸ hyA)).elim,
          (hyS (Or.inr h4)).elim]
  exact eq_empty_of_closed_of_isVertexConnected hG.isVertexConnected_three
    (encard_pair_lt_three a zb) hsub hclosed
    ⟨(hsepA.2.1 hcA₂).1, by
      rintro (rfl | rfl)
      exacts [hac rfl, (hsepB.2.1 hcB₂).2 (Or.inr (Or.inr rfl))]⟩
    (fun h ↦ disjoint_left.mp hsepB.2.2.2.2.1 h.2 hcB₂)

private lemma contra_of_third_mem_right_and_not_mem_right (hG : G.IsThreeConnSimple)
    {v a b c za zb : α} {A₁ A₂ B₁ B₂ : Set α}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hsepA : IsTripleSep G v a za A₁ A₂) (hsepB : IsTripleSep G v b zb B₁ B₂)
    (hbA₁ : b ∈ A₁) (hcA₂ : c ∈ A₂) (haB₁ : a ∈ B₁) (hcB₂ : c ∈ B₂)
    (hzaB₂ : za ∈ B₂) (hzb_not_A₂ : zb ∉ A₂) : False := by
  have hempty := inter_empty_of_third_mem_right hG hva hvb hvc hab hac hbc hv3
    hsepA hsepB hbA₁ hcA₂ haB₁ hcB₂ hzaB₂
  have hA₂_sub_B₂ : A₂ ⊆ B₂ := fun w hw ↦ by
    have hwVS : w ∈ V(G) \ {v, b, zb} := ⟨(hsepA.2.1 hw).1, by
      rintro (rfl | rfl | rfl)
      exacts [(hsepA.2.1 hw).2 (Or.inl rfl),
        disjoint_left.mp hsepA.2.2.2.2.1 hbA₁ hw, hzb_not_A₂ hw]⟩
    rw [← hsepB.2.2.2.2.2.1] at hwVS
    exact hwVS.resolve_left fun hwB₁ ↦ Set.notMem_empty w (hempty ▸ ⟨hw, hwB₁⟩)
  have hA₂sub : A₂ ⊆ V(G) \ {v, za} := fun w hw ↦ ⟨(hsepA.2.1 hw).1, by
    rintro (rfl | rfl)
    exacts [(hsepA.2.1 hw).2 (Or.inl rfl), (hsepA.2.1 hw).2 (Or.inr (Or.inr rfl))]⟩
  have hclosed : ∀ w ∈ A₂, ∀ y, G.Adj w y → y ∈ A₂ ∪ {v, za} := fun w hw y hwy ↦ by
    rcases hsepA.symm.adj_mem hw hwy with hyA₂ | h1 | h2 | h3
    exacts [Or.inl hyA₂, Or.inr (Or.inl h1),
      (hsepB.2.2.2.2.2.2 a haB₁ w (hA₂_sub_B₂ hw) (h2 ▸ hwy.symm)).elim, Or.inr (Or.inr h3)]
  exact hsepA.2.2.2.1.ne_empty (eq_empty_of_closed_of_isVertexConnected
    hG.isVertexConnected_three (encard_pair_lt_three v za) hA₂sub hclosed
    ⟨(hsepB.1 haB₁).1, by
      rintro (rfl | rfl)
      exacts [(hsepB.1 haB₁).2 (Or.inl rfl), disjoint_left.mp hsepB.2.2.2.2.1 haB₁ hzaB₂]⟩
    (fun h ↦ (hsepA.2.1 h).2 (Or.inr (Or.inl rfl))))

/-- **Non-Edge Contractible Edge Lemma**: at a degree-`3` vertex `v` with distinct neighbors
`a, b, c` in a `3`-connected simple graph on at least `5` vertices, if `a` and `b` are non-adjacent,
then at least one of the edges `va` or `vb` is contractible. -/
theorem IsThreeConnSimple.isContractibleEdge_or_of_deg_three_of_not_adj
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {v a b c : α} {ea eb ec : β}
    (hva : G.IsLink ea v a) (hvb : G.IsLink eb v b) (hvc : G.IsLink ec v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hnadj : ¬ G.Adj a b) : G.IsContractibleEdge ea ∨ G.IsContractibleEdge eb := by
  by_contra hboth; push Not at hboth
  obtain ⟨za, A₁₀, A₂₀, hsepA₀⟩ :=
    (not_isContractibleEdge_iff_exists_tripleSep hG hV hva).mp hboth.1
  obtain ⟨zb, B₁₀, B₂₀, hsepB₀⟩ :=
    (not_isContractibleEdge_iff_exists_tripleSep hG hV hvb).mp hboth.2
  have hA : ∃ A₁ A₂, IsTripleSep G v a za A₁ A₂ ∧ b ∈ A₁ ∧ c ∈ A₂ := by
    rcases tripleSep_deg_three_split hG hva.adj hvb.adj hvc.adj hab hac hbc hv3 hsepA₀ with
      ⟨hb, hc⟩ | ⟨hc, hb⟩
    exacts [⟨A₁₀, A₂₀, hsepA₀, hb, hc⟩, ⟨A₂₀, A₁₀, hsepA₀.symm, hb, hc⟩]
  have hB : ∃ B₁ B₂, IsTripleSep G v b zb B₁ B₂ ∧ a ∈ B₁ ∧ c ∈ B₂ := by
    rcases tripleSep_deg_three_split hG hvb.adj hva.adj hvc.adj hab.symm hbc hac hv3 hsepB₀ with
      ⟨ha, hc⟩ | ⟨hc, ha⟩
    exacts [⟨B₁₀, B₂₀, hsepB₀, ha, hc⟩, ⟨B₂₀, B₁₀, hsepB₀.symm, ha, hc⟩]
  obtain ⟨A₁, A₂, hsepA, hbA₁, hcA₂⟩ := hA
  obtain ⟨B₁, B₂, hsepB, haB₁, hcB₂⟩ := hB
  by_cases hzaB₂ : za ∈ B₂
  · by_cases hzbA₂ : zb ∈ A₂
    · have hempty := inter_empty_of_third_mem_right hG hva.adj hvb.adj hvc.adj
        hab hac hbc hv3 hsepA hsepB hbA₁ hcA₂ haB₁ hcB₂ hzaB₂
      obtain ⟨w₀, hw₀B₁, hbw₀⟩ := (hsepB.exists_adj_of_mem_triple hG.isVertexConnected_three).2.1
      have hw₀A₁ : w₀ ∈ A₁ := by
        have hwVS : w₀ ∈ V(G) \ {v, a, za} := ⟨(hsepB.1 hw₀B₁).1, by
          rintro (rfl | rfl | rfl)
          exacts [(hsepB.1 hw₀B₁).2 (Or.inl rfl), hnadj hbw₀.symm,
            disjoint_left.mp hsepB.2.2.2.2.1 hw₀B₁ hzaB₂]⟩
        rw [← hsepA.2.2.2.2.2.1] at hwVS
        exact hwVS.resolve_right fun hwA₂ ↦ Set.notMem_empty w₀ (hempty ▸ ⟨hwA₂, hw₀B₁⟩)
      have hsub : A₁ ∩ B₁ ⊆ V(G) \ {a, b} := fun w hw ↦ ⟨(hsepA.1 hw.1).1, by
        rintro (rfl | rfl)
        exacts [(hsepA.1 hw.1).2 (Or.inr (Or.inl rfl)), (hsepB.1 hw.2).2 (Or.inr (Or.inl rfl))]⟩
      have hclosed : ∀ w ∈ A₁ ∩ B₁, ∀ y, G.Adj w y → y ∈ (A₁ ∩ B₁) ∪ {a, b} := fun w hw y hwy ↦ by
        have hyA := hsepA.adj_mem hw.1 hwy
        have hyB := hsepB.adj_mem hw.2 hwy
        have hyv : y ≠ v := fun h ↦ by
          rcases (adj_iff_of_deg_three hG hva.adj hvb.adj hvc.adj hab hac hbc hv3 w).mp
              (h ▸ hwy.symm) with rfl | rfl | rfl
          exacts [(hsepA.1 hw.1).2 (Or.inr (Or.inl rfl)),
            (hsepB.1 hw.2).2 (Or.inr (Or.inl rfl)), disjoint_left.mp hsepA.2.2.2.2.1 hw.1 hcA₂]
        by_cases hyS : y ∈ ({a, b} : Set α)
        · exact Or.inr hyS
        · refine Or.inl ⟨?_, ?_⟩
          · rcases hyA with h1 | h2 | h3 | h4
            exacts [h1, (hyv h2).elim, (hyS (Or.inl h3)).elim,
              (hsepB.not_mem_left_union hzaB₂ (h4 ▸ hyB)).elim]
          · rcases hyB with h1 | h2 | h3 | h4
            exacts [h1, (hyv h2).elim, (hyS (Or.inr h3)).elim,
              (hsepA.not_mem_left_union hzbA₂ (h4 ▸ hyA)).elim]
      have hne0 : (A₁ ∩ B₁).Nonempty := ⟨w₀, hw₀A₁, hw₀B₁⟩
      exact hne0.ne_empty (eq_empty_of_closed_of_isVertexConnected hG.isVertexConnected_three
        (encard_pair_lt_three a b) hsub hclosed
        ⟨(hsepA.2.1 hcA₂).1, by rintro (rfl | rfl); exacts [hac rfl, hbc rfl]⟩
        (fun h ↦ disjoint_left.mp hsepA.2.2.2.2.1 h.1 hcA₂))
    · exact contra_of_third_mem_right_and_not_mem_right hG hva.adj hvb.adj hvc.adj
        hab hac hbc hv3 hsepA hsepB hbA₁ hcA₂ haB₁ hcB₂ hzaB₂ hzbA₂
  · by_cases hzbA₂ : zb ∈ A₂
    · exact contra_of_third_mem_right_and_not_mem_right hG hvb.adj hva.adj hvc.adj
        hab.symm hbc hac hv3 hsepB hsepA haB₁ hcB₂ hbA₁ hcA₂ hzbA₂ hzaB₂
    · have hsub : A₂ ∩ B₂ ⊆ V(G) \ {v, za} := fun w hw ↦ ⟨(hsepA.2.1 hw.1).1, by
        rintro (rfl | rfl)
        exacts [(hsepA.2.1 hw.1).2 (Or.inl rfl), (hsepA.2.1 hw.1).2 (Or.inr (Or.inr rfl))]⟩
      have hclosed : ∀ w ∈ A₂ ∩ B₂, ∀ y, G.Adj w y → y ∈ (A₂ ∩ B₂) ∪ {v, za} := fun w hw y hwy ↦ by
        have hyA := hsepA.symm.adj_mem hw.1 hwy
        have hyB := hsepB.symm.adj_mem hw.2 hwy
        by_cases hyS : y ∈ ({v, za} : Set α)
        · exact Or.inr hyS
        · have hyA₂ : y ∈ A₂ := by
            rcases hyA with h1 | h2 | h3 | h4
            exacts [h1, (hyS (Or.inl h2)).elim,
              (hsepB.symm.not_mem_left_union haB₁ (h3 ▸ hyB)).elim, (hyS (Or.inr h4)).elim]
          have hyB₂ : y ∈ B₂ := by
            rcases hyB with h1 | h2 | h3 | h4
            exacts [h1, (hyS (Or.inl h2)).elim,
              (disjoint_left.mp hsepA.2.2.2.2.1 hbA₁ (h3 ▸ hyA₂)).elim, (hzbA₂ (h4 ▸ hyA₂)).elim]
          exact Or.inl ⟨hyA₂, hyB₂⟩
      have hne_c : (A₂ ∩ B₂).Nonempty := ⟨c, hcA₂, hcB₂⟩
      exact hne_c.ne_empty (eq_empty_of_closed_of_isVertexConnected hG.isVertexConnected_three
        (encard_pair_lt_three v za) hsub hclosed
        ⟨(hsepB.1 haB₁).1, by
          rintro (rfl | rfl)
          exacts [(hsepB.1 haB₁).2 (Or.inl rfl),
            (hsepA.third_mem_and_ne hG.isVertexConnected_three).2.2 rfl]⟩
        (fun h ↦ disjoint_left.mp hsepB.2.2.2.2.1 haB₁ h.2))

/-- If two edges `eb, ec` incident to a degree-`3` vertex `v` in a `3`-connected simple graph on
at least `5` vertices are both non-contractible, then their opposite endpoints `b, c` are adjacent.
-/
theorem IsThreeConnSimple.adj_of_deg_three_of_not_isContractibleEdge
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {v a b c : α} {ea eb ec : β}
    (hva : G.IsLink ea v a) (hvb : G.IsLink eb v b) (hvc : G.IsLink ec v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3)
    (hnb : ¬ G.IsContractibleEdge eb) (hnc : ¬ G.IsContractibleEdge ec) : G.Adj b c := by
  by_contra hnadj
  rcases hG.isContractibleEdge_or_of_deg_three_of_not_adj hV hvb hvc hva hbc hab.symm hac.symm
      hv3 hnadj with hb | hc
  · exact hnb hb
  · exact hnc hc

/-- Every degree-`3` vertex in a `3`-connected simple graph on at least `5` vertices is incident to
at least one contractible edge. -/
theorem IsThreeConnSimple.exists_isContractibleEdge_inc_of_deg_three
    (hG : G.IsThreeConnSimple) (hV : 5 ≤ V(G).ncard) {v a b c : α} {ea eb ec : β}
    (hva : G.IsLink ea v a) (hvb : G.IsLink eb v b) (hvc : G.IsLink ec v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv3 : G.degree v = 3) :
    G.IsContractibleEdge ea ∨ G.IsContractibleEdge eb ∨ G.IsContractibleEdge ec := by
  by_cases hadj : G.Adj b c
  · exact Or.inl (hG.isContractibleEdge_of_deg_three_of_adj hV hva hvb hvc hab hac hbc hv3 hadj)
  · exact Or.inr
      (hG.isContractibleEdge_or_of_deg_three_of_not_adj hV hvb hvc hva hbc hab.symm hac.symm
        hv3 hadj)

end DegreeThree

/-! ### 5. Edge-Deletion Separations and Triangle Degree-3 Lemma -/

section MinThreeConn

private structure EdgeSep (G : Graph α β) (e : β) (x y : α) (S A B : Set α) : Prop where
  link : G.IsLink e x y
  sep_sub : S ⊆ V(G)
  sep_card : S.encard ≤ 2
  left_sub : A ⊆ V(G) \ S
  right_sub : B ⊆ V(G) \ S
  disj : Disjoint A B
  union_eq : A ∪ B = V(G) \ S
  left_mem : x ∈ A
  right_mem : y ∈ B
  no_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ (G.deleteEdges {e}).Adj a b

private lemma EdgeSep.symm {e : β} {x y : α} {S A B : Set α} (h : EdgeSep G e x y S A B) :
    EdgeSep G e y x S B A :=
  ⟨h.link.symm, h.sep_sub, h.sep_card, h.right_sub, h.left_sub, h.disj.symm,
    by rw [union_comm, h.union_eq], h.right_mem, h.left_mem,
    fun a ha b hb hab ↦ h.no_adj b hb a ha hab.symm⟩

private lemma EdgeSep.not_mem_left_union {e : β} {x y : α} {S A B : Set α}
    (h : EdgeSep G e x y S A B) {w : α} (hw : w ∈ B) : w ∉ A ∪ S :=
  fun hm ↦ hm.elim (fun hA ↦ disjoint_left.mp h.disj hA hw) (h.right_sub hw).2

private lemma EdgeSep.adj_mem_of_ne_edge {e : β} {x y : α} {S A B : Set α}
    (h : EdgeSep G e x y S A B) {f : β} {w z : α} (hw : w ∈ A) (hfe : f ≠ e)
    (hfwz : G.IsLink f w z) : z ∈ A ∪ S := by
  by_cases hzS : z ∈ S
  · exact Or.inr hzS
  · have hzVS : z ∈ V(G) \ S := ⟨hfwz.right_mem, hzS⟩
    rw [← h.union_eq] at hzVS
    exact Or.inl (hzVS.resolve_right fun hzB ↦ h.no_adj w hw z hzB ⟨f, hfwz, hfe⟩)

private lemma EdgeSep.adj_mem_of_ne_left {e : β} {x y : α} {S A B : Set α}
    (h : EdgeSep G e x y S A B) {w z : α} (hw : w ∈ A) (hwx : w ≠ x) (hwz : G.Adj w z) :
    z ∈ A ∪ S := by
  obtain ⟨f, hfwz⟩ := hwz
  refine h.adj_mem_of_ne_edge hw ?_ hfwz
  rintro rfl
  rcases hfwz.left_eq_or_eq h.link with rfl | rfl
  exacts [hwx rfl, disjoint_left.mp h.disj hw h.right_mem]

private lemma exists_edgeSep_of_not_isVertexConnected_deleteEdges (h3 : G.IsThreeConnSimple)
    {e : β} {x y : α} (hxy : G.IsLink e x y) (hnd : ¬ (G.deleteEdges {e}).IsVertexConnected 3) :
    ∃ S A B, EdgeSep G e x y S A B := by
  have hVfin : V(G).Finite := h3.finite_vertexSet
  have hcard : (3 : ℕ∞) + 1 ≤ ENat.card V(G.deleteEdges {e}) := by
    have : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; exact hVfin.to_subtype
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, vertexSet_deleteEdges]
    exact_mod_cast h3.four_le_ncard_vertexSet
  have hex : ∃ s t : V(G.deleteEdges {e}), ¬ (G.deleteEdges {e}).IsVertexReachable 3 s t := by
    by_contra hall; push Not at hall
    exact hnd (SimpleGraph.isVertexConnected_def.mpr ⟨hcard, hall⟩)
  obtain ⟨s, t, hnr⟩ := hex
  rw [isVertexReachable_iff] at hnr; push Not at hnr
  obtain ⟨S₀, hS₀lt, hsS₀, htS₀, hnr'⟩ := hnr
  let S : Set α := S₀ ∩ V(G)
  have hSlt : S.encard < 3 := (Set.encard_le_encard inter_subset_left).trans_lt hS₀lt
  have hSle : S.encard ≤ 2 := by
    cases h : S.encard with
    | top => simp [h] at hSlt
    | coe n => rw [h] at hSlt; norm_cast at hSlt ⊢; omega
  have hnc : ¬ ((G.deleteEdges {e}).deleteVerts S).Connected := fun hc ↦ by
    have hEq : (G.deleteEdges {e}).deleteVerts S = (G.deleteEdges {e}).deleteVerts S₀ := by
      refine Graph.ext (by ext w; simp only [vertexSet_deleteVerts, vertexSet_deleteEdges,
        mem_sdiff, S, mem_inter_iff]; tauto) fun f a b ↦ ?_
      simp only [deleteVerts_isLink, deleteEdges_isLink, S, mem_inter_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun h ↦ h2 ⟨h, h1.1.left_mem⟩, fun h ↦ h3 ⟨h, h1.1.right_mem⟩⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun h ↦ h2 h.1, fun h ↦ h3 h.1⟩⟩
    rw [hEq] at hc
    exact hnr' (hc.reachable (by rw [vertexSet_deleteVerts]; exact ⟨s.property, hsS₀⟩)
      (by rw [vertexSet_deleteVerts]; exact ⟨t.property, htS₀⟩))
  obtain ⟨A, B, hAsub, hBsub, hAne, hBne, hdisj, hAB, hno⟩ :=
    (not_connected_deleteVerts_iff (G := G.deleteEdges {e})
      (by rw [vertexSet_deleteEdges]; exact ⟨s, by simpa [vertexSet_deleteEdges] using s.property,
        fun h ↦ hsS₀ h.1⟩)).mp hnc
  rw [vertexSet_deleteEdges] at hAsub hBsub hAB
  by_cases hxyAB : x ∈ A ∧ y ∈ B
  · exact ⟨S, A, B, hxy, inter_subset_right, hSle, hAsub, hBsub, hdisj, hAB, hxyAB.1, hxyAB.2, hno⟩
  · by_cases hyxAB : y ∈ A ∧ x ∈ B
    · exact ⟨S, B, A, hxy, inter_subset_right, hSle, hBsub, hAsub, hdisj.symm,
        by rw [union_comm, hAB], hyxAB.2, hyxAB.1, fun a ha b hb hab ↦ hno b hb a ha hab.symm⟩
    · exfalso
      obtain ⟨b₀, hb₀⟩ := hBne
      have hclosed : ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∪ S := fun a ha w ⟨f, hfaw⟩ ↦ by
        by_cases hwS : w ∈ S
        · exact Or.inr hwS
        · have hwVS : w ∈ V(G) \ S := ⟨hfaw.right_mem, hwS⟩
          rw [← hAB] at hwVS
          refine Or.inl (hwVS.resolve_right fun hwB ↦ hno a ha w hwB ⟨f, hfaw, fun hfe ↦ ?_⟩)
          subst hfe
          rcases hfaw.left_eq_or_eq hxy with rfl | rfl <;>
            rcases hfaw.right_eq_or_eq hxy with rfl | rfl
          exacts [let _ := h3.loopless; hfaw.ne rfl, hxyAB ⟨ha, hwB⟩,
            hyxAB ⟨ha, hwB⟩, let _ := h3.loopless; hfaw.ne rfl]
      exact hAne.ne_empty (eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three
        hSlt hAsub hclosed (hBsub hb₀) (disjoint_right.mp hdisj hb₀))

private lemma EdgeSep.sdiff_left_nonempty (h3 : G.IsThreeConnSimple)
    {e : β} {x y : α} {S A B : Set α} (h : EdgeSep G e x y S A B) (hdeg : 4 ≤ G.degree x) :
    (A \ {x}).Nonempty := by
  let _ := h3.loopless
  have hVfin : V(G).Finite := h3.finite_vertexSet
  have hSfin : S.Finite := Set.finite_of_encard_le_coe h.sep_card
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hNsub : {w : α | G.Adj x w} ⊆ insert y S := fun w ⟨f, hfxw⟩ ↦ by
    by_cases hfe : f = e
    · rcases (hfe ▸ hfxw).right_eq_or_eq h.link with rfl | rfl
      exacts [(hfxw.ne rfl).elim, Or.inl rfl]
    · rcases h.adj_mem_of_ne_edge h.left_mem hfe hfxw with hwA | hwS
      exacts [(hfxw.ne (hempty hwA).symm).elim, Or.inr hwS]
  rw [degree_eq_ncard_neighborSet h3.simple x] at hdeg
  have hle := Set.ncard_le_ncard hNsub (hSfin.insert y)
  have hSnc : S.ncard ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), hSfin.cast_ncard_eq]; exact h.sep_card
  have := Set.ncard_insert_le y S; omega

private lemma EdgeSep.ncard_sep_eq_two (h3 : G.IsThreeConnSimple)
    {e : β} {x y : α} {S A B : Set α} (h : EdgeSep G e x y S A B) (hdeg : 4 ≤ G.degree x) :
    S.ncard = 2 := by
  have hSfin : S.Finite := Set.finite_of_encard_le_coe h.sep_card
  have hSnc_le : S.ncard ≤ 2 := by
    rw [← Nat.cast_le (α := ℕ∞), hSfin.cast_ncard_eq]; exact h.sep_card
  by_contra hne2
  have hTlt : (insert x S).encard < 3 := by
    have hTnc : (insert x S).ncard ≤ 2 := (Set.ncard_insert_le x S).trans (by omega)
    rw [← (hSfin.insert x).cast_ncard_eq]; exact_mod_cast (show (insert x S).ncard < 3 by omega)
  have hsub : A \ {x} ⊆ V(G) \ insert x S := fun w ⟨hwA, hwx⟩ ↦
    ⟨(h.left_sub hwA).1, by rintro (rfl | hwS); exacts [hwx rfl, (h.left_sub hwA).2 hwS]⟩
  have hclosed : ∀ w ∈ A \ {x}, ∀ z, G.Adj w z → z ∈ (A \ {x}) ∪ insert x S :=
    fun w ⟨hwA, hwx⟩ z hwz ↦ by
      rcases h.adj_mem_of_ne_left hwA hwx hwz with hzA | hzS
      · by_cases hzx : z = x
        · exact Or.inr (Or.inl hzx)
        · exact Or.inl ⟨hzA, hzx⟩
      · exact Or.inr (Or.inr hzS)
  exact (h.sdiff_left_nonempty h3 hdeg).ne_empty
    (eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three hTlt hsub hclosed
      ⟨(h.right_sub h.right_mem).1, by
        rintro (rfl | hyS)
        exacts [disjoint_left.mp h.disj h.left_mem h.right_mem, (h.right_sub h.right_mem).2 hyS]⟩
      (fun hy ↦ disjoint_left.mp h.disj hy.1 h.right_mem))

private lemma EdgeSep.exists_pair_sep (h3 : G.IsThreeConnSimple)
    {e : β} {x y : α} {S A B : Set α} (h : EdgeSep G e x y S A B) (hdeg : 4 ≤ G.degree x) :
    ∃ u v, u ≠ v ∧ S = {u, v} :=
  Set.ncard_eq_two.mp (h.ncard_sep_eq_two h3 hdeg)

/-- **Triangle Degree-3 Lemma**: in a finite minimally `3`-connected simple graph, if `v, b, c`
form a triangle and `v` has degree `3`, then at least one of `b` or `c` also has degree `3`. -/
theorem IsMinThreeConnSimple.exists_deg_three_of_triangle {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.IsMinThreeConnSimple) {v b c : α} (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hbc : G.Adj b c) (hv3 : G.degree v = 3) : G.degree b = 3 ∨ G.degree c = 3 := by
  have h3 := hG.1
  let _ := h3.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have _ : E(G).Finite := Set.toFinite E(G)
  obtain ⟨eb, heb⟩ := hvb; obtain ⟨ec, hec⟩ := hvc; obtain ⟨ebc, hebc⟩ := hbc
  by_contra hnot; push Not at hnot
  have hdegb : 4 ≤ G.degree b := by have := h3.three_le_degree hebc.left_mem; omega
  have hdegc : 4 ≤ G.degree c := by have := h3.three_le_degree hebc.right_mem; omega
  obtain ⟨S, A, B, hsep⟩ :=
    exists_edgeSep_of_not_isVertexConnected_deleteEdges h3 hebc (hG.2 ebc hebc.edge_mem)
  have heb_ne : eb ≠ ebc := fun h ↦ by
    rcases (h ▸ heb).left_eq_or_eq hebc with h1 | h1; exacts [heb.ne h1, hec.ne h1]
  have hec_ne : ec ≠ ebc := fun h ↦ by
    rcases (h ▸ hec).left_eq_or_eq hebc with h1 | h1; exacts [heb.ne h1, hec.ne h1]
  have hvS : v ∈ S := by
    by_contra hvnot
    have hvVS : v ∈ V(G) \ S := ⟨heb.left_mem, hvnot⟩
    rw [← hsep.union_eq] at hvVS
    rcases hvVS with hvA | hvB
    exacts [hsep.no_adj v hvA c hsep.right_mem ⟨ec, hec, hec_ne⟩,
      hsep.no_adj b hsep.left_mem v hvB ⟨eb, heb.symm, heb_ne⟩]
  obtain ⟨u₁, u₂, _, hSeq⟩ := hsep.exists_pair_sep h3 hdegb
  obtain ⟨u, hSvu⟩ : ∃ u, S = {v, u} := by
    rw [hSeq] at hvS
    rcases hvS with rfl | rfl
    exacts [⟨u₂, hSeq⟩, ⟨u₁, hSeq.trans (Set.pair_comm u₁ v)⟩]
  have hside : ∀ {x y : α} {X Y : Set α}, EdgeSep G ebc x y {v, u} X Y → 4 ≤ G.degree x →
      (∀ w ∈ X \ {x}, ¬ G.Adj v w) → False := by
    intro x y X Y hs hdx hnov
    have hsub : X \ {x} ⊆ V(G) \ {x, u} := fun w ⟨hwX, hwx⟩ ↦
      ⟨(hs.left_sub hwX).1, by
        rintro (rfl | rfl); exacts [hwx rfl, (hs.left_sub hwX).2 (Or.inr rfl)]⟩
    have hclosed : ∀ w ∈ X \ {x}, ∀ z, G.Adj w z → z ∈ (X \ {x}) ∪ {x, u} :=
      fun w ⟨hwX, hwx⟩ z hwz ↦ by
        rcases hs.adj_mem_of_ne_left hwX hwx hwz with hzX | hzv | hzu
        · by_cases hzx : z = x
          · exact Or.inr (Or.inl hzx)
          · exact Or.inl ⟨hzX, hzx⟩
        · exact (hnov w ⟨hwX, hwx⟩ (hzv ▸ hwz.symm)).elim
        · exact Or.inr (Or.inr hzu)
    exact (hs.sdiff_left_nonempty h3 hdx).ne_empty (eq_empty_of_closed_of_isVertexConnected
      h3.isVertexConnected_three (encard_pair_lt_three x u) hsub hclosed
      ⟨(hs.right_sub hs.right_mem).1, by
        rintro (rfl | rfl)
        exacts [disjoint_left.mp hs.disj hs.left_mem hs.right_mem,
          (hs.right_sub hs.right_mem).2 (Or.inr rfl)]⟩
      (fun h ↦ disjoint_left.mp hs.disj h.1 hs.right_mem))
  rw [hSvu] at hsep
  by_cases hA : ∀ w ∈ A \ {b}, ¬ G.Adj v w
  · exact hside hsep hdegb hA
  · push Not at hA; obtain ⟨w₁, hw₁, hvw₁⟩ := hA
    refine hside hsep.symm hdegc fun w₂ hw₂ hvw₂ ↦ ?_
    have hsub4 : ({b, c, w₁, w₂} : Set α) ⊆ {w : α | G.Adj v w} := by
      rintro w (rfl | rfl | rfl | rfl); exacts [heb.adj, hec.adj, hvw₁, hvw₂]
    have hw₁c : w₁ ≠ c := fun h ↦ disjoint_left.mp hsep.disj hw₁.1 (h ▸ hsep.right_mem)
    have hw₂b : w₂ ≠ b := fun h ↦ disjoint_left.mp hsep.disj hsep.left_mem (h ▸ hw₂.1)
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ disjoint_left.mp hsep.disj hw₁.1 (h ▸ hw₂.1)
    have h4card : ({b, c, w₁, w₂} : Set α).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hebc.ne, Ne.symm hw₁.2, hw₂b.symm]),
        Set.ncard_insert_of_notMem (by simp [hw₁c.symm, Ne.symm hw₂.2]),
        Set.ncard_insert_of_notMem (by simp [hw₁₂]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub4 (hVfin.subset fun _ h ↦ h.right_mem)
    rw [← degree_eq_ncard_neighborSet h3.simple v, hv3, h4card] at hle; omega

/-! ### 6. Halin's Theorem -/

private lemma exists_other_inc_in_walk {H : Graph α β} {s t : α} (q : H.Walk s t)
    (hnodup : q.edges.Nodup) {e : β} {x y : α} (he : e ∈ q.edges) (hxy : H.IsLink e x y)
    (hxs : x ≠ s) (hxt : x ≠ t) : ∃ e' ∈ q.edges, e' ≠ e ∧ H.Inc e' x := by
  induction q with
  | nil => simp at he
  | @cons a b c f hfab r ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | her
    · have hxb : x = b := (hxy.left_eq_or_eq hfab).resolve_left hxs
      subst hxb
      cases r with
      | nil => exact (hxt rfl).elim
      | @cons _ d _ g hgd r' =>
        exact ⟨g, by simp, fun h ↦ hnodup.1 (h ▸ by simp), hgd.inc_left⟩
    · by_cases hxb : x = b
      · exact ⟨f, by simp, fun h ↦ hnodup.1 (h ▸ her), hxb ▸ hfab.inc_right⟩
      · obtain ⟨e', he'r, he'ne, hinc⟩ := ih hnodup.2 her hxb hxt
        exact ⟨e', by rw [Walk.edges_cons]; exact List.mem_cons_of_mem f he'r, he'ne, hinc⟩

private lemma exists_other_inc_of_isCycle {H : Graph α β} [H.Loopless] {v₀ : α}
    (p : H.Walk v₀ v₀) (hp : p.IsCycle) {e : β} {x y : α}
    (he : e ∈ p.edges) (hxy : H.IsLink e x y) : ∃ e' ∈ p.edges, e' ≠ e ∧ H.Inc e' x := by
  by_cases hxv₀ : x = v₀
  · subst hxv₀
    match p with
    | .nil => exact (hp.ne_nil rfl).elim
    | .cons (y := w) f hfw q =>
      have hnodup : f ∉ q.edges :=
        (List.nodup_cons.mp (by simpa [Walk.edges_cons] using (Walk.isTrail_def _).mp hp.isTrail)).1
      by_cases hfe : f = e
      · subst hfe
        cases hr : q.reverse with
        | nil =>
          have hqnil : q.Nil := by simpa using congrArg Walk.length hr
          cases hqnil; exact (hfw.ne rfl).elim
        | @cons _ d _ g hgd r' =>
          have hgq : g ∈ q.edges := by
            have : g ∈ q.reverse.edges := by rw [hr]; simp
            rwa [Walk.edges_reverse, List.mem_reverse] at this
          exact ⟨g, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem f hgq,
            fun h ↦ hnodup (h ▸ hgq), hgd.inc_left⟩
      · exact ⟨f, by simp, hfe, hfw.inc_left⟩
  · exact exists_other_inc_in_walk p ((Walk.isTrail_def p).mp hp.isTrail) he hxy hxv₀ hxv₀

private lemma mem_edgeSet_of_mem_walk_edges {H : Graph α β} {s t : α} {p : H.Walk s t}
    {e : β} (he : e ∈ p.edges) : e ∈ E(H) := by
  induction p with
  | nil => simp at he
  | cons f hf r ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    exact he.elim (fun h ↦ h ▸ hf.edge_mem) ih

private lemma mk_edgeSep {e : β} {x y : α} {T A₀ : Set α}
    (hxy : G.IsLink e x y) (hTsub : T ⊆ V(G)) (hTenc : T.encard ≤ 2)
    (hA₀sub : A₀ ⊆ V(G) \ T) (hxA₀ : x ∈ A₀) (hyVT : y ∈ V(G) \ T) (hyA₀ : y ∉ A₀)
    (hcl : ∀ w ∈ A₀, ∀ f z, f ≠ e → G.IsLink f w z → z ∈ A₀ ∪ T) :
    EdgeSep G e x y T A₀ ((V(G) \ T) \ A₀) :=
  ⟨hxy, hTsub, hTenc, hA₀sub, sdiff_subset, disjoint_sdiff_self_right, union_sdiff_cancel hA₀sub,
    hxA₀, ⟨hyVT, hyA₀⟩, fun a ha b hb ⟨f, hfab, hfe⟩ ↦ (hcl a ha f b hfe hfab).elim hb.2 hb.1.2⟩

private lemma halin_case_sep_subset (h3 : G.IsThreeConnSimple)
    {e e' : β} {x y x' u v : α} {S' A B A' B' : Set α}
    (hsep : EdgeSep G e x y {u, v} A B) (hsep' : EdgeSep G e' x x' S' A' B')
    (hdegx : 4 ≤ G.degree x) (hVfin : V(G).Finite)
    (hmin : ∀ T A₀ B₀, EdgeSep G e x y T A₀ B₀ → A.ncard ≤ A₀.ncard)
    (hfe : e' ≠ e) (hx'Au : x' ∈ A ∨ x' = u) (huB' : u ∈ B') (hvB' : v ∈ B') : False := by
  have hS'fin : S'.Finite := Set.finite_of_encard_le_coe hsep'.sep_card
  have hS'nc : S'.ncard = 2 := hsep'.ncard_sep_eq_two h3 hdegx
  have hAfin : A.Finite := hVfin.subset (hsep.left_sub.trans sdiff_subset)
  by_cases hS'A : S' ⊆ A
  · have hyA' : y ∈ A' :=
      (hsep'.adj_mem_of_ne_edge hsep'.left_mem hfe.symm hsep.link).resolve_right
        fun hyS' ↦ disjoint_left.mp hsep.disj (hS'A hyS') hsep.right_mem
    have hsub : B ∩ A' ⊆ V(G) \ {x} := fun w hw ↦
      ⟨(hsep.right_sub hw.1).1, fun hwx ↦ disjoint_left.mp hsep.disj (hwx ▸ hsep.left_mem) hw.1⟩
    have hclosed : ∀ w ∈ B ∩ A', ∀ z, G.Adj w z → z ∈ (B ∩ A') ∪ {x} := fun w hw z ⟨f, hfwz⟩ ↦ by
      by_cases hfe0 : f = e
      · rcases (hfe0 ▸ hfwz).right_eq_or_eq hsep.link with rfl | rfl
        · exact Or.inr rfl
        · exact (let _ := h3.loopless
            hfwz.ne (((hfe0 ▸ hfwz).left_eq_or_eq hsep.link).resolve_left
              fun h ↦ disjoint_left.mp hsep.disj (h ▸ hsep.left_mem) hw.1)).elim
      · have hzB := hsep.symm.adj_mem_of_ne_edge hw.1 hfe0 hfwz
        have hzA' := hsep'.adj_mem_of_ne_left hw.2
          (fun h ↦ disjoint_left.mp hsep.disj (h ▸ hsep.left_mem) hw.1) ⟨f, hfwz⟩
        have hzB' : z ∈ B := hzB.resolve_right (by
          rintro (rfl | rfl)
          exacts [hsep'.not_mem_left_union huB' hzA', hsep'.not_mem_left_union hvB' hzA'])
        exact Or.inl ⟨hzB',
          hzA'.resolve_right fun hzS' ↦ disjoint_left.mp hsep.disj (hS'A hzS') hzB'⟩
    have hne : (B ∩ A').Nonempty := ⟨y, hsep.right_mem, hyA'⟩
    exact hne.ne_empty (eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three
      (encard_singleton_lt_three x) hsub hclosed
      ⟨(hsep'.right_sub huB').1, fun hux ↦ (hsep.left_sub hsep.left_mem).2 (Or.inl hux.symm)⟩
      (fun h ↦ disjoint_left.mp hsep'.disj h.2 huB'))
  · have hlt2 : (S' ∩ A).ncard ≤ 1 := by
      have hss : S' ∩ A ⊂ S' := ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
        hS'A (hEq ▸ inter_subset_right)⟩
      have := Set.ncard_lt_ncard hss hS'fin; omega
    let T : Set α := insert x' (S' ∩ A)
    have hTsub : T ⊆ V(G) := by
      rintro w (rfl | hw); exacts [hsep'.link.right_mem, hsep'.sep_sub hw.1]
    have hTenc : T.encard ≤ 2 := by
      have hTnc : T.ncard ≤ 2 := (Set.ncard_insert_le x' (S' ∩ A)).trans (by omega)
      rw [← ((hS'fin.subset inter_subset_left).insert x').cast_ncard_eq]; exact_mod_cast hTnc
    have hAA'sub : A ∩ A' ⊆ V(G) \ T := fun w hw ↦ ⟨(hsep.left_sub hw.1).1, by
      rintro (rfl | hwS')
      exacts [disjoint_left.mp hsep'.disj hw.2 hsep'.right_mem, (hsep'.left_sub hw.2).2 hwS'.1]⟩
    have hyVT : y ∈ V(G) \ T := ⟨(hsep.right_sub hsep.right_mem).1, by
      rintro (rfl | hyS')
      · exact hx'Au.elim (fun hyA ↦ disjoint_left.mp hsep.disj hyA hsep.right_mem)
          fun hyu ↦ (hsep.right_sub hsep.right_mem).2 (Or.inl hyu)
      · exact disjoint_left.mp hsep.disj hyS'.2 hsep.right_mem⟩
    have hcl : ∀ w ∈ A ∩ A', ∀ f z, f ≠ e → G.IsLink f w z → z ∈ (A ∩ A') ∪ T :=
      fun w hw f z hfe0 hfwz ↦ by
        have hz1 := hsep.adj_mem_of_ne_edge hw.1 hfe0 hfwz
        by_cases hfe' : f = e'
        · rcases (hfe' ▸ hfwz).right_eq_or_eq hsep'.link with rfl | rfl
          · exact (let _ := h3.loopless
              hfwz.ne (((hfe' ▸ hfwz).left_eq_or_eq hsep'.link).resolve_right
                fun h ↦ disjoint_left.mp hsep'.disj hw.2 (h ▸ hsep'.right_mem))).elim
          · exact Or.inr (Or.inl rfl)
        · have hz2 := hsep'.adj_mem_of_ne_edge hw.2 hfe' hfwz
          have hzA : z ∈ A := hz1.resolve_right (by
            rintro (rfl | rfl)
            exacts [hsep'.not_mem_left_union huB' hz2, hsep'.not_mem_left_union hvB' hz2])
          exact hz2.elim (fun hzA' ↦ Or.inl ⟨hzA, hzA'⟩) fun hzS' ↦ Or.inr (Or.inr ⟨hzS', hzA⟩)
    have hnew := mk_edgeSep hsep.link hTsub hTenc hAA'sub ⟨hsep.left_mem, hsep'.left_mem⟩ hyVT
      (fun h ↦ disjoint_left.mp hsep.disj h.1 hsep.right_mem) hcl
    have hTnc2 : T.ncard = 2 := hnew.ncard_sep_eq_two h3 hdegx
    have hS'A_ne : (S' ∩ A).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hTeq : T = {x'} := by ext w; simp [T, hempty]
      rw [hTeq, Set.ncard_singleton] at hTnc2; omega
    obtain ⟨w, hwS', hwA⟩ := hS'A_ne
    have hlt := Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
      (hsep'.left_sub (hEq.symm.subset hwA).2).2 hwS'⟩) hAfin
    have := hmin T (A ∩ A') ((V(G) \ T) \ (A ∩ A')) hnew; omega

private lemma halin_case_one_in_B'_of_inter_nonempty (h3 : G.IsThreeConnSimple)
    {e e' : β} {x y x' u v w : α} {S' A B A' B' : Set α}
    (hsep : EdgeSep G e x y {u, v} A B) (hsep' : EdgeSep G e' x x' S' A' B')
    (hdegx : 4 ≤ G.degree x) (hVfin : V(G).Finite) (hminB' : A.ncard ≤ B'.ncard)
    (hfe : e' ≠ e) (hx'Au : x' ∈ A ∨ x' = u) (huB' : u ∈ B') (hv_not_B' : v ∉ B')
    (hwS' : w ∈ S') (hwA : w ∈ A) : False := by
  have hS'fin : S'.Finite := Set.finite_of_encard_le_coe hsep'.sep_card
  have hS'nc : S'.ncard = 2 := hsep'.ncard_sep_eq_two h3 hdegx
  have hAfin : A.Finite := hVfin.subset (hsep.left_sub.trans sdiff_subset)
  let T : Set α := insert u (S' \ {w})
  have hTlt : T.encard < 3 := by
    have h1 : (S' \ {w}).ncard = 1 := by rw [Set.ncard_sdiff_singleton_of_mem hwS', hS'nc]
    have hTnc : T.ncard ≤ 2 := (Set.ncard_insert_le u (S' \ {w})).trans (by omega)
    rw [← (hS'fin.sdiff.insert u).cast_ncard_eq]; exact_mod_cast (show T.ncard < 3 by omega)
  have hsub : B ∩ B' ⊆ V(G) \ T := fun b hb ↦ ⟨(hsep.right_sub hb.1).1, by
    rintro (rfl | hbS')
    exacts [(hsep.right_sub hb.1).2 (Or.inl rfl), (hsep'.right_sub hb.2).2 hbS'.1]⟩
  have hclosed : ∀ b ∈ B ∩ B', ∀ z, G.Adj b z → z ∈ (B ∩ B') ∪ T := fun b hb z hbz ↦ by
    have hby : b ≠ y := fun h ↦ hsep'.not_mem_left_union (h ▸ hb.2)
      (hsep'.adj_mem_of_ne_edge hsep'.left_mem hfe.symm hsep.link)
    have hbx' : b ≠ x' := fun h ↦ hx'Au.elim
      (fun hx'A ↦ disjoint_left.mp hsep.disj (h ▸ hx'A) hb.1)
      fun hx'u ↦ (hsep.right_sub hb.1).2 (Or.inl (h.trans hx'u))
    have hz1 := hsep.symm.adj_mem_of_ne_left hb.1 hby hbz
    have hz2 := hsep'.symm.adj_mem_of_ne_left hb.2 hbx' hbz
    rcases hz1 with hzB | hzu | hzv
    · exact hz2.elim (fun hzB' ↦ Or.inl ⟨hzB, hzB'⟩) fun hzS' ↦
        Or.inr (Or.inr ⟨hzS', fun hzw ↦ disjoint_left.mp hsep.disj (hzw ▸ hwA) hzB⟩)
    · exact Or.inr (Or.inl hzu)
    · exact Or.inr (Or.inr ⟨hz2.resolve_left (hzv ▸ hv_not_B'),
        fun hzw ↦ (hsep.left_sub hwA).2 (Or.inr (hzw.symm.trans hzv))⟩)
  have hBB' : B ∩ B' = ∅ := eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three hTlt
    hsub hclosed ⟨(hsep.left_sub hsep.left_mem).1, by
      rintro (rfl | hxS')
      exacts [(hsep.left_sub hsep.left_mem).2 (Or.inl rfl),
        (hsep'.left_sub hsep'.left_mem).2 hxS'.1]⟩
    (fun h ↦ disjoint_left.mp hsep.disj hsep.left_mem h.1)
  have hB'sub : B' \ {u} ⊆ (A \ {x}) \ {w} := fun b ⟨hbB', hbu⟩ ↦ by
    have hbV : b ∈ V(G) \ {u, v} := ⟨(hsep'.right_sub hbB').1, by
      rintro (rfl | rfl); exacts [hbu rfl, hv_not_B' hbB']⟩
    rw [← hsep.union_eq] at hbV
    have hbA : b ∈ A := hbV.resolve_right fun hbB ↦ Set.notMem_empty b (hBB' ▸ ⟨hbB, hbB'⟩)
    exact ⟨⟨hbA, fun hbx ↦ disjoint_left.mp hsep'.disj (hbx ▸ hsep'.left_mem) hbB'⟩,
      fun hbw ↦ (hsep'.right_sub hbB').2 (hbw ▸ hwS')⟩
  have hw_in : w ∈ A \ {x} := ⟨hwA, fun h ↦ (hsep'.left_sub hsep'.left_mem).2 (h ▸ hwS')⟩
  have hle := Set.ncard_le_ncard hB'sub hAfin.sdiff.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem huB', Set.ncard_sdiff_singleton_of_mem hw_in,
    Set.ncard_sdiff_singleton_of_mem hsep.left_mem] at hle
  obtain ⟨a₀, ha₀A, ha₀x⟩ := hsep.sdiff_left_nonempty h3 hdegx
  have hle2 := Set.ncard_le_ncard (show ({x, a₀} : Set α) ⊆ A by
    rintro z (rfl | rfl); exacts [hsep.left_mem, ha₀A]) hAfin
  rw [Set.ncard_pair (Ne.symm ha₀x)] at hle2; omega

/-- **Halin's Theorem**: in a finite minimally `3`-connected simple multigraph, the vertices of
degree at least `4` induce a forest. -/
theorem IsMinThreeConnSimple.isForest_induce_deg_ge_four {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.IsMinThreeConnSimple) :
    (G.induce {v ∈ V(G) | 4 ≤ G.degree v}).IsForest := by
  classical
  have h3 := hG.1; let _ := h3.simple; let _ := h3.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G); have _ : E(G).Finite := Set.toFinite E(G)
  let D : Set α := {v ∈ V(G) | 4 ≤ G.degree v}
  let H : Graph α β := G.induce D
  let _ : H.Loopless := h3.loopless.anti (G.induce_le fun _ h ↦ h.1)
  rw [isForest_def]; intro v₀ p hp
  let P : ℕ → Prop := fun n ↦
    ∃ e x y S A B, e ∈ p.edges ∧ EdgeSep G e x y S A B ∧ A.ncard = n
  have hPne : ∃ n, P n := by
    match hpeq : p with
    | .nil => exact (hp.ne_nil rfl).elim
    | .cons (y := w) e₀ he₀ q =>
      have he₀G : G.IsLink e₀ v₀ w := by rw [induce_isLink] at he₀; exact he₀.1
      obtain ⟨S₀, A₀, B₀, hs₀⟩ :=
        exists_edgeSep_of_not_isVertexConnected_deleteEdges h3 he₀G (hG.2 e₀ he₀G.edge_mem)
      exact ⟨A₀.ncard, e₀, v₀, w, S₀, A₀, B₀, by rw [hpeq, Walk.edges_cons]; simp, hs₀, rfl⟩
  obtain ⟨e, x, y, S, A, B, hep, hsep, hAcard⟩ := Nat.find_spec hPne
  have hmin : ∀ e₀ x₀ y₀ T A₀ B₀, e₀ ∈ p.edges → EdgeSep G e₀ x₀ y₀ T A₀ B₀ →
      A.ncard ≤ A₀.ncard := fun e₀ x₀ y₀ T A₀ B₀ he₀ hs₀ ↦
    hAcard ▸ Nat.find_min' hPne ⟨e₀, x₀, y₀, T, A₀, B₀, he₀, hs₀, rfl⟩
  have heH : H.IsLink e x y := by
    obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet (mem_edgeSet_of_mem_walk_edges hep)
    have habG : G.IsLink e a b := by rw [induce_isLink] at hab; exact hab.1
    rcases hsep.link.left_eq_or_eq habG with rfl | rfl <;>
      rcases hsep.link.right_eq_or_eq habG with rfl | rfl
    exacts [(hsep.link.ne rfl).elim, hab, hab.symm, (hsep.link.ne rfl).elim]
  have hdegx : 4 ≤ G.degree x := by rw [induce_isLink] at heH; exact heH.2.1.2
  obtain ⟨u₀, v₁, huv₀, hSeq⟩ := hsep.exists_pair_sep h3 hdegx
  obtain ⟨e', he'p, he'ne, ⟨x', hx'H⟩⟩ := exists_other_inc_of_isCycle p hp hep heH
  have hx'G : G.IsLink e' x x' := by rw [induce_isLink] at hx'H; exact hx'H.1
  obtain ⟨S', A', B', hsep'⟩ :=
    exists_edgeSep_of_not_isVertexConnected_deleteEdges h3 hx'G (hG.2 e' hx'G.edge_mem)
  have hx'mem : x' ∈ A ∪ {u₀, v₁} := hSeq ▸ hsep.adj_mem_of_ne_edge hsep.left_mem he'ne hx'G
  obtain ⟨u, v, huv_ne, hS_uv, hx'Au⟩ : ∃ u v, u ≠ v ∧ S = {u, v} ∧ (x' ∈ A ∨ x' = u) := by
    rcases hx'mem with hx'A | h1 | h2
    exacts [⟨u₀, v₁, huv₀, hSeq, Or.inl hx'A⟩, ⟨u₀, v₁, huv₀, hSeq, Or.inr h1⟩,
      ⟨v₁, u₀, huv₀.symm, hSeq.trans (Set.pair_comm u₀ v₁), Or.inr h2⟩]
  rw [hS_uv] at hsep
  have hAfin : A.Finite := hVfin.subset (hsep.left_sub.trans sdiff_subset)
  have hminB' : A.ncard ≤ B'.ncard := hmin e' x' x S' B' A' he'p hsep'.symm
  have hone : ∀ u₁ v₁, EdgeSep G e x y {u₁, v₁} A B →
      (x' ∈ A ∨ x' = u₁) → u₁ ∈ B' → v₁ ∉ B' → False := fun u₁ v₁ hs hx'1 hu₁B' hv₁_not ↦ by
    by_cases hS'A : (S' ∩ A).Nonempty
    · obtain ⟨w, hwS', hwA⟩ := hS'A
      exact halin_case_one_in_B'_of_inter_nonempty h3 hs hsep' hdegx hVfin hminB'
        he'ne hx'1 hu₁B' hv₁_not hwS' hwA
    · rw [Set.not_nonempty_iff_eq_empty] at hS'A
      rcases hx'1 with hx'A | hx'u₁
      · have hcl : ∀ w ∈ A ∩ B', ∀ f z, f ≠ e' → G.IsLink f w z → z ∈ (A ∩ B') ∪ {u₁, v₁} :=
          fun w hw f z hfe' hfwz ↦ by
            have hz1 := hs.adj_mem_of_ne_left hw.1
              (fun h ↦ disjoint_left.mp hsep'.disj (h ▸ hsep'.left_mem) hw.2) ⟨f, hfwz⟩
            have hz2 := hsep'.symm.adj_mem_of_ne_edge hw.2 hfe' hfwz
            exact hz1.elim (fun hzA ↦ Or.inl ⟨hzA, hz2.resolve_right fun hzS' ↦
              Set.notMem_empty z (hS'A ▸ ⟨hzS', hzA⟩)⟩) Or.inr
        have hnew := mk_edgeSep hx'G.symm hs.sep_sub hs.sep_card
          (inter_subset_left.trans hs.left_sub)
          ⟨hx'A, hsep'.right_mem⟩ (hs.left_sub hs.left_mem)
          (fun h ↦ disjoint_left.mp hsep'.disj hsep'.left_mem h.2) hcl
        have hlt := Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
          disjoint_left.mp hsep'.disj hsep'.left_mem (hEq.symm.subset hs.left_mem).2⟩) hAfin
        have := hmin e' x' x {u₁, v₁} (A ∩ B') ((V(G) \ {u₁, v₁}) \ (A ∩ B')) he'p hnew; omega
      · have hAB' : A ∩ B' = ∅ := eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three
          (encard_pair_lt_three u₁ v₁) (inter_subset_left.trans hs.left_sub) (fun w hw z hwz ↦ by
            have hz1 := hs.adj_mem_of_ne_left hw.1
              (fun h ↦ disjoint_left.mp hsep'.disj (h ▸ hsep'.left_mem) hw.2) hwz
            have hz2 := hsep'.symm.adj_mem_of_ne_left hw.2
              (fun h ↦ (hs.left_sub hw.1).2 (Or.inl (h.trans hx'u₁))) hwz
            exact hz1.elim (fun hzA ↦ Or.inl ⟨hzA, hz2.resolve_right fun hzS' ↦
              Set.notMem_empty z (hS'A ▸ ⟨hzS', hzA⟩)⟩) Or.inr)
          (hs.left_sub hs.left_mem) (fun h ↦ disjoint_left.mp hsep'.disj hsep'.left_mem h.2)
        have hAsubA' : A ⊆ A' := fun a ha ↦ by
          have haV : a ∈ V(G) \ S' := ⟨(hs.left_sub ha).1, fun haS' ↦
            Set.notMem_empty a (hS'A ▸ ⟨haS', ha⟩)⟩
          rw [← hsep'.union_eq] at haV
          exact haV.resolve_right fun haB' ↦ Set.notMem_empty a (hAB' ▸ ⟨ha, haB'⟩)
        have hsub : A \ {x} ⊆ V(G) \ {x, v₁} := fun w ⟨hwA, hwx⟩ ↦
          ⟨(hs.left_sub hwA).1, by
            rintro (rfl | rfl); exacts [hwx rfl, (hs.left_sub hwA).2 (Or.inr rfl)]⟩
        have hclosed : ∀ w ∈ A \ {x}, ∀ z, G.Adj w z → z ∈ (A \ {x}) ∪ {x, v₁} :=
          fun w ⟨hwA, hwx⟩ z hwz ↦ by
            rcases hs.adj_mem_of_ne_left hwA hwx hwz with hzA | rfl | rfl
            · exact if hzx : z = x then Or.inr (Or.inl hzx) else Or.inl ⟨hzA, hzx⟩
            · exact (hsep'.not_mem_left_union hu₁B'
                (hsep'.adj_mem_of_ne_left (hAsubA' hwA) hwx hwz)).elim
            · exact Or.inr (Or.inr rfl)
        exact (hs.sdiff_left_nonempty h3 hdegx).ne_empty (eq_empty_of_closed_of_isVertexConnected
          h3.isVertexConnected_three (encard_pair_lt_three x v₁) hsub hclosed
          ⟨(hs.right_sub hs.right_mem).1, by
            rintro (rfl | rfl)
            exacts [disjoint_left.mp hs.disj hs.left_mem hs.right_mem,
              (hs.right_sub hs.right_mem).2 (Or.inr rfl)]⟩
          (fun h ↦ disjoint_left.mp hs.disj h.1 hs.right_mem))
  by_cases huB' : u ∈ B'
  · by_cases hvB' : v ∈ B'
    · exact halin_case_sep_subset h3 hsep hsep' hdegx hVfin
        (fun T A₀ B₀ hs₀ ↦ hmin e x y T A₀ B₀ hep hs₀) he'ne hx'Au huB' hvB'
    · exact hone u v hsep hx'Au huB' hvB'
  · have hx'A : x' ∈ A := hx'Au.resolve_right fun h ↦ huB' (h ▸ hsep'.right_mem)
    by_cases hvB' : v ∈ B'
    · exact hone v u (by rwa [Set.pair_comm]) (Or.inl hx'A) hvB' huB'
    · have hBB' : B ∩ B' = ∅ := eq_empty_of_closed_of_isVertexConnected h3.isVertexConnected_three
        (lt_of_le_of_lt hsep'.sep_card (by decide)) (inter_subset_right.trans hsep'.right_sub)
        (fun b hb z hbz ↦ by
          have hby : b ≠ y := fun h ↦ hsep'.not_mem_left_union (h ▸ hb.2)
            (hsep'.adj_mem_of_ne_edge hsep'.left_mem he'ne.symm hsep.link)
          have hbx' : b ≠ x' := fun h ↦ disjoint_left.mp hsep.disj hx'A (h ▸ hb.1)
          rcases hsep'.symm.adj_mem_of_ne_left hb.2 hbx' hbz with hzB' | hzS'
          · rcases hsep.symm.adj_mem_of_ne_left hb.1 hby hbz with hzB | rfl | rfl
            exacts [Or.inl ⟨hzB, hzB'⟩, (huB' hzB').elim, (hvB' hzB').elim]
          · exact Or.inr hzS')
        ⟨(hsep.left_sub hsep.left_mem).1, (hsep'.left_sub hsep'.left_mem).2⟩
        (fun h ↦ disjoint_left.mp hsep.disj hsep.left_mem h.1)
      have hB'sub : B' ⊂ A := ssubset_iff_subset_ne.mpr ⟨fun b hbB' ↦ by
        have hbV : b ∈ V(G) \ {u, v} := ⟨(hsep'.right_sub hbB').1, by
          rintro (rfl | rfl); exacts [huB' hbB', hvB' hbB']⟩
        rw [← hsep.union_eq] at hbV
        exact hbV.resolve_right fun hbB ↦ Set.notMem_empty b (hBB' ▸ ⟨hbB, hbB'⟩),
        fun hEq ↦ disjoint_left.mp hsep'.disj hsep'.left_mem (hEq.symm.subset hsep.left_mem)⟩
      have := Set.ncard_lt_ncard hB'sub hAfin; omega

end MinThreeConn

end Graph
