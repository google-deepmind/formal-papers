/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.ContractibleEdge
public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid
import TauCeti.Combinatorics.Graph.Connectivity.Menger.SetToSet
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Case B of Tutte's Excluded-Minor Theorem: Signed Coextension Reduction

This module implements core graph-theoretic and binary-cycle-space reductions for Case B of
Gerards's (1989) proof of Tutte's excluded-minor theorem for graphic matroids:

1. **Balanced Contractible-Edge Configuration (`Matroid.OddK4Config`, `Matroid.OddCyclePair`)**:
   given a finite simple `3`-vertex-connected graph `G` with at least `5` vertices, a contractible
   edge `f = uv`, and an edge signature `sig` that is even on `f` and on `G - {u, v}` with no
   blocking vertex, Menger's theorem on the `2`-vertex-connected graph `G - {u, v}` yields either
   an `oddK4` minor configuration (`OddK4Config`) or two vertex-disjoint odd cycles
   (`OddCyclePair`).
2. **Simple `3`-Connected Graph Extraction
   (`Matroid.exists_isThreeConnSimple_of_threeConnected_isGraphic`)**:
   every finite `3`-connected graphic matroid on at least `4` elements is the cycle matroid of a
   finite simple `3`-vertex-connected graph on at least `4` vertices.
3. **Dual Fano Cycle Space & Walk Boundary Vectors
   (`Matroid.mem_fanoMatroid_dual_binaryCycleSpace_iff`, `Matroid.walkVec`)**:
   binary cycle space of $F_7^*$ and `ZMod 2` boundary identity for graph walks.
-/

@[expose] public section

open Set Function
open scoped Graph

namespace Matroid

/-! ### 1. Pure-Graph Menger Reduction for Balanced Contractible Edges -/

section CaseBMenger

variable {α β : Type*}

/-- An `oddK4` minor configuration inside a signed graph `(G, sig)` built around an even edge
`e_uv` between `u` and `v` and two vertex-disjoint even paths `P₁, P₂` in `G - {u, v}` joined by
a minimal even bridge path `Q`: contracting `P₁`, `P₂`, and all but one edge of `Q` yields a
`K₄` on `{u, v, x*, y*}` whose two odd edges `{e_v1, e_u2}` form a matching (so all four
triangles are odd). -/
structure OddK4Config (G : Graph α β) (sig : Set β) where
  /-- First endpoint of the contractible edge. -/
  u : α
  /-- Second endpoint of the contractible edge. -/
  v : α
  /-- Endpoints `u` and `v` are distinct. -/
  huv_ne : u ≠ v
  /-- The even edge linking `u` and `v`. -/
  euv : β
  /-- `euv` links `u` and `v` in `G`. -/
  heuv : G.IsLink euv u v
  /-- `euv` is even. -/
  heuvEven : euv ∉ sig
  /-- First endpoint of `P₁` (even neighbor of `u`). -/
  a₁ : α
  /-- Second endpoint of `P₁` (odd neighbor of `v`). -/
  b₁ : α
  /-- First endpoint of `P₂` (even neighbor of `v`). -/
  a₂ : α
  /-- Second endpoint of `P₂` (odd neighbor of `u`). -/
  b₂ : α
  /-- Attachment vertex of `Q` on `P₁`. -/
  q₁ : α
  /-- Attachment vertex of `Q` on `P₂`. -/
  q₂ : α
  /-- First path in `G - {u, v}` from `a₁` to `b₁`. -/
  P₁ : (G.deleteVerts {u, v}).Walk a₁ b₁
  /-- Second path in `G - {u, v}` from `a₂` to `b₂`. -/
  P₂ : (G.deleteVerts {u, v}).Walk a₂ b₂
  /-- Bridge path in `G - {u, v}` from `q₁ ∈ P₁` to `q₂ ∈ P₂`. -/
  Q : (G.deleteVerts {u, v}).Walk q₁ q₂
  /-- `P₁` is a simple path. -/
  hP₁ : P₁.IsPath
  /-- `P₂` is a simple path. -/
  hP₂ : P₂.IsPath
  /-- `Q` is a simple path. -/
  hQ : Q.IsPath
  /-- `P₁` and `P₂` are vertex-disjoint. -/
  hdisj : P₁.support.Disjoint P₂.support
  /-- `q₁` lies on `P₁`. -/
  hq₁ : q₁ ∈ P₁.support
  /-- `q₂` lies on `P₂`. -/
  hq₂ : q₂ ∈ P₂.support
  /-- Every vertex of `Q` other than `q₁` avoids `P₁`. -/
  hQ_int₁ : ∀ w ∈ Q.support, w ≠ q₁ → w ∉ P₁.support
  /-- Every vertex of `Q` other than `q₂` avoids `P₂`. -/
  hQ_int₂ : ∀ w ∈ Q.support, w ≠ q₂ → w ∉ P₂.support
  /-- All edges of `P₁` are even. -/
  hP₁_even : ∀ e ∈ P₁.edges, e ∉ sig
  /-- All edges of `P₂` are even. -/
  hP₂_even : ∀ e ∈ P₂.edges, e ∉ sig
  /-- All edges of `Q` are even. -/
  hQ_even : ∀ e ∈ Q.edges, e ∉ sig
  /-- Even edge from `u` to `a₁`. -/
  eu1 : β
  /-- `eu1` links `u` and `a₁`. -/
  heu1 : G.IsLink eu1 u a₁
  /-- `eu1` is even. -/
  heu1Even : eu1 ∉ sig
  /-- Odd edge from `v` to `b₁`. -/
  ev1 : β
  /-- `ev1` links `v` and `b₁`. -/
  hev1 : G.IsLink ev1 v b₁
  /-- `ev1` is odd. -/
  hev1Odd : ev1 ∈ sig
  /-- Odd edge from `u` to `b₂`. -/
  eu2 : β
  /-- `eu2` links `u` and `b₂`. -/
  heu2 : G.IsLink eu2 u b₂
  /-- `eu2` is odd. -/
  heu2Odd : eu2 ∈ sig
  /-- Even edge from `v` to `a₂`. -/
  ev2 : β
  /-- `ev2` links `v` and `a₂`. -/
  hev2 : G.IsLink ev2 v a₂
  /-- `ev2` is even. -/
  hev2Even : ev2 ∉ sig

/-- Two vertex-disjoint cycles in `(G, sig)`, each containing a unique edge of `sig`. -/
structure OddCyclePair (G : Graph α β) (sig : Set β) where
  /-- Base vertex of the first odd cycle. -/
  x₁ : α
  /-- Base vertex of the second odd cycle. -/
  x₂ : α
  /-- First odd cycle. -/
  C₁ : G.Walk x₁ x₁
  /-- Second odd cycle. -/
  C₂ : G.Walk x₂ x₂
  /-- `C₁` is a graph cycle. -/
  hC₁ : C₁.IsCycle
  /-- `C₂` is a graph cycle. -/
  hC₂ : C₂.IsCycle
  /-- `C₁` and `C₂` are vertex-disjoint. -/
  hdisj : C₁.support.Disjoint C₂.support
  /-- The unique odd edge on `C₁`. -/
  e₁ : β
  /-- The unique odd edge on `C₂`. -/
  e₂ : β
  /-- `e₁` lies on `C₁`. -/
  he₁ : e₁ ∈ C₁.edges
  /-- `e₂` lies on `C₂`. -/
  he₂ : e₂ ∈ C₂.edges
  /-- `e₁` is the unique edge of `C₁` in `sig`. -/
  huniq₁ : ∀ e ∈ C₁.edges, e ∈ sig ↔ e = e₁
  /-- `e₂` is the unique edge of `C₂` in `sig`. -/
  huniq₂ : ∀ e ∈ C₂.edges, e ∈ sig ↔ e = e₂

private lemma walk_mem_vertexSet {H : Graph α β} {x y w : α} (p : H.Walk x y) (hx : x ∈ V(H))
    (hw : w ∈ p.support) : w ∈ V(H) := by
  induction p with
  | nil =>
    rw [Graph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hx
  | cons e he q ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact he.left_mem
    · exact ih he.right_mem hwq

private lemma walk_mem_edgeSet {H : Graph α β} {x y : α} {e : β} (p : H.Walk x y)
    (he : e ∈ p.edges) : e ∈ E(H) := by
  induction p with
  | nil => simp at he
  | cons f hf q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact hf.edge_mem
    · exact ih heq

private lemma exists_bridge_path {H : Graph α β} (hconn : H.Connected)
    {a₁ b₁ a₂ b₂ : α} (P₁ : H.Walk a₁ b₁) (P₂ : H.Walk a₂ b₂)
    (hdisj : P₁.support.Disjoint P₂.support) (ha₁ : a₁ ∈ V(H)) (ha₂ : a₂ ∈ V(H)) :
    ∃ (q₁ q₂ : α) (Q : H.Walk q₁ q₂),
      Q.IsPath ∧ q₁ ∈ P₁.support ∧ q₂ ∈ P₂.support ∧
      (∀ w ∈ Q.support, w ≠ q₁ → w ∉ P₁.support) ∧
      (∀ w ∈ Q.support, w ≠ q₂ → w ∉ P₂.support) := by
  classical
  obtain ⟨-, ⟨w₀⟩⟩ := Graph.reachable_def.mp (hconn.reachable ha₁ ha₂)
  let p₀ := w₀.bypass
  have hp₀ : p₀.IsPath := w₀.bypass_isPath
  obtain ⟨q₂, p₁, hp₁, hq₂, hint₂, -, -⟩ :=
    hp₀.exists_initialSegment_to_set (S := {x | x ∈ P₂.support}) P₂.start_mem_support
  have hp₁_avoid₂ : ∀ w ∈ p₁.support, w ≠ q₂ → w ∉ P₂.support := fun w hw hwq₂ ↦ by
    by_cases hwa₁ : w = a₁
    · exact hwa₁ ▸ hdisj P₁.start_mem_support
    · exact hint₂ w hw hwa₁ hwq₂
  obtain ⟨q₁, qrev, hqrev, hq₁, hint₁, hqrev_sub, -⟩ :=
    (Graph.Walk.isPath_reverse p₁ |>.mpr hp₁).exists_initialSegment_to_set
      (S := {x | x ∈ P₁.support}) P₁.start_mem_support
  refine ⟨q₁, q₂, qrev.reverse, (Graph.Walk.isPath_reverse qrev).mpr hqrev, hq₁, hq₂, ?_, ?_⟩
  · intro w hw hwq₁
    have hw_rev : w ∈ qrev.support := by
      simpa only [Graph.Walk.support_reverse, List.mem_reverse] using hw
    by_cases hwq₂ : w = q₂
    · exact hwq₂ ▸ fun h ↦ hdisj h hq₂
    · exact hint₁ w hw_rev hwq₂ hwq₁
  · intro w hw hwq₂
    have hw_rev : w ∈ qrev.support := by
      simpa only [Graph.Walk.support_reverse, List.mem_reverse] using hw
    have hw_p₁ : w ∈ p₁.support := by
      have := hqrev_sub hw_rev
      simpa only [Graph.Walk.support_reverse, List.mem_reverse] using this
    exact hp₁_avoid₂ w hw_p₁ hwq₂

private lemma odd_cycle_of_even_path {G : Graph α β} {S : Set α} {u a b : α} {sig : Set β}
    (huS : u ∈ S) (P : (G.deleteVerts S).Walk a b) (hP : P.IsPath)
    (hP_even : ∀ e ∈ P.edges, e ∉ sig) (haV : a ∈ V(G.deleteVerts S))
    {e₀ e₁ : β} (he₀ : G.IsLink e₀ u a) (he₀_even : e₀ ∉ sig)
    (he₁ : G.IsLink e₁ b u) (he₁_odd : e₁ ∈ sig) :
    ∃ C : G.Walk u u, C.IsCycle ∧ e₁ ∈ C.edges ∧
      (∀ e ∈ C.edges, e ∈ sig ↔ e = e₁) ∧
      ∀ w ∈ C.support, w = u ∨ w ∈ P.support := by
  have hle : G.deleteVerts S ≤ G := Graph.deleteVerts_le
  let PG : G.Walk a b := P.mapLe hle
  let q : G.Walk a u := PG.append (Graph.Walk.cons e₁ he₁ .nil)
  have hu_not_P : u ∉ P.support := fun huP ↦ by
    have hmem : u ∈ V(G.deleteVerts S) := walk_mem_vertexSet P haV huP
    rw [Graph.vertexSet_deleteVerts] at hmem
    exact hmem.2 huS
  have hq_supp : q.support = P.support ++ [u] := by
    simp only [q, PG, Graph.Walk.support_append, Graph.Walk.support_cons, Graph.Walk.support_nil,
      List.tail_cons, Graph.Walk.support_mapLe_eq_support]
  have hq_edges : q.edges = P.edges ++ [e₁] := by
    simp only [q, PG, Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
      Graph.Walk.edges_mapLe_eq_edges]
  have hq_path : q.IsPath := by
    rw [Graph.Walk.isPath_def, hq_supp]
    exact List.nodup_append.mpr
      ⟨hP.support_nodup, List.nodup_singleton u, fun w hwP z hzU hEq ↦
        hu_not_P (List.mem_singleton.mp hzU ▸ hEq ▸ hwP)⟩
  have he₀_not_q : e₀ ∉ q.edges := by
    rw [hq_edges, List.mem_append, List.mem_singleton]
    rintro (he₀P | rfl)
    · have hmem : e₀ ∈ E(G.deleteVerts S) := walk_mem_edgeSet P he₀P
      rw [Graph.edgeSet_deleteVerts] at hmem
      obtain ⟨x, y, hxy, hxnot, hynot⟩ := hmem
      rcases he₀.left_eq_or_eq hxy with h | h
      · exact hxnot (h ▸ huS)
      · exact hynot (h ▸ huS)
    · exact he₀_even he₁_odd
  let C : G.Walk u u := Graph.Walk.cons e₀ he₀ q
  refine ⟨C, (Graph.Walk.cons_isCycle_iff e₀ he₀ q).mpr ⟨hq_path, he₀_not_q⟩, ?_, ?_, ?_⟩
  · simp [C, hq_edges]
  · intro e heC
    simp only [C, Graph.Walk.edges_cons, hq_edges, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at heC
    rcases heC with rfl | heP | rfl
    · exact iff_of_false he₀_even fun h ↦ he₀_even (h ▸ he₁_odd)
    · exact iff_of_false (hP_even e heP) fun h ↦ hP_even e heP (h ▸ he₁_odd)
    · exact iff_of_true he₁_odd rfl
  · intro w hwC
    simp only [C, Graph.Walk.support_cons, hq_supp, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hwC
    rcases hwC with rfl | hwP | rfl
    · exact Or.inl rfl
    · exact Or.inr hwP
    · exact Or.inl rfl

private lemma exists_distinct_mem_of_two_le_ncard_union {A B : Set α}
    (hA : A.Nonempty) (hB : B.Nonempty) (h2 : 2 ≤ (A ∪ B).ncard) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hlt : 1 < (A ∪ B).ncard := by omega
  obtain ⟨x, hxAB, hxa₀⟩ := Set.exists_ne_of_one_lt_ncard hlt a₀
  rcases hxAB with hxA | hxB
  · obtain ⟨b₀, hb₀⟩ := hB
    by_cases hba : b₀ = a₀
    · exact ⟨x, hxA, b₀, hb₀, hba ▸ hxa₀⟩
    · exact ⟨a₀, ha₀, b₀, hb₀, Ne.symm hba⟩
  · exact ⟨a₀, ha₀, x, hxB, Ne.symm hxa₀⟩

private lemma exists_oddK4Config_of_inter_nonempty {G : Graph α β} {u v : α} {f : β}
    {sig : Set β} (huv_ne : u ≠ v) (hf : G.IsLink f u v) (hf_even : f ∉ sig)
    (hG'_conn2 : (G.deleteVerts {u, v}).IsVertexConnected 2)
    (hG'_even : ∀ e ∈ E(G.deleteVerts {u, v}), e ∉ sig)
    {x y z : α} (hxV : x ∈ V(G.deleteVerts {u, v})) (hyV : y ∈ V(G.deleteVerts {u, v}))
    (hzV : z ∈ V(G.deleteVerts {u, v})) (hyx : y ≠ x) (hzx : z ≠ x)
    {e_u1 e_v1 e_u2 e_v2 : β}
    (he_u1 : G.IsLink e_u1 u x) (he_u1_even : e_u1 ∉ sig)
    (he_v1 : G.IsLink e_v1 v x) (he_v1_odd : e_v1 ∈ sig)
    (he_u2 : G.IsLink e_u2 u y) (he_u2_odd : e_u2 ∈ sig)
    (he_v2 : G.IsLink e_v2 v z) (he_v2_even : e_v2 ∉ sig) :
    Nonempty (OddK4Config G sig) := by
  classical
  let G' := G.deleteVerts {u, v}
  have hreach_del : (G'.deleteVerts {x}).Reachable z y :=
    (Graph.isVertexReachable_iff.mp
      (hG'_conn2.isVertexReachable ⟨z, hzV⟩ ⟨y, hyV⟩)) (X := {x}) (by simp) hzx hyx
  obtain ⟨-, ⟨w₂⟩⟩ := Graph.reachable_def.mp hreach_del
  let P₂_del := w₂.bypass
  have hP₂_del : P₂_del.IsPath := w₂.bypass_isPath
  let P₂ : G'.Walk z y := P₂_del.mapLe Graph.deleteVerts_le
  have hP₂ : P₂.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_mapLe_eq_support]
    exact hP₂_del.support_nodup
  have hx_not_P₂ : x ∉ P₂.support := fun hxP₂ ↦ by
    rw [Graph.Walk.support_mapLe_eq_support] at hxP₂
    have hz_del : z ∈ V(G'.deleteVerts {x}) := by
      rw [Graph.vertexSet_deleteVerts]; exact ⟨hzV, hzx⟩
    have hmem := walk_mem_vertexSet P₂_del hz_del hxP₂
    rw [Graph.vertexSet_deleteVerts] at hmem
    exact hmem.2 rfl
  let P₁ : G'.Walk x x := .nil
  have hP₁ : P₁.IsPath := by simp [P₁]
  have hdisj : P₁.support.Disjoint P₂.support := by
    intro w hw₁ hw₂
    simp only [P₁, Graph.Walk.support_nil, List.mem_singleton] at hw₁
    exact hx_not_P₂ (hw₁ ▸ hw₂)
  have hG'_conn : G'.Connected := hG'_conn2.connected (by decide)
  obtain ⟨q₁, q₂, Q, hQ, hq₁, hq₂, hQ_int₁, hQ_int₂⟩ :=
    exists_bridge_path hG'_conn P₁ P₂ hdisj hxV hzV
  exact ⟨{
    u := u, v := v, huv_ne := huv_ne, euv := f, heuv := hf, heuvEven := hf_even,
    a₁ := x, b₁ := x, a₂ := z, b₂ := y, q₁ := q₁, q₂ := q₂,
    P₁ := P₁, P₂ := P₂, Q := Q, hP₁ := hP₁, hP₂ := hP₂, hQ := hQ,
    hdisj := hdisj, hq₁ := hq₁, hq₂ := hq₂, hQ_int₁ := hQ_int₁, hQ_int₂ := hQ_int₂,
    hP₁_even := fun e he ↦ hG'_even e (walk_mem_edgeSet P₁ he),
    hP₂_even := fun e he ↦ hG'_even e (walk_mem_edgeSet P₂ he),
    hQ_even := fun e he ↦ hG'_even e (walk_mem_edgeSet Q he),
    eu1 := e_u1, heu1 := he_u1, heu1Even := he_u1_even,
    ev1 := e_v1, hev1 := he_v1, hev1Odd := he_v1_odd,
    eu2 := e_u2, heu2 := he_u2, heu2Odd := he_u2_odd,
    ev2 := e_v2, hev2 := he_v2, hev2Even := he_v2_even
  }⟩

/-- **Menger Reduction for a Balanced Contractible Edge**: let `G` be a finite simple
`3`-vertex-connected graph with a contractible edge `f` linking `u` and `v`, and let `sig` be an
edge signature that is even on `f` and on every edge of `G' := G - {u, v}`. If both `u` and `v`
have at least one even and one odd neighbor in `G'`, and neither all even neighbors nor all odd
neighbors of `{u, v}` in `G'` collapse to a single vertex, then `(G, sig)` contains either an
`OddK4Config` or an `OddCyclePair`. -/
theorem exists_oddK4Config_or_oddCyclePair {G : Graph α β} [Finite V(G)]
    (hG : G.IsThreeConnSimple) {f : β} {u v : α} {sig : Set β}
    (hf_conn : G.IsContractibleEdge f) (hf : G.IsLink f u v) (hf_even : f ∉ sig)
    (hG'_even : ∀ e ∈ E(G.deleteVerts {u, v}), e ∉ sig)
    (hU₀ : ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e u x ∧ e ∉ sig}).Nonempty)
    (hU₁ : ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e u x ∧ e ∈ sig}).Nonempty)
    (hV₀ : ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e v x ∧ e ∉ sig}).Nonempty)
    (hV₁ : ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e v x ∧ e ∈ sig}).Nonempty)
    (hA2 : 2 ≤ ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e u x ∧ e ∉ sig} ∪
      {x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e v x ∧ e ∉ sig}).ncard)
    (hB2 : 2 ≤ ({x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e u x ∧ e ∈ sig} ∪
      {x ∈ V(G.deleteVerts {u, v}) | ∃ e, G.IsLink e v x ∧ e ∈ sig}).ncard) :
    Nonempty (OddK4Config G sig) ∨ Nonempty (OddCyclePair G sig) := by
  classical
  let _ := hG.simple
  let _ := hG.loopless
  let G' := G.deleteVerts {u, v}
  have hG'_conn2 : G'.IsVertexConnected 2 := hf_conn.2 u v hf
  have hG'_conn : G'.Connected := hG'_conn2.connected (by decide)
  have huv_ne : u ≠ v := hf.ne
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hG'_Vfin : V(G').Finite := hVfin.subset Graph.deleteVerts_le.vertexSet_mono
  have : Finite V(G') := hG'_Vfin.to_subtype
  set U₀ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e u x ∧ e ∉ sig}
  set U₁ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e u x ∧ e ∈ sig}
  set V₀ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e v x ∧ e ∉ sig}
  set V₁ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e v x ∧ e ∈ sig}
  have hdisj_U : Disjoint U₀ U₁ := disjoint_left.mpr fun x ⟨_, e₀, h0, he0⟩ ⟨_, e₁, h1, he1⟩ ↦
    he0 ((hG.simple.eq_of_isLink h0 h1) ▸ he1)
  have hdisj_V : Disjoint V₀ V₁ := disjoint_left.mpr fun x ⟨_, e₀, h0, he0⟩ ⟨_, e₁, h1, he1⟩ ↦
    he0 ((hG.simple.eq_of_isLink h0 h1) ▸ he1)
  -- Case 1: `U₀ ∩ V₁` is nonempty -> direct `OddK4Config`.
  by_cases h1 : (U₀ ∩ V₁).Nonempty
  · obtain ⟨x, ⟨hxV, e_u1, he_u1, he_u1_e⟩, ⟨_, e_v1, he_v1, he_v1_o⟩⟩ := h1
    obtain ⟨y, hyV, e_u2, he_u2, he_u2_o⟩ := hU₁
    obtain ⟨z, hzV, e_v2, he_v2, he_v2_e⟩ := hV₀
    have hyx : y ≠ x := fun h ↦
      disjoint_left.mp hdisj_U ⟨hxV, e_u1, he_u1, he_u1_e⟩ (h ▸ ⟨hyV, e_u2, he_u2, he_u2_o⟩)
    have hzx : z ≠ x := fun h ↦
      disjoint_left.mp hdisj_V (h ▸ ⟨hzV, e_v2, he_v2, he_v2_e⟩) ⟨hxV, e_v1, he_v1, he_v1_o⟩
    exact Or.inl (exists_oddK4Config_of_inter_nonempty huv_ne hf hf_even hG'_conn2 hG'_even
      hxV hyV hzV hyx hzx he_u1 he_u1_e he_v1 he_v1_o he_u2 he_u2_o he_v2 he_v2_e)
  -- Case 2: `U₁ ∩ V₀` is nonempty -> symmetric `OddK4Config` with `u` and `v` swapped.
  by_cases h2 : (U₁ ∩ V₀).Nonempty
  · obtain ⟨x, ⟨hxV, e_u2, he_u2, he_u2_o⟩, ⟨_, e_v2, he_v2, he_v2_e⟩⟩ := h2
    obtain ⟨y, hyV, e_v1, he_v1, he_v1_o⟩ := hV₁
    obtain ⟨z, hzV, e_u1, he_u1, he_u1_e⟩ := hU₀
    have hyx : y ≠ x := fun h ↦
      disjoint_left.mp hdisj_V ⟨hxV, e_v2, he_v2, he_v2_e⟩ (h ▸ ⟨hyV, e_v1, he_v1, he_v1_o⟩)
    have hzx : z ≠ x := fun h ↦
      disjoint_left.mp hdisj_U (h ▸ ⟨hzV, e_u1, he_u1, he_u1_e⟩) ⟨hxV, e_u2, he_u2, he_u2_o⟩
    have hpair : ({v, u} : Set α) = {u, v} := Set.pair_comm v u
    exact Or.inl (exists_oddK4Config_of_inter_nonempty huv_ne.symm hf.symm hf_even
      (hpair.symm ▸ hG'_conn2) (hpair.symm ▸ hG'_even)
      (hpair.symm ▸ hxV) (hpair.symm ▸ hyV) (hpair.symm ▸ hzV) hyx hzx
      he_v2 he_v2_e he_u2 he_u2_o he_v1 he_v1_o he_u1 he_u1_e)
  -- Case 3: `U₀ ∪ V₀` and `U₁ ∪ V₁` are disjoint -> Menger gives 2 disjoint paths in `G'`.
  obtain ⟨a_u, ha_u, a_v, ha_v, ha_ne⟩ := exists_distinct_mem_of_two_le_ncard_union hU₀ hV₀ hA2
  obtain ⟨b_u, hb_u, b_v, hb_v, hb_ne⟩ := exists_distinct_mem_of_two_le_ncard_union hU₁ hV₁ hB2
  let A : Finset α := {a_u, a_v}
  let B : Finset α := {b_u, b_v}
  have hA_sub : (A : Set α) ⊆ V(G') := by
    intro x hx; simp only [A, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl; exacts [ha_u.1, ha_v.1]
  have hB_sub : (B : Set α) ⊆ V(G') := by
    intro x hx; simp only [B, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl; exacts [hb_u.1, hb_v.1]
  have hA_card : A.card = 2 := Finset.card_pair ha_ne
  have hB_card : B.card = 2 := Finset.card_pair hb_ne
  have hmenger : ∀ X : Finset α, X.card < 2 →
      ∃ a ∈ A, ∃ b ∈ B, (G'.deleteVerts (X : Set α)).Reachable a b := fun X hX ↦ by
    obtain ⟨a, haA, haX⟩ : ∃ a ∈ A, a ∉ X := by
      by_contra! hsub
      have := Finset.card_le_card hsub; omega
    obtain ⟨b, hbB, hbX⟩ : ∃ b ∈ B, b ∉ X := by
      by_contra! hsub
      have := Finset.card_le_card hsub; omega
    have hXenc : ((X : Set α).encard) < (2 : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX
    exact ⟨a, haA, b, hbB,
      (Graph.isVertexReachable_iff.mp
        (hG'_conn2.isVertexReachable ⟨a, hA_sub haA⟩ ⟨b, hB_sub hbB⟩))
        (X := (X : Set α)) hXenc haX hbX⟩
  obtain ⟨pa, pb, P, hpa, hpb, hPpath, -, hPdisj⟩ :=
    (Graph.forall_exists_reachable_deleteVerts_iff_exists_paths (G := G') A B hA_sub hB_sub 2).mp
      hmenger
  have hpa_ne : pa 0 ≠ pa 1 := fun hEq ↦ by
    have h0 : pa 0 ∈ (P 0).support := (P 0).start_mem_support
    have h1 : pa 0 ∈ (P 1).support := by rw [hEq]; exact (P 1).start_mem_support
    exact hPdisj (by decide : (0 : Fin 2) ≠ 1) h0 h1
  -- Orient indices `i₀, i₁ : Fin 2` so `pa i₀ = a_u` and `pa i₁ = a_v`.
  obtain ⟨i₀, i₁, hi_ne, hpa0, hpa1⟩ :
      ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ pa i₀ = a_u ∧ pa i₁ = a_v := by
    have h0 : pa 0 = a_u ∨ pa 0 = a_v := by simpa [A] using hpa 0
    have h1 : pa 1 = a_u ∨ pa 1 = a_v := by simpa [A] using hpa 1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hpa_ne (h0.trans h1.symm)).elim
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨1, 0, by decide, h1, h0⟩
    · exact (hpa_ne (h0.trans h1.symm)).elim
  have hpb_cases : (pb i₀ = b_u ∧ pb i₁ = b_v) ∨ (pb i₀ = b_v ∧ pb i₁ = b_u) := by
    have h0 : pb i₀ = b_u ∨ pb i₀ = b_v := by simpa [B] using hpb i₀
    have h1 : pb i₁ = b_u ∨ pb i₁ = b_v := by simpa [B] using hpb i₁
    have hne : pb i₀ ≠ pb i₁ := fun hEq ↦ by
      have hm0 : pb i₀ ∈ (P i₀).support := (P i₀).end_mem_support
      have hm1 : pb i₀ ∈ (P i₁).support := by rw [hEq]; exact (P i₁).end_mem_support
      exact hPdisj hi_ne hm0 hm1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact (hne (h0.trans h1.symm)).elim
  obtain ⟨-, e_au, he_au, he_au_e⟩ := ha_u
  obtain ⟨-, e_av, he_av, he_av_e⟩ := ha_v
  obtain ⟨-, e_bu, he_bu, he_bu_o⟩ := hb_u
  obtain ⟨-, e_bv, he_bv, he_bv_o⟩ := hb_v
  rcases hpb_cases with ⟨hpb0, hpb1⟩ | ⟨hpb0, hpb1⟩
  · -- Straight pairing: `u - a_u - P i₀ - b_u - u` and `v - a_v - P i₁ - b_v - v`!
    obtain ⟨C₁, hC₁, he₁C₁, huniq₁, hsupp₁⟩ := odd_cycle_of_even_path
      (Or.inl rfl : u ∈ ({u, v} : Set α)) (P i₀) (hPpath i₀)
      (fun e he ↦ hG'_even e (walk_mem_edgeSet (P i₀) he)) (hA_sub (hpa i₀))
      (hpa0 ▸ he_au) he_au_e (hpb0 ▸ he_bu.symm) he_bu_o
    obtain ⟨C₂, hC₂, he₂C₂, huniq₂, hsupp₂⟩ := odd_cycle_of_even_path
      (Or.inr rfl : v ∈ ({u, v} : Set α)) (P i₁) (hPpath i₁)
      (fun e he ↦ hG'_even e (walk_mem_edgeSet (P i₁) he)) (hA_sub (hpa i₁))
      (hpa1 ▸ he_av) he_av_e (hpb1 ▸ he_bv.symm) he_bv_o
    have hCdisj : C₁.support.Disjoint C₂.support := fun w hw₁ hw₂ ↦ by
      rcases hsupp₁ w hw₁ with rfl | hwP₀ <;> rcases hsupp₂ w hw₂ with hEq | hwP₁
      · exact huv_ne hEq
      · have hmem := walk_mem_vertexSet (P i₁) (hA_sub (hpa i₁)) hwP₁
        rw [Graph.vertexSet_deleteVerts] at hmem; exact hmem.2 (Or.inl rfl)
      · have hmem := walk_mem_vertexSet (P i₀) (hA_sub (hpa i₀)) hwP₀
        rw [Graph.vertexSet_deleteVerts] at hmem; exact hmem.2 (Or.inr hEq)
      · exact hPdisj hi_ne hwP₀ hwP₁
    exact Or.inr ⟨{
      x₁ := u, x₂ := v, C₁ := C₁, C₂ := C₂, hC₁ := hC₁, hC₂ := hC₂, hdisj := hCdisj,
      e₁ := e_bu, e₂ := e_bv, he₁ := he₁C₁, he₂ := he₂C₂,
      huniq₁ := huniq₁, huniq₂ := huniq₂
    }⟩
  · -- Crossed pairing: `P i₀` (`a_u` to `b_v`), `P i₁` (`a_v` to `b_u`), bridge `Q`.
    obtain ⟨q₁, q₂, Q, hQ, hq₁, hq₂, hQ_int₁, hQ_int₂⟩ :=
      exists_bridge_path hG'_conn (P i₀) (P i₁) (hPdisj hi_ne)
        (hA_sub (hpa i₀)) (hA_sub (hpa i₁))
    exact Or.inl ⟨{
      u := u, v := v, huv_ne := huv_ne, euv := f, heuv := hf, heuvEven := hf_even,
      a₁ := pa i₀, b₁ := pb i₀, a₂ := pa i₁, b₂ := pb i₁, q₁ := q₁, q₂ := q₂,
      P₁ := P i₀, P₂ := P i₁, Q := Q, hP₁ := hPpath i₀, hP₂ := hPpath i₁, hQ := hQ,
      hdisj := hPdisj hi_ne, hq₁ := hq₁, hq₂ := hq₂, hQ_int₁ := hQ_int₁, hQ_int₂ := hQ_int₂,
      hP₁_even := fun e he ↦ hG'_even e (walk_mem_edgeSet (P i₀) he),
      hP₂_even := fun e he ↦ hG'_even e (walk_mem_edgeSet (P i₁) he),
      hQ_even := fun e he ↦ hG'_even e (walk_mem_edgeSet Q he),
      eu1 := e_au, heu1 := hpa0 ▸ he_au, heu1Even := he_au_e,
      ev1 := e_bv, hev1 := hpb0 ▸ he_bv, hev1Odd := he_bv_o,
      eu2 := e_bu, heu2 := hpb1 ▸ he_bu, heu2Odd := he_bu_o,
      ev2 := e_av, hev2 := hpa1 ▸ he_av, hev2Even := he_av_e
    }⟩

end CaseBMenger

/-! ### 2. Simple `3`-Connected Graph Extraction from `3`-Connected Graphic Matroids -/

section ThreeConnGraphExtract

private lemma cycleMatroid_eq_of_le_of_edgeSet_eq {α β : Type*} {H G : Graph α β}
    (hHG : H ≤ G) (hE : E(H) = E(G)) : H.cycleMatroid = G.cycleMatroid := by
  refine Matroid.ext_indep (by simp [hE]) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground] at hIE
  have hIG : I ⊆ E(G) := hE ▸ hIE
  rw [Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff, and_iff_right hIE,
    and_iff_right hIG]
  have hle : H.restrict I ≤ G.restrict I := Graph.restrict_mono_left hHG I
  refine ⟨fun hFH ↦ Graph.isForest_def.mpr fun u p hp ↦ ?_, fun hFG ↦ hFG.anti hle⟩
  have hpH : ∀ e, e ∈ p.edges → e ∈ E(H.restrict I) := fun e he ↦ by
    have hmem := p.edges_subset_edgeSet he
    rw [Graph.edgeSet_restrict] at hmem ⊢
    exact ⟨hE.symm ▸ hmem.1, hmem.2⟩
  exact Graph.isForest_def.mp hFH (p.transfer hle hpH)
    ((Graph.Walk.isCycle_transfer hle p hpH).mpr hp)

private lemma rk_cycleMatroid_add_componentCount_induce {α β : Type*} {G : Graph α β}
    [Finite V(G)] {X : Set β} (hXE : X ⊆ E(G)) {W : Set α} (hWV : W ⊆ V(G))
    (hinc : ∀ e ∈ X, ∀ v : α, G.Inc e v → v ∈ W) :
    G.cycleMatroid.rk X + ((G.restrict X).induce W).componentCount = W.ncard := by
  let H := (G.restrict X).induce W
  have hle : H ≤ G.restrict X := (G.restrict X).induce_le (by simpa using hWV)
  have hEH : E(H) = E(G.restrict X) := by
    ext e
    simp only [H, Graph.edgeSet_induce, Graph.restrict_isLink, mem_ofPred_eq,
      Graph.edgeSet_restrict, mem_inter_iff]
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
  rw [hrk, Graph.vertexSet_induce] at hcard
  exact hcard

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
      obtain ⟨a, b, hab, q, -, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      have haC : a ∈ V(C.val) := C.property.isClosedSubgraph.mem_vertexSet_of_reachable huC
        (q.reachable huH)
      exact ((C.property.isClosedSubgraph.isLink_congr haC).mpr hab).edge_mem
    · refine Or.inr (disjoint_left.mpr fun e he heC ↦ ?_)
      obtain ⟨a, b, hab, q, -, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      obtain ⟨x, y, hxyC⟩ := C.val.exists_isLink_of_mem_edgeSet heC
      have hxyH : H.IsLink e x y := hxyC.mono C.property.le
      have haC : a ∈ V(C.val) := by
        rcases hab.left_eq_or_eq hxyH with rfl | rfl
        · exact hxyC.left_mem
        · exact hxyC.right_mem
      exact huC
        (C.property.isClosedSubgraph.mem_vertexSet_of_reachable haC (q.reachable huH).symm)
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
  have hC_eq : C.val = H := (Graph.Compatible.of_le C.property.le).ext hVC_eq hEC_eq
  rw [← hC_eq]
  exact C.property.connected

private lemma three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid {α β : Type*}
    {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (hHconn : H.Connected) (h4 : 4 ≤ V(H).ncard) (h4E : 4 ≤ E(H).ncard)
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
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hHconn.reachable hv hu)
      cases p with
      | nil => exact (huv rfl).elim
      | cons e he _ => exact ⟨e, he.inc_left⟩
    exact Nat.one_le_iff_ne_zero.mpr ((ncard_pos hXfin).mpr hne).ne'
  have hcardE : X.ncard + Y.ncard = E(H).ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hXfin hEfin.sdiff, union_sdiff_cancel hXE]
  have hrk_del : H.cycleMatroid.rk Y + 1 ≤ H.cycleMatroid.rank := by
    let D := H.deleteEdges X
    have hD_finV : Finite V(D) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
    have hD_comp : 2 ≤ D.componentCount := by
      obtain ⟨u, hu, huv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < V(H).ncard) v
      have hvD : v ∈ V(D) := by simpa [D] using hv
      have huD : u ∈ V(D) := by simpa [D] using hu
      have hne_comp : D.connectedComponentOf v hvD ≠ D.connectedComponentOf u huD := by
        intro hEq
        have hreach := (D.connectedComponentOf_eq_connectedComponentOf_iff hvD huD).mp hEq
        obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
        cases p with
        | nil => exact huv rfl
        | cons e he _ => exact he.2 he.1.inc_left
      rw [Graph.componentCount_def]
      have h2pair : 2 ≤ ({D.connectedComponentOf v hvD, D.connectedComponentOf u huD} :
          Set D.ConnectedComponent).ncard := by rw [ncard_pair hne_comp]
      exact h2pair.trans (by
        rw [← ncard_univ]
        exact ncard_le_ncard (subset_univ _) (Set.toFinite _))
    have hDrank := D.cycleMatroid_rank_add_componentCount
    have hHrank := H.cycleMatroid_rank_add_componentCount
    rw [Graph.componentCount_eq_one_iff.mpr hHconn] at hHrank
    have hrkY_eq : H.cycleMatroid.rk Y = D.cycleMatroid.rank := by
      rw [show D.cycleMatroid = H.cycleMatroid ＼ X from H.cycleMatroid_deleteEdges X,
        ← Matroid.rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq,
        Graph.cycleMatroid_ground, sdiff_idem]
    rw [Graph.vertexSet_deleteEdges] at hDrank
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
    (hHconn : H.Connected) (h4 : 4 ≤ V(H).ncard) (h4E : 4 ≤ E(H).ncard)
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
      simp only [Graph.deleteVerts_isLink, S, mem_inter_iff]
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
    have huA : u.val ∈ A := ⟨⟨u.property, huS⟩, Graph.Reachable.refl (by simp [u.property, huS])⟩
    have hvB : v.val ∈ B := ⟨⟨v.property, hvS⟩, fun h ↦ hnot_reach h.2⟩
    have hAV : A ⊆ V(H) := fun _ h ↦ h.1.1
    have hBV : B ⊆ V(H) := fun _ h ↦ h.1.1
    have hnoAB : ∀ ⦃e x y⦄, H.IsLink e x y → x ∈ A → y ∉ B := by
      intro e x y hxy hxA hyB
      have hlinkD : (H.deleteVerts S).IsLink e x y := by
        rw [Graph.deleteVerts_isLink]; exact ⟨hxy, hxA.1.2, hyB.1.2⟩
      exact hyB.2 ⟨hyB.1, hxA.2.trans hlinkD.reachable⟩
    let X : Set β := {e ∈ E(H) | ∃ x ∈ A, H.Inc e x}
    let Y : Set β := E(H) \ X
    have hXE : X ⊆ E(H) := fun _ h ↦ h.1
    have hYE : Y ⊆ E(H) := sdiff_subset
    have hX_ge3 : 3 ≤ X.ncard := by
      have hsub : H.incidenceSet u.val ⊆ X := fun e he ↦
        ⟨H.incidenceSet_subset_edgeSet u.val he, u.val, huA, he⟩
      exact (three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid
        hHconn h4 h4E h3M u.property).trans (ncard_le_ncard hsub ((Set.toFinite E(H)).subset hXE))
    have hY_ge3 : 3 ≤ Y.ncard := by
      have hsub : H.incidenceSet v.val ⊆ Y := fun e he ↦ by
        refine ⟨H.incidenceSet_subset_edgeSet v.val he, fun ⟨_, x, hxA, hxinc⟩ ↦ ?_⟩
        obtain ⟨z, hvz⟩ := he
        rcases hxinc.eq_or_eq_of_isLink hvz with rfl | rfl
        · exact hvB.2 hxA
        · exact hnoAB hvz.symm hxA hvB
      exact (three_le_ncard_incidenceSet_of_threeConnected_cycleMatroid
        hHconn h4 h4E h3M v.property).trans (ncard_le_ncard hsub ((Set.toFinite E(H)).subset hYE))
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
      have hemp := Graph.componentCount_eq_zero_iff.mp h0
      rw [Graph.vertexSet_induce] at hemp
      exact notMem_empty u.val (hemp ▸ Or.inl huA)
    have hcY_pos : 1 ≤ ((H.restrict Y).induce (B ∪ S)).componentCount := by
      have hfinK : Finite V((H.restrict Y).induce (B ∪ S)) :=
        (hVfin.subset hBS_sub).to_subtype
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      have hemp := Graph.componentCount_eq_zero_iff.mp h0
      rw [Graph.vertexSet_induce] at hemp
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
      rwa [Graph.componentCount_eq_one_iff.mpr hHconn] at h
    have htc_sum := H.cycleMatroid.tutteConn_add_rank X
    rw [Graph.cycleMatroid_ground, show E(H) \ X = Y from rfl] at htc_sum
    have hsep2 : H.cycleMatroid.IsTutteSeparation 2 X :=
      ⟨by omega, by simpa only [Graph.cycleMatroid_ground] using hXE, by omega,
        by simpa only [Graph.cycleMatroid_ground] using (by omega : 2 ≤ Y.ncard), by omega⟩
    exact (h3M X).2 hsep2

/-- Every finite `3`-connected graphic matroid on at least `4` elements is the cycle matroid of a
finite simple `3`-vertex-connected graph on at least `4` vertices. -/
theorem exists_isThreeConnSimple_of_threeConnected_isGraphic {β : Type*} {N : Matroid β}
    [N.Finite] (h3 : N.ThreeConnected) (hgr : N.IsGraphic) (h4E : 4 ≤ N.E.ncard) :
    ∃ (G : Graph (β × Bool) β), Finite V(G) ∧ Finite E(G) ∧ G.IsThreeConnSimple ∧
      N = G.cycleMatroid := by
  classical
  obtain ⟨G₀, hG₀⟩ := (isGraphic_def N).mp hgr
  have hE₀ : E(G₀) = N.E := by rw [← Graph.cycleMatroid_ground, ← hG₀]
  have hE₀_fin : E(G₀).Finite := hE₀ ▸ N.ground_finite
  let W : Set (β × Bool) := {v ∈ V(G₀) | (G₀.incidenceSet v).Nonempty}
  let G : Graph (β × Bool) β := G₀.induce W
  have hWV : W ⊆ V(G₀) := fun _ h ↦ h.1
  have hle : G ≤ G₀ := G₀.induce_le hWV
  have hEG : E(G) = E(G₀) := by
    ext e
    simp only [G, Graph.edgeSet_induce, mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hxy, -, -⟩; exact hxy.edge_mem
    · intro he
      obtain ⟨x, y, hxy⟩ := G₀.exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, hxy, ⟨hxy.left_mem, e, hxy.inc_left⟩, ⟨hxy.right_mem, e, hxy.inc_right⟩⟩
  have hM : N = G.cycleMatroid := hG₀.trans (cycleMatroid_eq_of_le_of_edgeSet_eq hle hEG).symm
  have hEG_fin : E(G).Finite := hEG ▸ hE₀_fin
  have : Finite E(G) := hEG_fin.to_subtype
  have hVG_fin : V(G).Finite := by
    have hlink : ∀ e : E(G₀), ∃ x y, G₀.IsLink e.val x y := fun e ↦
      G₀.exists_isLink_of_mem_edgeSet e.property
    choose a b hab using hlink
    have hsub : V(G) ⊆ ⋃ e : E(G₀), ({a e, b e} : Set (β × Bool)) := by
      intro v hv
      rw [Graph.vertexSet_induce] at hv
      obtain ⟨-, e, hev⟩ := hv
      have heE : e ∈ E(G₀) := hev.edge_mem
      refine Set.mem_iUnion.mpr ⟨⟨e, heE⟩, ?_⟩
      rcases hev.eq_or_eq_of_isLink (hab ⟨e, heE⟩) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have : Finite E(G₀) := hE₀_fin.to_subtype
    exact (Set.finite_iUnion fun e ↦ Set.toFinite ({a e, b e} : Set (β × Bool))).subset hsub
  have : Finite V(G) := hVG_fin.to_subtype
  have h3G : G.cycleMatroid.ThreeConnected := hM ▸ h3
  have h4EG : 4 ≤ E(G).ncard := by rwa [hEG, hE₀]
  have hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty := by
    intro v hv
    rw [Graph.vertexSet_induce] at hv
    obtain ⟨hvV, e, w, hvw⟩ := hv
    refine ⟨e, w, ?_⟩
    rw [Graph.induce_isLink]
    exact ⟨hvw, ⟨hvV, e, hvw.inc_left⟩, ⟨hvw.right_mem, e, hvw.inc_right⟩⟩
  have hGmat_fin : G.cycleMatroid.Finite := hM ▸ ‹N.Finite›
  have h4Gmat : 4 ≤ G.cycleMatroid.E.ncard := by rwa [Graph.cycleMatroid_ground]
  have hloopless : G.Loopless := ⟨fun e v hloop ↦ by
    have hlink : G.IsLink e v v := hloop
    have hcirc : G.cycleMatroid.IsCircuit {e} := G.cycleMatroid_isCircuit_iff.mpr
      ⟨v, hlink.left_mem, Graph.Walk.cons e hlink .nil,
        (Graph.Walk.cons_isCycle_iff _ _ _).mpr ⟨by simp, by simp⟩,
        by ext d; simp⟩
    have h3c := h3G.three_le_ncard_isCircuit h4Gmat hcirc
    rw [ncard_singleton] at h3c
    omega⟩
  have hsimple : G.Simple :=
    { not_isLoopAt := hloopless.not_isLoopAt
      eq_of_isLink := fun e₁ e₂ u v h₁ h₂ ↦ by
        by_contra hne
        have hcirc : G.cycleMatroid.IsCircuit {e₁, e₂} := G.cycleMatroid_isCircuit_iff.mpr
          ⟨u, h₁.left_mem, Graph.Walk.cons e₁ h₁ h₂.symm.toWalk,
            (Graph.Walk.cons_isCycle_iff _ _ _).mpr
              ⟨h₂.symm.isPath_toWalk_iff.mpr h₂.ne.symm, by simp [hne]⟩,
            by ext d; simp [or_comm]⟩
        have h3c := h3G.three_le_ncard_isCircuit h4Gmat hcirc
        rw [ncard_pair hne] at h3c
        omega }
  have hVne : V(G).Nonempty := by
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (by omega : E(G).ncard ≠ 0)
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem⟩
  have h4V : 4 ≤ V(G).ncard := by
    have hdeg_le : ∀ v ∈ V(G), G.degree v ≤ V(G).ncard - 1 := fun v hv ↦ by
      rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
      have hother : ∀ e ∈ G.incidenceSet v, ∃ w ∈ V(G) \ {v}, G.IsLink e v w := by
        intro e he
        obtain ⟨w, hvw⟩ := he
        exact ⟨w, ⟨hvw.right_mem, hvw.ne.symm⟩, hvw⟩
      choose f hfV hflink using hother
      have hinj : Set.InjOn (fun e ↦ if h : e ∈ G.incidenceSet v then f e h else v)
          (G.incidenceSet v) := by
        intro e₁ he₁ e₂ he₂ hEq
        simp only [he₁, he₂, ↓reduceDIte] at hEq
        exact hsimple.eq_of_isLink (hflink e₁ he₁) (hEq ▸ hflink e₂ he₂)
      have hmaps : Set.MapsTo (fun e ↦ if h : e ∈ G.incidenceSet v then f e h else v)
          (G.incidenceSet v) (V(G) \ {v}) := by
        intro e he; simp only [he, ↓reduceDIte]; exact hfV e he
      have hsub1 : (V(G) \ {v}).ncard = V(G).ncard - 1 := by
        have h := ncard_sdiff_singleton_add_one hv hVG_fin
        omega
      calc
        (G.incidenceSet v).ncard ≤ (V(G) \ {v}).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmaps hinj hVG_fin.sdiff
        _ = V(G).ncard - 1 := hsub1
    have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    have hle_sum : ∑ v ∈ hVG_fin.toFinset, G.degree v ≤ V(G).ncard * (V(G).ncard - 1) := by
      calc
        ∑ v ∈ hVG_fin.toFinset, G.degree v
            ≤ ∑ _v ∈ hVG_fin.toFinset, (V(G).ncard - 1) :=
          Finset.sum_le_sum fun v hv ↦ hdeg_le v ((Set.Finite.mem_toFinset _).mp hv)
        _ = V(G).ncard * (V(G).ncard - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card V(G) hVG_fin]
    have hprod : 8 ≤ V(G).ncard * (V(G).ncard - 1) := by omega
    by_contra hlt
    push Not at hlt
    have hcases : V(G).ncard = 0 ∨ V(G).ncard = 1 ∨ V(G).ncard = 2 ∨ V(G).ncard = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at hprod <;> omega
  have hconn : G.Connected :=
    connected_of_cycleMatroid_connected h3G.connected hVne hnoiso
  have h3v : G.IsVertexConnected 3 :=
    isVertexConnected_three_of_threeConnected_cycleMatroid hconn h4V h4EG h3G
  exact ⟨G, inferInstance, inferInstance, ⟨hsimple, h4V, h3v⟩, hM⟩

end ThreeConnGraphExtract

/-! ### 3. Dual Fano Binary Cycle Space and Walk Boundary Vectors -/

section FanoDualAndWalkVec

/-- The binary cycle space of the dual Fano matroid $F_7^*$ is precisely the row space of
`fanoVec`: vectors `y : fanoMatroid✶.E → ZMod 2` of the form
`i ↦ ∑ j : Fin 3, c j * fanoVec i j`. -/
theorem mem_fanoMatroid_dual_binaryCycleSpace_iff (y : fanoMatroid✶.E → ZMod 2) :
    y ∈ fanoMatroid✶.binaryCycleSpace ↔
      ∃ c : Fin 3 → ZMod 2, ∀ i : fanoMatroid✶.E, y i = ∑ j : Fin 3, c j * fanoVec i.val j := by
  classical
  let Z : Submodule (ZMod 2) (fanoMatroid✶.E → ZMod 2) :=
    { carrier := {w | ∃ c : Fin 3 → ZMod 2,
        ∀ i : fanoMatroid✶.E, w i = ∑ j : Fin 3, c j * fanoVec i.val j}
      add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, fun i ↦ by
        simp only [Pi.add_apply, hc₁ i, hc₂ i, ← Finset.sum_add_distrib, add_mul]⟩
      zero_mem' := ⟨0, fun i ↦ by simp⟩
      smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a • c, fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hc i, Finset.mul_sum, mul_assoc]⟩ }
  have hrow_zero : ∀ c : Fin 3 → ZMod 2,
      (∀ i : Fin 7, ∑ j : Fin 3, c j * fanoVec i j = 0) → c = 0 := by decide
  have hperp2 : ∀ v₁ v₂ : Fin 3 → ZMod 2,
      ∃ c : Fin 3 → ZMod 2, c ≠ 0 ∧ (∑ j : Fin 3, c j * v₁ j = 0) ∧
        (∑ j : Fin 3, c j * v₂ j = 0) := by decide
  have hEq : ofBinaryCycleSpace fanoMatroid✶.E Z = fanoMatroid✶ := by
    refine Matroid.ext_indep (ofBinaryCycleSpace_ground _ _) fun I hIE ↦ ?_
    rw [ofBinaryCycleSpace_ground, dual_ground, fanoMatroid_ground] at hIE
    rw [ofBinaryCycleSpace_indep_iff, and_iff_right (by simp)]
    have hZ_iff : (∀ x ∈ Z, (∀ e : fanoMatroid✶.E, x e ≠ 0 → e.val ∈ I) → x = 0) ↔
        ∀ c : Fin 3 → ZMod 2, (∀ i : Fin 7, i ∉ I → ∑ j : Fin 3, c j * fanoVec i j = 0) →
          c = 0 := by
      constructor
      · intro h c hc
        let x : fanoMatroid✶.E → ZMod 2 := fun i ↦ ∑ j : Fin 3, c j * fanoVec i.val j
        have hx0 : x = 0 := h x ⟨c, fun _ ↦ rfl⟩ fun e he ↦ by
          by_contra heI
          exact he (hc e.val heI)
        exact hrow_zero c fun i ↦ by simpa [x] using congr_fun hx0 ⟨i, trivial⟩
      · intro h x ⟨c, hc⟩ hsupp
        have hc0 : c = 0 := h c fun i hiI ↦ by
          by_contra hne
          have hxi : x ⟨i, trivial⟩ ≠ 0 := by rw [hc ⟨i, trivial⟩]; exact hne
          exact hiI (hsupp ⟨i, trivial⟩ hxi)
        ext i; simp [hc i, hc0]
    rw [hZ_iff]
    let S : Set (Fin 7) := Set.univ \ I
    have hSE : S ⊆ fanoMatroid.E := subset_univ S
    have hS_rk_iff : fanoMatroid✶.Indep I ↔ fanoMatroid.rk S = 3 := by
      rw [Matroid.dual_indep_iff_exists (subset_univ I)]
      constructor
      · rintro ⟨B, hB, hdisj⟩
        have hBS : B ⊆ S := fun x hx ↦ ⟨trivial, disjoint_right.mp hdisj hx⟩
        have hB_base : fanoMatroid.IsBase B := hB
        have h3le : 3 ≤ fanoMatroid.rk S := by
          have hrkB : fanoMatroid.rk B = fanoMatroid.rank :=
            congr_arg ENat.toNat (Matroid.IsBase.eRk_eq_eRank hB_base)
          calc
            3 = fanoMatroid.rank := fanoMatroid_rank.symm
            _ = fanoMatroid.rk B := hrkB.symm
            _ ≤ fanoMatroid.rk S := fanoMatroid.rk_mono hBS
        have hle3 : fanoMatroid.rk S ≤ 3 := fanoMatroid_rank ▸ fanoMatroid.rk_le_rank S
        omega
      · intro hrk3
        obtain ⟨B, hB⟩ := fanoMatroid.exists_isBasis S hSE
        have hBcard : B.ncard = 3 := by rw [← hB.rk_eq_ncard, hrk3]
        obtain ⟨B', hB', hBB'⟩ := hB.indep.exists_isBase_superset
        have hB'card : B'.ncard = 3 := by
          have h1 : B'.ncard = fanoMatroid.rank :=
            congr_arg ENat.toNat (Matroid.IsBase.encard_eq_eRank hB')
          rw [fanoMatroid_rank] at h1
          exact h1
        have hBeq : B = B' := Set.eq_of_subset_of_ncard_le hBB' (by omega) (Set.toFinite B')
        exact ⟨B, hBeq ▸ hB', disjoint_left.mpr fun x hxI hxB ↦ (hB.subset hxB).2 hxI⟩
    rw [hS_rk_iff]
    have hrk_eq : fanoMatroid.rk S =
        Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (fanoVec '' S)) := by
      have h := vectorMatroid_rk_eq_finrank (ZMod 2) fanoVec Set.univ S
      rwa [Set.inter_univ] at h
    constructor
    · intro hhorth
      have hfin3 : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (fanoVec '' S)) = 3 := by
        by_contra hne
        have hle3 : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (fanoVec '' S)) ≤ 3 := by
          have := Submodule.finrank_le (Submodule.span (ZMod 2) (fanoVec '' S))
          rwa [Module.finrank_fin_fun] at this
        have hle2 : fanoMatroid.rk S ≤ 2 := by omega
        obtain ⟨B, hB⟩ := fanoMatroid.exists_isBasis S hSE
        have hBcard : B.ncard ≤ 2 := by rw [← hB.rk_eq_ncard]; omega
        have hBspan : Submodule.span (ZMod 2) (fanoVec '' B) =
            Submodule.span (ZMod 2) (fanoVec '' S) := by
          refine Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_mono (Set.image_mono hB.subset)) ?_
          have h1 := vectorMatroid_rk_eq_finrank (ZMod 2) fanoVec Set.univ B
          rw [Set.inter_univ] at h1
          change fanoMatroid.rk B = _ at h1
          rw [← h1, ← hrk_eq, hB.rk_eq_ncard, hB.indep.rk_eq_ncard]
        obtain ⟨v₁, v₂, hcov⟩ : ∃ v₁ v₂ : Fin 3 → ZMod 2,
            ∀ b ∈ B, fanoVec b = v₁ ∨ fanoVec b = v₂ := by
          rcases B.eq_empty_or_nonempty with rfl | ⟨b₁, hb₁⟩
          · exact ⟨0, 0, fun _ h ↦ h.elim⟩
          · by_cases hsub : (B \ {b₁}).Nonempty
            · obtain ⟨b₂, hb₂⟩ := hsub
              refine ⟨fanoVec b₁, fanoVec b₂, fun b hb ↦ ?_⟩
              by_cases h1 : b = b₁
              · exact Or.inl (congr_arg fanoVec h1)
              · refine Or.inr (congr_arg fanoVec ?_)
                by_contra h2
                have h3le : 3 ≤ B.ncard := by
                  have hsub3 : ({b₁, b₂, b} : Set (Fin 7)) ⊆ B := by
                    intro x hx; rcases hx with rfl | rfl | rfl; exacts [hb₁, hb₂.1, hb]
                  have h3c : ({b₁, b₂, b} : Set (Fin 7)).ncard = 3 := by
                    rw [ncard_insert_of_notMem (by simp [Ne.symm hb₂.2, Ne.symm h1]),
                      ncard_pair (Ne.symm h2)]
                  exact h3c ▸ ncard_le_ncard hsub3 (Set.toFinite B)
                omega
            · rw [Set.not_nonempty_iff_eq_empty] at hsub
              refine ⟨fanoVec b₁, 0, fun b hb ↦ Or.inl (congr_arg fanoVec ?_)⟩
              by_contra h1
              exact notMem_empty b (hsub ▸ ⟨hb, h1⟩)
        obtain ⟨c, hcne, hc1, hc2⟩ := hperp2 v₁ v₂
        let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun v ↦ ∑ j : Fin 3, c j * v j
            map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a u ↦ by simp [Finset.mul_sum, mul_left_comm] }
        have hker : Submodule.span (ZMod 2) (fanoVec '' B) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨b, hb, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          rcases hcov b hb with h | h <;> simp [φ, h, hc1, hc2]
        rw [hBspan] at hker
        exact hcne (hhorth c fun i hiI ↦ by
          have hmem : fanoVec i ∈ Submodule.span (ZMod 2) (fanoVec '' S) :=
            Submodule.subset_span ⟨i, ⟨trivial, hiI⟩, rfl⟩
          exact LinearMap.mem_ker.mp (hker hmem))
      omega
    · intro hrk3 c hc
      have htop : Submodule.span (ZMod 2) (fanoVec '' S) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [← hrk_eq, hrk3, Module.finrank_fin_fun])
      let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v ↦ ∑ j : Fin 3, c j * v j
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by simp [Finset.mul_sum, mul_left_comm] }
      have hker : ⊤ ≤ LinearMap.ker φ := by
        rw [← htop, Submodule.span_le]
        rintro _ ⟨i, ⟨-, hiI⟩, rfl⟩
        exact LinearMap.mem_ker.mpr (hc i hiI)
      ext j
      have hj := LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := Pi.single j (1 : ZMod 2))))
      simpa [φ, Pi.single_apply] using hj
  have hcs := binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq (M := fanoMatroid✶) hEq
  rw [hcs]
  rfl

/-- The `ZMod 2` edge-indicator vector of a graph walk `p` (computed modulo `2` along the walk). -/
noncomputable def walkVec {α β : Type*} [DecidableEq β] {G : Graph α β} {s t : α} :
    G.Walk s t → (β → ZMod 2)
  | .nil => 0
  | .cons e _ q => Pi.single (M := fun _ ↦ ZMod 2) e (1 : ZMod 2) + walkVec q

/-- `walkVec` of the trivial walk is `0`. -/
@[simp] lemma walkVec_nil {α β : Type*} [DecidableEq β] {G : Graph α β} {s : α} :
    walkVec (Graph.Walk.nil : G.Walk s s) = 0 := rfl

/-- `walkVec` of a `cons` walk adds the indicator of the leading edge to `walkVec` of the tail. -/
@[simp] lemma walkVec_cons {α β : Type*} [DecidableEq β] {G : Graph α β} {a b c : α} {e : β}
    (he : G.IsLink e a b) (q : G.Walk b c) :
    walkVec (Graph.Walk.cons e he q) =
      Pi.single (M := fun _ ↦ ZMod 2) e (1 : ZMod 2) + walkVec q := rfl

/-- `walkVec p` vanishes on every edge not appearing in `p.edges`. -/
lemma walkVec_eq_zero_of_notMem {α β : Type*} [DecidableEq β] {G : Graph α β} {s t : α}
    (p : G.Walk s t) {e : β} (he : e ∉ p.edges) : walkVec p e = 0 := by
  induction p with
  | nil => rfl
  | cons f _ q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at he
    simp only [walkVec, Pi.add_apply, Pi.single_eq_of_ne he.1, ih he.2, add_zero]

/-- **Walk Boundary Identity over `ZMod 2`**: the incidence-weighted sum of `walkVec p` at any
vertex `x` equals `(if x = s then 1 else 0) + (if x = t then 1 else 0)` in `ZMod 2`. -/
lemma sum_walkVec_mul_graphIncVec {α β : Type*} [DecidableEq α] [DecidableEq β] {G : Graph α β}
    [Fintype G.cycleMatroid.E] {s t : α} (p : G.Walk s t) (x : α) :
    ∑ e : G.cycleMatroid.E, walkVec p e.val * graphIncVec G e.val x =
      (if x = s then (1 : ZMod 2) else 0) + (if x = t then 1 else 0) := by
  induction p with
  | nil =>
    simp only [walkVec, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    split_ifs <;> decide
  | @cons a b c f hf q ih =>
    have hfE : f ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hf.edge_mem
    have hsplit : ∑ e : G.cycleMatroid.E, walkVec (.cons f hf q) e.val * graphIncVec G e.val x =
        ∑ e : G.cycleMatroid.E,
            Pi.single (M := fun _ ↦ ZMod 2) f (1 : ZMod 2) e.val * graphIncVec G e.val x +
          ∑ e : G.cycleMatroid.E, walkVec q e.val * graphIncVec G e.val x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [walkVec, Pi.add_apply, add_mul]
    rw [hsplit, ih]
    have hsingle : ∑ e : G.cycleMatroid.E,
        Pi.single (M := fun _ ↦ ZMod 2) f (1 : ZMod 2) e.val * graphIncVec G e.val x =
        graphIncVec G f x := by
      rw [Finset.sum_eq_single ⟨f, hfE⟩]
      · simp
      · intro e _ hne
        have hne' : e.val ≠ f := fun h ↦ hne (Subtype.ext h)
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle, graphIncVec_of_isLink hf x]
    have hcancel : ∀ p q r : ZMod 2, (p + q) + (q + r) = p + r := by decide
    convert hcancel (if x = a then 1 else 0) (if x = b then 1 else 0) (if x = c then 1 else 0)

end FanoDualAndWalkVec

end Matroid
