/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Edge-Induced Subgraphs, Edge-Cut Component Splits, and Edge-Ends of Multigraphs

This module develops edge-induced subgraphs (`Graph.edgeInduce`, `Graph.edgeCompl`), infinite-edge
connected component counts (`Graph.infCompCount`, `Graph.compCountNat`), and combinatorial
edge-end counts (`Graph.edgeEndCount`) together with separating and maximally separating finite
edge sets (`Graph.sepSet`, `Graph.sepmaxSet`) on universe-polymorphic multigraphs `Graph α β`. We
establish finiteness, pigeonhole lower bounds, monotonicity, and `edgeCompl` invariance of
infinite-edge component counts, prove that edge-end count agrees with vertex-end count
(`Graph.endCount`) on locally finite multigraphs (while separating them on an infinite bouquet),
and prove that the Cartesian box product `G₁ □ G₂` of any two connected infinite simple graphs has
both vertex-end count and edge-end count equal to `1`.

## Main declarations

* `Graph.edgeInduce`, `Graph.edgeCompl`: active-vertex-induced subgraph `G[F]` on an edge set `F`
  and its complement `G[E(G) \ F]`, with link, vertex and edge set, finiteness, degree, and
  `IsEven` transfer lemmas.
* `Graph.Connected.infinite_edgeSet_of_infinite_vertexSet`,
  `Graph.Connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite`,
  `Graph.Connected.infinite_edgeSet_iff_infinite_vertexSet`: comparison between vertex-set and
  edge-set infinitude on connected, locally finite, and simple multigraphs.
* `Graph.infCompEquivEdgeCompl`, `Graph.infCompCount`, `Graph.compCountNat`: canonical equivalence
  between infinite-edge components of `G.deleteEdges F` and `G.edgeCompl F`, and `ℕ∞`- and
  `ℕ`-valued infinite-edge component counts.
* `Graph.Connected.finite_connectedComponent_deleteEdges`,
  `Graph.Connected.natCard_connectedComponent_deleteEdges_le`,
  `Graph.Connected.one_le_infCompCount`, `Graph.infCompCount_mono`: finite component bound
  `|π₀(G - F)| ≤ |F ∩ E(G)| + 1`, pigeonhole lower bound, and cut-enlargement monotonicity.
* `Graph.edgeEndCount`, `Graph.sepSet`, `Graph.sepmaxSet`, `Graph.edgeEndCount_edgeCompl`:
  combinatorial edge-end count and separating finite edge-set families.
* `Graph.edgeEndCount_eq_endCount_of_locallyFinite`: equality of edge-end count and vertex-end
  count on locally finite multigraphs.
* `SimpleGraph.endCount_boxProd`, `SimpleGraph.isOneEnded_boxProd`,
  `Graph.edgeEndCount_ofSimpleGraph_boxProd`: one-endedness of Cartesian box products of connected
  infinite simple graphs.

## References

* Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas, *Paths, Ends and The
  Separation Problem for Infinite Graphs*, arXiv:2409.03113 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function
open scoped Graph SimpleGraph Sym2

universe u v

/-! ### 1. Edge-Induced Subgraphs and Active Edge Complements -/

section EdgeInduce

namespace Graph

variable {α : Type u} {β : Type v} (G : Graph α β) (F : Set β)

/-- The edge-induced subgraph `G[F]`, with edge set `E(G) ∩ F` and vertex set consisting of all
vertices of `G` incident to at least one edge in `F`. -/
def edgeInduce : Graph α β := (G.restrict F).induce (G.restrict F).activeVertexSet

/-- Unfolding characterization of `Graph.edgeInduce`. -/
theorem edgeInduce_def : G.edgeInduce F = (G.restrict F).induce (G.restrict F).activeVertexSet :=
  (rfl)

theorem vertexSet_edgeInduce_eq_activeVertexSet :
    V(G.edgeInduce F) = (G.restrict F).activeVertexSet := (rfl)

@[simp, grind =] theorem vertexSet_edgeInduce :
    V(G.edgeInduce F) = {v ∈ V(G) | ∃ e ∈ F, G.Inc e v} := by
  ext v
  simp only [edgeInduce, vertexSet_induce, activeVertexSet_def, vertexSet_restrict, mem_ofPred_eq,
    Set.Nonempty, mem_incidenceSet, restrict_inc, and_comm]

theorem mem_vertexSet_edgeInduce_iff {v : α} :
    v ∈ V(G.edgeInduce F) ↔ ∃ e ∈ F, G.Inc e v := by
  rw [vertexSet_edgeInduce, mem_ofPred_eq]
  exact ⟨And.right, fun ⟨e, heF, hinc⟩ ↦ ⟨hinc.vertex_mem, e, heF, hinc⟩⟩

@[simp, grind =] theorem edgeInduce_isLink {e : β} {x y : α} :
    (G.edgeInduce F).IsLink e x y ↔ e ∈ F ∧ G.IsLink e x y := by
  simp only [edgeInduce, induce_isLink, restrict_isLink, mem_activeVertexSet_iff, Set.Nonempty,
    mem_incidenceSet, restrict_inc]
  exact ⟨fun h ↦ h.1, fun ⟨heF, hxy⟩ ↦
    ⟨⟨heF, hxy⟩, ⟨e, hxy.inc_left, heF⟩, ⟨e, hxy.inc_right, heF⟩⟩⟩

@[simp, grind =] theorem edgeSet_edgeInduce : E(G.edgeInduce F) = E(G) ∩ F := by
  ext e
  simp only [G.edge_mem_iff_exists_isLink, (G.edgeInduce F).edge_mem_iff_exists_isLink,
    edgeInduce_isLink, mem_inter_iff]
  exact ⟨fun ⟨x, y, heF, hxy⟩ ↦ ⟨⟨x, y, hxy⟩, heF⟩, fun ⟨⟨x, y, hxy⟩, heF⟩ ↦ ⟨x, y, heF, hxy⟩⟩

theorem edgeInduce_le_restrict : G.edgeInduce F ≤ G.restrict F :=
  (G.restrict F).induce_le (G.restrict F).activeVertexSet_subset_vertexSet

@[simp] theorem edgeInduce_le : G.edgeInduce F ≤ G :=
  (G.edgeInduce_le_restrict F).trans restrict_le

@[simp, grind =] theorem edgeInduce_inc {e : β} {x : α} :
    (G.edgeInduce F).Inc e x ↔ G.Inc e x ∧ e ∈ F := by simp [Inc, and_comm]

@[simp, grind =] theorem edgeInduce_isLoopAt {e : β} {x : α} :
    (G.edgeInduce F).IsLoopAt e x ↔ G.IsLoopAt e x ∧ e ∈ F := by simp [← isLink_self_iff, and_comm]

@[simp, grind =] theorem incidenceSet_edgeInduce (x : α) :
    (G.edgeInduce F).incidenceSet x = (G.restrict F).incidenceSet x := by ext; simp

theorem incidenceSet_edgeInduce_eq_inter (x : α) :
    (G.edgeInduce F).incidenceSet x = G.incidenceSet x ∩ F := by ext; simp

@[simp, grind =] theorem loopSet_edgeInduce (x : α) :
    (G.edgeInduce F).loopSet x = (G.restrict F).loopSet x := by ext; simp

theorem loopSet_edgeInduce_eq_inter (x : α) :
    (G.edgeInduce F).loopSet x = G.loopSet x ∩ F := by ext; simp

@[simp, grind =] theorem eDegree_edgeInduce (x : α) :
    (G.edgeInduce F).eDegree x = (G.restrict F).eDegree x := by
  rw [eDegree_def, eDegree_def, incidenceSet_edgeInduce, loopSet_edgeInduce]

@[simp, grind =] theorem degree_edgeInduce (x : α) :
    (G.edgeInduce F).degree x = (G.restrict F).degree x := by
  rw [degree_def, degree_def, eDegree_edgeInduce]

/-- `G.edgeInduce F` is even if and only if `G.restrict F` is even. -/
@[simp, grind =] theorem isEven_edgeInduce_iff :
    (G.edgeInduce F).IsEven ↔ (G.restrict F).IsEven := by
  rw [isEven_def, isEven_def]
  refine ⟨fun h x _ ↦ ?_, fun h x hx ↦ ?_⟩
  · by_cases hx : x ∈ V(G.edgeInduce F)
    · simpa only [incidenceSet_edgeInduce, degree_edgeInduce] using h x hx
    · have hemp : (G.restrict F).incidenceSet x = ∅ := by
        rwa [← Set.not_nonempty_iff_eq_empty, ← mem_activeVertexSet_iff]
      have hdeg : (G.restrict F).degree x = 0 :=
        ((G.restrict F).degree_eq_zero_iff (hemp ▸ finite_empty)).mpr hemp
      exact ⟨hemp ▸ finite_empty, hdeg ▸ Even.zero⟩
  · simpa only [incidenceSet_edgeInduce, degree_edgeInduce] using
      h x ((G.edgeInduce_le F).vertexSet_mono hx)

@[simp] theorem activeVertexSet_edgeInduce :
    (G.edgeInduce F).activeVertexSet = V(G.edgeInduce F) := by
  ext x; simp only [mem_activeVertexSet_iff, incidenceSet_edgeInduce,
    vertexSet_edgeInduce_eq_activeVertexSet]

private theorem finite_inc_of_mem_edgeSet {G : Graph α β} {e : β} (he : e ∈ E(G)) :
    {v : α | G.Inc e v}.Finite := by
  obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ((finite_singleton u).insert w).subset fun v hv ↦ by
    rcases hv.eq_or_eq_of_isLink huw with rfl | rfl <;> simp

/-- For any finite set `F`, `E(G.edgeInduce F)` is finite. -/
theorem finite_edgeSet_edgeInduce {G : Graph α β} {F : Set β} (hF : F.Finite) :
    E(G.edgeInduce F).Finite :=
  edgeSet_edgeInduce G F ▸ hF.subset inter_subset_right

/-- For any finite set `F`, `V(G.edgeInduce F)` is finite. -/
theorem finite_vertexSet_edgeInduce {G : Graph α β} {F : Set β} (hF : F.Finite) :
    V(G.edgeInduce F).Finite :=
  ((hF.subset inter_subset_left).biUnion fun _ he ↦ finite_inc_of_mem_edgeSet he.2).subset
    fun _ hv ↦ let ⟨_, heF, hinc⟩ := (G.mem_vertexSet_edgeInduce_iff F).mp hv
      mem_biUnion ⟨heF, hinc.edge_mem⟩ hinc

/-- Degree additivity on `G.edgeInduce` across disjoint finite edge sets. -/
theorem degree_edgeInduce_union {G : Graph α β} {F₁ F₂ : Set β} (h₁ : F₁.Finite) (h₂ : F₂.Finite)
    (hd : Disjoint F₁ F₂) (x : α) :
    (G.edgeInduce (F₁ ∪ F₂)).degree x =
      (G.edgeInduce F₁).degree x + (G.edgeInduce F₂).degree x := by
  have hf₁ : ((G.edgeInduce F₁).incidenceSet x).Finite :=
    incidenceSet_edgeInduce_eq_inter G F₁ x ▸ h₁.subset inter_subset_right
  have hf₂ : ((G.edgeInduce F₂).incidenceSet x).Finite :=
    incidenceSet_edgeInduce_eq_inter G F₂ x ▸ h₂.subset inter_subset_right
  have hf₁₂ : ((G.edgeInduce (F₁ ∪ F₂)).incidenceSet x).Finite :=
    incidenceSet_edgeInduce_eq_inter G (F₁ ∪ F₂) x ▸ (h₁.union h₂).subset inter_subset_right
  rw [(G.edgeInduce (F₁ ∪ F₂)).degree_eq_ncard_add_ncard hf₁₂,
    (G.edgeInduce F₁).degree_eq_ncard_add_ncard hf₁,
    (G.edgeInduce F₂).degree_eq_ncard_add_ncard hf₂]
  simp only [incidenceSet_edgeInduce_eq_inter, loopSet_edgeInduce_eq_inter,
    inter_union_distrib_left]
  rw [Set.ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
      (h₁.subset inter_subset_right) (h₂.subset inter_subset_right),
    Set.ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
      (h₁.subset inter_subset_right) (h₂.subset inter_subset_right)]
  omega

/-- The active edge-complement `G \ F := G[E(G) \ F]`, obtained by deleting `F` and discarding
isolated vertices. -/
def edgeCompl : Graph α β := G.edgeInduce (E(G) \ F)

/-- Unfolding characterization of `Graph.edgeCompl`. -/
theorem edgeCompl_def : G.edgeCompl F = G.edgeInduce (E(G) \ F) := (rfl)

theorem vertexSet_edgeCompl_eq_activeVertexSet :
    V(G.edgeCompl F) = (G.deleteEdges F).activeVertexSet := by
  rw [edgeCompl, vertexSet_edgeInduce_eq_activeVertexSet, restrict_edgeSet_sdiff_eq_deleteEdges]

@[simp, grind =] theorem vertexSet_edgeCompl :
    V(G.edgeCompl F) = {v ∈ V(G) | ∃ e, G.Inc e v ∧ e ∉ F} := by
  ext v; simp only [edgeCompl, vertexSet_edgeInduce, mem_sdiff, mem_ofPred_eq]
  exact ⟨fun ⟨hv, e, ⟨_, heF⟩, hinc⟩ ↦ ⟨hv, e, hinc, heF⟩,
    fun ⟨hv, e, hinc, heF⟩ ↦ ⟨hv, e, ⟨hinc.edge_mem, heF⟩, hinc⟩⟩

@[simp, grind =] theorem edgeCompl_isLink {e : β} {x y : α} :
    (G.edgeCompl F).IsLink e x y ↔ G.IsLink e x y ∧ e ∉ F := by
  simp only [edgeCompl, edgeInduce_isLink, mem_sdiff]
  exact ⟨fun ⟨⟨_, heF⟩, hxy⟩ ↦ ⟨hxy, heF⟩, fun ⟨hxy, heF⟩ ↦ ⟨⟨hxy.edge_mem, heF⟩, hxy⟩⟩

@[simp, grind =] theorem edgeSet_edgeCompl : E(G.edgeCompl F) = E(G) \ F := by
  rw [edgeCompl, edgeSet_edgeInduce, inter_eq_right.mpr sdiff_subset]

theorem edgeCompl_le_deleteEdges : G.edgeCompl F ≤ G.deleteEdges F := by
  rw [← restrict_edgeSet_sdiff_eq_deleteEdges]; exact G.edgeInduce_le_restrict (E(G) \ F)

@[simp] theorem edgeCompl_le : G.edgeCompl F ≤ G :=
  (G.edgeCompl_le_deleteEdges F).trans deleteEdges_le

@[simp, grind =] theorem edgeCompl_inc {e : β} {x : α} :
    (G.edgeCompl F).Inc e x ↔ G.Inc e x ∧ e ∉ F := by
  simp only [edgeCompl, edgeInduce_inc, mem_sdiff]
  exact ⟨fun ⟨h, _, heF⟩ ↦ ⟨h, heF⟩, fun ⟨h, heF⟩ ↦ ⟨h, h.edge_mem, heF⟩⟩

@[simp, grind =] theorem incidenceSet_edgeCompl (x : α) :
    (G.edgeCompl F).incidenceSet x = (G.deleteEdges F).incidenceSet x := by
  rw [edgeCompl, incidenceSet_edgeInduce, restrict_edgeSet_sdiff_eq_deleteEdges]

@[simp, grind =] theorem loopSet_edgeCompl (x : α) :
    (G.edgeCompl F).loopSet x = (G.deleteEdges F).loopSet x := by
  rw [edgeCompl, loopSet_edgeInduce, restrict_edgeSet_sdiff_eq_deleteEdges]

@[simp, grind =] theorem eDegree_edgeCompl (x : α) :
    (G.edgeCompl F).eDegree x = (G.deleteEdges F).eDegree x := by
  rw [edgeCompl, eDegree_edgeInduce, restrict_edgeSet_sdiff_eq_deleteEdges]

@[simp, grind =] theorem degree_edgeCompl (x : α) :
    (G.edgeCompl F).degree x = (G.deleteEdges F).degree x := by
  rw [edgeCompl, degree_edgeInduce, restrict_edgeSet_sdiff_eq_deleteEdges]

@[simp] theorem edgeCompl_edgeCompl (F₁ F₂ : Set β) :
    (G.edgeCompl F₁).edgeCompl F₂ = G.edgeCompl (F₁ ∪ F₂) := by
  refine (Compatible.of_le_le ((G.edgeCompl F₁).edgeCompl_le F₂ |>.trans (G.edgeCompl_le F₁))
    (G.edgeCompl_le (F₁ ∪ F₂))).ext ?_ ?_
  · ext v; simp only [vertexSet_edgeCompl, edgeCompl_inc, mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨_, e, ⟨hinc, he₁⟩, he₂⟩ ↦ ⟨hinc.vertex_mem, e, hinc, fun h ↦ h.elim he₁ he₂⟩,
      fun ⟨_, e, hinc, he₁₂⟩ ↦ ⟨⟨hinc.vertex_mem, e, hinc, fun h ↦ he₁₂ (.inl h)⟩, e,
        ⟨hinc, fun h ↦ he₁₂ (.inl h)⟩, fun h ↦ he₁₂ (.inr h)⟩⟩
  · rw [edgeSet_edgeCompl, edgeSet_edgeCompl, edgeSet_edgeCompl, sdiff_sdiff]

end Graph

end EdgeInduce

/-! ### 2. Infinite Connected Components and Edge-End Counts -/

section EdgeEnds

namespace Graph

variable {α : Type u} {β : Type v}

/-- Every vertex of a connected multigraph with at least one edge is active. -/
theorem Connected.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet {H : Graph α β}
    (hH : H.Connected) (hne : E(H).Nonempty) : H.activeVertexSet = V(H) := by
  refine Subset.antisymm H.activeVertexSet_subset_vertexSet fun x hx ↦ ?_
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u₀, _, hu₀⟩ := H.exists_isLink_of_mem_edgeSet he₀
  by_cases hxu : x = u₀
  · exact hxu ▸ mem_activeVertexSet_iff.mpr ⟨e₀, hu₀.inc_left⟩
  · obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hH.reachable hx hu₀.left_mem)
    cases p with
    | nil => exact absurd rfl hxu
    | cons e₁ he₁ _ => exact mem_activeVertexSet_iff.mpr ⟨e₁, he₁.inc_left⟩

/-- A connected multigraph with infinite vertex set has infinite edge set. -/
theorem Connected.infinite_edgeSet_of_infinite_vertexSet {H : Graph α β}
    (hH : H.Connected) (hV : V(H).Infinite) : E(H).Infinite := by
  intro hEfin
  obtain ⟨r, hr⟩ := hH.nonempty
  have hsub : V(H) ⊆ insert r (⋃ e ∈ E(H), {x : α | H.Inc e x}) := fun x hx ↦ by
    by_cases hxr : x = r
    · exact mem_insert_iff.mpr (.inl hxr)
    · obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hH.reachable hx hr)
      cases p with
      | nil => exact absurd rfl hxr
      | cons e he _ => exact mem_insert_of_mem _ (mem_biUnion he.edge_mem he.inc_left)
  exact hV (((hEfin.biUnion fun _ he ↦ finite_inc_of_mem_edgeSet he).insert r).subset hsub)

/-- On a connected multigraph, `V(H).Infinite ∨ E(H).Infinite` is equivalent to `E(H).Infinite`. -/
theorem Connected.infinite_vertexSet_or_infinite_edgeSet_iff {H : Graph α β} (hH : H.Connected) :
    V(H).Infinite ∨ E(H).Infinite ↔ E(H).Infinite :=
  ⟨fun h ↦ h.elim hH.infinite_edgeSet_of_infinite_vertexSet id, Or.inr⟩

/-- On a locally finite multigraph, an infinite edge set forces an infinite vertex set. -/
theorem infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite {H : Graph α β}
    (hloc : ∀ x ∈ V(H), (H.incidenceSet x).Finite) (hE : E(H).Infinite) : V(H).Infinite :=
  fun hVfin ↦ hE ((hVfin.biUnion hloc).subset fun _ he ↦
    let ⟨_, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet he; mem_biUnion hxy.left_mem hxy.inc_left)

/-- On a locally finite connected multigraph, `E(H).Infinite` is equivalent to `V(H).Infinite`. -/
theorem Connected.infinite_edgeSet_iff_infinite_vertexSet_of_locallyFinite {H : Graph α β}
    (hH : H.Connected) (hloc : ∀ x ∈ V(H), (H.incidenceSet x).Finite) :
    E(H).Infinite ↔ V(H).Infinite :=
  ⟨infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite hloc,
    hH.infinite_edgeSet_of_infinite_vertexSet⟩

/-- On a simple multigraph, an infinite edge set forces an infinite vertex set. -/
theorem infinite_vertexSet_of_infinite_edgeSet_of_simple {H : Graph α β} [H.Simple]
    (hE : E(H).Infinite) : V(H).Infinite := by
  classical
  intro hVfin
  let _ : Finite V(H) := hVfin.to_subtype
  let xOf : E(H) → V(H) := fun e ↦
    ⟨(H.exists_isLink_of_mem_edgeSet e.property).choose,
      (H.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose_spec.left_mem⟩
  let yOf : E(H) → V(H) := fun e ↦
    ⟨(H.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose,
      (H.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose_spec.right_mem⟩
  have hlinkOf : ∀ e : E(H), H.IsLink e.val (xOf e).val (yOf e).val := fun e ↦
    (H.exists_isLink_of_mem_edgeSet e.property).choose_spec.choose_spec
  have hinj : Function.Injective (fun e : E(H) ↦ s(xOf e, yOf e)) := fun e₁ e₂ heq ↦ by
    have hl₁ := hlinkOf e₁; have hl₂ := hlinkOf e₂
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at hl₁; exact Subtype.ext (hl₁.eq hl₂)
    · rw [hx, hy] at hl₁; exact Subtype.ext (hl₁.eq hl₂.symm)
  exact hE (Set.finite_coe_iff.mp (Finite.of_injective _ hinj))

/-- On a simple connected multigraph, `E(H).Infinite` is equivalent to `V(H).Infinite`. -/
theorem Connected.infinite_edgeSet_iff_infinite_vertexSet {H : Graph α β} [H.Simple]
    (hH : H.Connected) : E(H).Infinite ↔ V(H).Infinite :=
  ⟨infinite_vertexSet_of_infinite_edgeSet_of_simple, hH.infinite_edgeSet_of_infinite_vertexSet⟩

private theorem isConnectedComponentOf_of_connected_isClosedSubgraph {H K : Graph α β}
    (hH : H.Connected) (hHK : H ≤c K) : H.IsConnectedComponentOf K :=
  isConnectedComponentOf_iff.mpr ⟨hHK, hH.nonempty, fun _ hLK hLne hLH ↦
    hH.ext_of_isClosedSubgraph (hLK.anti_right hLH hHK.le) hLne⟩

private theorem isConnectedComponentOf_edgeCompl_of_nonempty_edgeSet {G : Graph α β} {F : Set β}
    (C : (G.deleteEdges F).ConnectedComponent) (hne : E(C.val).Nonempty) :
    C.val.IsConnectedComponentOf (G.edgeCompl F) := by
  have hV : V(C.val) ⊆ V(G.edgeCompl F) := by
    rw [← C.property.connected.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hne,
      vertexSet_edgeCompl_eq_activeVertexSet]
    exact activeVertexSet_mono C.property.le
  have hle : C.val ≤ G.edgeCompl F :=
    (Compatible.of_le_le (C.property.le.trans deleteEdges_le) (G.edgeCompl_le F)).le_iff.mpr
      ⟨hV, (edgeSet_edgeCompl G F).symm ▸ (edgeSet_deleteEdges G F ▸ C.property.le.edgeSet_mono)⟩
  exact isConnectedComponentOf_of_connected_isClosedSubgraph C.property.connected
    (C.property.isClosedSubgraph.anti_right hle (G.edgeCompl_le_deleteEdges F))

private theorem isConnectedComponentOf_deleteEdges_of_edgeCompl {G : Graph α β} {F : Set β}
    (D : (G.edgeCompl F).ConnectedComponent) :
    D.val.IsConnectedComponentOf (G.deleteEdges F) :=
  isConnectedComponentOf_of_connected_isClosedSubgraph D.property.connected <|
    IsClosedSubgraph.mk' (D.property.le.trans (G.edgeCompl_le_deleteEdges F)) fun _ _ hinc hx ↦
      D.property.isClosedSubgraph.closed ((G.edgeCompl_inc F).mpr ((deleteEdges_inc ..).mp hinc)) hx

/-- Canonical equivalence between the infinite-edge connected components of `G.deleteEdges F` and
those of `G.edgeCompl F`, acting as the identity on underlying component subgraphs. -/
def infCompEquivEdgeCompl (G : Graph α β) (F : Set β) :
    {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} ≃
      {D : (G.edgeCompl F).ConnectedComponent // E(D.val).Infinite} where
  toFun C := ⟨⟨C.val.val, isConnectedComponentOf_edgeCompl_of_nonempty_edgeSet C.val
      C.property.nonempty⟩, C.property⟩
  invFun D := ⟨⟨D.val.val, isConnectedComponentOf_deleteEdges_of_edgeCompl D.val⟩, D.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coe_infCompEquivEdgeCompl_apply (G : Graph α β) (F : Set β)
    (C : {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite}) :
    ((infCompEquivEdgeCompl G F C).val : Graph α β) = C.val.val := (rfl)

@[simp, grind =] theorem coe_infCompEquivEdgeCompl_symm_apply (G : Graph α β) (F : Set β)
    (D : {D : (G.edgeCompl F).ConnectedComponent // E(D.val).Infinite}) :
    (((infCompEquivEdgeCompl G F).symm D).val : Graph α β) = D.val.val := (rfl)

/-- Extended cardinality (`ℕ∞`) of connected components of `G.deleteEdges F` with infinitely many
edges. -/
noncomputable def infCompCount (G : Graph α β) (F : Set β) : ℕ∞ :=
  ENat.card {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite}

/-- Unfolding characterization of `Graph.infCompCount`. -/
theorem infCompCount_def (G : Graph α β) (F : Set β) :
    G.infCompCount F = ENat.card {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} :=
  (rfl)

/-- Natural-number truncation `(G.infCompCount F).toNat` of infinite-edge component count. -/
noncomputable def compCountNat (G : Graph α β) (F : Set β) : ℕ := (G.infCompCount F).toNat

/-- Unfolding characterization of `Graph.compCountNat`. -/
theorem compCountNat_def (G : Graph α β) (F : Set β) :
    G.compCountNat F = (G.infCompCount F).toNat := (rfl)

@[simp] theorem infCompCount_inter_edgeSet (G : Graph α β) (F : Set β) :
    G.infCompCount (F ∩ E(G)) = G.infCompCount F := by
  have heq : G.deleteEdges (F ∩ E(G)) = G.deleteEdges F :=
    (Compatible.of_le_le deleteEdges_le deleteEdges_le).ext rfl
      (by ext e; simp only [edgeSet_deleteEdges, mem_sdiff, mem_inter_iff]; tauto)
  rw [infCompCount_def, infCompCount_def, heq]

@[simp] theorem infCompCount_empty (G : Graph α β) :
    G.infCompCount ∅ = ENat.card {C : G.ConnectedComponent // E(C.val).Infinite} := by
  rw [infCompCount_def, deleteEdges_empty]

@[simp] theorem infCompCount_edgeCompl (G : Graph α β) (F F' : Set β) :
    (G.edgeCompl F).infCompCount F' = G.infCompCount (F ∪ F') := by
  rw [infCompCount_def, infCompCount_def]
  exact ENat.card_congr <| (infCompEquivEdgeCompl (G.edgeCompl F) F').trans <|
    (Equiv.cast (by rw [edgeCompl_edgeCompl])).trans (infCompEquivEdgeCompl G (F ∪ F')).symm

private theorem finite_and_natCard_deleteEdges_le_aux {G : Graph α β} (hG : G.Connected)
    {S : Set β} (hS : S.Finite) :
    Finite (G.deleteEdges S).ConnectedComponent ∧
      Nat.card (G.deleteEdges S).ConnectedComponent ≤ S.ncard + 1 := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    rw [deleteEdges_empty]
    have hc : Nat.card G.ConnectedComponent = 1 :=
      G.componentCount_def.symm.trans (componentCount_eq_one_iff.mpr hG)
    exact ⟨Nat.finite_of_card_ne_zero (by omega), by simp [hc]⟩
  | @insert e S heS hSfin ih =>
    obtain ⟨hFinS, hleS⟩ := ih
    have heq : G.deleteEdges (insert e S) = (G.deleteEdges S).deleteEdges {e} := by
      rw [deleteEdges_deleteEdges, union_comm, ← insert_eq]
    rw [heq, Set.ncard_insert_of_notMem heS hSfin]
    have hpos : 0 < (G.deleteEdges S).componentCount := Nat.pos_of_ne_zero fun h0 ↦
      ((vertexSet_deleteEdges G S).symm ▸ hG.nonempty).ne_empty
        ((G.deleteEdges S).componentCount_eq_zero_iff.mp h0)
    rw [componentCount_def] at hpos
    by_cases hb : (G.deleteEdges S).IsBridge e
    · have hc := hb.componentCount_deleteEdges
      rw [componentCount_def, componentCount_def] at hc
      exact ⟨Nat.finite_of_card_ne_zero (by omega), by omega⟩
    · have hc := componentCount_deleteEdges_of_not_isBridge hb
      rw [componentCount_def, componentCount_def] at hc
      exact ⟨Nat.finite_of_card_ne_zero (by omega), by omega⟩

/-- Deleting a finite edge set `F` from a connected multigraph `G` yields finitely many connected
components. -/
theorem Connected.finite_connectedComponent_deleteEdges {G : Graph α β} (hG : G.Connected)
    {F : Set β} (hF : F.Finite) : Finite (G.deleteEdges F).ConnectedComponent := by
  have heq : G.deleteEdges (F ∩ E(G)) = G.deleteEdges F :=
    (Compatible.of_le_le deleteEdges_le deleteEdges_le).ext rfl
      (by ext e; simp only [edgeSet_deleteEdges, mem_sdiff, mem_inter_iff]; tauto)
  exact heq ▸ (finite_and_natCard_deleteEdges_le_aux hG (hF.subset inter_subset_left)).1

/-- Deleting a finite edge set `F` from a connected multigraph `G` splits `G` into at most
`(F ∩ E(G)).ncard + 1` connected components. -/
theorem Connected.natCard_connectedComponent_deleteEdges_le {G : Graph α β} (hG : G.Connected)
    {F : Set β} (hF : F.Finite) :
    Nat.card (G.deleteEdges F).ConnectedComponent ≤ (F ∩ E(G)).ncard + 1 := by
  have heq : G.deleteEdges (F ∩ E(G)) = G.deleteEdges F :=
    (Compatible.of_le_le deleteEdges_le deleteEdges_le).ext rfl
      (by ext e; simp only [edgeSet_deleteEdges, mem_sdiff, mem_inter_iff]; tauto)
  exact heq ▸ (finite_and_natCard_deleteEdges_le_aux hG (hF.subset inter_subset_left)).2

/-- On a connected multigraph `G`, deleting a finite edge set `F` yields `G.infCompCount F < ⊤`. -/
theorem Connected.infCompCount_lt_top {G : Graph α β} (hG : G.Connected) {F : Set β}
    (hF : F.Finite) : G.infCompCount F < ⊤ := by
  have _ := hG.finite_connectedComponent_deleteEdges hF
  exact (ENat.card_lt_top (α :=
      {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite})).mpr
    Subtype.finite

/-- Coercing `G.compCountNat F` to `ℕ∞` recovers `G.infCompCount F` for finite `F` on connected
`G`. -/
theorem Connected.cast_compCountNat_eq {G : Graph α β} (hG : G.Connected) {F : Set β}
    (hF : F.Finite) : (G.compCountNat F : ℕ∞) = G.infCompCount F :=
  ENat.natCast_toNat (hG.infCompCount_lt_top hF).ne_top

/-- **Pigeonhole Lower Bound**: deleting a finite edge set `F` from a connected multigraph `G` with
`E(G).Infinite` leaves at least one connected component with infinitely many edges. -/
theorem Connected.one_le_infCompCount {G : Graph α β} (hG : G.Connected) (hE : E(G).Infinite)
    {F : Set β} (hF : F.Finite) : 1 ≤ G.infCompCount F := by
  have _ : Finite (G.deleteEdges F).ConnectedComponent :=
    hG.finite_connectedComponent_deleteEdges hF
  have hcov : E(G) \ F ⊆ ⋃ C : (G.deleteEdges F).ConnectedComponent, E(C.val) := fun e he ↦ by
    have he' : e ∈ E(G.deleteEdges F) := by rwa [edgeSet_deleteEdges]
    obtain ⟨x, _, hxy⟩ := (G.deleteEdges F).exists_isLink_of_mem_edgeSet he'
    let C := (G.deleteEdges F).connectedComponentOf x hxy.left_mem
    exact mem_iUnion.mpr ⟨C, C.property.isClosedSubgraph.closed hxy.inc_left
      ((G.deleteEdges F).mem_vertexSet_connectedComponentOf_self hxy.left_mem)⟩
  by_contra hlt
  have hall : ∀ C : (G.deleteEdges F).ConnectedComponent, E(C.val).Finite := fun C ↦ by
    by_contra hinf
    exact hlt ((ENat.one_le_card_iff_nonempty _).mpr ⟨⟨C, hinf⟩⟩)
  exact (hE.sdiff hF) ((Set.finite_iUnion hall).subset hcov)

/-- Natural-number form of the pigeonhole lower bound: `1 ≤ G.compCountNat F`. -/
theorem Connected.one_le_compCountNat {G : Graph α β} (hG : G.Connected) (hE : E(G).Infinite)
    {F : Set β} (hF : F.Finite) : 1 ≤ G.compCountNat F := by
  have h1 := hG.one_le_infCompCount hE hF
  rw [← hG.cast_compCountNat_eq hF] at h1; exact_mod_cast h1

/-- **Monotonicity of Infinite-Edge Component Count**: if `F₁ ⊆ F₂` and `F₂` is finite, then
`G.infCompCount F₁ ≤ G.infCompCount F₂`. -/
theorem infCompCount_mono (G : Graph α β) {F₁ F₂ : Set β} (hsub : F₁ ⊆ F₂) (hfin : F₂.Finite) :
    G.infCompCount F₁ ≤ G.infCompCount F₂ := by
  classical
  have hpick : ∀ C : {C : (G.deleteEdges F₁).ConnectedComponent // E(C.val).Infinite},
      ∃ D : {D : (G.deleteEdges F₂).ConnectedComponent // E(D.val).Infinite},
        V(D.val.val) ⊆ V(C.val.val) := fun ⟨C, hCinf⟩ ↦ by
    obtain ⟨⟨B, hBinf⟩⟩ := (ENat.one_le_card_iff_nonempty _).mp
      (C.property.connected.one_le_infCompCount hCinf hfin)
    have hCG : C.val ≤ G := C.property.le.trans deleteEdges_le
    have hclosedC : C.val.deleteEdges F₂ ≤c G.deleteEdges F₂ :=
      IsClosedSubgraph.mk' ((Compatible.of_le_le (deleteEdges_le.trans hCG)
        deleteEdges_le).le_iff.mpr ⟨hCG.vertexSet_mono, by
          rw [edgeSet_deleteEdges, edgeSet_deleteEdges]
          exact sdiff_subset_sdiff_left hCG.edgeSet_mono⟩) fun e x hinc hx ↦ by
        obtain ⟨hincG, heF₂⟩ := (deleteEdges_inc ..).mp hinc
        rw [edgeSet_deleteEdges]
        exact ⟨C.property.isClosedSubgraph.closed
          ((deleteEdges_inc ..).mpr ⟨hincG, fun h ↦ heF₂ (hsub h)⟩) hx, heF₂⟩
    exact ⟨⟨⟨B.val, isConnectedComponentOf_of_connected_isClosedSubgraph B.property.connected
      (B.property.isClosedSubgraph.trans hclosedC)⟩, hBinf⟩, B.property.le.vertexSet_mono⟩
  let f := fun C ↦ (hpick C).choose
  refine ENat.card_le_card_of_injective (f := f) fun C₁ C₂ heq ↦ ?_
  obtain ⟨x, hx⟩ := (f C₁).val.property.nonempty
  exact Subtype.ext (ConnectedComponent.eq_of_mem_of_mem ((hpick C₁).choose_spec hx)
    ((hpick C₂).choose_spec (by simpa only [f, ← heq] using hx)))

/-- The combinatorial edge-end count of a multigraph `G`, defined as the supremum of
`G.infCompCount F` over all finite subsets `F ⊆ E(G)`. -/
noncomputable def edgeEndCount (G : Graph α β) : ℕ∞ :=
  ⨆ F : {F : Set β // F ⊆ E(G) ∧ F.Finite}, G.infCompCount F.val

/-- Unfolding characterization of `Graph.edgeEndCount`. -/
theorem edgeEndCount_def (G : Graph α β) :
    G.edgeEndCount = ⨆ F : {F : Set β // F ⊆ E(G) ∧ F.Finite}, G.infCompCount F.val := (rfl)

theorem edgeEndCount_le_iff {G : Graph α β} {b : ℕ∞} :
    G.edgeEndCount ≤ b ↔ ∀ ⦃F : Set β⦄, F ⊆ E(G) → F.Finite → G.infCompCount F ≤ b := by
  rw [edgeEndCount_def, iSup_le_iff]
  exact ⟨fun h F hFE hF ↦ h ⟨F, hFE, hF⟩, fun h ⟨F, hFE, hF⟩ ↦ h hFE hF⟩

theorem infCompCount_le_edgeEndCount (G : Graph α β) {F : Set β} (hF : F.Finite) :
    G.infCompCount F ≤ G.edgeEndCount := by
  rw [← G.infCompCount_inter_edgeSet F]
  exact le_iSup (fun S : {S : Set β // S ⊆ E(G) ∧ S.Finite} ↦ G.infCompCount S.val)
    ⟨F ∩ E(G), inter_subset_right, hF.subset inter_subset_left⟩

/-- A multigraph with finitely many edges has `edgeEndCount = 0`. -/
theorem edgeEndCount_eq_zero_of_finite_edgeSet {G : Graph α β} (hE : E(G).Finite) :
    G.edgeEndCount = 0 := by
  refine le_antisymm (edgeEndCount_le_iff.mpr fun F _ _ ↦ ?_) bot_le
  have hemp : IsEmpty {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} :=
    ⟨fun ⟨C, hinf⟩ ↦ hinf (hE.subset (C.property.le.edgeSet_mono.trans sdiff_subset))⟩
  rw [infCompCount_def, (ENat.card_eq_zero_iff_empty _).mpr hemp]

/-- A connected multigraph with infinitely many edges has `1 ≤ G.edgeEndCount`. -/
theorem Connected.one_le_edgeEndCount {G : Graph α β} (hG : G.Connected) (hE : E(G).Infinite) :
    1 ≤ G.edgeEndCount :=
  (hG.one_le_infCompCount hE finite_empty).trans (G.infCompCount_le_edgeEndCount finite_empty)

/-- Deleting a finite edge set via `edgeCompl` preserves `edgeEndCount`. -/
@[simp] theorem edgeEndCount_edgeCompl (G : Graph α β) {F : Set β} (hF : F.Finite) :
    (G.edgeCompl F).edgeEndCount = G.edgeEndCount := by
  refine le_antisymm (edgeEndCount_le_iff.mpr fun F' _ hF' ↦ ?_)
    (edgeEndCount_le_iff.mpr fun F₁ _ hF₁ ↦ ?_)
  · rw [infCompCount_edgeCompl]; exact G.infCompCount_le_edgeEndCount (hF.union hF')
  · have hsub : F₁ ⊆ F ∪ (F₁ \ F) := fun e he ↦ by
      by_cases h : e ∈ F <;> [exact .inl h; exact .inr ⟨he, h⟩]
    exact (G.infCompCount_mono hsub (hF.union hF₁.sdiff)).trans
      ((G.infCompCount_edgeCompl F (F₁ \ F)).symm ▸
        (G.edgeCompl F).infCompCount_le_edgeEndCount hF₁.sdiff)

/-- The family of finite edge sets `F ⊆ E(G)` splitting `G` into at least two infinite-edge
components. -/
def sepSet (G : Graph α β) : Set (Set β) := {F | F ⊆ E(G) ∧ F.Finite ∧ 2 ≤ G.infCompCount F}

/-- Unfolding characterization of `Graph.sepSet`. -/
theorem sepSet_def (G : Graph α β) :
    G.sepSet = {F | F ⊆ E(G) ∧ F.Finite ∧ 2 ≤ G.infCompCount F} := (rfl)

@[simp, grind =] theorem mem_sepSet_iff {G : Graph α β} {F : Set β} :
    F ∈ G.sepSet ↔ F ⊆ E(G) ∧ F.Finite ∧ 2 ≤ G.infCompCount F := Iff.rfl

/-- The family of finite edge sets `F ⊆ E(G)` realizing `G.infCompCount F = G.edgeEndCount`. -/
def sepmaxSet (G : Graph α β) : Set (Set β) :=
  {F | F ⊆ E(G) ∧ F.Finite ∧ G.infCompCount F = G.edgeEndCount}

/-- Unfolding characterization of `Graph.sepmaxSet`. -/
theorem sepmaxSet_def (G : Graph α β) :
    G.sepmaxSet = {F | F ⊆ E(G) ∧ F.Finite ∧ G.infCompCount F = G.edgeEndCount} := (rfl)

@[simp, grind =] theorem mem_sepmaxSet_iff {G : Graph α β} {F : Set β} :
    F ∈ G.sepmaxSet ↔ F ⊆ E(G) ∧ F.Finite ∧ G.infCompCount F = G.edgeEndCount := Iff.rfl

/-- When `1 < G.edgeEndCount`, every maximally separating finite edge set lies in `G.sepSet`. -/
theorem sepmaxSet_subset_sepSet {G : Graph α β} (h : 1 < G.edgeEndCount) :
    G.sepmaxSet ⊆ G.sepSet := fun _ ⟨hFE, hFfin, heq⟩ ↦
  ⟨hFE, hFfin, heq ▸ Order.succ_le_of_lt h⟩

/-- When `G` is connected and `G.edgeEndCount = ⊤`, no finite edge set achieves `⊤`. -/
theorem Connected.sepmaxSet_eq_empty_of_edgeEndCount_eq_top {G : Graph α β} (hG : G.Connected)
    (htop : G.edgeEndCount = ⊤) : G.sepmaxSet = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hFfin, heq⟩ ↦
    (hG.infCompCount_lt_top hFfin).ne_top (heq.trans htop)

/-- When `G.edgeEndCount = 1`, no finite edge set splits `G` into `≥ 2` infinite-edge components. -/
theorem sepSet_eq_empty_of_edgeEndCount_eq_one {G : Graph α β} (h1 : G.edgeEndCount = 1) :
    G.sepSet = ∅ :=
  eq_empty_of_forall_notMem fun F ⟨_, hFfin, hge⟩ ↦ by
    have hle := G.infCompCount_le_edgeEndCount (F := F) hFfin
    rw [h1] at hle; exact absurd (hge.trans hle) (by decide)

/-- When `G` is connected and `G.edgeEndCount = 1`, `G.sepmaxSet` consists of all finite subsets of
`E(G)` (including `∅`). -/
theorem Connected.sepmaxSet_eq_of_edgeEndCount_eq_one {G : Graph α β} (hG : G.Connected)
    (h1 : G.edgeEndCount = 1) :
    G.sepmaxSet = {F | F ⊆ E(G) ∧ F.Finite} ∧ ∅ ∈ G.sepmaxSet := by
  have hE : E(G).Infinite := fun hfin ↦
    one_ne_zero (h1.symm.trans (G.edgeEndCount_eq_zero_of_finite_edgeSet hfin))
  have hset : G.sepmaxSet = {F | F ⊆ E(G) ∧ F.Finite} := by
    ext F; rw [mem_sepmaxSet_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hFE, hFfin, _⟩ ↦ ⟨hFE, hFfin⟩, fun ⟨hFE, hFfin⟩ ↦ ⟨hFE, hFfin, ?_⟩⟩
    have hle := G.infCompCount_le_edgeEndCount (F := F) hFfin
    rw [h1] at hle ⊢; exact le_antisymm hle (hG.one_le_infCompCount hE hFfin)
  exact ⟨hset, hset ▸ ⟨empty_subset _, finite_empty⟩⟩

end Graph

end EdgeEnds

/-! ### 3. Equivalence with Vertex-Ends on Locally Finite Multigraphs -/

section VertexEndEquivalence

namespace Graph

variable {α : Type u} {β : Type v}

private theorem reachable_deleteEdges_of_simpleGraph_walk {G : Graph α β} (K : Finset V(G))
    {u v : V(G)} (p : G.toSimpleGraph.Walk u v) (hp : ∀ z ∈ p.support, z ∉ (K : Set V(G))) :
    (G.deleteEdges (⋃ x ∈ (K : Set V(G)), G.incidenceSet x.val)).Reachable u.val v.val := by
  induction p with
  | @nil u =>
    exact Reachable.refl (by rw [vertexSet_deleteEdges]; exact u.property)
  | @cons u w v hadj q ih =>
    obtain ⟨e, he⟩ := hadj.2
    have heF : e ∉ ⋃ x ∈ (K : Set V(G)), G.incidenceSet x.val := fun hmem ↦ by
      obtain ⟨x, hxK, hinc⟩ := mem_iUnion₂.mp hmem
      rcases ((G.mem_incidenceSet x.val e).mp hinc).eq_or_eq_of_isLink he with h1 | h2
      · exact hp u (by simp) (Subtype.ext h1 ▸ hxK)
      · exact hp w (by simp) (Subtype.ext h2 ▸ hxK)
    exact (IsLink.reachable ((deleteEdges_isLink ..).mpr ⟨he, heF⟩)).trans
      (ih fun z hz ↦ hp z (by simp [hz]))

private theorem mem_componentCompl_of_graph_walk_deleteEdges {G : Graph α β} (K : Set V(G))
    {F : Set β} (hKF : ∀ x ∈ K, G.incidenceSet x.val ⊆ F) {u v : α} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∉ F) {huG : u ∈ V(G)} {C : G.toSimpleGraph.ComponentCompl K}
    (huC : (⟨u, huG⟩ : V(G)) ∈ C) : (⟨v, p.end_mem_vertexSet huG⟩ : V(G)) ∈ C := by
  induction p with
  | nil => exact huC
  | @cons u w v e he q ih =>
    have hwK : (⟨w, he.right_mem⟩ : V(G)) ∉ K :=
      fun hw ↦ hp e (by simp) (hKF _ hw ((G.mem_incidenceSet w e).mpr he.inc_right))
    have hwC : (⟨w, he.right_mem⟩ : V(G)) ∈ C := by
      by_cases huw : u = w
      · subst huw; exact huC
      · exact SimpleGraph.ComponentCompl.mem_of_adj _ _ huC hwK ⟨Subtype.coe_ne_coe.mp huw, he.adj⟩
    exact ih (fun f hf ↦ hp f (by simp [hf])) hwC

/-- **Edge-Ends vs. Vertex-Ends**: on any locally finite multigraph `G`, the combinatorial edge-end
count `G.edgeEndCount` equals the combinatorial vertex-end count `G.endCount`. -/
theorem edgeEndCount_eq_endCount_of_locallyFinite {G : Graph α β}
    (hloc : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    G.edgeEndCount = G.endCount := by
  classical
  rw [endCount_def]
  apply le_antisymm
  · refine edgeEndCount_le_iff.mpr fun F hFE hF ↦ ?_
    have hSF_fin : {x : V(G) | ∃ e ∈ F, G.Inc e x.val}.Finite :=
      (hF.biUnion fun _ heF ↦ (finite_inc_of_mem_edgeSet (hFE heF)).preimage
        Subtype.coe_injective.injOn).subset fun _ ⟨e, heF, hinc⟩ ↦ mem_biUnion heF hinc
    let K : Finset V(G) := hSF_fin.toFinset
    have hK_iff : ∀ x : V(G), x ∈ (K : Set V(G)) ↔ ∃ e ∈ F, G.Inc e x.val := fun x ↦ by simp [K]
    let FK : Set β := F ∪ ⋃ x ∈ (K : Set V(G)), G.incidenceSet x.val
    have hFK_fin : FK.Finite := hF.union (K.finite_toSet.biUnion fun x _ ↦ hloc x.val x.property)
    have hpick : ∀ D : {D : (G.deleteEdges F).ConnectedComponent // E(D.val).Infinite},
        ∃ C : {C : G.toSimpleGraph.ComponentCompl (K : Set V(G)) // (C : Set V(G)).Infinite},
          ∃ z : V(G), z ∈ (C.val : Set V(G)) ∧ z.val ∈ V(D.val.val) := fun ⟨D, hDinf⟩ ↦ by
      obtain ⟨⟨B, hBinf⟩⟩ := (ENat.one_le_card_iff_nonempty _).mp
        (D.property.connected.one_le_infCompCount hDinf hFK_fin)
      have hBG : B.val ≤ G :=
          B.property.le.trans (deleteEdges_le.trans (D.property.le.trans deleteEdges_le))
      have hVB_inf : V(B.val).Infinite := infinite_vertexSet_of_infinite_edgeSet_of_locallyFinite
        (fun x hx ↦ (hloc x (hBG.vertexSet_mono hx)).subset fun _ he ↦ Inc.mono hBG he) hBinf
      have hB_notK : ∀ {x : α} (hxB : x ∈ V(B.val)),
          (⟨x, hBG.vertexSet_mono hxB⟩ : V(G)) ∉ (K : Set V(G)) := by
        intro x hxB hxK
        obtain ⟨e, heInc⟩ := mem_activeVertexSet_iff.mp
          ((B.property.connected.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hBinf.nonempty)
              ▸ hxB)
        exact ((edgeSet_deleteEdges D.val FK) ▸ B.property.le.edgeSet_mono heInc.edge_mem).2
          (mem_union_right F (mem_biUnion hxK ((G.mem_incidenceSet x e).mpr (Inc.mono hBG heInc))))
      obtain ⟨x₀, hx₀B⟩ := B.property.nonempty
      let C₀ := G.toSimpleGraph.componentComplMk (hB_notK hx₀B)
      have hC₀_inf : (C₀ : Set V(G)).Infinite := by
        let emb : V(B.val) → V(G) := fun x ↦ ⟨x.val, hBG.vertexSet_mono x.property⟩
        have hsubC : emb '' Set.univ ⊆ (C₀ : Set V(G)) := by
          rintro _ ⟨⟨x, hxB⟩, -, rfl⟩
          obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (B.property.connected.reachable hx₀B hxB)
          exact mem_componentCompl_of_graph_walk_deleteEdges (K : Set V(G))
            (fun y hy _ he ↦ mem_union_right F (mem_biUnion hy he)) (p.mapLe hBG)
            (fun e he ↦ ((edgeSet_deleteEdges D.val FK) ▸ B.property.le.edgeSet_mono
              (p.edges_subset_edgeSet ((Walk.edges_mapLe_eq_edges hBG p) ▸ he))).2)
            (G.toSimpleGraph.componentComplMk_mem (hB_notK hx₀B))
        have hinj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
        have : Infinite V(B.val) := hVB_inf.to_subtype
        exact (Set.infinite_univ.image hinj.injOn).mono hsubC
      exact ⟨⟨C₀, hC₀_inf⟩, ⟨x₀, hBG.vertexSet_mono hx₀B⟩,
        G.toSimpleGraph.componentComplMk_mem (hB_notK hx₀B), B.property.le.vertexSet_mono hx₀B⟩
    let f := fun D ↦ (hpick D).choose
    refine (ENat.card_le_card_of_injective (f := f) fun D₁ D₂ heq ↦ ?_).trans
      (G.toSimpleGraph.card_infinite_componentCompl_le_endCount K)
    obtain ⟨z₁, hz₁C, hz₁D⟩ := (hpick D₁).choose_spec
    obtain ⟨z₂, hz₂C, hz₂D⟩ := (hpick D₂).choose_spec
    have hz₂C₁ : z₂ ∈ ((f D₁).val : Set V(G)) := by simpa only [f, ← heq] using hz₂C
    obtain ⟨p, hp⟩ := SimpleGraph.ComponentCompl.exists_walk_mem hz₁C hz₂C₁
    have hleDel : G.deleteEdges (⋃ x ∈ (K : Set V(G)), G.incidenceSet x.val) ≤ G.deleteEdges F :=
      (Compatible.of_le_le deleteEdges_le deleteEdges_le).le_iff.mpr ⟨Subset.rfl, fun e he ↦ by
        obtain ⟨heG, heNot⟩ := (edgeSet_deleteEdges G _) ▸ he
        refine (edgeSet_deleteEdges G F).symm ▸ ⟨heG, fun heF ↦ heNot ?_⟩
        obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
        exact mem_biUnion ((hK_iff ⟨x, hxy.left_mem⟩).mpr ⟨e, heF, hxy.inc_left⟩)
          ((G.mem_incidenceSet x e).mpr hxy.inc_left)⟩
    have hz₂D₁ : z₂.val ∈ V(D₁.val.val) := by
      rw [D₁.val.eq_connectedComponentOf hz₁D, mem_vertexSet_connectedComponentOf_iff]
      exact (reachable_deleteEdges_of_simpleGraph_walk K p
        fun w hw ↦ (f D₁).val.notMem_of_mem (hp w hw)).mono hleDel
    exact Subtype.ext (ConnectedComponent.eq_of_mem_of_mem hz₂D₁ hz₂D)
  · rw [SimpleGraph.endCount_le_iff]
    intro K
    let F : Set β := ⋃ x ∈ (K : Set V(G)), G.incidenceSet x.val
    have hF_fin : F.Finite := K.finite_toSet.biUnion fun x _ ↦ hloc x.val x.property
    have hmap : ∀ C : {C : G.toSimpleGraph.ComponentCompl (K : Set V(G)) //
          (C : Set V(G)).Infinite},
        ∃ D : {D : (G.deleteEdges F).ConnectedComponent // E(D.val).Infinite},
          ∀ z ∈ (C.val : Set V(G)), z.val ∈ V(D.val.val) := fun ⟨C, hCinf⟩ ↦ by
      obtain ⟨v₀, hv₀⟩ := C.nonempty
      have hv₀F : v₀.val ∈ V(G.deleteEdges F) := by rw [vertexSet_deleteEdges]; exact v₀.property
      let D₀ := (G.deleteEdges F).connectedComponentOf v₀.val hv₀F
      have hsubD : ∀ z ∈ (C : Set V(G)), z.val ∈ V(D₀.val) := fun z hz ↦ by
        obtain ⟨p, hp⟩ := SimpleGraph.ComponentCompl.exists_walk_mem hv₀ hz
        change z.val ∈ V(((G.deleteEdges F).connectedComponentOf v₀.val hv₀F).val)
        exact ((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hv₀F).mpr
          (reachable_deleteEdges_of_simpleGraph_walk K p fun w hw ↦ C.notMem_of_mem (hp w hw))
      have hVD_inf : V(D₀.val).Infinite :=
        (hCinf.image Subtype.coe_injective.injOn).mono (by rintro _ ⟨z, hz, rfl⟩; exact hsubD z hz)
      exact ⟨⟨D₀, D₀.property.connected.infinite_edgeSet_of_infinite_vertexSet hVD_inf⟩, hsubD⟩
    let g := fun C ↦ (hmap C).choose
    refine (ENat.card_le_card_of_injective (f := g) fun C₁ C₂ heq ↦ ?_).trans
      (G.infCompCount_le_edgeEndCount hF_fin)
    obtain ⟨v₁, hv₁⟩ := C₁.val.nonempty; obtain ⟨v₂, hv₂⟩ := C₂.val.nonempty
    have hv₁D : v₁.val ∈ V((g C₁).val.val) := (hmap C₁).choose_spec v₁ hv₁
    have hv₂D : v₂.val ∈ V((g C₁).val.val) := by
        simpa only [g, ← heq] using (hmap C₂).choose_spec v₂ hv₂
    obtain ⟨_, ⟨q⟩⟩ := reachable_def.mp ((g C₁).val.property.connected.reachable hv₁D hv₂D)
    have hleG : (g C₁).val.val ≤ G := (g C₁).val.property.le.trans deleteEdges_le
    have hv₂C₁ : v₂ ∈ (C₁.val : Set V(G)) :=
      mem_componentCompl_of_graph_walk_deleteEdges (K : Set V(G))
        (fun x hx _ he ↦ mem_biUnion hx he) (q.mapLe hleG)
        (fun e he ↦ ((edgeSet_deleteEdges G F) ▸ (g C₁).val.property.le.edgeSet_mono
          (q.edges_subset_edgeSet ((Walk.edges_mapLe_eq_edges hleG q) ▸ he))).2) hv₁
    by_contra hne
    exact Set.disjoint_left.mp
      (SimpleGraph.ComponentCompl.pairwise_disjoint (Subtype.coe_ne_coe.mpr hne)) hv₂C₁ hv₂

/-- **Sharpness of Local Finiteness**: the infinite bouquet `Graph.bouquet (0 : ℕ) Set.univ` is
connected and satisfies `endCount = 0` while `edgeEndCount = 1`. -/
theorem endCount_bouquet_nat_univ_ne_edgeEndCount :
    let G := Graph.bouquet (0 : ℕ) (Set.univ : Set ℕ)
    G.Connected ∧ G.endCount = 0 ∧ G.edgeEndCount = 1 := by
  let G := Graph.bouquet (0 : ℕ) (Set.univ : Set ℕ)
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hVG : V(G) = {0} := by simp [G]
  have hEG : E(G) = Set.univ := by simp [G]
  have hend : G.endCount = 0 := by
    let _ : Finite V(G) := (hVG ▸ finite_singleton (0 : ℕ)).to_subtype
    exact SimpleGraph.endCount_eq_zero_of_finite G.toSimpleGraph
  have hedge : G.edgeEndCount = 1 := by
    refine le_antisymm (edgeEndCount_le_iff.mpr fun F _ hF ↦ ?_)
      (hconn.one_le_edgeEndCount (hEG ▸ Set.infinite_univ))
    have _ : Finite (G.deleteEdges F).ConnectedComponent :=
      hconn.finite_connectedComponent_deleteEdges hF
    have hconnF : (G.deleteEdges F).Connected :=
      connected_of_vertexSet_eq_singleton ((vertexSet_deleteEdges G F).trans hVG)
    have hc : Nat.card (G.deleteEdges F).ConnectedComponent = 1 :=
      (G.deleteEdges F).componentCount_def.symm.trans (componentCount_eq_one_iff.mpr hconnF)
    have _ : Subsingleton (G.deleteEdges F).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    rw [infCompCount_def]; exact ENat.card_le_one
  exact ⟨hconn, hend, hedge⟩

end Graph

end VertexEndEquivalence

/-! ### 4. Cartesian Box Products of Connected Infinite Graphs are One-Ended -/

section BoxProdOneEnded

namespace SimpleGraph

variable {V₁ : Type u} {V₂ : Type v}

private def liftWalkLeft {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (b : V₂) :
    {a₁ a₂ : V₁} → G₁.Walk a₁ a₂ → (G₁ □ G₂).Walk (a₁, b) (a₂, b)
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons (boxProd_adj_left.mpr h) (liftWalkLeft G₂ b q)

private lemma snd_mem_support_liftWalkLeft {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) {a₁ a₂ : V₁}
    (b : V₂) (p : G₁.Walk a₁ a₂) {z : V₁ × V₂} (hz : z ∈ (liftWalkLeft G₂ b p).support) :
    z.2 = b := by
  induction p with
  | nil => rw [liftWalkLeft, Walk.support_nil, List.mem_singleton] at hz; exact congrArg Prod.snd hz
  | cons _ _ ih =>
    rw [liftWalkLeft, Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (congrArg Prod.snd) ih

private def liftWalkRight (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂} (a : V₁) :
    {b₁ b₂ : V₂} → G₂.Walk b₁ b₂ → (G₁ □ G₂).Walk (a, b₁) (a, b₂)
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons (boxProd_adj_right.mpr h) (liftWalkRight G₁ a q)

private lemma fst_mem_support_liftWalkRight (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂} (a : V₁)
    {b₁ b₂ : V₂} (p : G₂.Walk b₁ b₂) {z : V₁ × V₂} (hz : z ∈ (liftWalkRight G₁ a p).support) :
    z.1 = a := by
  induction p with
  | nil =>
    rw [liftWalkRight, Walk.support_nil, List.mem_singleton] at hz
    exact congrArg Prod.fst hz
  | cons _ _ ih =>
    rw [liftWalkRight, Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (congrArg Prod.fst) ih

private lemma exists_walk_boxProd_avoiding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) {K : Finset (V₁ × V₂)} {a₀ a : V₁} {b₀ b : V₂}
    (ha₀ : ∀ z : V₁ × V₂, z.1 = a₀ → z ∉ (K : Set (V₁ × V₂)))
    (hb₀ : ∀ z : V₁ × V₂, z.2 = b₀ → z ∉ (K : Set (V₁ × V₂)))
    (hab : (∀ z : V₁ × V₂, z.1 = a → z ∉ (K : Set (V₁ × V₂))) ∨
      (∀ z : V₁ × V₂, z.2 = b → z ∉ (K : Set (V₁ × V₂)))) :
    ∃ w : (G₁ □ G₂).Walk (a₀, b₀) (a, b), ∀ z ∈ w.support, z ∉ (K : Set (V₁ × V₂)) := by
  obtain ⟨p₁⟩ := h₁ a₀ a; obtain ⟨p₂⟩ := h₂ b₀ b
  rcases hab with ha | hb
  · refine ⟨(liftWalkLeft G₂ b₀ p₁).append (liftWalkRight G₁ a p₂), fun z hz ↦ ?_⟩
    rcases List.mem_append.mp (Walk.support_append _ _ ▸ hz) with hz₁ | hz₂
    · exact hb₀ z (snd_mem_support_liftWalkLeft G₂ b₀ p₁ hz₁)
    · exact ha z (fst_mem_support_liftWalkRight G₁ a p₂ (List.mem_of_mem_tail hz₂))
  · refine ⟨(liftWalkRight G₁ a₀ p₂).append (liftWalkLeft G₂ b p₁), fun z hz ↦ ?_⟩
    rcases List.mem_append.mp (Walk.support_append _ _ ▸ hz) with hz₁ | hz₂
    · exact ha₀ z (fst_mem_support_liftWalkRight G₁ a₀ p₂ hz₁)
    · exact hb z (snd_mem_support_liftWalkLeft G₂ b p₁ (List.mem_of_mem_tail hz₂))

/-- **One-Endedness of Cartesian Box Products**: for any two connected infinite simple graphs
`G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂`, `(G₁ □ G₂).endCount = 1`. -/
theorem endCount_boxProd {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Infinite V₁] [Infinite V₂]
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (G₁ □ G₂).endCount = 1 := by
  classical
  have _ : Fact (G₁ □ G₂).Preconnected := ⟨(h₁.boxProd h₂).preconnected⟩
  refine le_antisymm (endCount_le_iff.mpr fun K ↦ ?_) (one_le_endCount_of_infinite (G₁ □ G₂))
  let K₁ : Finset V₁ := K.image Prod.fst; let K₂ : Finset V₂ := K.image Prod.snd
  obtain ⟨a₀, ha₀⟩ := (Set.infinite_univ.sdiff K₁.finite_toSet).nonempty
  obtain ⟨b₀, hb₀⟩ := (Set.infinite_univ.sdiff K₂.finite_toSet).nonempty
  have hfst : ∀ {a : V₁}, a ∉ (K₁ : Set V₁) → ∀ z : V₁ × V₂, z.1 = a → z ∉ (K : Set (V₁ × V₂)) :=
    fun ha _ heq hmem ↦ ha (heq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hmem))
  have hsnd : ∀ {b : V₂}, b ∉ (K₂ : Set V₂) → ∀ z : V₁ × V₂, z.2 = b → z ∉ (K : Set (V₁ × V₂)) :=
    fun hb _ heq hmem ↦ hb (heq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hmem))
  let C₀ := (G₁ □ G₂).componentComplMk (hfst ha₀.2 (a₀, b₀) rfl)
  have hcofin : ((K : Set (V₁ × V₂))ᶜ \ (C₀ : Set (V₁ × V₂))).Finite := by
    refine (K₁ ×ˢ K₂).finite_toSet.subset fun ⟨a, b⟩ hp ↦ ?_
    by_contra hnotProd
    rw [Finset.coe_product, mem_prod, not_and_or] at hnotProd
    obtain ⟨w, hw⟩ := exists_walk_boxProd_avoiding h₁ h₂ (hfst ha₀.2) (hsnd hb₀.2)
      (hnotProd.imp hfst hsnd)
    exact hp.2 (ComponentCompl.mem_of_walk_avoiding
      ((G₁ □ G₂).componentComplMk_mem (hfst ha₀.2 (a₀, b₀) rfl)) w hw)
  have _ : Subsingleton {C : (G₁ □ G₂).ComponentCompl (K : Set (V₁ × V₂)) //
      (C : Set (V₁ × V₂)).Infinite} :=
    ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext
      ((ComponentCompl.eq_of_cofinite_supp hcofin hC₁).trans
        (ComponentCompl.eq_of_cofinite_supp hcofin hC₂).symm)⟩
  exact ENat.card_le_one

/-- For locally finite connected infinite simple graphs `G₁` and `G₂`, `G₁ □ G₂` satisfies
`SimpleGraph.IsOneEnded`. -/
theorem isOneEnded_boxProd {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Infinite V₁] [Infinite V₂]
    [G₁.LocallyFinite] [G₂.LocallyFinite] (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (G₁ □ G₂).IsOneEnded := by
  let _ : (G₁ □ G₂).LocallyFinite := fun _ ↦ inferInstance
  have _ : Fact (G₁ □ G₂).Preconnected := ⟨(h₁.boxProd h₂).preconnected⟩
  exact (endCount_eq_one_iff_isOneEnded (G₁ □ G₂)).mp (endCount_boxProd h₁ h₂)

end SimpleGraph

end BoxProdOneEnded

namespace Graph

/-- **Edge-End Count of Cartesian Box Products**: for any two connected infinite simple graphs
`G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂`,
`(Graph.ofSimpleGraph (G₁ □ G₂)).edgeEndCount = 1`. -/
theorem edgeEndCount_ofSimpleGraph_boxProd {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Infinite V₁] [Infinite V₂]
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (Graph.ofSimpleGraph (G₁ □ G₂)).edgeEndCount = 1 := by
  classical
  let M := Graph.ofSimpleGraph (G₁ □ G₂)
  have hconnM : M.Connected :=
    connected_iff_toSimpleGraph_connected.mpr
      ((toSimpleGraphOfSimpleGraphIso (G₁ □ G₂)).symm.connected_iff.mp (h₁.boxProd h₂))
  have hSimpleM : M.Simple :=
    { not_isLoopAt := fun _ x h ↦ (G₁ □ G₂).loopless.irrefl x ((ofSimpleGraph_adj_iff x x).mp h.adj)
      eq_of_isLink := fun _ _ _ _ he hf ↦ he.1.trans hf.1.symm }
  have hVM_inf : V(M).Infinite := by rw [vertexSet_ofSimpleGraph]; exact Set.infinite_univ
  refine le_antisymm (edgeEndCount_le_iff.mpr fun F hFE hF ↦ ?_)
    (hconnM.one_le_edgeEndCount (hconnM.infinite_edgeSet_of_infinite_vertexSet hVM_inf))
  have hVF_fin : {p : V₁ × V₂ | ∃ e ∈ F, M.Inc e p}.Finite :=
    (hF.biUnion fun _ heF ↦ finite_inc_of_mem_edgeSet (hFE heF)).subset
      fun _ ⟨e, heF, hinc⟩ ↦ mem_biUnion heF hinc
  let K : Finset (V₁ × V₂) := hVF_fin.toFinset
  let K₁ : Finset V₁ := K.image Prod.fst; let K₂ : Finset V₂ := K.image Prod.snd
  obtain ⟨a₀, ha₀⟩ := (Set.infinite_univ.sdiff K₁.finite_toSet).nonempty
  obtain ⟨b₀, hb₀⟩ := (Set.infinite_univ.sdiff K₂.finite_toSet).nonempty
  have hfst : ∀ {a : V₁}, a ∉ (K₁ : Set V₁) → ∀ z : V₁ × V₂, z.1 = a → z ∉ (K : Set (V₁ × V₂)) :=
    fun ha _ heq hmem ↦ ha (heq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hmem))
  have hsnd : ∀ {b : V₂}, b ∉ (K₂ : Set V₂) → ∀ z : V₁ × V₂, z.2 = b → z ∉ (K : Set (V₁ × V₂)) :=
    fun hb _ heq hmem ↦ hb (heq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hmem))
  have hreach_walk : ∀ {p q : V₁ × V₂} (w : (G₁ □ G₂).Walk p q),
      (∀ z ∈ w.support, z ∉ (K : Set (V₁ × V₂))) → (M.deleteEdges F).Reachable p q := by
    intro p q w hw; induction w with
    | @nil p => exact Reachable.refl (by simp [M])
    | @cons p r q hadj w' ih =>
      have hlinkM : M.IsLink s(p, r) p r := ⟨rfl, (G₁ □ G₂).mem_edgeSet.mpr hadj⟩
      have hnotF : s(p, r) ∉ F := fun heF ↦ hw p (by simp)
        (by simp only [K, Set.Finite.coe_toFinset, mem_ofPred_eq]; exact ⟨s(p, r), heF,
          hlinkM.inc_left⟩)
      exact (IsLink.reachable ((deleteEdges_isLink ..).mpr ⟨hlinkM, hnotF⟩)).trans
        (ih fun z hz ↦ hw z (by simp [hz]))
  have ha₀M : (a₀, b₀) ∈ V(M.deleteEdges F) := by simp [M]
  let C₀ := (M.deleteEdges F).connectedComponentOf (a₀, b₀) ha₀M
  have _ : Subsingleton {C : (M.deleteEdges F).ConnectedComponent // E(C.val).Infinite} := by
    have heqC₀ : ∀ C : (M.deleteEdges F).ConnectedComponent, E(C.val).Infinite → C = C₀ := by
      intro C hCinf; by_contra hne
      have hVC_sub : V(C.val) ⊆ ((K₁ ×ˢ K₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)) := by
        rintro ⟨a, b⟩ habC; by_contra hnotP
        rw [Finset.coe_product, mem_prod, not_and_or] at hnotP
        obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_boxProd_avoiding h₁ h₂
          (hfst ha₀.2) (hsnd hb₀.2) (hnotP.imp hfst hsnd)
        have habC₀ : (a, b) ∈ V(C₀.val) :=
          ((M.deleteEdges F).mem_vertexSet_connectedComponentOf_iff ha₀M).mpr (hreach_walk w hw)
        exact hne (ConnectedComponent.eq_of_mem_of_mem habC habC₀)
      have _ : C.val.Simple := hSimpleM.anti (C.property.le.trans deleteEdges_le)
      exact infinite_vertexSet_of_infinite_edgeSet_of_simple hCinf
        ((K₁ ×ˢ K₂).finite_toSet.subset hVC_sub)
    exact ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext ((heqC₀ C₁ hC₁).trans (heqC₀ C₂ hC₂).symm)⟩
  exact ENat.card_le_one

end Graph
