/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Combinatorics.Graph.Lattice
public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Multigraph $m$-Tree-Connectivity and Fundamental Spanning-Tree Edge Exchange

This module develops subgraph, restriction, incidence, and degree permanence identities on
multigraphs `G : Graph α β`, defines $m$-tree-connectivity (`Graph.IsTreeConnected`), proves its
structural properties, edge-connectivity and minimum-degree bounds, and Nash–Williams–Tutte
partition characterization, and establishes component non-cut leaf matchings and fundamental
spanning-tree edge exchange.

## References

* Morteza Hasanvand, *The existence of $m$-tree-connected $(g,f+f'-m)$-factors using
  $(g,f)$-factors and $m$-tree-connected $(m,f')$-factors*, arXiv:2205.06717 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Graph

/-! ### Subgraph Permanence, Incidence Sets, and Vertex Degrees -/

section LooplessAndFinite

variable {α : Type u} {β : Type v} {G H H₁ H₂ : Graph α β}

/-- Every subgraph of a finite-vertex multigraph has finitely many vertices. -/
theorem IsSubgraph.finite_vertexSet (hle : H ≤ G) [Finite V(G)] : Finite V(H) :=
  ((Set.toFinite V(G)).subset hle.vertexSet_mono).to_subtype

/-- Every subgraph of a finite-edge multigraph has finitely many edges. -/
theorem IsSubgraph.finite_edgeSet (hle : H ≤ G) [Finite E(G)] : Finite E(H) :=
  ((Set.toFinite E(G)).subset hle.edgeSet_mono).to_subtype

/-- Deleting edges from a loopless multigraph preserves looplessness. -/
scoped instance instLooplessDeleteEdges (G : Graph α β) [G.Loopless] (F : Set β) :
    (G.deleteEdges F).Loopless := Loopless.anti deleteEdges_le

/-- Restricting a loopless multigraph to an edge subset preserves looplessness. -/
scoped instance instLooplessRestrict (G : Graph α β) [G.Loopless] (F : Set β) :
    (G.restrict F).Loopless := Loopless.anti restrict_le

/-- Deleting vertices from a loopless multigraph preserves looplessness. -/
scoped instance instLooplessDeleteVerts (G : Graph α β) [G.Loopless] (X : Set α) :
    (G.deleteVerts X).Loopless := Loopless.anti deleteVerts_le

/-- Inducing a loopless multigraph on a vertex set produces a loopless multigraph. -/
scoped instance instLooplessInduce (G : Graph α β) [G.Loopless] (X : Set α) :
    (G.induce X).Loopless where
  not_isLoopAt e x hx := G.not_isLoopAt e x hx.1

/-- The infimum `G ⊓ H` is loopless whenever `G` is loopless. -/
scoped instance instLooplessInfLeft (G H : Graph α β) [G.Loopless] : (G ⊓ H).Loopless :=
  Loopless.anti inf_le_left

/-- The infimum `G ⊓ H` is loopless whenever `H` is loopless. -/
scoped instance instLooplessInfRight (G H : Graph α β) [H.Loopless] : (G ⊓ H).Loopless :=
  Loopless.anti inf_le_right

/-- The compatible union of two loopless multigraphs is loopless. -/
theorem Compatible.union_loopless (h : H₁.Compatible H₂) [H₁.Loopless] [H₂.Loopless] :
    h.union.Loopless where
  not_isLoopAt e x hx :=
    (h.union_isLoopAt_iff.mp hx).elim (H₁.not_isLoopAt e x) (H₂.not_isLoopAt e x)

/-- Instance form of `Graph.Compatible.union_loopless`. -/
scoped instance instLooplessUnion {H₁ H₂ : Graph α β} (h : H₁.Compatible H₂)
    [H₁.Loopless] [H₂.Loopless] : h.union.Loopless := h.union_loopless

/-- Deleting edges preserves finiteness of the vertex set. -/
scoped instance instFiniteVertexSetDeleteEdges (G : Graph α β) [Finite V(G)] (F : Set β) :
    Finite V(G.deleteEdges F) := deleteEdges_le.finite_vertexSet

/-- Deleting edges preserves finiteness of the edge set. -/
scoped instance instFiniteEdgeSetDeleteEdgesOfFinite (G : Graph α β) [Finite E(G)] (F : Set β) :
    Finite E(G.deleteEdges F) := deleteEdges_le.finite_edgeSet

/-- Restricting edges preserves finiteness of the vertex set. -/
scoped instance instFiniteVertexSetRestrict (G : Graph α β) [Finite V(G)] (F : Set β) :
    Finite V(G.restrict F) := restrict_le.finite_vertexSet

/-- Restricting edges preserves finiteness of the edge set. -/
scoped instance instFiniteEdgeSetRestrict (G : Graph α β) [Finite E(G)] (F : Set β) :
    Finite E(G.restrict F) := restrict_le.finite_edgeSet

/-- Deleting vertices preserves finiteness of the vertex set. -/
scoped instance instFiniteVertexSetDeleteVerts (G : Graph α β) [Finite V(G)] (X : Set α) :
    Finite V(G.deleteVerts X) := deleteVerts_le.finite_vertexSet

/-- Deleting vertices preserves finiteness of the edge set. -/
scoped instance instFiniteEdgeSetDeleteVerts (G : Graph α β) [Finite E(G)] (X : Set α) :
    Finite E(G.deleteVerts X) := deleteVerts_le.finite_edgeSet

/-- The compatible union of two finite-vertex multigraphs has finitely many vertices. -/
scoped instance instFiniteVertexSetUnion {H₁ H₂ : Graph α β} (h : H₁.Compatible H₂)
    [Finite V(H₁)] [Finite V(H₂)] : Finite V(h.union) := by
  rw [h.vertexSet_union]
  exact ((Set.toFinite V(H₁)).union (Set.toFinite V(H₂))).to_subtype

/-- The compatible union of two finite-edge multigraphs has finitely many edges. -/
scoped instance instFiniteEdgeSetUnion {H₁ H₂ : Graph α β} (h : H₁.Compatible H₂)
    [Finite E(H₁)] [Finite E(H₂)] : Finite E(h.union) := by
  rw [h.edgeSet_union]
  exact ((Set.toFinite E(H₁)).union (Set.toFinite E(H₂))).to_subtype

/-- The infimum `G ⊓ H` has finitely many vertices whenever `G` does. -/
scoped instance instFiniteVertexSetInfLeft (G H : Graph α β) [Finite V(G)] : Finite V(G ⊓ H) :=
  (inf_le_left : G ⊓ H ≤ G).finite_vertexSet

/-- The infimum `G ⊓ H` has finitely many edges whenever `G` does. -/
scoped instance instFiniteEdgeSetInfLeft (G H : Graph α β) [Finite E(G)] : Finite E(G ⊓ H) :=
  (inf_le_left : G ⊓ H ≤ G).finite_edgeSet

end LooplessAndFinite

section SpanningRestrictAndIncidence

variable {α : Type u} {β : Type v} {G H H₁ H₂ : Graph α β}

/-- Restricting `G` to the edge set of a spanning subgraph `H ≤s G` recovers `H`. -/
theorem IsSpanningSubgraph.restrict_edgeSet (hHG : H ≤s G) : G.restrict E(H) = H :=
  (Compatible.of_le_le restrict_le hHG.le).ext
    (by rw [vertexSet_restrict, hHG.vertexSet_eq])
    (by rw [edgeSet_restrict, inter_eq_right.mpr hHG.le.edgeSet_mono])

/-- For a spanning subgraph `H ≤s G` and `B ⊆ E(H)`, `G.restrict B = H.restrict B`. -/
theorem IsSpanningSubgraph.restrict_eq_of_subset (hHG : H ≤s G) {B : Set β} (hB : B ⊆ E(H)) :
    G.restrict B = H.restrict B :=
  (Compatible.of_le_le restrict_le (restrict_le.trans hHG.le)).ext
    (by rw [vertexSet_restrict, vertexSet_restrict, hHG.vertexSet_eq])
    (by
      rw [edgeSet_restrict, edgeSet_restrict, inter_eq_right.mpr (hB.trans hHG.le.edgeSet_mono),
        inter_eq_right.mpr hB])

/-- For `H ≤s G` and any edge set `F`, `G.restrict (E(H) \ F) = H.deleteEdges F`. -/
theorem IsSpanningSubgraph.restrict_sdiff_eq_deleteEdges (hHG : H ≤s G) (F : Set β) :
    G.restrict (E(H) \ F) = H.deleteEdges F := by
  rw [hHG.restrict_eq_of_subset sdiff_subset, restrict_edgeSet_sdiff_eq_deleteEdges]

/-- Restricting `G` to `F₁ ∪ F₂` equals the compatible union of `G.restrict F₁` and
`G.restrict F₂`. -/
theorem restrict_union (G : Graph α β) (F₁ F₂ : Set β) :
    G.restrict (F₁ ∪ F₂) =
      (Compatible.of_le_le (restrict_le (G := G) (E₀ := F₁))
        (restrict_le (G := G) (E₀ := F₂))).union := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [restrict_isLink, mem_union, Compatible.union_isLink]
  tauto

/-- Incidence set of an edge-restricted multigraph `G.restrict F`. -/
@[simp]
theorem incidenceSet_restrict (G : Graph α β) (F : Set β) (v : α) :
    (G.restrict F).incidenceSet v = G.incidenceSet v ∩ F := by ext e; simp [mem_incidenceSet]

/-- Incidence sets are monotone along subgraphs `H ≤ G`. -/
theorem IsSubgraph.incidenceSet_mono (hle : H ≤ G) (v : α) :
    H.incidenceSet v ⊆ G.incidenceSet v := fun _ he ↦ he.mono hle

/-- For a subgraph `H ≤ G`, `H.incidenceSet v = G.incidenceSet v ∩ E(H)`. -/
theorem IsSubgraph.incidenceSet_eq_inter_edgeSet (hle : H ≤ G) (v : α) :
    H.incidenceSet v = G.incidenceSet v ∩ E(H) := by
  ext e; simp only [mem_incidenceSet, mem_inter_iff]
  exact ⟨fun he ↦ ⟨he.mono hle, he.edge_mem⟩, fun ⟨heG, heH⟩ ↦ (hle.inc_congr heH).mpr heG⟩

/-- A closed subgraph `H ≤c G` has the same incidence set as `G` at every vertex `v ∈ V(H)`. -/
theorem IsClosedSubgraph.incidenceSet_eq (hcl : H ≤c G) {v : α} (hv : v ∈ V(H)) :
    H.incidenceSet v = G.incidenceSet v := by ext e; exact hcl.inc_congr hv

/-- Loop sets commute with graph infima `G ⊓ H`. -/
@[simp]
theorem loopSet_inf (G H : Graph α β) (v : α) :
    (G ⊓ H).loopSet v = G.loopSet v ∩ H.loopSet v := by ext e; simp [mem_loopSet]

/-- Incidence set of the infimum `H₁ ⊓ H₂` of two compatible multigraphs. -/
theorem Compatible.incidenceSet_inf (h : H₁.Compatible H₂) (v : α) :
    (H₁ ⊓ H₂).incidenceSet v = H₁.incidenceSet v ∩ H₂.incidenceSet v := by
  ext e; simp only [mem_incidenceSet, mem_inter_iff, inf_inc_iff]
  refine ⟨fun ⟨w, h₁, h₂⟩ ↦ ⟨⟨w, h₁⟩, ⟨w, h₂⟩⟩, fun ⟨⟨w, hw₁⟩, he₂⟩ ↦ ?_⟩
  exact ⟨w, hw₁, (h.isLink_congr hw₁.edge_mem he₂.edge_mem).mp hw₁⟩

end SpanningRestrictAndIncidence

section DegreeHelpers

variable {α : Type u} {β : Type v} {G H H₁ H₂ : Graph α β}

/-- On a loopless multigraph, `G.degree v` equals `(G.incidenceSet v).ncard`. -/
theorem degree_eq_ncard_incidenceSet [G.Loopless] (v : α) :
    G.degree v = (G.incidenceSet v).ncard := by
  rw [G.degree_eq_incidenceCount, G.incidenceCount_def]

/-- Extended vertex degree is monotone along subgraphs `H ≤ G`. -/
theorem IsSubgraph.eDegree_mono (hle : H ≤ G) (v : α) : H.eDegree v ≤ G.eDegree v := by
  rw [eDegree_def, eDegree_def]
  exact add_le_add (encard_le_encard (hle.incidenceSet_mono v))
    (encard_le_encard fun _ he ↦ he.mono hle)

/-- Natural-number vertex degree is monotone along subgraphs `H ≤ G` when `E(G)` is finite. -/
theorem IsSubgraph.degree_mono (hle : H ≤ G) [Finite E(G)] (v : α) :
    H.degree v ≤ G.degree v := by
  have hfinG : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hfinH : (H.incidenceSet v).Finite := hfinG.subset (hle.incidenceSet_mono v)
  rw [← Nat.cast_le (α := ℕ∞), H.cast_degree_eq hfinH, G.cast_degree_eq hfinG]
  exact hle.eDegree_mono v

/-- A closed subgraph `H ≤c G` preserves vertex degrees at every vertex `v ∈ V(H)`. -/
theorem IsClosedSubgraph.degree_eq (hcl : H ≤c G) {v : α} (hv : v ∈ V(H)) :
    H.degree v = G.degree v := by
  have hloop : H.loopSet v = G.loopSet v := by
    ext e
    simp only [mem_loopSet, ← isLink_self_iff]
    exact hcl.isLink_congr hv
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hcl.incidenceSet_eq hv, hloop]

/-- **Modular Degree Identity**: for compatible finite-edge multigraphs `H₁` and `H₂`,
`h.union.degree v + (H₁ ⊓ H₂).degree v = H₁.degree v + H₂.degree v`. -/
theorem Compatible.degree_union_add_degree_inf (h : H₁.Compatible H₂)
    [Finite E(H₁)] [Finite E(H₂)] (v : α) :
    h.union.degree v + (H₁ ⊓ H₂).degree v = H₁.degree v + H₂.degree v := by
  have hinc := ncard_union_add_ncard_inter (H₁.incidenceSet v) (H₂.incidenceSet v)
    (H₁.finite_incidenceSet v) (H₂.finite_incidenceSet v)
  have hloop := ncard_union_add_ncard_inter (H₁.loopSet v) (H₂.loopSet v)
    (H₁.finite_loopSet v) (H₂.finite_loopSet v)
  rw [degree_eq_ncard_add_ncard_of_finite, degree_eq_ncard_add_ncard_of_finite,
    degree_eq_ncard_add_ncard_of_finite, degree_eq_ncard_add_ncard_of_finite,
    h.incidenceSet_union, h.loopSet_union, h.incidenceSet_inf, loopSet_inf]
  omega

/-- Subadditivity of vertex degree across a compatible union of finite-edge multigraphs. -/
theorem Compatible.degree_union_le_add (h : H₁.Compatible H₂)
    [Finite E(H₁)] [Finite E(H₂)] (v : α) :
    h.union.degree v ≤ H₁.degree v + H₂.degree v := by
  have hmod := h.degree_union_add_degree_inf v
  omega

/-- Degree of `v` in `h.union` when `H₁` and `H₂` have disjoint incidence sets at `v`. -/
theorem Compatible.degree_union_eq_add_of_disjoint (h : H₁.Compatible H₂)
    [Finite E(H₁)] [Finite E(H₂)] {v : α}
    (hdisj : Disjoint (H₁.incidenceSet v) (H₂.incidenceSet v)) :
    h.union.degree v = H₁.degree v + H₂.degree v := by
  have hinf_inc : (H₁ ⊓ H₂).incidenceSet v = ∅ := by
    rw [h.incidenceSet_inf, hdisj.eq_bot]
    rfl
  have hinf_deg : (H₁ ⊓ H₂).degree v = 0 := by
    rw [((H₁ ⊓ H₂).degree_eq_zero_iff ((H₁ ⊓ H₂).finite_incidenceSet v)).mpr hinf_inc]
  have hmod := h.degree_union_add_degree_inf v
  omega

/-- Degree splitting `(F.deleteEdges E(T)).degree v + (F ⊓ T).degree v = F.degree v`. -/
theorem Compatible.degree_deleteEdges_add_degree_inf {F T : Graph α β} (h : F.Compatible T)
    [Finite E(F)] (v : α) :
    (F.deleteEdges E(T)).degree v + (F ⊓ T).degree v = F.degree v := by
  have hdel := F.degree_deleteEdges_add_ncard_inter E(T) (F.finite_incidenceSet v)
  have hinc : F.incidenceSet v ∩ E(T) = (F ⊓ T).incidenceSet v := by
    rw [h.incidenceSet_inf]
    ext e
    simp only [mem_inter_iff, mem_incidenceSet]
    refine ⟨fun ⟨⟨w, hfw⟩, heT⟩ ↦ ⟨⟨w, hfw⟩, ⟨w, (h.isLink_congr hfw.edge_mem heT).mp hfw⟩⟩,
      fun ⟨hf, ht⟩ ↦ ⟨hf, ht.edge_mem⟩⟩
  have hloop : F.loopSet v ∩ E(T) = (F ⊓ T).loopSet v := by
    rw [loopSet_inf]
    ext e
    simp only [mem_inter_iff, mem_loopSet, ← isLink_self_iff]
    refine ⟨fun ⟨hf, heT⟩ ↦ ⟨hf, (h.isLink_congr hf.edge_mem heT).mp hf⟩,
      fun ⟨hf, ht⟩ ↦ ⟨hf, ht.edge_mem⟩⟩
  rw [hinc, hloop, add_assoc, ← degree_eq_ncard_add_ncard_of_finite] at hdel
  exact hdel

/-- On a loopless multigraph, `(G.restrict F).degree v = (G.incidenceSet v ∩ F).ncard`. -/
theorem degree_restrict [G.Loopless] (F : Set β) (v : α) :
    (G.restrict F).degree v = (G.incidenceSet v ∩ F).ncard := by
  rw [degree_eq_ncard_incidenceSet, incidenceSet_restrict]

/-- On a loopless multigraph, `(G.deleteEdges F).degree v = (G.incidenceSet v \ F).ncard`. -/
theorem degree_deleteEdges [G.Loopless] (F : Set β) (v : α) :
    (G.deleteEdges F).degree v = (G.incidenceSet v \ F).ncard := by
  rw [degree_eq_ncard_incidenceSet, incidenceSet_deleteEdges]

/-- Deleting an incident edge `e` from a loopless finite-edge multigraph drops degree by `1`. -/
theorem degree_deleteEdges_singleton_of_inc [G.Loopless] [Finite E(G)] {e : β} {v : α}
    (h : G.Inc e v) :
    (G.deleteEdges {e}).degree v + 1 = G.degree v := by
  have hdel := G.degree_deleteEdges_add_ncard_inter {e} (G.finite_incidenceSet v)
  have hinter : G.incidenceSet v ∩ {e} = {e} := inter_eq_right.mpr (singleton_subset_iff.mpr h)
  rwa [G.loopSet_eq_empty v, empty_inter, ncard_empty, add_zero, hinter, ncard_singleton] at hdel

/-- Deleting an edge `e` not incident to `v` leaves `G.degree v` unchanged. -/
theorem degree_deleteEdges_singleton_of_not_inc {e : β} {v : α} (h : ¬ G.Inc e v) :
    (G.deleteEdges {e}).degree v = G.degree v := by
  have hinc : (G.deleteEdges {e}).incidenceSet v = G.incidenceSet v := by
    rw [incidenceSet_deleteEdges, sdiff_eq_left]
    exact disjoint_singleton_right.mpr h
  have hloop : (G.deleteEdges {e}).loopSet v = G.loopSet v := by
    rw [loopSet_deleteEdges, sdiff_eq_left]
    exact disjoint_singleton_right.mpr fun hl ↦ h (G.loopSet_subset_incidenceSet v hl)
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hinc, hloop]

/-- Inserting an incident edge `e ∉ B` into `G.restrict B` increases the degree of `v` by `1`. -/
theorem degree_restrict_insert_of_inc [G.Loopless] [Finite E(G)] {B : Set β} {e : β} {v : α}
    (heB : e ∉ B) (h : G.Inc e v) :
    (G.restrict (insert e B)).degree v = (G.restrict B).degree v + 1 := by
  rw [degree_restrict, degree_restrict]
  have hinter : G.incidenceSet v ∩ insert e B = insert e (G.incidenceSet v ∩ B) := by
    ext f
    simp only [mem_inter_iff, mem_insert_iff, mem_incidenceSet]
    exact ⟨fun ⟨hfv, hfeB⟩ ↦ hfeB.elim Or.inl fun hfB ↦ Or.inr ⟨hfv, hfB⟩,
      fun hf ↦ hf.elim (fun hfe ↦ ⟨hfe ▸ h, Or.inl hfe⟩) fun ⟨hfv, hfB⟩ ↦ ⟨hfv, Or.inr hfB⟩⟩
  have hnotMem : e ∉ G.incidenceSet v ∩ B := fun he' ↦ heB he'.2
  rw [hinter, ncard_insert_of_notMem hnotMem ((G.finite_incidenceSet v).inter_of_left B)]

/-- Inserting an edge `e` not incident to `v` into `G.restrict B` preserves `degree v`. -/
theorem degree_restrict_insert_of_not_inc {B : Set β} {e : β} {v : α} (h : ¬ G.Inc e v) :
    (G.restrict (insert e B)).degree v = (G.restrict B).degree v := by
  have hinc : (G.restrict (insert e B)).incidenceSet v = (G.restrict B).incidenceSet v := by
    ext f
    simp only [mem_incidenceSet, restrict_inc, mem_insert_iff]
    exact ⟨fun ⟨hfv, hfeB⟩ ↦ ⟨hfv, hfeB.resolve_left fun hfe ↦ h (hfe ▸ hfv)⟩,
      fun ⟨hfv, hfB⟩ ↦ ⟨hfv, Or.inr hfB⟩⟩
  have hloop : (G.restrict (insert e B)).loopSet v = (G.restrict B).loopSet v := by
    ext f
    simp only [mem_loopSet, restrict_isLoopAt, mem_insert_iff]
    exact ⟨fun ⟨hfv, hfeB⟩ ↦ ⟨hfv, hfeB.resolve_left fun hfe ↦ h (hfe ▸ hfv.inc)⟩,
      fun ⟨hfv, hfB⟩ ↦ ⟨hfv, Or.inr hfB⟩⟩
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hinc, hloop]

end DegreeHelpers

/-! ### Multigraph $m$-Tree-Connectivity -/

section TreeConnectivity

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- A multigraph `G` is $m$-tree-connected if it has $m$ pairwise edge-disjoint spanning trees. -/
def IsTreeConnected (G : Graph α β) (m : ℕ) : Prop :=
  ∃ Ts : Fin m → Set β,
    (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧ Pairwise (Disjoint on Ts)

/-- Unfolding characterization of `Graph.IsTreeConnected`. -/
theorem isTreeConnected_def (G : Graph α β) (m : ℕ) :
    G.IsTreeConnected m ↔
      ∃ Ts : Fin m → Set β,
        (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧
          Pairwise (Disjoint on Ts) := Iff.rfl

/-- Characterization of `Graph.IsTreeConnected` via `Fin m`-indexed spanning tree edge sets. -/
@[grind =]
theorem isTreeConnected_iff {m : ℕ} :
    G.IsTreeConnected m ↔
      ∃ Ts : Fin m → Set β,
        (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧
          Pairwise (Disjoint on Ts) := Iff.rfl

/-- Every multigraph is $0$-tree-connected. -/
@[simp]
theorem isTreeConnected_zero (G : Graph α β) : G.IsTreeConnected 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A single isolated vertex `Graph.noEdge {x} β` is $m$-tree-connected for every `m : ℕ`. -/
@[simp]
theorem isTreeConnected_noEdge_singleton (x : α) (m : ℕ) :
    (Graph.noEdge {x} β).IsTreeConnected m := by
  refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, ?_⟩, fun _ _ _ ↦ disjoint_empty ∅⟩
  have hres : (Graph.noEdge {x} β).restrict (∅ : Set β) = Graph.noEdge {x} β := by
    rw [restrict_eq_self_iff]; simp
  rw [hres]
  exact (isSpanningTree_def _ _).mpr ⟨IsSpanningSubgraph.rfl, isTree_noEdge_singleton x⟩

/-- A multigraph `G` is $1$-tree-connected if and only if `G` is connected. -/
theorem isTreeConnected_one_iff_connected : G.IsTreeConnected 1 ↔ G.Connected := by
  refine ⟨fun ⟨Ts, hTs, _⟩ ↦ (hTs 0).2.connected, fun hG ↦ ?_⟩
  obtain ⟨T, hT⟩ := G.connected_iff_exists_isSpanningTree.mp hG
  refine ⟨fun _ ↦ E(T), fun _ ↦ ⟨hT.le.edgeSet_mono, ?_⟩, Subsingleton.pairwise⟩
  rwa [hT.isSpanningSubgraph.restrict_edgeSet]

/-- $m$-tree-connectivity is antitone in the threshold $m$. -/
theorem IsTreeConnected.anti {k m : ℕ} (hkm : k ≤ m) (hG : G.IsTreeConnected m) :
    G.IsTreeConnected k := by
  obtain ⟨Ts, hTs, hdisj⟩ := hG
  exact ⟨fun i ↦ Ts (Fin.castLE hkm i), fun i ↦ hTs (Fin.castLE hkm i),
    hdisj.comp_of_injective (Fin.castLE_injective hkm)⟩

/-- Every $m$-tree-connected multigraph with $0 < m$ is connected. -/
theorem IsTreeConnected.connected {m : ℕ} (hm : 0 < m) (hG : G.IsTreeConnected m) :
    G.Connected :=
  isTreeConnected_one_iff_connected.mp (hG.anti hm)

/-- Every $m$-tree-connected multigraph with $0 < m$ has a nonempty vertex set. -/
theorem IsTreeConnected.nonempty {m : ℕ} (hm : 0 < m) (hG : G.IsTreeConnected m) :
    V(G).Nonempty :=
  (hG.connected hm).nonempty

/-- $m$-tree-connectivity transfers upward along spanning subgraphs `H ≤s G`. -/
theorem IsTreeConnected.mono_spanning {m : ℕ} (hHG : H ≤s G) (hH : H.IsTreeConnected m) :
    G.IsTreeConnected m := by
  obtain ⟨Ts, hTs, hdisj⟩ := hH
  refine ⟨Ts, fun i ↦ ⟨(hTs i).1.trans hHG.le.edgeSet_mono, ?_⟩, hdisj⟩
  refine (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph (Ts i), ?_⟩
  rw [hHG.restrict_eq_of_subset (hTs i).1]
  exact (hTs i).2.isTree

/-- Every $m$-tree-connected multigraph is $m$-edge-connected. -/
theorem IsTreeConnected.isEdgeConnected {m : ℕ} (hG : G.IsTreeConnected m) :
    G.IsEdgeConnected m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact IsEdgeConnected.zero
  have hV : V(G).Nonempty := hG.nonempty hm
  obtain ⟨Ts, hTs, hdisj⟩ := hG
  refine (isEdgeConnected_iff_forall_connected hV).mpr fun F hF ↦ ?_
  have hex : ∃ i : Fin m, Disjoint (Ts i) F := by
    by_contra! hnot
    have hne : ∀ i : Fin m, (Ts i ∩ F).Nonempty :=
      fun i ↦ not_disjoint_iff_nonempty_inter.mp (hnot i)
    let φ : Fin m → β := fun i ↦ (hne i).some
    have hφ_inj : Injective φ := fun i j hij ↦ by_contra fun hne_ij ↦ by
      have hj : φ i ∈ Ts j := by rw [hij]; exact (hne j).some_mem.1
      exact disjoint_left.mp (hdisj hne_ij) (hne i).some_mem.1 hj
    have hsub_range : range φ ⊆ F := range_subset_iff.mpr fun i ↦ (hne i).some_mem.2
    have hrcard : (range φ).encard = m := by
      rw [← (finite_range φ).cast_ncard_eq, ← Nat.card_coe_set_eq,
        Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hle : (m : ℕ∞) ≤ F.encard := hrcard ▸ encard_le_encard hsub_range
    exact not_lt_of_ge hle hF
  obtain ⟨i, hiF⟩ := hex
  have hsub : Ts i ⊆ E(G) \ F := subset_sdiff.mpr ⟨(hTs i).1, hiF⟩
  have hspan : G.restrict (Ts i) ≤s G.deleteEdges F := by
    refine ⟨?_, by simp⟩
    rw [← restrict_edgeSet_sdiff_eq_deleteEdges]
    exact G.restrict_mono_right hsub
  exact ((isSpanningTree_def _ _).mpr ⟨hspan, (hTs i).2.isTree⟩).connected

/-- In a nontrivial finite-edge $m$-tree-connected multigraph, every vertex has degree `≥ m`. -/
theorem IsTreeConnected.le_degree [Finite E(G)] {m : ℕ} (hG : G.IsTreeConnected m)
    (hnt : V(G).Nontrivial) {v : α} (hv : v ∈ V(G)) : m ≤ G.degree v := by
  obtain ⟨w, hw, hwm⟩ := hnt.exists_ne v
  have hreach : G.IsEdgeReachable m v w := hG.isEdgeConnected.isEdgeReachable hv hw
  have hle : m ≤ G.nonloopIncidenceCount v :=
    hreach.le_nonloopIncidenceCount hwm.symm ((G.finite_incidenceSet v).sdiff)
  have hdeg := G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet v)
  omega

/-- **Nash–Williams–Tutte Characterization**: partition criterion for $m$-tree-connectivity. -/
theorem isTreeConnected_iff_forall_isVertexPartition [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (m : ℕ) :
    G.IsTreeConnected m ↔
      ∀ P : Set (Set α), G.IsVertexPartition P →
        m * (P.ncard - 1) ≤ (G.crossPartitionEdgeSet P).ncard :=
  G.exists_pairwiseDisjoint_isSpanningTree_iff hV m

/-- Positive witness: a two-edge banana on distinct vertices is $2$-tree-connected. -/
theorem isTreeConnected_two_banana_pair {u v : α} {e₁ e₂ : β} (huv : u ≠ v) (he₁₂ : e₁ ≠ e₂) :
    (Graph.banana u v {e₁, e₂}).IsTreeConnected 2 := by
  let G : Graph α β := Graph.banana u v {e₁, e₂}
  let Ts : Fin 2 → Set β := fun i ↦ if i = 0 then {e₁} else {e₂}
  refine ⟨Ts, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsub : Ts i ⊆ E(G) := by
      dsimp only [Ts]; split_ifs <;> simp [G]
    refine ⟨hsub, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph (Ts i), ?_⟩⟩
    have hres : G.restrict (Ts i) = Graph.banana u v (Ts i) := by
      refine Graph.ext (by simp [G]) fun f x y ↦ ?_
      simp only [restrict_isLink, G, banana_isLink]
      exact ⟨fun ⟨hfT, _, hxy⟩ ↦ ⟨hfT, hxy⟩, fun ⟨hfT, hxy⟩ ↦ ⟨hfT, hsub hfT, hxy⟩⟩
    rw [hres]
    dsimp only [Ts]
    split_ifs <;> exact isTree_banana_singleton huv _
  · dsimp only [Ts, onFun]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact disjoint_singleton.mpr he₁₂
    · exact disjoint_singleton.mpr he₁₂.symm
    · exact (hij (by omega : i = j)).elim

/-- Positive witness: a single-edge banana on distinct vertices is $1$-tree-connected. -/
theorem isTreeConnected_one_banana_singleton {u v : α} (huv : u ≠ v) (e : β) :
    (Graph.banana u v {e}).IsTreeConnected 1 :=
  isTreeConnected_one_iff_connected.mpr (isTree_banana_singleton huv e).connected

/-- Negative witness: a single-edge banana on distinct vertices is not $2$-tree-connected. -/
theorem not_isTreeConnected_two_banana_singleton {u v : α} (huv : u ≠ v) (e : β) :
    ¬ (Graph.banana u v {e}).IsTreeConnected 2 :=
  not_exists_two_disjoint_isSpanningTree_banana_singleton huv e

end TreeConnectivity

/-! ### Component Non-Cut Matchings and Spanning-Tree Edge Exchange -/

section MatchingAndExchange

variable {α : Type u} {β : Type v}

/-- Any ambient endpoint of an edge belonging to a connected component `C` lies in `V(C.1)`. -/
theorem ConnectedComponent.mem_vertexSet_of_mem_edgeSet_of_inc {G : Graph α β}
    {C : G.ConnectedComponent} {e : β} {z : α} (he : e ∈ E(C.val)) (hz : G.Inc e z) :
    z ∈ V(C.val) := by
  obtain ⟨x, y, hxy⟩ := C.val.exists_isLink_of_mem_edgeSet he
  rcases hz.eq_or_eq_of_isLink (hxy.mono C.property.le) with rfl | rfl
  · exact hxy.left_mem
  · exact hxy.right_mem

/-- Two connected components of `G` sharing an edge are equal. -/
theorem ConnectedComponent.eq_of_mem_edgeSet {G : Graph α β} {C₁ C₂ : G.ConnectedComponent}
    {e : β} (h₁ : e ∈ E(C₁.val)) (h₂ : e ∈ E(C₂.val)) : C₁ = C₂ := by
  obtain ⟨x, _, hxy⟩ := C₁.val.exists_isLink_of_mem_edgeSet h₁
  exact ConnectedComponent.eq_of_mem_of_mem hxy.left_mem
    (C₂.mem_vertexSet_of_mem_edgeSet_of_inc h₂ (hxy.mono C₁.property.le).inc_left)

private theorem not_isCutVertex_of_connected_deleteVerts_component {F : Graph α β}
    {C : F.ConnectedComponent} {x : α} (hxC : x ∈ V(C.val))
    (hconn : (C.val.deleteVerts {x}).Connected) : ¬ F.IsCutVertex x := by
  intro hcut
  obtain ⟨u, z, hux, hzx, huz, hnr⟩ := isCutVertex_def.mp hcut
  by_cases huC : u ∈ V(C.val)
  · have hzC : z ∈ V(C.val) := by
      have hCeq := C.eq_connectedComponentOf huC
      rwa [hCeq, mem_vertexSet_connectedComponentOf_iff]
    have hu' : u ∈ V(C.val.deleteVerts {x}) := by simp [huC, hux]
    have hz' : z ∈ V(C.val.deleteVerts {x}) := by simp [hzC, hzx]
    have hle : C.val.deleteVerts {x} ≤ F.deleteVerts {x} :=
      ⟨by
        rw [vertexSet_deleteVerts, vertexSet_deleteVerts]
        exact sdiff_subset_sdiff_left C.property.le.vertexSet_mono, fun e a b h ↦ by
        rw [deleteVerts_isLink] at h ⊢
        exact ⟨h.1.mono C.property.le, h.2⟩⟩
    exact hnr ((hconn.reachable hu' hz').mono hle)
  · obtain ⟨huF, ⟨p⟩⟩ := reachable_def.mp huz
    refine hnr (reachable_deleteVerts_iff_exists_walk.mpr ⟨p, huF, fun w hw hwx ↦ ?_⟩)
    rw [mem_singleton_iff] at hwx
    subst hwx
    obtain ⟨q, _, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
    have hxF : w ∈ V(F) := C.property.le.vertexSet_mono hxC
    have huC' : u ∈ V(C.val) := by
      rw [C.eq_connectedComponentOf hxC, mem_vertexSet_connectedComponentOf_iff hxF]
      exact (q.reachable huF).symm
    exact huC huC'

/-- Existence of a matching choosing a non-cut-incident edge per nontrivial component. -/
theorem exists_isMatching_component_nonCutVertex {F : Graph α β} [Finite V(F)] :
    ∃ M : Set E(F), F.IsMatching M ∧
      (∀ C : F.ConnectedComponent, V(C.val).Nontrivial → ∃! e : E(F), e ∈ M ∧ e.val ∈ E(C.val)) ∧
      (∀ e ∈ M, ∃ x, F.Inc e.val x ∧ ¬ F.IsCutVertex x) := by
  have hcomp : ∀ C : {C : F.ConnectedComponent // V(C.val).Nontrivial},
      ∃ e : E(F), e.val ∈ E(C.val.val) ∧ (∀ z, ¬ F.IsLoopAt e.val z) ∧
        ∃ x, F.Inc e.val x ∧ ¬ F.IsCutVertex x := by
    rintro ⟨C, hCnt⟩
    have hVCfin : Finite V(C.val) := C.property.le.finite_vertexSet
    obtain ⟨T, hT⟩ := C.val.connected_iff_exists_isSpanningTree.mp C.property.connected
    have hVTfin : Finite V(T) := hT.le.finite_vertexSet
    have hcard : 2 ≤ V(T).ncard := by
      obtain ⟨u, hu, v, hv, huv⟩ := hCnt
      rw [hT.vertexSet_eq, ← ncard_pair huv]
      exact ncard_le_ncard (pair_subset hu hv) (Set.toFinite V(C.val))
    obtain ⟨x, w, hxw, hxleaf, hwleaf⟩ := hT.isTree.exists_ne_isLeaf hcard
    have hne_del : (V(T) \ {x}).Nonempty := ⟨w, hwleaf.vertex_mem, hxw.symm⟩
    have hTdel : (T.deleteVerts {x}).IsTree :=
      hT.isTree.isTree_deleteVerts_singleton_of_isLeaf hxleaf hne_del
    have hspan_del : T.deleteVerts {x} ≤s C.val.deleteVerts {x} :=
      ⟨⟨by rw [vertexSet_deleteVerts, vertexSet_deleteVerts, hT.vertexSet_eq], fun e a b h ↦ by
        rw [deleteVerts_isLink] at h ⊢
        exact ⟨h.1.mono hT.le, h.2⟩⟩,
        by rw [vertexSet_deleteVerts, vertexSet_deleteVerts, hT.vertexSet_eq]⟩
    have hCdel_conn : (C.val.deleteVerts {x}).Connected :=
      ((isSpanningTree_def _ _).mpr ⟨hspan_del, hTdel⟩).connected
    have hxC : x ∈ V(C.val) := hT.vertexSet_eq ▸ hxleaf.vertex_mem
    have hncut : ¬ F.IsCutVertex x :=
      not_isCutVertex_of_connected_deleteVerts_component hxC hCdel_conn
    obtain ⟨⟨e₀, he₀x, _⟩, _⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hxleaf
    have hTF : T ≤ F := hT.le.trans C.property.le
    have he₀C : e₀ ∈ E(C.val) := hT.le.edgeSet_mono he₀x.edge_mem
    have he₀F : e₀ ∈ E(F) := C.property.le.edgeSet_mono he₀C
    refine ⟨⟨e₀, he₀F⟩, he₀C, fun z hz ↦ ?_, x, he₀x.mono hTF, hncut⟩
    exact hT.isTree.loopless.not_isLoopAt e₀ z ((hTF.isLoopAt_congr he₀x.edge_mem).mpr hz)
  let sel : {C : F.ConnectedComponent // V(C.val).Nontrivial} → E(F) := fun C ↦ (hcomp C).choose
  have hsel_mem : ∀ C, (sel C).val ∈ E(C.val.val) := fun C ↦ (hcomp C).choose_spec.1
  have hsel_nloop : ∀ C z, ¬ F.IsLoopAt (sel C).val z := fun C ↦ (hcomp C).choose_spec.2.1
  have hsel_ncut : ∀ C, ∃ x, F.Inc (sel C).val x ∧ ¬ F.IsCutVertex x :=
    fun C ↦ (hcomp C).choose_spec.2.2
  refine ⟨range sel, isMatching_def.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨C, rfl⟩ z
    exact hsel_nloop C z
  · rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ hne z ⟨hz₁, hz₂⟩
    have hCeq : C₁.val = C₂.val := ConnectedComponent.eq_of_mem_of_mem
      (C₁.val.mem_vertexSet_of_mem_edgeSet_of_inc (hsel_mem C₁) hz₁)
      (C₂.val.mem_vertexSet_of_mem_edgeSet_of_inc (hsel_mem C₂) hz₂)
    exact hne (congrArg sel (Subtype.ext hCeq))
  · intro C hCnt
    refine ⟨sel ⟨C, hCnt⟩, ⟨⟨⟨C, hCnt⟩, rfl⟩, hsel_mem ⟨C, hCnt⟩⟩, ?_⟩
    rintro _ ⟨⟨C', rfl⟩, heC⟩
    have hCeq : C'.val = C := ConnectedComponent.eq_of_mem_edgeSet (hsel_mem C') heC
    exact congrArg sel (Subtype.ext hCeq)
  · rintro _ ⟨C, rfl⟩
    exact hsel_ncut C

/-- **Fundamental Spanning-Tree Edge Exchange**: swapping an incident tree edge for a link. -/
theorem IsSpanningTree.exists_inc_exchange {T₀ H : Graph α β} [Finite V(H)]
    (hT₀ : T₀.IsSpanningTree H) {f : β} {a b : α} (hf : H.IsLink f a b) (hab : a ≠ b)
    (hfT : f ∉ E(T₀)) :
    ∃ e' ∈ T₀.incidenceSet b,
      (∃ c, T₀.IsLink e' b c) ∧ (H.restrict ((E(T₀) \ {e'}) ∪ {f})).IsSpanningTree H := by
  have haT : a ∈ V(T₀) := hT₀.vertexSet_eq.symm ▸ hf.left_mem
  have hbT : b ∈ V(T₀) := hT₀.vertexSet_eq.symm ▸ hf.right_mem
  obtain ⟨p, hp⟩ := (hT₀.isTree.connected.reachable hbT haT).exists_isPath
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ c _ e' he' q =>
    obtain ⟨_, hb_not_q⟩ := (Walk.isPath_cons e' he' q).mp hp
    have he'_not_q : e' ∉ q.edges :=
      fun heq ↦ hb_not_q (q.mem_support_of_isLink_of_mem_edges he' heq)
    let B : Set β := (E(T₀) \ {e'}) ∪ {f}
    let T' : Graph α β := H.restrict B
    refine ⟨e', he'.inc_left, ⟨c, he'⟩,
      (isSpanningTree_def T' H).mpr ⟨H.restrict_isSpanningSubgraph B, ?_⟩⟩
    have hVT₀_fin : Finite V(T₀) := hT₀.le.finite_vertexSet
    have hET₀_fin : E(T₀).Finite := hT₀.isTree.finite_edgeSet
    have hB_sub : B ⊆ E(H) :=
      union_subset (sdiff_subset.trans hT₀.le.edgeSet_mono) (singleton_subset_iff.mpr hf.edge_mem)
    have hET' : E(T') = insert f (E(T₀) \ {e'}) := by
      rw [edgeSet_restrict, inter_eq_right.mpr hB_sub]
      exact union_singleton
    have hET'_fin : Finite E(T') := by
      rw [hET']
      exact (hET₀_fin.sdiff.insert f).to_subtype
    have hET'_card : E(T').ncard = E(T₀).ncard := by
      have hsdiff := ncard_sdiff_singleton_add_one he'.edge_mem hET₀_fin
      have hf_not : f ∉ E(T₀) \ {e'} := fun h ↦ hfT h.1
      rw [hET', ncard_insert_of_notMem hf_not hET₀_fin.sdiff, hsdiff]
    have hVT'_card : V(T').ncard = E(T').ncard + 1 := by
      rw [vertexSet_restrict, ← hT₀.vertexSet_eq, hET'_card]
      exact hT₀.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    have hq_reach : T'.Reachable c a := by
      have hle_q : T₀.deleteEdges {e'} ≤ T' := by
        refine ⟨by rw [vertexSet_deleteEdges, vertexSet_restrict, hT₀.vertexSet_eq], ?_⟩
        intro g u w hguw
        rw [deleteEdges_isLink, mem_singleton_iff] at hguw
        exact ⟨Or.inl ⟨hguw.1.edge_mem, hguw.2⟩, hguw.1.mono hT₀.le⟩
      have hq_mem : ∀ g, g ∈ q.edges → g ∈ E(T₀.deleteEdges {e'}) := fun g hg ↦ by
        rw [edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff]
        exact ⟨q.edges_subset_edgeSet hg, fun hge ↦ he'_not_q (hge ▸ hg)⟩
      exact ((q.transfer deleteEdges_le hq_mem).reachable
        (by simpa using he'.right_mem)).mono hle_q
    have hba_reach : T'.Reachable b a :=
      IsLink.reachable (e := f) ⟨Or.inr (mem_singleton f), hf.symm⟩
    have hbc_reach : T'.Reachable b c := hba_reach.trans hq_reach.symm
    have hlink_reach : ∀ {g u w}, T₀.IsLink g u w → T'.Reachable u w := by
      intro g u w hguw
      by_cases hge : g = e'
      · subst hge
        rcases he'.eq_and_eq_or_eq_and_eq hguw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbc_reach
        · exact hbc_reach.symm
      · exact IsLink.reachable (e := g) ⟨Or.inl ⟨hguw.edge_mem, hge⟩, hguw.mono hT₀.le⟩
    have hwalk_reach : ∀ {u w : α}, u ∈ V(T₀) → T₀.Walk u w → T'.Reachable u w := by
      intro u w hu r
      induction r with
      | nil => exact Reachable.refl (by simpa [T', hT₀.vertexSet_eq] using hu)
      | cons g hg _ ih => exact (hlink_reach hg).trans (ih hg.right_mem)
    have hT'_conn : T'.Connected := by
      rw [connected_iff_forall_reachable]
      refine ⟨⟨a, hf.left_mem⟩, fun x y hx hy ↦ ?_⟩
      obtain ⟨hxT, ⟨r⟩⟩ := reachable_def.mp
        (hT₀.isTree.connected.reachable (hT₀.vertexSet_eq.symm ▸ hx)
          (hT₀.vertexSet_eq.symm ▸ hy))
      exact hwalk_reach hxT r
    exact isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hT'_conn, hVT'_card⟩

end MatchingAndExchange

end Graph
