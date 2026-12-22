/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Nash–Williams–Tutte Tree Packing and Oriented Reduced Incidence Matrices

This module establishes two foundational theorems for multigraphs `G : Graph α β`:

1. **The Nash–Williams–Tutte Tree-Packing Theorem**: we introduce vertex partitions
   (`Graph.IsVertexPartition`), the connected-component partition (`Graph.componentPartition`), and
   cross-partition edge sets (`Graph.crossPartitionEdgeSet`), compute the graphic matroid subset
   rank `G.cycleMatroid.rk X = V(G).ncard - (G.restrict X).componentCount`, and deduce via
   Edmonds' matroid base packing theorem (`Matroid.exists_pairwiseDisjoint_isBase_iff`) that a
   finite nonempty multigraph `G` contains `d` pairwise edge-disjoint spanning trees if and only if
   every vertex partition `P` of `G` has at least `d * (P.ncard - 1)` cross-partition edges.
2. **Oriented Reduced Incidence Matrices and Spanning-Tree Unimodularity**: for any multigraph
   orientation `o : G.Orientation` and ring `R`, we define the oriented incidence matrix
   `o.incidenceMatrix R` and rooted reduced incidence matrix `o.reducedIncidenceMatrix root R`,
   develop their entrywise, reversal, functoriality, restriction, and matrix--vector APIs, and
   prove by leaf-peeling induction that for any finite tree `T`, orientation `o : T.Orientation`,
   root `root : V(T)`, and edge bijection `e : {v : V(T) // v ≠ root} ≃ E(T)`, the square reduced
   incidence matrix `(o.reducedIncidenceMatrix root R).submatrix id e` has determinant `1` or `-1`
   over every commutative ring `R` (and absolute determinant `1` over `ℤ`).

## Main declarations

* `Graph.IsVertexPartition`, `Graph.componentPartition`, `Graph.crossPartitionEdgeSet`: vertex
  partitions, connected-component partitions, and cross-partition edge sets of a multigraph.
* `Graph.cycleMatroid_rk_eq`, `Graph.Connected.cycleMatroid_rank_sub_rk_eq`: subset rank and
  corank formulas for the graphic cycle matroid `G.cycleMatroid`.
* `Graph.exists_pairwiseDisjoint_isSpanningTree_iff`,
  `Graph.exists_pairwiseDisjoint_isSpanningTree_iff_fin`: the Nash–Williams–Tutte tree-packing
  theorem in set-partition and `Fin`-indexed partition forms.
* `Graph.Orientation.incidenceMatrix`, `Graph.Orientation.reducedIncidenceMatrix`: oriented
  incidence and rooted reduced incidence matrices of a multigraph over a ring `R`.
* `Graph.Orientation.det_reducedIncidenceMatrix_eq_one_or_neg_one`,
  `Graph.Orientation.abs_det_reducedIncidenceMatrix_eq_one`,
  `Graph.Orientation.isUnit_det_reducedIncidenceMatrix`,
  `Graph.Orientation.det_reducedIncidenceMatrix_eq_one_or_neg_one_of_isSpanningTree`:
  unimodularity of the reduced incidence matrix of a finite tree or spanning tree.
* `Graph.exists_isVertexPartition_and_not`, `Graph.exists_two_disjoint_isSpanningTree_banana`,
  `Graph.not_exists_two_disjoint_isSpanningTree_banana_singleton`,
  `Graph.Orientation.exists_abs_det_reducedIncidenceMatrix_eq_one`,
  `Graph.Orientation.exists_det_reducedIncidenceMatrix_eq_zero_of_not_isTree`: non-vacuity and
  hypothesis-sharpness witnesses.

## References

* Morteza Hasanvand, *The existence of $m$-tree-connected $(g,f+f'-m)$-factors using
  $(g,f)$-factors and $m$-tree-connected $(m,f')$-factors*, arXiv:2205.06717 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Function Matrix
open scoped Graph Matroid

universe u v

namespace Graph

/-! ### Vertex Partitions and Cross-Partition Edge Sets -/

section VertexPartitions

variable {α : Type u} {β : Type v} {G H : Graph α β} {P : Set (Set α)}

/-- A family `P : Set (Set α)` is a vertex partition of a multigraph `G` if its members are
pairwise disjoint nonempty sets whose union equals `V(G)`. -/
def IsVertexPartition (G : Graph α β) (P : Set (Set α)) : Prop :=
  P.PairwiseDisjoint id ∧ (∀ S ∈ P, S.Nonempty) ∧ ⋃₀ P = V(G)

/-- Unfolding characterization of `Graph.IsVertexPartition`. -/
theorem isVertexPartition_def (G : Graph α β) (P : Set (Set α)) :
    G.IsVertexPartition P ↔ P.PairwiseDisjoint id ∧ (∀ S ∈ P, S.Nonempty) ∧ ⋃₀ P = V(G) :=
  Iff.rfl

/-- Parts of a vertex partition are pairwise disjoint. -/
theorem IsVertexPartition.pairwiseDisjoint (hP : G.IsVertexPartition P) :
    P.PairwiseDisjoint id := hP.1

/-- Every part of a vertex partition is nonempty. -/
theorem IsVertexPartition.nonempty_of_mem (hP : G.IsVertexPartition P) {S : Set α} (hS : S ∈ P) :
    S.Nonempty := hP.2.1 S hS

/-- The union of all parts of a vertex partition equals `V(G)`. -/
theorem IsVertexPartition.sUnion_eq (hP : G.IsVertexPartition P) : ⋃₀ P = V(G) := hP.2.2

/-- Every part of a vertex partition of `G` is a subset of `V(G)`. -/
theorem IsVertexPartition.subset_vertexSet (hP : G.IsVertexPartition P) {S : Set α} (hS : S ∈ P) :
    S ⊆ V(G) := hP.sUnion_eq ▸ subset_sUnion_of_mem hS

/-- Every actual vertex of `G` belongs to some part of a vertex partition `P`. -/
theorem IsVertexPartition.exists_mem (hP : G.IsVertexPartition P) {x : α} (hx : x ∈ V(G)) :
    ∃ S ∈ P, x ∈ S := mem_sUnion.mp (hP.sUnion_eq.symm ▸ hx)

/-- Two parts of a vertex partition sharing a vertex are equal. -/
theorem IsVertexPartition.eq_of_mem (hP : G.IsVertexPartition P) {S T : Set α} (hS : S ∈ P)
    (hT : T ∈ P) {x : α} (hxS : x ∈ S) (hxT : x ∈ T) : S = T :=
  by_contra fun hne ↦ disjoint_left.mp (hP.pairwiseDisjoint hS hT hne) hxS hxT

/-- Every actual vertex of `G` belongs to a unique part of a vertex partition `P`. -/
theorem IsVertexPartition.existsUnique_mem (hP : G.IsVertexPartition P) {x : α} (hx : x ∈ V(G)) :
    ∃! S, S ∈ P ∧ x ∈ S := by
  obtain ⟨S, hSP, hxS⟩ := hP.exists_mem hx
  exact ⟨S, ⟨hSP, hxS⟩, fun T ⟨hTP, hxT⟩ ↦ hP.eq_of_mem hTP hSP hxT hxS⟩

/-- Vertex partitions depend only on the vertex set of `G`. -/
theorem IsVertexPartition.of_vertexSet_eq (hP : G.IsVertexPartition P) (hV : V(G) = V(H)) :
    H.IsVertexPartition P := ⟨hP.1, hP.2.1, hP.2.2.trans hV⟩

/-- A vertex partition is nonempty if and only if `V(G)` is nonempty. -/
theorem IsVertexPartition.nonempty_iff (hP : G.IsVertexPartition P) :
    P.Nonempty ↔ V(G).Nonempty := by
  refine ⟨fun ⟨S, hS⟩ ↦ (hP.nonempty_of_mem hS).mono (hP.subset_vertexSet hS), fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨S, hSP, -⟩ := hP.exists_mem hx
  exact ⟨S, hSP⟩

private theorem IsVertexPartition.exists_injective_to_vertexSet (hP : G.IsVertexPartition P) :
    ∃ f : P → V(G), Injective f := by
  refine ⟨fun S ↦ ⟨(hP.nonempty_of_mem S.property).some,
    hP.subset_vertexSet S.property (hP.nonempty_of_mem S.property).some_mem⟩, fun S T hST ↦ ?_⟩
  have hval : (hP.nonempty_of_mem S.property).some = (hP.nonempty_of_mem T.property).some :=
    congrArg Subtype.val hST
  exact Subtype.ext (hP.eq_of_mem S.property T.property (hP.nonempty_of_mem S.property).some_mem
    (hval ▸ (hP.nonempty_of_mem T.property).some_mem))

/-- Every vertex partition of a multigraph with finitely many vertices is finite. -/
theorem IsVertexPartition.finite [Finite V(G)] (hP : G.IsVertexPartition P) : P.Finite := by
  obtain ⟨f, hf⟩ := hP.exists_injective_to_vertexSet
  have _ : Finite P := Finite.of_injective f hf
  exact Set.toFinite P

/-- A vertex partition of a finite-vertex multigraph has at most `V(G).ncard` parts. -/
theorem IsVertexPartition.ncard_le_ncard_vertexSet [Finite V(G)] (hP : G.IsVertexPartition P) :
    P.ncard ≤ V(G).ncard := by
  obtain ⟨f, hf⟩ := hP.exists_injective_to_vertexSet
  rw [ncard_def, ncard_def]
  exact Nat.card_le_card_of_injective f hf

/-- A vertex partition of a finite nonempty multigraph has strictly positive cardinality. -/
theorem IsVertexPartition.ncard_pos [Finite V(G)] (hP : G.IsVertexPartition P)
    (hV : V(G).Nonempty) : 0 < P.ncard :=
  (Set.ncard_pos hP.finite).mpr (hP.nonempty_iff.mpr hV)

/-- The trivial one-part partition `{V(G)}` of a nonempty multigraph. -/
theorem isVertexPartition_singleton (hV : V(G).Nonempty) : G.IsVertexPartition {V(G)} :=
  ⟨pairwiseDisjoint_singleton V(G) id, fun _ hS ↦ (mem_singleton_iff.mp hS) ▸ hV,
    sUnion_singleton _⟩

/-- The discrete singleton partition `{{v} | v ∈ V(G)}` of any multigraph. -/
theorem isVertexPartition_singletons (G : Graph α β) :
    G.IsVertexPartition (singleton '' V(G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact disjoint_singleton.mpr fun hxy ↦ hne (congrArg singleton hxy)
  · rintro _ ⟨x, -, rfl⟩; exact singleton_nonempty x
  · ext x; simp

/-- A pairwise disjoint `Fin`-indexed cover of `V(G)` by nonempty sets induces a vertex partition
`Set.range P` of cardinality `r`. -/
theorem isVertexPartition_range_fin {r : ℕ} {P : Fin r → Set α} (hdisj : Pairwise (Disjoint on P))
    (hne : ∀ i, (P i).Nonempty) (hcov : (⋃ i, P i) = V(G)) :
    G.IsVertexPartition (range P) ∧ (range P).ncard = r := by
  have hinj : Injective P := fun i j hij ↦ by_contra fun hne' ↦ by
    obtain ⟨x, hx⟩ := hne i
    exact disjoint_left.mp (hdisj hne') hx (hij ▸ hx)
  refine ⟨⟨?_, ?_, by rw [sUnion_range, hcov]⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne'
    exact hdisj fun hij ↦ hne' (congrArg P hij)
  · rintro _ ⟨i, rfl⟩; exact hne i
  · rw [ncard_def]
    exact (Nat.card_congr (Equiv.ofInjective P hinj).symm).trans (by simp)

/-- A pairwise disjoint `Finset (Finset α)` of nonempty finsets covering `V(G)` yields a vertex
partition of `G` with the same cardinality. -/
theorem isVertexPartition_coe_finset {P : Finset (Finset α)}
    (hdisj : (P : Set (Finset α)).PairwiseDisjoint fun s : Finset α ↦ (s : Set α))
    (hne : ∀ s ∈ P, s.Nonempty) (hcov : (⋃ s ∈ P, (s : Set α)) = V(G)) :
    G.IsVertexPartition (((↑) : Finset α → Set α) '' (P : Set (Finset α))) ∧
      (((↑) : Finset α → Set α) '' (P : Set (Finset α))).ncard = P.card := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    exact hdisj hs ht fun h ↦ hst (congrArg _ h)
  · rintro _ ⟨s, hs, rfl⟩; exact hne s hs
  · rw [sUnion_image]; exact hcov
  · rw [ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]

/-- The vertex partition of `G` into the vertex sets of its connected components. -/
def componentPartition (G : Graph α β) : Set (Set α) :=
  range fun C : G.ConnectedComponent ↦ V(C.val)

/-- Unfolding characterization of `Graph.componentPartition`. -/
theorem componentPartition_def (G : Graph α β) :
    G.componentPartition = range fun C : G.ConnectedComponent ↦ V(C.val) := by
  rw [componentPartition]

/-- Membership in `G.componentPartition`. -/
@[simp, grind =]
theorem mem_componentPartition_iff {S : Set α} :
    S ∈ G.componentPartition ↔ ∃ C : G.ConnectedComponent, V(C.val) = S := Iff.rfl

private theorem vertexSet_connectedComponent_injective (G : Graph α β) :
    Injective fun C : G.ConnectedComponent ↦ V(C.val) := fun C D hCD ↦ by
  obtain ⟨x, hx⟩ := C.property.nonempty
  have hEq : V(C.val) = V(D.val) := hCD
  exact ConnectedComponent.eq_of_mem_of_mem hx (hEq ▸ hx)

/-- The connected components of any multigraph `G` form a vertex partition of `G`. -/
theorem isVertexPartition_componentPartition (G : Graph α β) :
    G.IsVertexPartition G.componentPartition := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩ hCD
    exact disjoint_left.mpr fun x hxC hxD ↦
      hCD (congrArg (fun K : G.ConnectedComponent ↦ V(K.val))
        (ConnectedComponent.eq_of_mem_of_mem hxC hxD))
  · rintro _ ⟨C, rfl⟩; exact C.property.nonempty
  · ext x
    simp only [componentPartition, sUnion_range, mem_iUnion]
    exact ⟨fun ⟨C, hxC⟩ ↦ C.property.le.vertexSet_mono hxC,
      fun hx ↦ ⟨G.connectedComponentOf x hx, mem_vertexSet_connectedComponentOf_self hx⟩⟩

/-- The cardinality of `G.componentPartition` equals `G.componentCount`. -/
@[simp]
theorem ncard_componentPartition (G : Graph α β) :
    G.componentPartition.ncard = G.componentCount := by
  rw [componentPartition_def, ncard_def, componentCount_def]
  exact Nat.card_congr
    (Equiv.ofInjective (fun C : G.ConnectedComponent ↦ V(C.val))
      (vertexSet_connectedComponent_injective G)).symm

/-- The set of actual edges of `G` whose endpoints do not lie in any common part of `P`. -/
def crossPartitionEdgeSet (G : Graph α β) (P : Set (Set α)) : Set β :=
  {e ∈ E(G) | ∃ x y, G.IsLink e x y ∧ ∀ S ∈ P, ¬ (x ∈ S ∧ y ∈ S)}

/-- Unfolding characterization of `Graph.crossPartitionEdgeSet`. -/
theorem crossPartitionEdgeSet_def (G : Graph α β) (P : Set (Set α)) :
    G.crossPartitionEdgeSet P =
      {e ∈ E(G) | ∃ x y, G.IsLink e x y ∧ ∀ S ∈ P, ¬ (x ∈ S ∧ y ∈ S)} := by
  rw [crossPartitionEdgeSet]

/-- Membership characterization of `Graph.crossPartitionEdgeSet`. -/
@[simp, grind =]
theorem mem_crossPartitionEdgeSet_iff {e : β} :
    e ∈ G.crossPartitionEdgeSet P ↔
      e ∈ E(G) ∧ ∃ x y, G.IsLink e x y ∧ ∀ S ∈ P, ¬ (x ∈ S ∧ y ∈ S) := Iff.rfl

/-- For an edge `e` linking `x` and `y` in `G`, `e` crosses `P` if and only if no part of `P`
contains both `x` and `y`. -/
theorem mem_crossPartitionEdgeSet_iff_of_isLink {e : β} {x y : α} (hxy : G.IsLink e x y) :
    e ∈ G.crossPartitionEdgeSet P ↔ ∀ S ∈ P, ¬ (x ∈ S ∧ y ∈ S) := by
  refine ⟨fun ⟨_, x', y', hx'y', hcross⟩ S hS hxyS ↦ ?_,
    fun h ↦ ⟨hxy.edge_mem, x, y, hxy, h⟩⟩
  rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcross S hS hxyS
  · exact hcross S hS ⟨hxyS.2, hxyS.1⟩

/-- Every cross-partition edge belongs to `E(G)`. -/
theorem crossPartitionEdgeSet_subset_edgeSet (G : Graph α β) (P : Set (Set α)) :
    G.crossPartitionEdgeSet P ⊆ E(G) := fun _ he ↦ he.1

/-- When `E(G)` is finite, `G.crossPartitionEdgeSet P` is finite. -/
theorem finite_crossPartitionEdgeSet [Finite E(G)] (P : Set (Set α)) :
    (G.crossPartitionEdgeSet P).Finite :=
  (Set.toFinite E(G)).subset (G.crossPartitionEdgeSet_subset_edgeSet P)

/-- Under a vertex partition `P` of `G`, no loop of `G` is a cross-partition edge. -/
theorem notMem_crossPartitionEdgeSet_of_isLoopAt (hP : G.IsVertexPartition P) {e : β} {x : α}
    (hl : G.IsLoopAt e x) : e ∉ G.crossPartitionEdgeSet P := by
  rw [mem_crossPartitionEdgeSet_iff_of_isLink (isLink_self_iff.mpr hl)]
  obtain ⟨S, hSP, hxS⟩ := hP.exists_mem hl.vertex_mem
  exact fun h ↦ h S hSP ⟨hxS, hxS⟩

/-- No edge of `G` crosses the connected-component partition `G.componentPartition`. -/
@[simp]
theorem crossPartitionEdgeSet_componentPartition_eq_empty (G : Graph α β) :
    G.crossPartitionEdgeSet G.componentPartition = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨_, x, y, hxy, hcross⟩ := mem_crossPartitionEdgeSet_iff.mp he
  refine hcross V((G.connectedComponentOf x hxy.left_mem).val)
    ⟨G.connectedComponentOf x hxy.left_mem, rfl⟩
    ⟨mem_vertexSet_connectedComponentOf_self hxy.left_mem, ?_⟩
  exact (mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy.reachable

/-- For any edge subset `X : Set β`, every edge of `G` crossing the connected-component partition
of `G.restrict X` lies outside `X`. -/
theorem crossPartitionEdgeSet_restrict_componentPartition_subset (G : Graph α β) (X : Set β) :
    G.crossPartitionEdgeSet (G.restrict X).componentPartition ⊆ E(G) \ X := by
  intro e he
  obtain ⟨heE, x, y, hxy, hcross⟩ := mem_crossPartitionEdgeSet_iff.mp he
  refine ⟨heE, fun heX ↦ ?_⟩
  have hxyX : (G.restrict X).IsLink e x y := ⟨heX, hxy⟩
  refine hcross V(((G.restrict X).connectedComponentOf x hxyX.left_mem).val)
    ⟨(G.restrict X).connectedComponentOf x hxyX.left_mem, rfl⟩
    ⟨mem_vertexSet_connectedComponentOf_self hxyX.left_mem, ?_⟩
  exact (mem_vertexSet_connectedComponentOf_iff hxyX.left_mem).mpr hxyX.reachable

/-- If `P` is a vertex partition of a finite-vertex multigraph `G` and `X = E(G) \ cross(P)` is the
set of edges internal to parts of `P`, then `P.ncard ≤ (G.restrict X).componentCount`. -/
theorem IsVertexPartition.ncard_le_componentCount_restrict_sdiff_crossPartitionEdgeSet
    [Finite V(G)] (hP : G.IsVertexPartition P) :
    P.ncard ≤ (G.restrict (E(G) \ G.crossPartitionEdgeSet P)).componentCount := by
  let X : Set β := E(G) \ G.crossPartitionEdgeSet P
  have hreach_same_part : ∀ {x y : α} {S : Set α}, S ∈ P → x ∈ S →
      (G.restrict X).Reachable x y → y ∈ S := by
    intro x y S hSP hxS hr
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact hxS
    | @cons a b c e he p' ih =>
      have heG : G.IsLink e a b := he.2
      have hnot_cross : e ∉ G.crossPartitionEdgeSet P := he.1.2
      rw [mem_crossPartitionEdgeSet_iff_of_isLink heG] at hnot_cross
      push Not at hnot_cross
      obtain ⟨T, hTP, haT, hbT⟩ := hnot_cross
      have hTS : T = S := hP.eq_of_mem hTP hSP haT hxS
      exact ih (hTS ▸ hbT)
  have hC_sub : ∀ C : (G.restrict X).ConnectedComponent, ∃ S ∈ P, V(C.val) ⊆ S := fun C ↦ by
    obtain ⟨x, hxC⟩ := C.property.nonempty
    have hxV : x ∈ V(G) := by
      simpa [vertexSet_restrict] using C.property.le.vertexSet_mono hxC
    obtain ⟨S, hSP, hxS⟩ := hP.exists_mem hxV
    refine ⟨S, hSP, fun y hyC ↦ hreach_same_part hSP hxS ?_⟩
    have hCeq := C.eq_connectedComponentOf hxC
    rw [hCeq, mem_vertexSet_connectedComponentOf_iff] at hyC
    exact hyC
  let φ : (G.restrict X).ConnectedComponent → P :=
    fun C ↦ ⟨(hC_sub C).choose, (hC_sub C).choose_spec.1⟩
  have hsurj : Surjective φ := fun ⟨S, hSP⟩ ↦ by
    obtain ⟨x, hxS⟩ := hP.nonempty_of_mem hSP
    have hxV : x ∈ V(G.restrict X) := by
      rw [vertexSet_restrict]; exact hP.subset_vertexSet hSP hxS
    let C : (G.restrict X).ConnectedComponent := (G.restrict X).connectedComponentOf x hxV
    refine ⟨C, Subtype.ext ?_⟩
    exact hP.eq_of_mem (hC_sub C).choose_spec.1 hSP
      ((hC_sub C).choose_spec.2 (mem_vertexSet_connectedComponentOf_self hxV)) hxS
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  rw [ncard_def, componentCount_def]
  exact Nat.card_le_card_of_surjective φ hsurj

end VertexPartitions

/-! ### Graphic Matroid Subset Rank and the Nash–Williams–Tutte Tree-Packing Theorem -/

section NashWilliamsTutte

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- When `V(G)` is finite, the subset rank of any `X : Set β` in `G.cycleMatroid` equals
`V(G).ncard - (G.restrict X).componentCount`. -/
theorem cycleMatroid_rk_eq [Finite V(G)] (X : Set β) :
    G.cycleMatroid.rk X = V(G).ncard - (G.restrict X).componentCount := by
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hres := (G.restrict X).cycleMatroid_rank_eq
  rw [vertexSet_restrict, G.cycleMatroid_restrict_eq_restrict_inter X] at hres
  have hrk : (G.cycleMatroid ↾ (E(G) ∩ X)).rank = G.cycleMatroid.rk X := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl,
      inter_comm, ← G.cycleMatroid_ground, Matroid.rk_inter_ground]
  rw [← hrk, hres]

/-- For a connected finite-vertex multigraph `G`, the corank of any edge set `X : Set β` in
`G.cycleMatroid` equals `(G.restrict X).componentCount - 1`. -/
theorem Connected.cycleMatroid_rank_sub_rk_eq [Finite V(G)] (hG : G.Connected) (X : Set β) :
    G.cycleMatroid.rank - G.cycleMatroid.rk X = (G.restrict X).componentCount - 1 := by
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  have hle : (G.restrict X).componentCount ≤ V(G).ncard := by
    simpa [vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
  have hpos : 1 ≤ (G.restrict X).componentCount := by
    have hne : (G.restrict X).componentCount ≠ 0 :=
      (componentCount_eq_zero_iff).not.mpr (by simpa using hG.nonempty.ne_empty)
    omega
  rw [G.cycleMatroid_rank_eq, componentCount_eq_one_iff.mpr hG, G.cycleMatroid_rk_eq X]
  omega

/-- **Nash–Williams–Tutte Tree-Packing Theorem**: a finite nonempty multigraph `G` contains `d`
pairwise edge-disjoint spanning trees if and only if for every vertex partition `P` of `G`, the
number of edges crossing `P` is at least `d * (P.ncard - 1)`. -/
theorem exists_pairwiseDisjoint_isSpanningTree_iff [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (d : ℕ) :
    (∃ Ts : Fin d → Set β,
      (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧ Pairwise (Disjoint on Ts)) ↔
      ∀ P : Set (Set α), G.IsVertexPartition P →
        d * (P.ncard - 1) ≤ (G.crossPartitionEdgeSet P).ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ _ _ ↦ by simp, fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  constructor
  · rintro ⟨Ts, hTs, hdisj⟩ P hP
    have hG : G.Connected := (hTs ⟨0, hd⟩).2.connected
    have hpack := (Matroid.exists_pairwiseDisjoint_isBase_iff G.cycleMatroid d).mp
      ⟨Ts, fun i ↦ hG.cycleMatroid_isBase_iff.mpr (hTs i), hdisj⟩
    let X : Set β := E(G) \ G.crossPartitionEdgeSet P
    have hXE : X ⊆ E(G) := sdiff_subset
    have hsdiff : E(G) \ X = G.crossPartitionEdgeSet P :=
      sdiff_sdiff_eq_self (G.crossPartitionEdgeSet_subset_edgeSet P)
    have hXpack := hpack X (by rw [cycleMatroid_ground]; exact hXE)
    rw [cycleMatroid_ground, hsdiff, hG.cycleMatroid_rank_sub_rk_eq X] at hXpack
    have hP_le := hP.ncard_le_componentCount_restrict_sdiff_crossPartitionEdgeSet
    exact (Nat.mul_le_mul_left d (Nat.sub_le_sub_right hP_le 1)).trans hXpack
  · intro hpart
    have hG : G.Connected := by
      have hc := hpart G.componentPartition G.isVertexPartition_componentPartition
      rw [G.ncard_componentPartition, G.crossPartitionEdgeSet_componentPartition_eq_empty,
        ncard_empty] at hc
      have hne0 : G.componentCount ≠ 0 := componentCount_eq_zero_iff.not.mpr hV.ne_empty
      have hsub0 : G.componentCount - 1 = 0 :=
        (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hc)).resolve_left hd.ne'
      exact componentCount_eq_one_iff.mp (by omega)
    have hbase_cond : ∀ X ⊆ G.cycleMatroid.E,
        d * (G.cycleMatroid.rank - G.cycleMatroid.rk X) ≤ (G.cycleMatroid.E \ X).ncard := by
      intro X _
      rw [cycleMatroid_ground, hG.cycleMatroid_rank_sub_rk_eq X]
      have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
      have hP : G.IsVertexPartition (G.restrict X).componentPartition :=
        (G.restrict X).isVertexPartition_componentPartition.of_vertexSet_eq (vertexSet_restrict G X)
      have hPc := hpart _ hP
      rw [(G.restrict X).ncard_componentPartition] at hPc
      exact hPc.trans (ncard_le_ncard
        (G.crossPartitionEdgeSet_restrict_componentPartition_subset X) (Set.toFinite E(G)).sdiff)
    obtain ⟨Ts, hTs, hdisj⟩ := (Matroid.exists_pairwiseDisjoint_isBase_iff G.cycleMatroid d).mpr
      hbase_cond
    exact ⟨Ts, fun i ↦ hG.cycleMatroid_isBase_iff.mp (hTs i), hdisj⟩

/-- Indexed-partition form of the **Nash–Williams–Tutte Tree-Packing Theorem**, quantifying over
all `Fin r`-indexed vertex partitions of `G`. -/
theorem exists_pairwiseDisjoint_isSpanningTree_iff_fin [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (d : ℕ) :
    (∃ Ts : Fin d → Set β,
      (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧ Pairwise (Disjoint on Ts)) ↔
      ∀ (r : ℕ) (P : Fin r → Set α),
        Pairwise (Disjoint on P) → (∀ i, (P i).Nonempty) → (⋃ i, P i) = V(G) →
          d * (r - 1) ≤ (G.crossPartitionEdgeSet (range P)).ncard := by
  rw [G.exists_pairwiseDisjoint_isSpanningTree_iff hV d]
  refine ⟨fun h r P hdisj hne hcov ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨hPr, hcard⟩ := isVertexPartition_range_fin (G := G) hdisj hne hcov
    have h' := h (range P) hPr
    rwa [hcard] at h'
  · have _ : Finite P := hP.finite.to_subtype
    let e : Fin P.ncard ≃ P :=
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq P)).symm
    let Q : Fin P.ncard → Set α := fun i ↦ (e i).val
    have hQrange : range Q = P := by
      ext S
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [Q]⟩⟩
    have hQdisj : Pairwise (Disjoint on Q) := fun i j hij ↦
      hP.pairwiseDisjoint (e i).property (e j).property fun h ↦ hij (e.injective (Subtype.ext h))
    have hQne : ∀ i, (Q i).Nonempty := fun i ↦ hP.nonempty_of_mem (e i).property
    have hQcov : (⋃ i, Q i) = V(G) := by rw [← sUnion_range, hQrange, hP.sUnion_eq]
    simpa [hQrange] using h P.ncard Q hQdisj hQne hQcov

/-- Non-vacuity and non-tautology witness for `Graph.IsVertexPartition`: on any nontrivial vertex
type `α`, there exist a nontrivial multigraph `G` and families `P, Q` with `G.IsVertexPartition P`
and `¬ G.IsVertexPartition Q`. -/
theorem exists_isVertexPartition_and_not (α : Type u) (β : Type v) [Nontrivial α] :
    ∃ (G : Graph α β) (P Q : Set (Set α)),
      V(G).Nontrivial ∧ G.IsVertexPartition P ∧ ¬ G.IsVertexPartition Q := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  let G : Graph α β := Graph.noEdge {u, v} β
  refine ⟨G, {{u}, {v}}, {{u}}, ⟨u, by simp [G], v, by simp [G], huv⟩, ?_, fun hQ ↦ ?_⟩
  · have hpair : ({({u} : Set α), {v}} : Set (Set α)) = singleton '' V(G) := by
      ext S; simp [G]
    rw [hpair]; exact G.isVertexPartition_singletons
  · have hv : v ∈ ⋃₀ ({({u} : Set α)} : Set (Set α)) := by rw [hQ.sUnion_eq]; simp [G]
    simp only [sUnion_singleton, mem_singleton_iff] at hv
    exact huv hv.symm

/-- Positive tree-packing witness: on any nontrivial vertex and edge types, the two-edge banana
multigraph `Graph.banana u v {e₁, e₂}` (`u ≠ v`, `e₁ ≠ e₂`) admits two pairwise edge-disjoint
spanning trees. -/
theorem exists_two_disjoint_isSpanningTree_banana (α : Type u) (β : Type v) [Nontrivial α]
    [Nontrivial β] :
    ∃ (G : Graph α β) (_ : Finite V(G)) (_ : Finite E(G)) (Ts : Fin 2 → Set β),
      V(G).Nontrivial ∧
        (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧ Pairwise (Disjoint on Ts) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨e₁, e₂, he₁₂⟩ := exists_pair_ne β
  let G : Graph α β := Graph.banana u v {e₁, e₂}
  have hVfin : Finite V(G) := by
    rw [vertexSet_banana]; exact ((finite_singleton v).insert u).to_subtype
  have hEfin : Finite E(G) := by
    rw [edgeSet_banana]; exact ((finite_singleton e₂).insert e₁).to_subtype
  let Ts : Fin 2 → Set β := fun i ↦ if i = 0 then {e₁} else {e₂}
  refine ⟨G, hVfin, hEfin, Ts, ⟨u, by simp [G], v, by simp [G], huv⟩, ?_, ?_⟩
  · intro i
    have hsub : Ts i ⊆ E(G) := by
      dsimp [Ts]; split_ifs <;> simp [G]
    refine ⟨hsub, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph (Ts i), ?_⟩⟩
    have hres : G.restrict (Ts i) = Graph.banana u v (Ts i) := by
      refine Graph.ext (by simp [G]) fun f x y ↦ ?_
      simp only [restrict_isLink, G, banana_isLink]
      exact ⟨fun ⟨hfT, _, hxy⟩ ↦ ⟨hfT, hxy⟩, fun ⟨hfT, hxy⟩ ↦ ⟨hfT, hsub hfT, hxy⟩⟩
    rw [hres]
    dsimp [Ts]
    split_ifs <;> exact isTree_banana_singleton huv _
  · intro i j hij
    dsimp [Ts, onFun]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact disjoint_singleton.mpr he₁₂
    · exact disjoint_singleton.mpr he₁₂.symm
    · exact (hij (by omega : i = j)).elim

/-- Negative tree-packing witness: on two distinct vertices `u ≠ v` joined by a single edge `e`,
`Graph.banana u v {e}` does not admit two pairwise edge-disjoint spanning trees. -/
theorem not_exists_two_disjoint_isSpanningTree_banana_singleton {u v : α} (huv : u ≠ v) (e : β) :
    ¬ ∃ Ts : Fin 2 → Set β,
      (∀ i, Ts i ⊆ E(Graph.banana u v {e}) ∧
        ((Graph.banana u v {e}).restrict (Ts i)).IsSpanningTree (Graph.banana u v {e})) ∧
      Pairwise (Disjoint on Ts) := by
  let G : Graph α β := Graph.banana u v {e}
  have _ : Finite V(G) := by
    rw [vertexSet_banana]; exact ((finite_singleton v).insert u).to_subtype
  have _ : Finite E(G) := by
    rw [edgeSet_banana]; exact (finite_singleton e).to_subtype
  intro h
  have hpart := (G.exists_pairwiseDisjoint_isSpanningTree_iff ⟨u, by simp [G]⟩ 2).mp h
  let P : Set (Set α) := (singleton : α → Set α) '' V(G)
  have hsingle := hpart P G.isVertexPartition_singletons
  have hPcard : P.ncard = 2 := by
    rw [ncard_image_of_injective _ singleton_injective, vertexSet_banana, ncard_pair huv]
  have hcross_le : (G.crossPartitionEdgeSet P).ncard ≤ 1 := by
    refine (ncard_le_ncard (G.crossPartitionEdgeSet_subset_edgeSet P) (Set.toFinite E(G))).trans_eq
      ?_
    rw [edgeSet_banana, ncard_singleton]
  omega

end NashWilliamsTutte

/-! ### Oriented Incidence Matrices and Reduced Incidence Matrices -/

namespace Orientation

section IncidenceMatrix

variable {α : Type u} {β : Type v} {G H : Graph α β} {R S : Type*}

/-- The oriented vertex--edge incidence matrix of a multigraph orientation `o : G.Orientation`
over a ring `R`: entry `(w, e)` equals `1` if `w` is the tail of `e` (and not its head), `-1` if
`w` is the head of `e` (and not its tail), and `0` otherwise (in particular, `0` on loops). -/
noncomputable def incidenceMatrix (o : G.Orientation) (R : Type*) [Ring R] :
    Matrix V(G) E(G) R :=
  Matrix.of fun w e ↦
    @ite R (o.tail e = w) (Classical.propDecidable _) 1 0 -
      @ite R (o.head e = w) (Classical.propDecidable _) 1 0

/-- Unfolding characterization of `Graph.Orientation.incidenceMatrix`. -/
theorem incidenceMatrix_def (o : G.Orientation) (R : Type*) [Ring R] :
    o.incidenceMatrix R =
      Matrix.of fun w e ↦
        @ite R (o.tail e = w) (Classical.propDecidable _) 1 0 -
          @ite R (o.head e = w) (Classical.propDecidable _) 1 0 := by
  rw [incidenceMatrix]

/-- Entrywise `if`-`then`-`else` evaluation of `o.incidenceMatrix R` when `[DecidableEq α]`. -/
theorem incidenceMatrix_apply [Ring R] [DecidableEq α] (o : G.Orientation) (w : V(G)) (e : E(G)) :
    o.incidenceMatrix R w e = (if o.tail e = w then (1 : R) else 0) -
      (if o.head e = w then (1 : R) else 0) := by
  rw [incidenceMatrix_def, Matrix.of_apply]
  congr 1 <;> split_ifs <;> rfl

/-- If an edge `e` has equal tail and head (i.e. is a loop), its column in `o.incidenceMatrix R`
vanishes identically. -/
theorem incidenceMatrix_apply_of_tail_eq_head [Ring R] (o : G.Orientation) {e : E(G)}
    (h : o.tail e = o.head e) (w : V(G)) : o.incidenceMatrix R w e = 0 := by
  classical
  rw [incidenceMatrix_apply, h, sub_self]

/-- Every loop column of `o.incidenceMatrix R` vanishes identically. -/
theorem incidenceMatrix_apply_of_isLoopAt [Ring R] (o : G.Orientation) {e : E(G)} {x : α}
    (hl : G.IsLoopAt e.val x) (w : V(G)) : o.incidenceMatrix R w e = 0 := by
  have hl' : G.IsLink e.val x x := isLink_self_iff.mpr hl
  have hx : x = (o.tail e).val := by
    rcases hl'.eq_and_eq_or_eq_and_eq (o.isLink e) with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h
  exact o.incidenceMatrix_apply_of_tail_eq_head
    ((o.tail_eq_head_iff_isLoopAt e).mpr (hx ▸ hl)) w

/-- For a nonloop edge (`o.tail e ≠ o.head e`), entry `(o.tail e, e)` of `o.incidenceMatrix R`
equals `1`. -/
theorem incidenceMatrix_apply_tail_of_ne [Ring R] (o : G.Orientation) {e : E(G)}
    (h : o.tail e ≠ o.head e) : o.incidenceMatrix R (o.tail e) e = 1 := by
  classical
  simp [incidenceMatrix_apply, h.symm]

/-- For a nonloop edge (`o.tail e ≠ o.head e`), entry `(o.head e, e)` of `o.incidenceMatrix R`
equals `-1`. -/
theorem incidenceMatrix_apply_head_of_ne [Ring R] (o : G.Orientation) {e : E(G)}
    (h : o.tail e ≠ o.head e) : o.incidenceMatrix R (o.head e) e = -1 := by
  classical
  simp [incidenceMatrix_apply, h]

/-- On a loopless multigraph, entry `(o.tail e, e)` of `o.incidenceMatrix R` equals `1`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_tail [Ring R] [G.Loopless] (o : G.Orientation) (e : E(G)) :
    o.incidenceMatrix R (o.tail e) e = 1 :=
  o.incidenceMatrix_apply_tail_of_ne fun h ↦
    G.not_isLoopAt e.val (o.tail e).val ((o.tail_eq_head_iff_isLoopAt e).mp h)

/-- On a loopless multigraph, entry `(o.head e, e)` of `o.incidenceMatrix R` equals `-1`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_head [Ring R] [G.Loopless] (o : G.Orientation) (e : E(G)) :
    o.incidenceMatrix R (o.head e) e = -1 :=
  o.incidenceMatrix_apply_head_of_ne fun h ↦
    G.not_isLoopAt e.val (o.tail e).val ((o.tail_eq_head_iff_isLoopAt e).mp h)

/-- If `w` is neither the tail nor the head of `e`, entry `(w, e)` of `o.incidenceMatrix R`
is `0`. -/
theorem incidenceMatrix_apply_of_ne [Ring R] (o : G.Orientation) {w : V(G)} {e : E(G)}
    (ht : o.tail e ≠ w) (hh : o.head e ≠ w) : o.incidenceMatrix R w e = 0 := by
  classical
  simp [incidenceMatrix_apply, ht, hh]

/-- If `e` is not incident with `w`, entry `(w, e)` of `o.incidenceMatrix R` is `0`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_of_not_inc [Ring R] (o : G.Orientation) {w : V(G)} {e : E(G)}
    (h : ¬ G.Inc e.val w.val) : o.incidenceMatrix R w e = 0 :=
  o.incidenceMatrix_apply_of_ne (fun ht ↦ h (ht ▸ o.tail_inc e)) (fun hh ↦ h (hh ▸ o.head_inc e))

/-- Reversing an orientation negates its incidence matrix. -/
@[simp]
theorem incidenceMatrix_reverse [Ring R] (o : G.Orientation) :
    o.reverse.incidenceMatrix R = -o.incidenceMatrix R := by
  classical
  ext w e
  simp only [Matrix.neg_apply, incidenceMatrix_apply, reverse_tail, reverse_head, neg_sub]

/-- Functoriality of `Graph.Orientation.incidenceMatrix` along ring homomorphisms. -/
@[simp, grind =]
theorem map_incidenceMatrix [Ring R] [Ring S] (o : G.Orientation) (f : R →+* S) :
    (o.incidenceMatrix R).map f = o.incidenceMatrix S := by
  classical
  ext w e
  simp only [Matrix.map_apply, incidenceMatrix_apply, map_sub]
  congr 1 <;> split_ifs <;> simp

/-- Every column of `o.incidenceMatrix R` sums to `0`. -/
@[simp]
theorem sum_incidenceMatrix_col [Ring R] [Fintype V(G)] (o : G.Orientation) (e : E(G)) :
    ∑ w : V(G), o.incidenceMatrix R w e = 0 := by
  classical
  simp_rw [incidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sub_self]

/-- Left multiplication of `o.incidenceMatrix R` by a vertex potential `f : V(G) → R` evaluates the
discrete coboundary `f (o.tail e) - f (o.head e)` on each edge `e`. -/
@[simp]
theorem vecMul_incidenceMatrix_apply [Ring R] [Fintype V(G)] (o : G.Orientation) (f : V(G) → R)
    (e : E(G)) : (f ᵥ* o.incidenceMatrix R) e = f (o.tail e) - f (o.head e) := by
  classical
  simp only [vecMul, dotProduct, incidenceMatrix_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Right multiplication of `o.incidenceMatrix R` by an edge flow `x : E(G) → R` evaluates the net
outflow minus inflow at each vertex `w`. -/
theorem incidenceMatrix_mulVec_apply [Ring R] [Fintype E(G)] [DecidableEq α] (o : G.Orientation)
    (x : E(G) → R) (w : V(G)) :
    (o.incidenceMatrix R *ᵥ x) w =
      (∑ e : E(G) with o.tail e = w, x e) - ∑ e : E(G) with o.head e = w, x e := by
  simp only [mulVec, dotProduct, incidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Restricting an orientation to a subgraph `H ≤ G` restricts its incidence matrix to `V(H)` and
`E(H)`. -/
@[simp]
theorem incidenceMatrix_restrict_apply [Ring R] (o : G.Orientation) (h : H ≤ G) (w : V(H))
    (e : E(H)) :
    (o.restrict h).incidenceMatrix R w e =
      o.incidenceMatrix R (inclusion h.vertexSet_mono w) (inclusion h.edgeSet_mono e) := by
  classical
  simp only [incidenceMatrix_apply, Subtype.ext_iff, coe_restrict_tail, coe_restrict_head]

/-- The rooted reduced incidence matrix of a multigraph orientation `o : G.Orientation` with
respect to a root vertex `root : V(G)`, obtained by deleting the row indexed by `root`. -/
noncomputable def reducedIncidenceMatrix (o : G.Orientation) (root : V(G)) (R : Type*) [Ring R] :
    Matrix {v : V(G) // v ≠ root} E(G) R :=
  (o.incidenceMatrix R).submatrix Subtype.val id

/-- Unfolding characterization of `Graph.Orientation.reducedIncidenceMatrix`. -/
theorem reducedIncidenceMatrix_def (o : G.Orientation) (root : V(G)) (R : Type*) [Ring R] :
    o.reducedIncidenceMatrix root R = (o.incidenceMatrix R).submatrix Subtype.val id := by
  rw [reducedIncidenceMatrix]

/-- Entrywise evaluation of `Graph.Orientation.reducedIncidenceMatrix`. -/
@[simp, grind =]
theorem reducedIncidenceMatrix_apply [Ring R] (o : G.Orientation) (root : V(G))
    (v : {v : V(G) // v ≠ root}) (e : E(G)) :
    o.reducedIncidenceMatrix root R v e = o.incidenceMatrix R v.val e := by
  rw [reducedIncidenceMatrix_def]; rfl

/-- Reversing an orientation negates its reduced incidence matrix. -/
@[simp]
theorem reducedIncidenceMatrix_reverse [Ring R] (o : G.Orientation) (root : V(G)) :
    o.reverse.reducedIncidenceMatrix root R = -o.reducedIncidenceMatrix root R := by
  ext v e; simp

/-- Functoriality of `Graph.Orientation.reducedIncidenceMatrix` along ring homomorphisms. -/
@[simp, grind =]
theorem map_reducedIncidenceMatrix [Ring R] [Ring S] (o : G.Orientation) (root : V(G))
    (f : R →+* S) :
    (o.reducedIncidenceMatrix root R).map f = o.reducedIncidenceMatrix root S := by
  ext v e; simp [← o.map_incidenceMatrix f]

/-- Restricting an orientation to a subgraph `H ≤ G` containing `root` restricts its reduced
incidence matrix accordingly. -/
theorem reducedIncidenceMatrix_restrict_apply [Ring R] (o : G.Orientation) (h : H ≤ G)
    (root : V(H)) (v : {v : V(H) // v ≠ root}) (e : E(H)) :
    (o.restrict h).reducedIncidenceMatrix root R v e =
      o.reducedIncidenceMatrix (inclusion h.vertexSet_mono root) R
        ⟨inclusion h.vertexSet_mono v.val, fun hv ↦ v.property
            (inclusion_injective h.vertexSet_mono hv)⟩
        (inclusion h.edgeSet_mono e) := by
  simp [reducedIncidenceMatrix_apply]

end IncidenceMatrix

end Orientation

/-! ### Unimodularity of Reduced Incidence Matrices of Finite Trees -/

section TreeUnimodularity

variable {α : Type u} {β : Type v} {R : Type*}

/-- In any finite tree `T`, the non-root vertices `{v : V(T) // v ≠ root}` and edges `E(T)` have
the same cardinality. -/
theorem IsTree.card_ne_root_eq_card_edgeSet {T : Graph α β} [Fintype V(T)] [Fintype E(T)]
    [DecidableEq α] (hT : T.IsTree) (root : V(T)) :
    Fintype.card {v : V(T) // v ≠ root} = Fintype.card E(T) := by
  have hcard := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [ncard_eq_toFinset_card', Set.toFinset_card, ncard_eq_toFinset_card', Set.toFinset_card]
    at hcard
  have hne : Fintype.card {v : V(T) // v ≠ root} = Fintype.card V(T) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

private theorem det_eq_mul_det_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (u : ι) (hu : ∀ j, j ≠ u → M u j = 0) :
    M.det = M u u * (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).det := by
  let k : ℕ := Fintype.card {x : ι // x ≠ u}
  let ψ : Fin k ≃ {x : ι // x ≠ u} := (Fintype.equivFin {x : ι // x ≠ u}).symm
  let φ : Fin (k + 1) ≃ ι :=
    (finSuccEquiv' (0 : Fin (k + 1))).trans ((Equiv.optionCongr ψ).trans (Equiv.optionSubtypeNe u))
  have hφ0 : φ 0 = u := by simp [φ]
  have hφsucc : ∀ i : Fin k, φ i.succ = (ψ i).val := fun i ↦ by
    dsimp [φ]
    rw [← Fin.succAbove_zero, finSuccEquiv'_succAbove]
    rfl
  rw [← Matrix.det_submatrix_equiv_self φ M, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · have hsub : (M.submatrix φ φ).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
        (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).submatrix ψ ψ := by
      ext i j
      simp [hφsucc]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, hφ0, hsub,
      Matrix.det_submatrix_equiv_self ψ]
  · intro j _ hj
    have hne : φ j ≠ u := hφ0 ▸ φ.injective.ne hj
    simp [hφ0, hu (φ j) hne]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private theorem edgeSet_deleteVerts_singleton_of_isLeaf {T : Graph α β} {u : α} {e₀ : β}
    (huniq : ∀ f, T.Inc f u ↔ f = e₀) :
    E(T.deleteVerts {u}) = E(T) \ {e₀} := by
  ext f
  simp only [edgeSet_deleteVerts, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    refine ⟨hxy.edge_mem, fun hfe ↦ ?_⟩
    have hinc : T.Inc f u := (huniq f).mpr hfe
    rcases hinc.eq_or_eq_of_isLink hxy with rfl | rfl
    · exact hx rfl
    · exact hy rfl
  · rintro ⟨hfE, hfe⟩
    obtain ⟨x, y, hxy⟩ := T.exists_isLink_of_mem_edgeSet hfE
    have hnot_inc : ¬ T.Inc f u := fun h ↦ hfe ((huniq f).mp h)
    exact ⟨x, y, hxy, fun hxu ↦ hnot_inc (hxu ▸ hxy.inc_left),
      fun hyu ↦ hnot_inc (hyu ▸ hxy.inc_right)⟩

private theorem det_reducedIncidenceMatrix_int_aux :
    ∀ (n : ℕ) {T : Graph α β} [Fintype V(T)] [DecidableEq α],
      Fintype.card V(T) = n → T.IsTree → ∀ (o : T.Orientation) (root : V(T))
      (e : {v : V(T) // v ≠ root} ≃ E(T)),
        ((o.reducedIncidenceMatrix root ℤ).submatrix id e).det = 1 ∨
          ((o.reducedIncidenceMatrix root ℤ).submatrix id e).det = -1
  | 0, T, _, _, hcard, hT, _, _, _ => by
    obtain ⟨v, hv⟩ := hT.nonempty
    have hpos : 0 < Fintype.card V(T) := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    omega
  | 1, T, _, _, hcard, _, _, root, _ => by
    have _ : IsEmpty {v : V(T) // v ≠ root} := by
      refine ⟨fun ⟨v, hv⟩ ↦ hv ?_⟩
      have _ : Subsingleton V(T) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim v root
    exact Or.inl Matrix.det_isEmpty
  | m + 2, T, _, _, hcard, hT, o, root, e => by
    classical
    have _ : T.Loopless := hT.loopless
    have hVncard : 2 ≤ V(T).ncard := by
      rw [ncard_eq_toFinset_card', Set.toFinset_card]; omega
    obtain ⟨u₁, u₂, hu₁₂, hleaf₁, hleaf₂⟩ := hT.exists_ne_isLeaf hVncard
    have hex_leaf : ∃ u, T.IsLeaf u ∧ u ≠ root.val := by
      by_cases h1 : u₁ = root.val
      · exact ⟨u₂, hleaf₂, fun h2 ↦ hu₁₂ (h1.trans h2.symm)⟩
      · exact ⟨u₁, hleaf₁, h1⟩
    obtain ⟨u, hu_leaf, hu_ne⟩ := hex_leaf
    let u' : {v : V(T) // v ≠ root} :=
      ⟨⟨u, hu_leaf.vertex_mem⟩, fun h ↦ hu_ne (congrArg Subtype.val h)⟩
    obtain ⟨⟨e₀, he₀_inc, he₀_uniq⟩, _⟩ := isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hu_leaf
    have huniq_iff : ∀ f, T.Inc f u ↔ f = e₀ := fun f ↦
      ⟨he₀_uniq f, fun h ↦ h ▸ he₀_inc⟩
    let e₀' : E(T) := ⟨e₀, he₀_inc.edge_mem⟩
    let σ : Equiv.Perm {v : V(T) // v ≠ root} := Equiv.swap u' (e.symm e₀')
    let e₁ : {v : V(T) // v ≠ root} ≃ E(T) := σ.trans e
    have he₁_u' : e₁ u' = e₀' := by simp [e₁, σ]
    let M : Matrix {v : V(T) // v ≠ root} {v : V(T) // v ≠ root} ℤ :=
      (o.reducedIncidenceMatrix root ℤ).submatrix id e₁
    have hM_perm : M = ((o.reducedIncidenceMatrix root ℤ).submatrix id e).submatrix id σ := by
      ext i j; rfl
    have hdet_rel : M.det = (Equiv.Perm.sign σ : ℤ) *
        ((o.reducedIncidenceMatrix root ℤ).submatrix id e).det := by
      simpa [hM_perm] using Matrix.det_permute' σ ((o.reducedIncidenceMatrix root ℤ).submatrix id e)
    have hrow_zero : ∀ j : {v : V(T) // v ≠ root}, j ≠ u' → M u' j = 0 := fun j hj ↦ by
      have hne_e : e₁ j ≠ e₀' := he₁_u' ▸ e₁.injective.ne hj
      have hnot_inc : ¬ T.Inc (e₁ j).val u := fun h ↦ hne_e (Subtype.ext (he₀_uniq _ h))
      exact o.incidenceMatrix_apply_of_not_inc hnot_inc
    have hdiag : M u' u' = 1 ∨ M u' u' = -1 := by
      change o.incidenceMatrix ℤ u'.val (e₁ u') = 1 ∨ o.incidenceMatrix ℤ u'.val (e₁ u') = -1
      rw [he₁_u']
      rcases he₀_inc.eq_or_eq_of_isLink (o.isLink e₀') with ht | hh
      · left
        have hEq : u'.val = o.tail e₀' := Subtype.ext ht
        rw [hEq, o.incidenceMatrix_apply_tail]
      · right
        have hEq : u'.val = o.head e₀' := Subtype.ext hh
        rw [hEq, o.incidenceMatrix_apply_head]
    have hdet_exp := det_eq_mul_det_submatrix_ne M u' hrow_zero
    let T' : Graph α β := T.deleteVerts {u}
    have hT' : T'.IsTree :=
      hT.isTree_deleteVerts_singleton_of_isLeaf hu_leaf ⟨root.val, root.property, hu_ne.symm⟩
    have hT'V : V(T') = V(T) \ {u} := vertexSet_deleteVerts T {u}
    have hT'E : E(T') = E(T) \ {e₀} := edgeSet_deleteVerts_singleton_of_isLeaf huniq_iff
    have _ : Fintype V(T') :=
      ((Set.toFinite V(T)).subset (hT'V.symm ▸ sdiff_subset)).fintype
    have hT'card : Fintype.card V(T') = m + 1 := by
      have hnc := ncard_sdiff_singleton_add_one hu_leaf.vertex_mem (Set.toFinite V(T))
      rw [← hT'V, ncard_eq_toFinset_card', Set.toFinset_card,
        ncard_eq_toFinset_card', Set.toFinset_card] at hnc
      omega
    let root' : V(T') := ⟨root.val, hT'V.symm ▸ ⟨root.property, hu_ne.symm⟩⟩
    let o' : T'.Orientation := o.restrict deleteVerts_le
    let α_v : {x : {v : V(T) // v ≠ root} // x ≠ u'} ≃ {v : V(T') // v ≠ root'} :=
      { toFun := fun x ↦
          ⟨⟨x.val.val.val, (Set.ext_iff.mp hT'V x.val.val.val).mpr ⟨x.val.val.property, fun hxu ↦
              x.property (Subtype.ext (Subtype.ext (mem_singleton_iff.mp hxu)))⟩⟩,
           fun h ↦ x.val.property (Subtype.ext (congrArg (Subtype.val : V(T') → α) h))⟩
        invFun := fun y ↦
          ⟨⟨⟨y.val.val, ((Set.ext_iff.mp hT'V y.val.val).mp y.val.property).1⟩,
            fun h ↦ y.property (Subtype.ext (congrArg (Subtype.val : V(T) → α) h))⟩,
           fun h ↦ ((Set.ext_iff.mp hT'V y.val.val).mp y.val.property).2
              (mem_singleton_iff.mpr (congrArg (fun z : {v : V(T) // v ≠ root} ↦ z.val.val) h))⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let e' : {v : V(T') // v ≠ root'} ≃ E(T') :=
      { toFun := fun y ↦
          ⟨(e₁ (α_v.symm y).val).val, (Set.ext_iff.mp hT'E _).mpr ⟨(e₁
              (α_v.symm y).val).property, fun hfe ↦
            (α_v.symm y).property (e₁.injective (he₁_u'.symm ▸ Subtype.ext
                (mem_singleton_iff.mp hfe)))⟩⟩
        invFun := fun f ↦
          α_v ⟨e₁.symm ⟨f.val, ((Set.ext_iff.mp hT'E f.val).mp f.property).1⟩, fun h ↦
            ((Set.ext_iff.mp hT'E f.val).mp f.property).2 (mem_singleton_iff.mpr
                (congrArg Subtype.val
              (by simpa [he₁_u'] using e₁.symm_apply_eq.mp h)))⟩
        left_inv := fun y ↦ by
          apply α_v.symm.injective
          apply Subtype.ext
          simp
        right_inv := fun f ↦ by
          apply Subtype.ext
          simp }
    have hsub_eq :
        M.submatrix (Subtype.val : {x : {v : V(T) // v ≠ root} // x ≠ u'} → _) Subtype.val =
          ((o'.reducedIncidenceMatrix root' ℤ).submatrix id e').submatrix α_v α_v := by
      ext x y
      change o.incidenceMatrix ℤ x.val.val (e₁ y.val) =
        (o.restrict deleteVerts_le).incidenceMatrix ℤ (α_v x).val (e' (α_v y))
      rw [o.incidenceMatrix_restrict_apply deleteVerts_le]
      have hv_eq : inclusion deleteVerts_le.vertexSet_mono (α_v x).val = x.val.val :=
          Subtype.ext rfl
      have he_eq : inclusion deleteVerts_le.edgeSet_mono (e' (α_v y)) = e₁ y.val :=
        Subtype.ext (by simp [e'])
      rw [hv_eq, he_eq]
    have hih := det_reducedIncidenceMatrix_int_aux (m + 1) hT'card hT' o' root' e'
    have hsub_det :
        (M.submatrix (Subtype.val : {x : {v : V(T) // v ≠ root} // x ≠ u'} → _) Subtype.val).det =
          ((o'.reducedIncidenceMatrix root' ℤ).submatrix id e').det := by
      rw [hsub_eq, Matrix.det_submatrix_equiv_self α_v]
    have hM_pm : M.det = 1 ∨ M.det = -1 := by
      rw [hdet_exp, hsub_det]
      rcases hdiag with h1 | h1 <;> rcases hih with h2 | h2 <;> simp [h1, h2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
    · rw [hsign, Units.val_one, one_mul] at hdet_rel
      exact hdet_rel ▸ hM_pm
    · rw [hsign, Units.val_neg, Units.val_one, neg_one_mul] at hdet_rel
      rcases hM_pm with h1 | h1
      · right; omega
      · left; omega

namespace Orientation

/-- **Unimodularity of Reduced Incidence Matrices of Finite Trees**: for any finite tree `T`,
orientation `o : T.Orientation`, root `root : V(T)`, edge bijection
`e : {v : V(T) // v ≠ root} ≃ E(T)`, and commutative ring `R`, the determinant of the square
reduced incidence matrix `(o.reducedIncidenceMatrix root R).submatrix id e` equals `1` or `-1`. -/
theorem det_reducedIncidenceMatrix_eq_one_or_neg_one {T : Graph α β} [Fintype V(T)]
    [DecidableEq α] [CommRing R] (hT : T.IsTree) (o : T.Orientation) (root : V(T))
    (e : {v : V(T) // v ≠ root} ≃ E(T)) :
    ((o.reducedIncidenceMatrix root R).submatrix id e).det = 1 ∨
      ((o.reducedIncidenceMatrix root R).submatrix id e).det = -1 := by
  have hZ := det_reducedIncidenceMatrix_int_aux (Fintype.card V(T)) rfl hT o root e
  have hmap : (Int.castRingHom R).mapMatrix ((o.reducedIncidenceMatrix root ℤ).submatrix id e) =
      (o.reducedIncidenceMatrix root R).submatrix id e := by
    ext v w
    change (Int.castRingHom R) (o.reducedIncidenceMatrix root ℤ v (e w)) =
      o.reducedIncidenceMatrix root R v (e w)
    rw [← o.map_reducedIncidenceMatrix root (Int.castRingHom R), Matrix.map_apply]
  have hdet := (Int.castRingHom R).map_det ((o.reducedIncidenceMatrix root ℤ).submatrix id e)
  rw [hmap] at hdet
  rcases hZ with h1 | h1
  · left; rw [← hdet, h1, map_one]
  · right; rw [← hdet, h1, map_neg, map_one]

/-- Over `ℤ`, the square reduced incidence matrix of any oriented finite tree has absolute
determinant `1`. -/
theorem abs_det_reducedIncidenceMatrix_eq_one {T : Graph α β} [Fintype V(T)]
    [DecidableEq α] (hT : T.IsTree) (o : T.Orientation) (root : V(T))
    (e : {v : V(T) // v ≠ root} ≃ E(T)) :
    |((o.reducedIncidenceMatrix root ℤ).submatrix id e).det| = 1 := by
  rcases o.det_reducedIncidenceMatrix_eq_one_or_neg_one (R := ℤ) hT root e with h | h <;> simp [h]

/-- Over any commutative ring `R`, the square reduced incidence matrix of an oriented finite tree
has a unit determinant. -/
theorem isUnit_det_reducedIncidenceMatrix {T : Graph α β} [Fintype V(T)]
    [DecidableEq α] [CommRing R] (hT : T.IsTree) (o : T.Orientation) (root : V(T))
    (e : {v : V(T) // v ≠ root} ≃ E(T)) :
    IsUnit ((o.reducedIncidenceMatrix root R).submatrix id e).det := by
  rcases o.det_reducedIncidenceMatrix_eq_one_or_neg_one (R := R) hT root e with h | h
  · rw [h]; exact isUnit_one
  · rw [h]; exact isUnit_one.neg

/-- **Spanning-Tree Reduced Incidence Unimodularity**: given an oriented multigraph
`o : G.Orientation`, a finite spanning tree `T.IsSpanningTree G`, a root `root : V(T)`, and any
bijection `e : {v : V(T) // v ≠ root} ≃ E(T)`, the restricted reduced incidence matrix on `T` has
determinant `1` or `-1` over every commutative ring `R`. -/
theorem det_reducedIncidenceMatrix_eq_one_or_neg_one_of_isSpanningTree {G T : Graph α β}
    [Fintype V(T)] [DecidableEq α] [CommRing R] (hT : T.IsSpanningTree G)
    (o : G.Orientation) (root : V(T)) (e : {v : V(T) // v ≠ root} ≃ E(T)) :
    (((o.restrict hT.le).reducedIncidenceMatrix root R).submatrix id e).det = 1 ∨
      (((o.restrict hT.le).reducedIncidenceMatrix root R).submatrix id e).det = -1 :=
  (o.restrict hT.le).det_reducedIncidenceMatrix_eq_one_or_neg_one hT.isTree root e

/-- Positive witness for reduced incidence unimodularity: on any nontrivial vertex type `α` and
edge `e : β`, the single-edge tree `T = Graph.banana u v {e}` (`u ≠ v`) with any orientation and
root has `|det| = 1`. -/
theorem exists_abs_det_reducedIncidenceMatrix_eq_one (α : Type u) (β : Type v) [Nontrivial α]
    [DecidableEq α] [Nonempty β] :
    ∃ (T : Graph α β) (_ : Fintype V(T)) (o : T.Orientation) (root : V(T))
      (e : {v : V(T) // v ≠ root} ≃ E(T)),
      V(T).Nontrivial ∧ T.IsTree ∧
        |((o.reducedIncidenceMatrix root ℤ).submatrix id e).det| = 1 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨e₀⟩ := ‹Nonempty β›
  let T : Graph α β := Graph.banana u v {e₀}
  have hT : T.IsTree := isTree_banana_singleton huv e₀
  have _ : Finite V(T) := by
    rw [vertexSet_banana]; exact ((finite_singleton v).insert u).to_subtype
  have _ : Finite E(T) := by
    rw [edgeSet_banana]; exact (finite_singleton e₀).to_subtype
  let hVfin : Fintype V(T) := Fintype.ofFinite V(T)
  let _ : Fintype E(T) := Fintype.ofFinite E(T)
  let root : V(T) := ⟨u, by simp [T]⟩
  let o : T.Orientation := Orientation.ofEdgeEnds T
  let equivE : {w : V(T) // w ≠ root} ≃ E(T) :=
    Fintype.equivOfCardEq (hT.card_ne_root_eq_card_edgeSet root)
  exact ⟨T, hVfin, o, root, equivE, ⟨u, by simp [T], v, by simp [T], huv⟩, hT,
    o.abs_det_reducedIncidenceMatrix_eq_one hT root equivE⟩

/-- Hypothesis-sharpness witness for `T.IsTree`: on `Fin 3` vertices with two parallel edges
between `0` and `1` and an isolated vertex `2`, the graph has `|E| = 2 = |V| - 1` so its reduced
incidence matrix at root `2` is square (`2 × 2`), yet it is not a tree and its determinant is
`0`. -/
theorem exists_det_reducedIncidenceMatrix_eq_zero_of_not_isTree :
    ∃ (G : Graph (Fin 3) (Fin 2)) (_ : Fintype V(G)) (o : G.Orientation)
      (root : V(G)) (e : {v : V(G) // v ≠ root} ≃ E(G)),
      ¬ G.IsTree ∧ ((o.reducedIncidenceMatrix root ℤ).submatrix id e).det = 0 := by
  let G : Graph (Fin 3) (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun _ x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
        (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun _ ↦ ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, trivial⟩
      head := fun _ ↦ ⟨1, trivial⟩
      isLink := fun _ ↦ Or.inl ⟨rfl, rfl⟩ }
  let root : V(G) := ⟨2, trivial⟩
  let e : {v : V(G) // v ≠ root} ≃ E(G) :=
    { toFun := fun v ↦ if v.val.val = 0 then ⟨0, trivial⟩ else ⟨1, trivial⟩
      invFun := fun f ↦ if f.val = 0 then ⟨⟨0, trivial⟩, by decide⟩ else ⟨⟨1, trivial⟩, by decide⟩
      left_inv := fun ⟨⟨x, _⟩, hx⟩ ↦ by
        fin_cases x
        · rfl
        · rfl
        · exact (hx rfl).elim
      right_inv := fun ⟨f, _⟩ ↦ by
        fin_cases f <;> rfl }
  refine ⟨G, inferInstance, o, root, e, fun hT ↦ ?_, ?_⟩
  · have h01 : G.IsLink (0 : Fin 2) (0 : Fin 3) 1 := Or.inl ⟨rfl, rfl⟩
    have h11 : G.IsLink (1 : Fin 2) (0 : Fin 3) 1 := Or.inl ⟨rfl, rfl⟩
    have hEq := hT.simple.eq_of_isLink h01 h11
    exact absurd hEq (by decide)
  · have hcol : ∀ w : {v : V(G) // v ≠ root},
        ((o.reducedIncidenceMatrix root ℤ).submatrix id e) w ⟨⟨0, trivial⟩, by decide⟩ =
          ((o.reducedIncidenceMatrix root ℤ).submatrix id e) w ⟨⟨1, trivial⟩, by decide⟩ := by
      intro w
      simp [reducedIncidenceMatrix_apply, incidenceMatrix_apply, o]
    exact Matrix.det_zero_of_column_eq (i := ⟨⟨0, trivial⟩, by decide⟩)
      (j := ⟨⟨1, trivial⟩, by decide⟩) (by decide) hcol

end Orientation

end TreeUnimodularity

end Graph
