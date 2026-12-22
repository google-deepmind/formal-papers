/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Set Partitions, Self-Loop Closures, Edge Boundaries, and Submodularity

This module develops ordered finite-tuple set partitions, the self-loop closure $G^\circ$ of a
simple graph $G$, vertex edge boundaries $\delta_H(X)$ in multigraphs $H$, partition boundaries
$\delta_H(P)$ and widths $\mathrm{wd}_H(P) = |\delta_H(P)|$, and submodularity of edge-partition
width following Adler and Fluck (2024), formalized over universe-polymorphic carrier types under
standard Lean axioms:

1. **Self-loop closure $G^\circ$**: `SimpleGraph.PlacementCopRobber.loopClosure` adjoins every
   diagonal pair $s(v, v)$ as a self-loop to `G`, with characterizations of its vertex set, edge
   set, link relation, incidence, self-loops, adjacency, and spanning-subgraph embedding of
   `Graph.ofSimpleGraph G`.
2. **Vertex edge boundaries $\delta_H(X)$**: `SimpleGraph.PlacementCopRobber.edgeBoundary` collects
   all vertices incident both to an edge in $X$ and to an edge of $H$ outside $X$, with
   complementation, edge-set intersection, subgraph monotonicity, union/intersection/difference
   subadditivity, and exact evaluations on loop-only graphs and singleton edges in `loopClosure G`.
3. **Ordered finite-tuple set partitions**: `SimpleGraph.PlacementCopRobber.SetPartition` models an
   ordered tuple $(P_0, \dots, P_{k-1})$ of pairwise disjoint parts covering $A$ (allowing empty
   parts), together with `SetPartition.ofFintype`, `SetPartition.twoParts`, and the $F$-extension
   `SetPartition.extend` moving $F \cap A$ into part $i$ and removing $F$ from all other parts.
4. **Partition boundaries, width, and submodularity**:
   `SimpleGraph.PlacementCopRobber.partBoundary` and `SimpleGraph.PlacementCopRobber.partWidth`
   define $\delta_H(P) = \bigcup_i \delta_H(P_i)$ and $\mathrm{wd}_H(P) = |\delta_H(P)|$,
   establishing the boundary union/intersection bounds under complementary extensions and proving
   `SimpleGraph.PlacementCopRobber.partWidth_add_partWidth_extend_le` and
   `SimpleGraph.PlacementCopRobber.isSubmodularPartFn_partWidth` for finite-vertex graphs.

## Main declarations

* Self-loop closure: `SimpleGraph.PlacementCopRobber.loopClosure`,
  `SimpleGraph.PlacementCopRobber.loopClosure_def`,
  `SimpleGraph.PlacementCopRobber.vertexSet_loopClosure`,
  `SimpleGraph.PlacementCopRobber.edgeSet_loopClosure`,
  `SimpleGraph.PlacementCopRobber.mem_edgeSet_loopClosure_iff`,
  `SimpleGraph.PlacementCopRobber.loopClosure_isLink_iff`,
  `SimpleGraph.PlacementCopRobber.loopClosure_inc_iff`,
  `SimpleGraph.PlacementCopRobber.loopClosure_inc_iff_mem_edgeSet`,
  `SimpleGraph.PlacementCopRobber.loopClosure_isLoopAt_iff`,
  `SimpleGraph.PlacementCopRobber.loopClosure_adj_iff`,
  `SimpleGraph.PlacementCopRobber.ofSimpleGraph_isSpanningSubgraph_loopClosure`,
  `SimpleGraph.PlacementCopRobber.ofSimpleGraph_le_loopClosure`,
  `SimpleGraph.PlacementCopRobber.loopClosure_edgeSet_eq_empty_iff`.
* Edge boundaries: `SimpleGraph.PlacementCopRobber.edgeBoundary`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_def`,
  `SimpleGraph.PlacementCopRobber.mem_edgeBoundary_iff`,
  `SimpleGraph.PlacementCopRobber.mem_edgeBoundary_iff_sdiff`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_eq_biUnion`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_subset_vertexSet`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_inter_edgeSet`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_edgeSet_inter`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_empty`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_univ`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_edgeSet`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_compl`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_sdiff_self`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_mono_sub`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_union_subset`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_inter_subset`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_sdiff_subset`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_eq_empty_of_isLoopAt_only`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_bot`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_nonloop`,
  `SimpleGraph.PlacementCopRobber.mem_edgeBoundary_loopClosure_singleton_loop_iff`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_subset`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_exists_adj`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_adj`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop_of_isolated`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_loopClosure_singleton_loop`.
* Ordered set partitions: `SimpleGraph.PlacementCopRobber.SetPartition`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ext_of_size_eq`,
  `SimpleGraph.PlacementCopRobber.SetPartition.parts_subset`,
  `SimpleGraph.PlacementCopRobber.SetPartition.disjoint_parts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.exists_mem_parts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.eq_of_mem_parts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ofFintype`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_size`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ofFintypeEquiv`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_parts_def`,
  `SimpleGraph.PlacementCopRobber.SetPartition.ofFintype_parts_equiv`,
  `SimpleGraph.PlacementCopRobber.SetPartition.iUnion_ofFintype_parts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.twoParts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.twoParts_size`,
  `SimpleGraph.PlacementCopRobber.SetPartition.instNeZeroTwoPartsSize`,
  `SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_def`,
  `SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_zero`,
  `SimpleGraph.PlacementCopRobber.SetPartition.twoParts_parts_one`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_def`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_size`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_self`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_ne`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_parts_self_of_subset`,
  `SimpleGraph.PlacementCopRobber.SetPartition.sdiff_parts_eq_biUnion`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_of_subset_parts`,
  `SimpleGraph.PlacementCopRobber.SetPartition.extend_empty`.
* Partition boundaries, width, and submodularity:
  `SimpleGraph.PlacementCopRobber.partBoundary`,
  `SimpleGraph.PlacementCopRobber.partBoundary_def`,
  `SimpleGraph.PlacementCopRobber.mem_partBoundary_iff`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_parts_subset_partBoundary`,
  `SimpleGraph.PlacementCopRobber.partBoundary_subset_vertexSet`,
  `SimpleGraph.PlacementCopRobber.partBoundary_ofFintype`,
  `SimpleGraph.PlacementCopRobber.partBoundary_eq_edgeBoundary_of_size_eq_two`,
  `SimpleGraph.PlacementCopRobber.partBoundary_two_parts`,
  `SimpleGraph.PlacementCopRobber.partBoundary_twoParts`,
  `SimpleGraph.PlacementCopRobber.partWidth`,
  `SimpleGraph.PlacementCopRobber.partWidth_apply`,
  `SimpleGraph.PlacementCopRobber.partWidth_def`,
  `SimpleGraph.PlacementCopRobber.partBoundary_extend_subset_union`,
  `SimpleGraph.PlacementCopRobber.partBoundary_extend_inter_subset`,
  `SimpleGraph.PlacementCopRobber.IsSubmodularPartFn`,
  `SimpleGraph.PlacementCopRobber.isSubmodularPartFn_def`,
  `SimpleGraph.PlacementCopRobber.isSubmodularPartFn_iff`,
  `SimpleGraph.PlacementCopRobber.partWidth_add_partWidth_extend_le`,
  `SimpleGraph.PlacementCopRobber.isSubmodularPartFn_partWidth`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set
open scoped Graph Sym2

/-! ### Self-loop closure $G^\circ$ -/

/-- The graph $G^\circ$ obtained from a simple graph $G$ by adding all self-loops $s(v, v)$ for
every vertex $v$. -/
def loopClosure {V : Type*} (G : SimpleGraph V) : Graph V (Sym2 V) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 V | e.IsDiag ∨ e ∈ G.edgeSet}
  IsLink e x y := e = s(x, y) ∧ (x = y ∨ G.Adj x y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl | hadj⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨Sym2.eq_swap, Or.inr hadj.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.1.symm.trans h₂.1)).imp And.left And.left
  edge_mem_iff_exists_isLink e := by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
      refine ⟨fun h ↦ ⟨x, y, rfl, h⟩, ?_⟩
      rintro ⟨u, v, heq, rfl | hadj⟩
      · exact Or.inl (Sym2.mk_isDiag_iff.mp (heq ▸ Sym2.mk_isDiag_iff.mpr rfl))
      · have hmem : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
        exact Or.inr (G.mem_edgeSet.mp (heq ▸ hmem))
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Characterization of the vertex set, edge set, and link relation of `loopClosure G`. -/
theorem loopClosure_def {V : Type*} (G : SimpleGraph V) :
    V(loopClosure G) = Set.univ ∧
      E(loopClosure G) = {e : Sym2 V | e.IsDiag ∨ e ∈ G.edgeSet} ∧
      ∀ e x y, (loopClosure G).IsLink e x y ↔ e = s(x, y) ∧ (x = y ∨ G.Adj x y) := by
  exact ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- The vertex set of `loopClosure G` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_loopClosure {V : Type*} (G : SimpleGraph V) :
    V(loopClosure G) = Set.univ := by
  rfl

/-- Explicit description of the edge set of `loopClosure G`. -/
theorem edgeSet_loopClosure {V : Type*} (G : SimpleGraph V) :
    E(loopClosure G) = {e : Sym2 V | e.IsDiag ∨ e ∈ G.edgeSet} := by
  rfl

/-- An unordered pair lies in `E(loopClosure G)` if and only if it is a self-loop or an edge of
`G`. -/
@[simp, grind =]
theorem mem_edgeSet_loopClosure_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ E(loopClosure G) ↔ e.IsDiag ∨ e ∈ G.edgeSet := by
  rfl

/-- Link relation in `loopClosure G`. -/
@[simp, grind =]
theorem loopClosure_isLink_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x y : V} :
    (loopClosure G).IsLink e x y ↔ e = s(x, y) ∧ (x = y ∨ G.Adj x y) := by
  rfl

/-- Incidence in `loopClosure G` in terms of edge validity and pair membership. -/
@[simp, grind =]
theorem loopClosure_inc_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).Inc e x ↔ (e.IsDiag ∨ e ∈ G.edgeSet) ∧ x ∈ e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Graph.Inc, loopClosure_isLink_iff, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff]
    constructor
    · rintro ⟨y, heq, hxy⟩
      have huv : u = v ∨ G.Adj u v := by
        rcases hxy with rfl | hadj
        · exact Or.inl (Sym2.mk_isDiag_iff.mp (heq ▸ Sym2.mk_isDiag_iff.mpr rfl))
        · have hmem : s(x, y) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
          exact Or.inr (G.mem_edgeSet.mp (heq.symm ▸ hmem))
      have hmem : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x y
      exact ⟨huv, Sym2.mem_iff.mp hmem⟩
    · rintro ⟨huv, rfl | rfl⟩
      · exact ⟨v, rfl, huv⟩
      · exact ⟨u, Sym2.eq_swap, huv.imp Eq.symm SimpleGraph.Adj.symm⟩

/-- Incidence in `loopClosure G` holds if and only if the edge belongs to `E(loopClosure G)` and
contains the vertex. -/
theorem loopClosure_inc_iff_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).Inc e x ↔ e ∈ E(loopClosure G) ∧ x ∈ e :=
  loopClosure_inc_iff

/-- Self-loops at `x` in `loopClosure G` are precisely the diagonal pairs `s(x, x)`. -/
@[simp, grind =]
theorem loopClosure_isLoopAt_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x : V} :
    (loopClosure G).IsLoopAt e x ↔ e = s(x, x) := by
  rw [← Graph.isLink_self_iff, loopClosure_isLink_iff]
  simp

/-- Adjacency in `loopClosure G` is reflexive closure of adjacency in `G`. -/
@[simp, grind =]
theorem loopClosure_adj_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    (loopClosure G).Adj x y ↔ x = y ∨ G.Adj x y := by
  simp [Graph.Adj]

/-- `Graph.ofSimpleGraph G` is a spanning subgraph of `loopClosure G`. -/
theorem ofSimpleGraph_isSpanningSubgraph_loopClosure {V : Type*} (G : SimpleGraph V) :
    Graph.ofSimpleGraph G ≤s loopClosure G where
  vertexSet_eq := rfl
  isLink_mono e x y h := by
    obtain ⟨rfl, he⟩ := h
    exact ⟨rfl, Or.inr (G.mem_edgeSet.mp he)⟩

/-- `Graph.ofSimpleGraph G` is a subgraph of `loopClosure G`. -/
theorem ofSimpleGraph_le_loopClosure {V : Type*} (G : SimpleGraph V) :
    Graph.ofSimpleGraph G ≤ loopClosure G :=
  (ofSimpleGraph_isSpanningSubgraph_loopClosure G).le

/-- The edge set of `loopClosure G` is empty if and only if the vertex type `V` is empty. -/
@[simp, grind =]
theorem loopClosure_edgeSet_eq_empty_iff {V : Type*} {G : SimpleGraph V} :
    E(loopClosure G) = ∅ ↔ IsEmpty V := by
  constructor
  · intro h
    refine ⟨fun v ↦ ?_⟩
    have hv : s(v, v) ∈ E(loopClosure G) := by simp
    rw [h] at hv
    exact hv
  · intro h
    ext e
    exact e.ind fun v _ ↦ (h.false v).elim

/-! ### Edge boundary $\delta_H(X)$ -/

/-- The vertex boundary $\delta_H(X)$ of an edge set $X$ in a graph $H$: the set of vertices
incident to both an edge in $X$ and an edge of $H$ outside $X$. -/
def edgeBoundary {V β : Type*} (H : Graph V β) (X : Set β) : Set V :=
  {v : V | ∃ e ∈ X, ∃ e' ∉ X, H.Inc e v ∧ H.Inc e' v}

/-- Explicit set-builder definition of `edgeBoundary`. -/
theorem edgeBoundary_def {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X = {v : V | ∃ e ∈ X, ∃ e' ∉ X, H.Inc e v ∧ H.Inc e' v} := by
  rfl

/-- Membership in `edgeBoundary H X`. -/
@[simp, grind =]
theorem mem_edgeBoundary_iff {V β : Type*} {H : Graph V β} {X : Set β} {v : V} :
    v ∈ edgeBoundary H X ↔ ∃ e ∈ X, ∃ e' ∉ X, H.Inc e v ∧ H.Inc e' v := by
  rfl

/-- Membership in `edgeBoundary H X` expressed with `e' ∈ E(H) \ X`. -/
theorem mem_edgeBoundary_iff_sdiff {V β : Type*} {H : Graph V β} {X : Set β} {v : V} :
    v ∈ edgeBoundary H X ↔ ∃ e ∈ X, ∃ e' ∈ E(H) \ X, H.Inc e v ∧ H.Inc e' v := by
  simp only [mem_edgeBoundary_iff, mem_sdiff]
  refine ⟨fun ⟨e, he, e', he', hinc, hinc'⟩ ↦ ⟨e, he, e', ⟨hinc'.edge_mem, he'⟩, hinc, hinc'⟩,
    fun ⟨e, he, e', ⟨_, he'⟩, hinc, hinc'⟩ ↦ ⟨e, he, e', he', hinc, hinc'⟩⟩

/-- Expression of `edgeBoundary H X` as a nested bounded union over edge pairs. -/
theorem edgeBoundary_eq_biUnion {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X = ⋃ e ∈ X, ⋃ e' ∈ E(H) \ X, {v : V | H.Inc e v ∧ H.Inc e' v} := by
  ext v
  rw [mem_edgeBoundary_iff_sdiff]
  simp only [mem_iUnion, mem_sdiff, mem_ofPred_eq, exists_prop]

/-- Every vertex in `edgeBoundary H X` belongs to `V(H)`. -/
theorem edgeBoundary_subset_vertexSet {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H X ⊆ V(H) := by
  rintro v ⟨_, _, _, _, hinc, _⟩
  exact hinc.vertex_mem

/-- Intersecting `X` with `E(H)` does not change `edgeBoundary H X`. -/
@[simp, grind =]
theorem edgeBoundary_inter_edgeSet {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (X ∩ E(H)) = edgeBoundary H X := by
  ext v
  simp only [mem_edgeBoundary_iff, mem_inter_iff, not_and]
  refine ⟨fun ⟨e, ⟨he, _⟩, e', he', hinc, hinc'⟩ ↦
      ⟨e, he, e', fun hx ↦ he' hx hinc'.edge_mem, hinc, hinc'⟩,
    fun ⟨e, he, e', he', hinc, hinc'⟩ ↦
      ⟨e, ⟨he, hinc.edge_mem⟩, e', fun hx _ ↦ he' hx, hinc, hinc'⟩⟩

/-- Intersecting `E(H)` on the left with `X` does not change `edgeBoundary H X`. -/
@[simp, grind =]
theorem edgeBoundary_edgeSet_inter {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (E(H) ∩ X) = edgeBoundary H X := by
  rw [inter_comm, edgeBoundary_inter_edgeSet]

/-- The edge boundary of the empty set is empty. -/
@[simp, grind =]
theorem edgeBoundary_empty {V β : Type*} (H : Graph V β) :
    edgeBoundary H ∅ = ∅ := by
  ext v
  simp

/-- The edge boundary of `Set.univ` is empty. -/
@[simp, grind =]
theorem edgeBoundary_univ {V β : Type*} (H : Graph V β) :
    edgeBoundary H Set.univ = ∅ := by
  ext v
  simp

/-- The edge boundary of the full edge set `E(H)` is empty. -/
@[simp, grind =]
theorem edgeBoundary_edgeSet {V β : Type*} (H : Graph V β) :
    edgeBoundary H E(H) = ∅ := by
  ext v
  simp only [mem_edgeBoundary_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro _ _ _ he' _ hinc'
  exact he' hinc'.edge_mem

/-- Taking the complement of `X` removes no boundary vertices and adds none. -/
@[simp, grind =]
theorem edgeBoundary_compl {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H Xᶜ = edgeBoundary H X := by
  ext v
  simp only [mem_edgeBoundary_iff, mem_compl_iff, not_not]
  exact ⟨fun ⟨e, he, e', he', hinc, hinc'⟩ ↦ ⟨e', he', e, he, hinc', hinc⟩,
    fun ⟨e, he, e', he', hinc, hinc'⟩ ↦ ⟨e', he', e, he, hinc', hinc⟩⟩

/-- Taking the relative complement `E(H) \ X` preserves `edgeBoundary H`. -/
@[simp, grind =]
theorem edgeBoundary_sdiff_self {V β : Type*} (H : Graph V β) (X : Set β) :
    edgeBoundary H (E(H) \ X) = edgeBoundary H X := by
  rw [sdiff_eq_compl_inter, edgeBoundary_inter_edgeSet, edgeBoundary_compl]

/-- Monotonicity of `edgeBoundary` with respect to the subgraph relation `H₁ ≤ H₂`. -/
theorem edgeBoundary_mono_sub {V β : Type*} {H₁ H₂ : Graph V β} (h : H₁ ≤ H₂) (X : Set β) :
    edgeBoundary H₁ X ⊆ edgeBoundary H₂ X := by
  rintro v ⟨e, he, e', he', hinc, hinc'⟩
  exact ⟨e, he, e', he', hinc.mono h, hinc'.mono h⟩

/-- Subadditivity of `edgeBoundary` under union. -/
theorem edgeBoundary_union_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X ∪ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y := by
  rintro v ⟨e, heX | heY, e', he', hinc, hinc'⟩
  · exact Or.inl ⟨e, heX, e', fun hx ↦ he' (Or.inl hx), hinc, hinc'⟩
  · exact Or.inr ⟨e, heY, e', fun hy ↦ he' (Or.inr hy), hinc, hinc'⟩

/-- Subadditivity of `edgeBoundary` under intersection. -/
theorem edgeBoundary_inter_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X ∩ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y := by
  rintro v ⟨e, ⟨heX, heY⟩, e', he', hinc, hinc'⟩
  by_cases hx : e' ∈ X
  · exact Or.inr ⟨e, heY, e', fun hy ↦ he' ⟨hx, hy⟩, hinc, hinc'⟩
  · exact Or.inl ⟨e, heX, e', hx, hinc, hinc'⟩

/-- Subadditivity of `edgeBoundary` under set difference. -/
theorem edgeBoundary_sdiff_subset {V β : Type*} (H : Graph V β) (X Y : Set β) :
    edgeBoundary H (X \ Y) ⊆ edgeBoundary H X ∪ edgeBoundary H Y := by
  rw [Set.sdiff_eq, ← edgeBoundary_compl H Y]
  exact edgeBoundary_inter_subset H X Yᶜ

/-- If every edge of `H` is a loop and each vertex has at most one loop, every edge boundary in
`H` is empty. -/
theorem edgeBoundary_eq_empty_of_isLoopAt_only {V β : Type*} {H : Graph V β}
    (hloop : ∀ e v, H.Inc e v → H.IsLoopAt e v)
    (huniq : ∀ e₁ e₂ v, H.IsLoopAt e₁ v → H.IsLoopAt e₂ v → e₁ = e₂) (X : Set β) :
    edgeBoundary H X = ∅ := by
  ext v
  simp only [mem_edgeBoundary_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro e he e' he' hinc hinc'
  exact he' (huniq e e' v (hloop e v hinc) (hloop e' v hinc') ▸ he)

/-- In `loopClosure ⊥`, every edge boundary is empty because each vertex has only its own
self-loop. -/
@[simp, grind =]
theorem edgeBoundary_loopClosure_bot {V : Type*} (X : Set (Sym2 V)) :
    edgeBoundary (loopClosure (⊥ : SimpleGraph V)) X = ∅ := by
  refine edgeBoundary_eq_empty_of_isLoopAt_only ?_ ?_ X
  · intro e v hinc
    rw [loopClosure_inc_iff] at hinc
    induction e using Sym2.ind with
    | _ x y =>
      rcases hinc with ⟨hdiag | hbot, hmem⟩
      · rw [Sym2.mk_isDiag_iff] at hdiag
        subst hdiag
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> simp
      · simp at hbot
  · intro e₁ e₂ v hl₁ hl₂
    rw [loopClosure_isLoopAt_iff] at hl₁ hl₂
    exact hl₁.trans hl₂.symm

/-- For an edge $uv$ of $G$, the boundary $\delta_{G^\circ}(\{s(u, v)\})$ in `loopClosure G` is
$\{u, v\}$. -/
theorem edgeBoundary_loopClosure_singleton_nonloop {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    edgeBoundary (loopClosure G) {s(u, v)} = {u, v} := by
  ext w
  simp only [mem_edgeBoundary_iff, mem_singleton_iff, mem_insert_iff]
  constructor
  · rintro ⟨e, rfl, _, _, hinc, _⟩
    rw [loopClosure_inc_iff] at hinc
    simpa [Sym2.mem_iff] using hinc.2
  · intro hw
    refine ⟨s(u, v), rfl, s(w, w), ?_, ?_, by simp⟩
    · intro heq
      exact hadj.ne (Sym2.mk_isDiag_iff.mp (heq ▸ Sym2.mk_isDiag_iff.mpr rfl))
    · rw [loopClosure_inc_iff]
      exact ⟨Or.inr (G.mem_edgeSet.mpr hadj), by simpa [Sym2.mem_iff] using hw⟩

/-- Membership in $\delta_{G^\circ}(\{s(v, v)\})$ holds if and only if the vertex is $v$ and $v$
is non-isolated in $G$. -/
@[grind =]
theorem mem_edgeBoundary_loopClosure_singleton_loop_iff {V : Type*} {G : SimpleGraph V}
    {v w : V} :
    w ∈ edgeBoundary (loopClosure G) {s(v, v)} ↔ w = v ∧ ∃ u, G.Adj v u := by
  simp only [mem_edgeBoundary_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl, e', he', hinc, hinc'⟩
    rw [loopClosure_inc_iff] at hinc hinc'
    have hw : w = v := by simpa using hinc.2
    subst hw
    induction e' using Sym2.ind with
    | _ x y =>
      rcases hinc' with ⟨hdiag | hedge, hmem⟩
      · rw [Sym2.mk_isDiag_iff] at hdiag
        subst hdiag
        have hwx : w = x := by simpa using hmem
        subst hwx
        exact (he' rfl).elim
      · rw [SimpleGraph.mem_edgeSet] at hedge
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨rfl, y, hedge⟩
        · exact ⟨rfl, x, hedge.symm⟩
  · rintro ⟨rfl, u, hadj⟩
    refine ⟨s(w, w), rfl, s(w, u), ?_, by simp, ?_⟩
    · intro heq
      exact hadj.ne (Sym2.mk_isDiag_iff.mp (heq.symm ▸ Sym2.mk_isDiag_iff.mpr rfl))
    · rw [loopClosure_inc_iff]
      exact ⟨Or.inr (G.mem_edgeSet.mpr hadj), Sym2.mem_mk_left w u⟩

/-- The boundary $\delta_{G^\circ}(\{s(v, v)\})$ is always contained in $\{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_subset {V : Type*} (G : SimpleGraph V) (v : V) :
    edgeBoundary (loopClosure G) {s(v, v)} ⊆ {v} := by
  intro w hw
  rw [mem_edgeBoundary_loopClosure_singleton_loop_iff] at hw
  exact mem_singleton_iff.mpr hw.1

/-- When $v$ has a neighbor in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_exists_adj {V : Type*} {G : SimpleGraph V}
    {v : V} (h : ∃ u, G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = {v} := by
  ext w
  rw [mem_edgeBoundary_loopClosure_singleton_loop_iff, mem_singleton_iff]
  exact ⟨And.left, fun hw ↦ ⟨hw, h⟩⟩

/-- When $v$ has a neighbor $u$ in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \{v\}$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_adj {V : Type*} {G : SimpleGraph V}
    {v u : V} (hadj : G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = {v} :=
  edgeBoundary_loopClosure_singleton_loop_of_exists_adj ⟨u, hadj⟩

/-- When $v$ is isolated in $G$, $\delta_{G^\circ}(\{s(v, v)\}) = \emptyset$. -/
theorem edgeBoundary_loopClosure_singleton_loop_of_isolated {V : Type*} {G : SimpleGraph V}
    {v : V} (h : ∀ u, ¬ G.Adj v u) :
    edgeBoundary (loopClosure G) {s(v, v)} = ∅ := by
  ext w
  rw [mem_edgeBoundary_loopClosure_singleton_loop_iff]
  simp only [mem_empty_iff_false, iff_false, not_and, not_exists]
  exact fun _ u hadj ↦ h u hadj

/-- Dichotomy for $\delta_{G^\circ}(\{s(v, v)\})$: equals $\{v\}$ when $v$ has a neighbor in $G$,
and $\emptyset$ when $v$ is isolated in $G$. -/
theorem edgeBoundary_loopClosure_singleton_loop {V : Type*} (G : SimpleGraph V) (v : V) :
    ((∃ u, G.Adj v u) ∧ edgeBoundary (loopClosure G) {s(v, v)} = {v}) ∨
      ((∀ u, ¬ G.Adj v u) ∧ edgeBoundary (loopClosure G) {s(v, v)} = ∅) := by
  classical
  by_cases h : ∃ u, G.Adj v u
  · exact Or.inl ⟨h, edgeBoundary_loopClosure_singleton_loop_of_exists_adj h⟩
  · push Not at h
    exact Or.inr ⟨h, edgeBoundary_loopClosure_singleton_loop_of_isolated h⟩

/-! ### Ordered finite-tuple set partitions -/

/-- An ordered finite-tuple partition of a set $A$, allowing empty parts. -/
structure SetPartition {α : Type*} (A : Set α) where
  /-- Number of parts in the partition. -/
  size : ℕ
  /-- Indexed family of parts. -/
  parts : Fin size → Set α
  /-- Distinct indices have disjoint parts. -/
  pairwiseDisjoint : Pairwise (fun i j ↦ Disjoint (parts i) (parts j))
  /-- The union of all parts equals $A$. -/
  iUnion_eq : (⋃ i, parts i) = A

namespace SetPartition

/-- Extensionality for `SetPartition` of equal size. -/
theorem ext_of_size_eq {α : Type*} {A : Set α} {P Q : SetPartition A} (hsize : P.size = Q.size)
    (hparts : ∀ (i : Fin P.size), P.parts i = Q.parts (Fin.cast hsize i)) : P = Q := by
  cases P with
  | mk sP pP _ _ =>
    cases Q with
    | mk sQ pQ _ _ =>
      simp only at hsize
      subst hsize
      congr
      funext i
      exact hparts i

/-- Every part of a `SetPartition A` is a subset of $A$. -/
theorem parts_subset {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    P.parts i ⊆ A :=
  fun _ hx ↦ P.iUnion_eq ▸ mem_iUnion.mpr ⟨i, hx⟩

/-- Distinct indices of `P` have disjoint parts. -/
theorem disjoint_parts {α : Type*} {A : Set α} (P : SetPartition A) {i j : Fin P.size}
    (hij : i ≠ j) : Disjoint (P.parts i) (P.parts j) :=
  P.pairwiseDisjoint hij

/-- Every element of $A$ belongs to some part of `P`. -/
theorem exists_mem_parts {α : Type*} {A : Set α} (P : SetPartition A) {x : α} (hx : x ∈ A) :
    ∃ i : Fin P.size, x ∈ P.parts i := by
  rwa [← P.iUnion_eq, mem_iUnion] at hx

/-- If an element belongs to two parts of `P`, their indices are equal. -/
theorem eq_of_mem_parts {α : Type*} {A : Set α} (P : SetPartition A) {i j : Fin P.size} {x : α}
    (hi : x ∈ P.parts i) (hj : x ∈ P.parts j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (P.pairwiseDisjoint hij) hi hj

/-- Smart constructor building a `SetPartition A` from a finite-indexed pairwise-disjoint family
covering $A$. -/
noncomputable def ofFintype {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    SetPartition A where
  size := Fintype.card ι
  parts i := f ((Fintype.equivFin ι).symm i)
  pairwiseDisjoint i j hij := hdisj ((Fintype.equivFin ι).symm.injective.ne hij)
  iUnion_eq := by
    ext a
    rw [← hunion, mem_iUnion, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(Fintype.equivFin ι).symm i, hi⟩,
      fun ⟨x, hx⟩ ↦ ⟨Fintype.equivFin ι x, by simpa using hx⟩⟩

/-- The size of `SetPartition.ofFintype` equals `Fintype.card ι`. -/
@[simp, grind =]
theorem ofFintype_size {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    (ofFintype f hdisj hunion).size = Fintype.card ι := by
  rfl

/-- Canonical equivalence between the index type `ι` and `Fin (ofFintype f hdisj hunion).size`. -/
noncomputable def ofFintypeEquiv {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) :
    ι ≃ Fin (ofFintype f hdisj hunion).size :=
  Fintype.equivFin ι

/-- Explicit formula for the parts of `SetPartition.ofFintype`. -/
theorem ofFintype_parts_def {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A)
    (i : Fin (ofFintype f hdisj hunion).size) :
    (ofFintype f hdisj hunion).parts i = f ((ofFintypeEquiv f hdisj hunion).symm i) := by
  rfl

/-- Evaluating `ofFintype` at `ofFintypeEquiv ... x` recovers `f x`. -/
@[simp, grind =]
theorem ofFintype_parts_equiv {α ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A) (x : ι) :
    (ofFintype f hdisj hunion).parts (ofFintypeEquiv f hdisj hunion x) = f x := by
  change f ((Fintype.equivFin ι).symm (Fintype.equivFin ι x)) = f x
  simp

/-- Reindexing an `iUnion` over the parts of `ofFintype` back to `ι`. -/
theorem iUnion_ofFintype_parts {α β ι : Type*} {A : Set α} [Fintype ι] (f : ι → Set α)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = A)
    (g : Set α → Set β) :
    (⋃ i, g ((ofFintype f hdisj hunion).parts i)) = ⋃ x : ι, g (f x) := by
  ext b
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(ofFintypeEquiv f hdisj hunion).symm i, hi⟩,
    fun ⟨x, hx⟩ ↦ ⟨ofFintypeEquiv f hdisj hunion x, by simpa using hx⟩⟩

/-- The two-part partition $(X, A \setminus X)$ of $A$ for $X \subseteq A$. -/
def twoParts {α : Type*} (A X : Set α) (hX : X ⊆ A) : SetPartition A where
  size := 2
  parts i := if i.val = 0 then X else A \ X
  pairwiseDisjoint i j hij := by
    dsimp only
    rcases i with ⟨iv, ilt⟩
    rcases j with ⟨jv, jlt⟩
    split_ifs with h₁ h₂
    · exfalso
      apply hij
      exact Fin.ext (h₁.trans h₂.symm)
    · exact disjoint_sdiff_self_right
    · exact disjoint_sdiff_self_left
    · exfalso
      apply hij
      exact Fin.ext (by omega)
  iUnion_eq := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two]
    refine ⟨fun h ↦ h.elim (fun hx ↦ hX hx) fun hx ↦ hx.1, fun hxA ↦ ?_⟩
    by_cases hx : x ∈ X
    · exact Or.inl hx
    · exact Or.inr ⟨hxA, hx⟩

/-- `twoParts` has size `2`. -/
@[simp, grind =]
theorem twoParts_size {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).size = 2 := by
  rfl

/-- The two-part partition always has nonzero size. -/
instance instNeZeroTwoPartsSize {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    NeZero (twoParts A X hX).size :=
  ⟨by simp⟩

/-- Explicit formula for the parts of `SetPartition.twoParts`. -/
theorem twoParts_parts_def {α : Type*} (A X : Set α) (hX : X ⊆ A)
    (i : Fin (twoParts A X hX).size) :
    (twoParts A X hX).parts i = if i.val = 0 then X else A \ X := by
  rfl

/-- Part `0` of `twoParts A X hX` is `X`. -/
@[simp, grind =]
theorem twoParts_parts_zero {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).parts 0 = X := by
  change (if (0 % 2 : ℕ) = 0 then X else A \ X) = X
  simp

/-- Part `1` of `twoParts A X hX` is `A \ X`. -/
@[simp, grind =]
theorem twoParts_parts_one {α : Type*} (A X : Set α) (hX : X ⊆ A) :
    (twoParts A X hX).parts 1 = A \ X := by
  change (if (1 % 2 : ℕ) = 0 then X else A \ X) = A \ X
  simp

/-- The $F$-extension $P_{X_i \to F}$ of a partition $P$ of $A$ at index $i$: adds $F \cap A$ to
part $i$ and removes $F$ from all other parts. -/
@[expose]
def extend {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) (F : Set α) :
    SetPartition A where
  size := P.size
  parts j := if j = i then (P.parts i ∪ F) ∩ A else P.parts j \ F
  pairwiseDisjoint j k hjk := by
    dsimp only
    split_ifs with hji hki hki
    · exact (hjk (hji.trans hki.symm)).elim
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases hx₁.1 with hxi | hxF
      · exact Set.disjoint_left.mp (P.pairwiseDisjoint (hji ▸ hjk)) hxi hx₂.1
      · exact hx₂.2 hxF
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases hx₂.1 with hxk | hxF
      · exact Set.disjoint_left.mp (P.pairwiseDisjoint (hki ▸ hjk)) hx₁.1 hxk
      · exact hx₁.2 hxF
    · exact (P.pairwiseDisjoint hjk).mono sdiff_subset sdiff_subset
  iUnion_eq := by
    classical
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hji
      · exact hj.2
      · exact P.parts_subset j hj.1
    · intro hxA
      by_cases hxF : x ∈ F
      · exact ⟨i, by simp [hxF, hxA]⟩
      · obtain ⟨j, hj⟩ := P.exists_mem_parts hxA
        by_cases hji : j = i
        · subst j
          exact ⟨i, by simp [hj, hxA]⟩
        · exact ⟨j, by simp [hji, hj, hxF]⟩

/-- Unapplied formula for the parts of `P.extend i F`. -/
theorem extend_parts_def {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    (F : Set α) :
    (P.extend i F).parts = fun j ↦ if j = i then (P.parts i ∪ F) ∩ A else P.parts j \ F :=
  rfl

/-- Extending a partition preserves its size. -/
@[simp, grind =]
theorem extend_size {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) (F : Set α) :
    (P.extend i F).size = P.size :=
  rfl

/-- At the extended index `i`, `(P.extend i F).parts i` equals `(P.parts i ∪ F) ∩ A`. -/
@[simp, grind =]
theorem extend_parts_self {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    (F : Set α) :
    (P.extend i F).parts i = (P.parts i ∪ F) ∩ A := by
  simp [extend_parts_def]

/-- At any index `j ≠ i`, `(P.extend i F).parts j` equals `P.parts j \ F`. -/
@[simp, grind =]
theorem extend_parts_ne {α : Type*} {A : Set α} (P : SetPartition A) (i j : Fin P.size)
    (F : Set α) (h : j ≠ i) :
    (P.extend i F).parts j = P.parts j \ F := by
  simp [extend_parts_def, h]

/-- When `F ⊆ A`, `(P.extend i F).parts i` simplifies to `P.parts i ∪ F`. -/
theorem extend_parts_self_of_subset {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size)
    {F : Set α} (hF : F ⊆ A) :
    (P.extend i F).parts i = P.parts i ∪ F := by
  rw [extend_parts_self, inter_eq_left]
  exact union_subset (P.parts_subset i) hF

/-- Complement of part `i` in `A` equals the union of all other parts. -/
theorem sdiff_parts_eq_biUnion {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    A \ P.parts i = ⋃ (j : Fin P.size) (_ : j ≠ i), P.parts j := by
  ext x
  simp only [mem_sdiff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxA, hxi⟩
    obtain ⟨j, hj⟩ := P.exists_mem_parts hxA
    exact ⟨j, fun hji ↦ hxi (hji ▸ hj), hj⟩
  · rintro ⟨j, hji, hj⟩
    exact ⟨P.parts_subset j hj, Set.disjoint_left.mp (P.disjoint_parts hji) hj⟩

/-- Extending part `i` by a subset already contained in `P.parts i` leaves `P` unchanged. -/
theorem extend_of_subset_parts {α : Type*} {A : Set α} {P : SetPartition A} {i : Fin P.size}
    {F : Set α} (hF : F ⊆ P.parts i) :
    P.extend i F = P := by
  refine ext_of_size_eq rfl fun j ↦ ?_
  change (P.extend i F).parts j = P.parts j
  by_cases hji : j = i
  · subst j
    rw [extend_parts_self_of_subset P i (hF.trans (P.parts_subset i)), union_eq_left.mpr hF]
  · rw [extend_parts_ne P i j F hji, sdiff_eq_left]
    exact (P.disjoint_parts hji).mono_right hF

/-- Extending any part by the empty set leaves `P` unchanged. -/
@[simp, grind =]
theorem extend_empty {α : Type*} {A : Set α} (P : SetPartition A) (i : Fin P.size) :
    P.extend i ∅ = P :=
  extend_of_subset_parts (empty_subset _)

end SetPartition

/-! ### Partition boundary $\delta(\pi)$ and partition width $\mathrm{wd}(\pi)$ -/

/-- The vertex boundary $\delta_H(P) = \bigcup_i \delta_H(P_i)$ of an edge partition $P$ of
$H$. -/
def partBoundary {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) : Set V :=
  ⋃ i : Fin P.size, edgeBoundary H (P.parts i)

/-- Explicit `iUnion` definition of `partBoundary`. -/
theorem partBoundary_def {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partBoundary H P = ⋃ i : Fin P.size, edgeBoundary H (P.parts i) := by
  rfl

/-- Membership in `partBoundary H P`. -/
@[simp, grind =]
theorem mem_partBoundary_iff {V β : Type*} {H : Graph V β} {P : SetPartition E(H)} {v : V} :
    v ∈ partBoundary H P ↔ ∃ i : Fin P.size, v ∈ edgeBoundary H (P.parts i) :=
  mem_iUnion

/-- Every part's edge boundary is contained in `partBoundary H P`. -/
theorem edgeBoundary_parts_subset_partBoundary {V β : Type*} (H : Graph V β)
    (P : SetPartition E(H)) (i : Fin P.size) :
    edgeBoundary H (P.parts i) ⊆ partBoundary H P :=
  subset_iUnion (fun j ↦ edgeBoundary H (P.parts j)) i

/-- `partBoundary H P` is always a subset of `V(H)`. -/
theorem partBoundary_subset_vertexSet {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partBoundary H P ⊆ V(H) :=
  iUnion_subset fun i ↦ edgeBoundary_subset_vertexSet H (P.parts i)

/-- Partition boundary of `SetPartition.ofFintype` as a union over the original index type. -/
@[simp, grind =]
theorem partBoundary_ofFintype {V β ι : Type*} [Fintype ι] (H : Graph V β) (f : ι → Set β)
    (hdisj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) (hunion : (⋃ x, f x) = E(H)) :
    partBoundary H (SetPartition.ofFintype f hdisj hunion) = ⋃ x : ι, edgeBoundary H (f x) :=
  SetPartition.iUnion_ofFintype_parts f hdisj hunion (edgeBoundary H)

/-- For any two-part partition `P` of `E(H)` and any index `i`, `partBoundary H P` equals
`edgeBoundary H (P.parts i)`. -/
theorem partBoundary_eq_edgeBoundary_of_size_eq_two {V β : Type*} (H : Graph V β)
    (P : SetPartition E(H)) (h : P.size = 2) (i : Fin P.size) :
    partBoundary H P = edgeBoundary H (P.parts i) := by
  let i₀ : Fin P.size := ⟨0, by omega⟩
  let i₁ : Fin P.size := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun heq ↦ by simpa [i₀, i₁] using congrArg Fin.val heq
  have htwo : ∀ k : Fin P.size, k = i₀ ∨ k = i₁ := by
    rintro ⟨kval, hklt⟩
    rcases (show kval = 0 ∨ kval = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcomp : P.parts i₁ = E(H) \ P.parts i₀ := by
    ext e
    simp only [mem_sdiff]
    refine ⟨fun he₁ ↦ ⟨P.parts_subset i₁ he₁, Set.disjoint_right.mp (P.disjoint_parts hi₀₁) he₁⟩,
      fun ⟨heE, he₀⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := P.exists_mem_parts heE
    rcases htwo k with rfl | rfl
    · exact (he₀ hk).elim
    · exact hk
  have hbd_eq : edgeBoundary H (P.parts i₁) = edgeBoundary H (P.parts i₀) := by
    rw [hcomp, edgeBoundary_sdiff_self]
  have hpart : partBoundary H P = edgeBoundary H (P.parts i₀) := by
    refine Subset.antisymm (iUnion_subset fun k ↦ ?_)
      (edgeBoundary_parts_subset_partBoundary H P i₀)
    rcases htwo k with rfl | rfl
    · exact Subset.rfl
    · exact hbd_eq.subset
  rcases htwo i with rfl | rfl
  · exact hpart
  · exact hpart.trans hbd_eq.symm

/-- For a two-part partition `P` of `E(H)`, `partBoundary H P` equals the boundary of its first
part. -/
theorem partBoundary_two_parts {V β : Type*} (H : Graph V β) (P : SetPartition E(H))
    (h : P.size = 2) :
    partBoundary H P = edgeBoundary H (P.parts ⟨0, by omega⟩) :=
  partBoundary_eq_edgeBoundary_of_size_eq_two H P h ⟨0, by omega⟩

/-- Partition boundary of `SetPartition.twoParts E(H) X hX` equals `edgeBoundary H X`. -/
@[simp, grind =]
theorem partBoundary_twoParts {V β : Type*} (H : Graph V β) (X : Set β) (hX : X ⊆ E(H)) :
    partBoundary H (SetPartition.twoParts E(H) X hX) = edgeBoundary H X := by
  rw [partBoundary_eq_edgeBoundary_of_size_eq_two H (SetPartition.twoParts E(H) X hX)
    (SetPartition.twoParts_size E(H) X hX) 0, SetPartition.twoParts_parts_zero]

/-- The width $\mathrm{wd}(P) = |\delta_H(P)|$ of an edge partition $P$ of $H$. -/
noncomputable def partWidth {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) : ℕ :=
  (partBoundary H P).ncard

/-- Definition of `partWidth` as the `Set.ncard` of `partBoundary`. -/
@[simp, grind =]
theorem partWidth_apply {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partWidth H P = (partBoundary H P).ncard := by
  rfl

/-- Explicit definition of `partWidth`. -/
theorem partWidth_def {V β : Type*} (H : Graph V β) (P : SetPartition E(H)) :
    partWidth H P = (partBoundary H P).ncard := by
  rfl

/-! ### Submodularity of partition width -/

/-- Extending $P$ by $F$ adds only boundary vertices from $\delta_H(F)$:
$\delta(P_{X_i \to F}) \subseteq \delta(P) \cup \delta(F)$. -/
theorem partBoundary_extend_subset_union {V β : Type*} (H : Graph V β) (P : SetPartition E(H))
    (i : Fin P.size) (F : Set β) :
    partBoundary H (P.extend i F) ⊆ partBoundary H P ∪ edgeBoundary H F := by
  refine iUnion_subset fun k ↦ ?_
  by_cases hki : k = i
  · rw [show edgeBoundary H ((P.extend i F).parts k) =
        edgeBoundary H ((P.extend i F).parts i) from congrArg _ (congrArg _ hki),
      SetPartition.extend_parts_self, edgeBoundary_inter_edgeSet]
    exact (edgeBoundary_union_subset H (P.parts i) F).trans
      (union_subset_union_left _ (edgeBoundary_parts_subset_partBoundary H P i))
  · rw [SetPartition.extend_parts_ne P i k F hki]
    exact (edgeBoundary_sdiff_subset H (P.parts k) F).trans
      (union_subset_union_left _ (edgeBoundary_parts_subset_partBoundary H P k))

/-- If $v \notin \delta_H(P)$ and $e_0 \in P_k$ is incident to $v$, then every edge of $H$
incident to $v$ lies in $P_k$. -/
private theorem inc_mem_parts_of_notMem_partBoundary {V β : Type*} {H : Graph V β}
    {P : SetPartition E(H)} {v : V} (hv : v ∉ partBoundary H P) {k : Fin P.size} {e₀ : β}
    (he₀ : e₀ ∈ P.parts k) (hinc₀ : H.Inc e₀ v) {e : β} (hinc : H.Inc e v) :
    e ∈ P.parts k := by
  by_contra he
  apply hv
  exact edgeBoundary_parts_subset_partBoundary H P k ⟨e₀, he₀, e, he, hinc₀, hinc⟩

/-- If every edge of $H$ incident to $v$ belongs to a single part $P_k$, then
$v \notin \delta_H(P)$. -/
private theorem notMem_partBoundary_of_forall_inc_mem {V β : Type*} {H : Graph V β}
    {P : SetPartition E(H)} {v : V} {k : Fin P.size}
    (hall : ∀ e, H.Inc e v → e ∈ P.parts k) :
    v ∉ partBoundary H P := by
  intro hv
  rw [mem_partBoundary_iff] at hv
  rcases hv with ⟨m, e, he, e', he', hinc, hinc'⟩
  have hek : e ∈ P.parts k := hall e hinc
  have hmk : m = k := P.eq_of_mem_parts he hek
  subst hmk
  exact he' (hall e' hinc')

/-- Any vertex newly introduced in $\delta(P_{X_i \to E(H) \setminus Y_j}) \setminus \delta(P)$ is
absent from $\delta(Q_{Y_j \to E(H) \setminus X_i})$. -/
private theorem notMem_partBoundary_extend_of_mem_sdiff {V β : Type*} {H : Graph V β}
    {P Q : SetPartition E(H)} {i : Fin P.size} {j : Fin Q.size} {v : V}
    (hvP' : v ∈ partBoundary H (P.extend i (E(H) \ Q.parts j)))
    (hvP : v ∉ partBoundary H P) :
    v ∉ partBoundary H (Q.extend j (E(H) \ P.parts i)) := by
  obtain ⟨m, e₀, _, _, _, hinc₀, _⟩ := mem_partBoundary_iff.mp hvP'
  obtain ⟨k, he₀k⟩ := P.exists_mem_parts hinc₀.edge_mem
  have hall_k : ∀ e, H.Inc e v → e ∈ P.parts k :=
    fun e hinc ↦ inc_mem_parts_of_notMem_partBoundary hvP he₀k hinc₀ hinc
  have hki : k ≠ i := by
    rintro rfl
    refine notMem_partBoundary_of_forall_inc_mem (P := P.extend k (E(H) \ Q.parts j)) (k := k)
      (fun e hinc ↦ ?_) hvP'
    rw [SetPartition.extend_parts_self]
    exact ⟨Or.inl (hall_k e hinc), hinc.edge_mem⟩
  refine notMem_partBoundary_of_forall_inc_mem (k := j) (fun e hinc ↦ ?_)
  rw [SetPartition.extend_parts_self]
  refine ⟨Or.inr ⟨hinc.edge_mem, ?_⟩, hinc.edge_mem⟩
  exact Set.disjoint_left.mp (P.disjoint_parts hki) (hall_k e hinc)

/-- Intersection inclusion for complementary partition extensions:
$\delta(P_{X_i \to E(H) \setminus Y_j}) \cap \delta(Q_{Y_j \to E(H) \setminus X_i})
\subseteq \delta(P) \cap \delta(Q)$. -/
theorem partBoundary_extend_inter_subset {V β : Type*} (H : Graph V β)
    (P Q : SetPartition E(H)) (i : Fin P.size) (j : Fin Q.size) :
    partBoundary H (P.extend i (E(H) \ Q.parts j)) ∩
        partBoundary H (Q.extend j (E(H) \ P.parts i)) ⊆
      partBoundary H P ∩ partBoundary H Q := by
  rintro v ⟨hvP', hvQ'⟩
  refine ⟨?_, ?_⟩
  · by_contra hvP
    exact notMem_partBoundary_extend_of_mem_sdiff hvP' hvP hvQ'
  · by_contra hvQ
    exact notMem_partBoundary_extend_of_mem_sdiff hvQ' hvQ hvP'

/-- Submodularity of partition functions $w : \mathrm{Part}(A) \to \mathbb{N}$: for all partitions
$P, Q$ of $A$ and parts $X_i \in P$, $Y_j \in Q$ with $X_i \cup Y_j \ne A$,
$w(P_{X_i \to A \setminus Y_j}) + w(Q_{Y_j \to A \setminus X_i}) \le w(P) + w(Q)$. -/
def IsSubmodularPartFn {α : Type*} {A : Set α} (w : SetPartition A → ℕ) : Prop :=
  ∀ (P Q : SetPartition A) (i : Fin P.size) (j : Fin Q.size),
    P.parts i ∪ Q.parts j ≠ A →
    w (P.extend i (A \ Q.parts j)) + w (Q.extend j (A \ P.parts i)) ≤ w P + w Q

/-- Explicit definition of `IsSubmodularPartFn`. -/
theorem isSubmodularPartFn_def {α : Type*} {A : Set α} (w : SetPartition A → ℕ) :
    IsSubmodularPartFn w =
      ∀ (P Q : SetPartition A) (i : Fin P.size) (j : Fin Q.size),
        P.parts i ∪ Q.parts j ≠ A →
        w (P.extend i (A \ Q.parts j)) + w (Q.extend j (A \ P.parts i)) ≤ w P + w Q := by
  rfl

/-- Logical equivalence for `IsSubmodularPartFn`. -/
@[grind =]
theorem isSubmodularPartFn_iff {α : Type*} {A : Set α} {w : SetPartition A → ℕ} :
    IsSubmodularPartFn w ↔
      ∀ (P Q : SetPartition A) (i : Fin P.size) (j : Fin Q.size),
        P.parts i ∪ Q.parts j ≠ A →
        w (P.extend i (A \ Q.parts j)) + w (Q.extend j (A \ P.parts i)) ≤ w P + w Q := by
  rfl

/-- Unrestricted submodularity inequality for `partWidth H` on a finite-vertex graph:
$\mathrm{wd}(P_{X_i \to E(H) \setminus Y_j}) + \mathrm{wd}(Q_{Y_j \to E(H) \setminus X_i})
\le \mathrm{wd}(P) + \mathrm{wd}(Q)$. -/
theorem partWidth_add_partWidth_extend_le {V β : Type*} [Finite V] (H : Graph V β)
    (P Q : SetPartition E(H)) (i : Fin P.size) (j : Fin Q.size) :
    partWidth H (P.extend i (E(H) \ Q.parts j)) +
        partWidth H (Q.extend j (E(H) \ P.parts i)) ≤
      partWidth H P + partWidth H Q := by
  let A₁ := partBoundary H (P.extend i (E(H) \ Q.parts j))
  let A₂ := partBoundary H (Q.extend j (E(H) \ P.parts i))
  let B₁ := partBoundary H P
  let B₂ := partBoundary H Q
  have hunion : A₁ ∪ A₂ ⊆ B₁ ∪ B₂ := by
    refine union_subset ?_ ?_
    · refine (partBoundary_extend_subset_union H P i (E(H) \ Q.parts j)).trans ?_
      rw [edgeBoundary_sdiff_self]
      exact union_subset_union_right B₁ (edgeBoundary_parts_subset_partBoundary H Q j)
    · refine (partBoundary_extend_subset_union H Q j (E(H) \ P.parts i)).trans ?_
      rw [edgeBoundary_sdiff_self, union_comm]
      exact union_subset_union_left B₂ (edgeBoundary_parts_subset_partBoundary H P i)
  have hinter : A₁ ∩ A₂ ⊆ B₁ ∩ B₂ := partBoundary_extend_inter_subset H P Q i j
  change A₁.ncard + A₂.ncard ≤ B₁.ncard + B₂.ncard
  rw [← Set.ncard_union_add_ncard_inter A₁ A₂, ← Set.ncard_union_add_ncard_inter B₁ B₂]
  exact Nat.add_le_add (Set.ncard_le_ncard hunion) (Set.ncard_le_ncard hinter)

/-- For every graph $H$ on a finite vertex type, `partWidth H` is a submodular partition
function. -/
theorem isSubmodularPartFn_partWidth {V β : Type*} [Finite V] (H : Graph V β) :
    IsSubmodularPartFn (partWidth H) :=
  fun P Q i j _ ↦ partWidth_add_partWidth_extend_le H P Q i j

end SimpleGraph.PlacementCopRobber
