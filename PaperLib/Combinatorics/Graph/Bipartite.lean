/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Graph.Bipartition
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Bipartite Multigraphs, Walk Parity, and König's Odd-Cycle Theorem

This module develops arbitrary-cardinality displayed bipartitions (`Graph.IsBipartiteWith`) and the
bipartiteness predicate (`Graph.IsBipartite`) for multigraphs `G : Graph α β` without finiteness or
connectivity assumptions, establishes permanence under subgraphs, multigraph isomorphisms, edge
deletion, parallel edges (`Graph.banana`), and reductions to `G.toSimpleGraph`,
`Graph.ofSimpleGraph`, and `TauCeti`'s finite `Graph.IsBipartition`, proves uniqueness of the two
color classes on a connected multigraph up to swapping, and proves walk-length alternation and
König's odd-cycle theorem characterizing bipartite multigraphs and simple graphs by the evenness of
all closed walks or all cycles.

## Main declarations

* `Graph.IsBipartiteWith`: a displayed bipartition `(A, B)` of a multigraph `G : Graph α β` into
  disjoint vertex subsets covering `V(G)` across which every link crosses.
* `Graph.IsBipartite`: predicate that `G` admits a displayed bipartition.
* `Graph.isBipartite_iff_loopless_and_toSimpleGraph_isBipartite`: `G` is bipartite if and only if
  `G` is loopless and its underlying simple graph `G.toSimpleGraph` is bipartite.
* `Graph.instSimpleOfSimpleGraph`: `Graph.ofSimpleGraph H` is simple for any simple graph `H`.
* `Graph.isBipartite_ofSimpleGraph_iff`: `(Graph.ofSimpleGraph H).IsBipartite ↔ H.IsBipartite`.
* `Graph.isBipartite_iff_exists_isBipartition`: on a multigraph with finitely many actual vertices,
  `G.IsBipartite` is equivalent to the existence of a finite `Graph.IsBipartition`.
* `Graph.Iso.isBipartite_iff`: multigraph isomorphism invariance of `Graph.IsBipartite`.
* `Graph.Connected.eq_or_eq_swap_of_isBipartiteWith`: on a connected multigraph, any two
  bipartitions contained in `V(G)` either coincide or differ by swapping the two parts.
* `Graph.IsBipartiteWith.even_length_iff`, `Graph.IsBipartiteWith.odd_length_iff`: walk-length
  parity along a walk from `x ∈ V(G)` to `y` records whether `x` and `y` lie on the same side of
  `(A, B)`.
* `Graph.Walk.exists_isCycle_odd_of_odd_length`: every closed walk of odd length in `G` contains an
  odd-length cycle using a subset of its traversed edges.
* `Graph.isBipartite_iff_forall_walk_even`, `Graph.isBipartite_iff_forall_isCycle_even`,
  `Graph.tfae_isBipartite`: König's odd-cycle theorem on arbitrary multigraphs.
* `Graph.IsForest.isBipartite`: every multigraph forest is bipartite.
* `SimpleGraph.isBipartite_iff_forall_isCycle_even`, `SimpleGraph.tfae_isBipartite`: König's
  odd-cycle theorem on arbitrary simple graphs.
-/

public section

open Set
open scoped Graph Sym2

universe u v u' v'

namespace Graph

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G K : Graph α β} {H : Graph α' β'} {A B A₁ B₁ A₂ B₂ : Set α}

/-! ### Displayed Bipartitions and Bipartite Multigraphs -/

/-- A displayed bipartition of a multigraph `G : Graph α β` into vertex subsets `A, B : Set α`:
`A` and `B` are disjoint, `V(G) ⊆ A ∪ B`, and every link of `G` has one endpoint in `A` and the
other endpoint in `B`. -/
structure IsBipartiteWith (G : Graph α β) (A B : Set α) : Prop where
  /-- The two vertex parts are disjoint. -/
  disjoint : Disjoint A B
  /-- Every actual vertex of `G` belongs to `A ∪ B`. -/
  vertexSet_subset : V(G) ⊆ A ∪ B
  /-- Every link of `G` connects a vertex in `A` to a vertex in `B` in either direction. -/
  mem_of_isLink : ∀ ⦃e x y⦄, G.IsLink e x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

/-- Unfolding characterization of `Graph.IsBipartiteWith`. -/
theorem isBipartiteWith_def (G : Graph α β) (A B : Set α) :
    G.IsBipartiteWith A B ↔
      Disjoint A B ∧ V(G) ⊆ A ∪ B ∧
        ∀ ⦃e x y⦄, G.IsLink e x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) :=
  ⟨fun h ↦ ⟨h.disjoint, h.vertexSet_subset, h.mem_of_isLink⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A multigraph `G` is bipartite if it admits a displayed bipartition `(A, B)`. -/
def IsBipartite (G : Graph α β) : Prop :=
  ∃ A B : Set α, G.IsBipartiteWith A B

/-- Unfolding characterization of `Graph.IsBipartite`. -/
theorem isBipartite_def (G : Graph α β) :
    G.IsBipartite ↔ ∃ A B : Set α, G.IsBipartiteWith A B :=
  Iff.rfl

namespace IsBipartiteWith

/-- Swapping the two parts of a bipartition yields a bipartition. -/
protected theorem symm (h : G.IsBipartiteWith A B) : G.IsBipartiteWith B A where
  disjoint := h.disjoint.symm
  vertexSet_subset := h.vertexSet_subset.trans (union_comm A B).subset
  mem_of_isLink _ _ _ he := (h.mem_of_isLink he).symm

/-- Every actual vertex of `G` lies in `A` or in `B`. -/
theorem mem_or_mem (h : G.IsBipartiteWith A B) {x : α} (hx : x ∈ V(G)) : x ∈ A ∨ x ∈ B :=
  h.vertexSet_subset hx

/-- For an actual vertex `x ∈ V(G)`, `x ∉ A` holds if and only if `x ∈ B`. -/
theorem notMem_left_iff (h : G.IsBipartiteWith A B) {x : α} (hx : x ∈ V(G)) :
    x ∉ A ↔ x ∈ B :=
  ⟨(h.mem_or_mem hx).resolve_left, fun hxB ↦ disjoint_right.mp h.disjoint hxB⟩

/-- For an actual vertex `x ∈ V(G)`, `x ∉ B` holds if and only if `x ∈ A`. -/
theorem notMem_right_iff (h : G.IsBipartiteWith A B) {x : α} (hx : x ∈ V(G)) :
    x ∉ B ↔ x ∈ A :=
  h.symm.notMem_left_iff hx

/-- If `G.IsLink e x y` and `x ∈ A`, then `y ∈ B`. -/
theorem mem_right_of_isLink (h : G.IsBipartiteWith A B) {e : β} {x y : α}
    (he : G.IsLink e x y) (hx : x ∈ A) : y ∈ B :=
  (h.mem_of_isLink he).elim And.right fun hxy ↦
    absurd hx (disjoint_right.mp h.disjoint hxy.1)

/-- If `G.IsLink e x y` and `x ∈ B`, then `y ∈ A`. -/
theorem mem_left_of_isLink (h : G.IsBipartiteWith A B) {e : β} {x y : α}
    (he : G.IsLink e x y) (hx : x ∈ B) : y ∈ A :=
  h.symm.mem_right_of_isLink he hx

/-- Along any link `G.IsLink e x y`, membership in `A` flips between the two endpoints. -/
theorem mem_left_iff_notMem_left_of_isLink (h : G.IsBipartiteWith A B) {e : β} {x y : α}
    (he : G.IsLink e x y) : x ∈ A ↔ y ∉ A := by
  rw [h.notMem_left_iff he.right_mem]
  exact ⟨h.mem_right_of_isLink he, h.mem_left_of_isLink he.symm⟩

/-- Intersecting both parts of a bipartition with `V(G)` yields a bipartition of `G` whose parts
are subsets of `V(G)`. -/
theorem inter_vertexSet (h : G.IsBipartiteWith A B) :
    G.IsBipartiteWith (A ∩ V(G)) (B ∩ V(G)) where
  disjoint := h.disjoint.mono inter_subset_left inter_subset_left
  vertexSet_subset x hx := by
    rcases h.mem_or_mem hx with hxA | hxB
    · exact Or.inl ⟨hxA, hx⟩
    · exact Or.inr ⟨hxB, hx⟩
  mem_of_isLink e x y he := by
    rcases h.mem_of_isLink he with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · exact Or.inl ⟨⟨hxA, he.left_mem⟩, ⟨hyB, he.right_mem⟩⟩
    · exact Or.inr ⟨⟨hxB, he.left_mem⟩, ⟨hyA, he.right_mem⟩⟩

/-- If `A ⊆ V(G)` and `B ⊆ V(G)`, then `A ∪ B = V(G)`. -/
theorem union_eq_vertexSet (h : G.IsBipartiteWith A B) (hA : A ⊆ V(G)) (hB : B ⊆ V(G)) :
    A ∪ B = V(G) :=
  Subset.antisymm (union_subset hA hB) h.vertexSet_subset

/-- If `B ⊆ V(G)`, then `B = V(G) \ A`. -/
theorem right_eq_sdiff_vertexSet (h : G.IsBipartiteWith A B) (hB : B ⊆ V(G)) :
    B = V(G) \ A := by
  ext x
  simp only [mem_sdiff]
  exact ⟨fun hxB ↦ ⟨hB hxB, disjoint_right.mp h.disjoint hxB⟩,
    fun ⟨hxG, hxA⟩ ↦ (h.notMem_left_iff hxG).mp hxA⟩

/-- If `A ⊆ V(G)`, then `A = V(G) \ B`. -/
theorem left_eq_sdiff_vertexSet (h : G.IsBipartiteWith A B) (hA : A ⊆ V(G)) :
    A = V(G) \ B :=
  h.symm.right_eq_sdiff_vertexSet hA

/-- A displayed bipartition of `G` restricts to a displayed bipartition of any subgraph `K ≤ G`. -/
theorem anti (hKG : K ≤ G) (h : G.IsBipartiteWith A B) : K.IsBipartiteWith A B where
  disjoint := h.disjoint
  vertexSet_subset := hKG.vertexSet_mono.trans h.vertexSet_subset
  mem_of_isLink _ _ _ he := h.mem_of_isLink (he.mono hKG)

/-- Deleting edges preserves a displayed bipartition. -/
theorem deleteEdges (h : G.IsBipartiteWith A B) (F : Set β) :
    (G.deleteEdges F).IsBipartiteWith A B :=
  h.anti deleteEdges_le

/-- Deleting vertices preserves a displayed bipartition. -/
theorem deleteVerts (h : G.IsBipartiteWith A B) (S : Set α) :
    (G.deleteVerts S).IsBipartiteWith A B :=
  h.anti deleteVerts_le

/-- Inducing on a vertex subset `S ⊆ V(G)` preserves a displayed bipartition. -/
theorem induce {S : Set α} (hS : S ⊆ V(G)) (h : G.IsBipartiteWith A B) :
    (G.induce S).IsBipartiteWith A B :=
  h.anti (G.induce_le hS)

/-- A displayed bipartition witnesses that `G` is bipartite. -/
theorem isBipartite (h : G.IsBipartiteWith A B) : G.IsBipartite :=
  ⟨A, B, h⟩

/-- Every multigraph admitting a displayed bipartition is loopless. -/
theorem loopless (h : G.IsBipartiteWith A B) : G.Loopless where
  not_isLoopAt e x hx := by
    rcases h.mem_of_isLink hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩ <;>
      exact disjoint_left.mp h.disjoint hxA hxB

end IsBipartiteWith

/-- `Graph.IsBipartiteWith` is symmetric in its two vertex sets. -/
theorem isBipartiteWith_comm : G.IsBipartiteWith A B ↔ G.IsBipartiteWith B A :=
  ⟨IsBipartiteWith.symm, IsBipartiteWith.symm⟩

/-- A multigraph `G` is bipartite if and only if it admits a bipartition `(A, B)` with
`A ⊆ V(G)` and `B ⊆ V(G)`. -/
theorem isBipartite_iff_exists_subset_vertexSet :
    G.IsBipartite ↔ ∃ A B : Set α, A ⊆ V(G) ∧ B ⊆ V(G) ∧ G.IsBipartiteWith A B :=
  ⟨fun ⟨A, B, h⟩ ↦ ⟨A ∩ V(G), B ∩ V(G), inter_subset_right, inter_subset_right,
    h.inter_vertexSet⟩, fun ⟨A, B, _, _, h⟩ ↦ ⟨A, B, h⟩⟩

/-- Bipartiteness is downward closed under subgraphs. -/
theorem IsBipartite.anti (hKG : K ≤ G) (hG : G.IsBipartite) : K.IsBipartite :=
  let ⟨A, B, h⟩ := hG
  ⟨A, B, h.anti hKG⟩

/-- Deleting edges preserves bipartiteness. -/
theorem IsBipartite.deleteEdges (hG : G.IsBipartite) (F : Set β) :
    (G.deleteEdges F).IsBipartite :=
  hG.anti deleteEdges_le

/-- Deleting vertices preserves bipartiteness. -/
theorem IsBipartite.deleteVerts (hG : G.IsBipartite) (S : Set α) :
    (G.deleteVerts S).IsBipartite :=
  hG.anti deleteVerts_le

/-- Every bipartite multigraph is loopless. -/
theorem IsBipartite.loopless (hG : G.IsBipartite) : G.Loopless :=
  let ⟨_, _, h⟩ := hG
  h.loopless

/-- A multigraph with a loop is not bipartite. -/
theorem not_isBipartite_of_isLoopAt {e : β} {x : α} (h : G.IsLoopAt e x) :
    ¬ G.IsBipartite :=
  fun hG ↦ hG.loopless.not_isLoopAt e x h

/-- The empty multigraph `⊥` has the empty bipartition `(∅, ∅)`. -/
@[simp]
theorem isBipartiteWith_bot_empty : (⊥ : Graph α β).IsBipartiteWith ∅ ∅ where
  disjoint := disjoint_empty ∅
  vertexSet_subset := by simp
  mem_of_isLink _ _ _ he := by simp at he

/-- The empty multigraph `⊥` is bipartite. -/
@[simp]
theorem isBipartite_bot : (⊥ : Graph α β).IsBipartite :=
  isBipartiteWith_bot_empty.isBipartite

/-- An edgeless multigraph `Graph.noEdge V β` has the bipartition `(V, ∅)`. -/
theorem isBipartiteWith_noEdge (V : Set α) : (Graph.noEdge V β).IsBipartiteWith V ∅ where
  disjoint := disjoint_empty V
  vertexSet_subset := by simp
  mem_of_isLink _ _ _ he := by simp at he

/-- Every edgeless multigraph `Graph.noEdge V β` is bipartite. -/
@[simp]
theorem isBipartite_noEdge (V : Set α) : (Graph.noEdge V β).IsBipartite :=
  (isBipartiteWith_noEdge V).isBipartite

/-- Two distinct vertices `u ≠ w` joined by an arbitrary set `F` of parallel edges form a
bipartite multigraph with bipartition `({u}, {w})`. -/
theorem isBipartiteWith_banana {u w : α} (huw : u ≠ w) (F : Set β) :
    (Graph.banana u w F).IsBipartiteWith {u} {w} where
  disjoint := disjoint_singleton.mpr huw
  vertexSet_subset x hx := by
    simp only [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hx | hx
    · exact Or.inl (mem_singleton_iff.mpr hx)
    · exact Or.inr (mem_singleton_iff.mpr hx)
  mem_of_isLink e x y he := by
    simp only [banana_isLink] at he
    rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨mem_singleton_iff.mpr hx, mem_singleton_iff.mpr hy⟩
    · exact Or.inr ⟨mem_singleton_iff.mpr hx, mem_singleton_iff.mpr hy⟩

/-- For distinct vertices `u ≠ w`, `Graph.banana u w F` is bipartite for any edge set `F`. -/
theorem isBipartite_banana {u w : α} (huw : u ≠ w) (F : Set β) :
    (Graph.banana u w F).IsBipartite :=
  (isBipartiteWith_banana huw F).isBipartite

/-! ### Simple-Graph Reduction, Finite Bipartitions, Isomorphisms, and Connected Uniqueness -/

/-- A displayed bipartition `(A, B)` of `G` induces a `SimpleGraph.IsBipartiteWith` on
`G.toSimpleGraph` by pulling `A` and `B` back to `V(G)`. -/
theorem IsBipartiteWith.toSimpleGraph (h : G.IsBipartiteWith A B) :
    G.toSimpleGraph.IsBipartiteWith {x : V(G) | (x : α) ∈ A} {x : V(G) | (x : α) ∈ B} where
  disjoint := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact Set.disjoint_left.mp h.disjoint hxA hxB
  mem_of_adj x y hadj := by
    obtain ⟨_, e, he⟩ := (G.toSimpleGraph_adj x y).mp hadj
    exact h.mem_of_isLink he

/-- The underlying simple graph of a bipartite multigraph is bipartite. -/
theorem IsBipartite.toSimpleGraph (hG : G.IsBipartite) : G.toSimpleGraph.IsBipartite :=
  let ⟨_, _, h⟩ := hG
  h.toSimpleGraph.isBipartite

/-- A multigraph `G` is bipartite if and only if `G` is loopless and its underlying simple graph
`G.toSimpleGraph` is bipartite. -/
theorem isBipartite_iff_loopless_and_toSimpleGraph_isBipartite :
    G.IsBipartite ↔ G.Loopless ∧ G.toSimpleGraph.IsBipartite := by
  refine ⟨fun hG ↦ ⟨hG.loopless, hG.toSimpleGraph⟩, fun ⟨hloop, hsim⟩ ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hsim
  refine ⟨Subtype.val '' s, V(G) \ Subtype.val '' s, ?_, ?_, ?_⟩
  · exact disjoint_sdiff_right
  · intro x hx
    by_cases hxs : x ∈ Subtype.val '' s
    · exact Or.inl hxs
    · exact Or.inr ⟨hx, hxs⟩
  · intro e x y he
    have hne : x ≠ y := @IsLink.ne _ _ _ _ _ _ hloop he
    let vx : V(G) := ⟨x, he.left_mem⟩
    let vy : V(G) := ⟨y, he.right_mem⟩
    have hadj : G.toSimpleGraph.Adj vx vy :=
      (G.toSimpleGraph_adj vx vy).mpr ⟨Subtype.coe_ne_coe.mp hne, e, he⟩
    rcases hst.mem_of_adj hadj with ⟨hxs, hyt⟩ | ⟨hxt, hys⟩
    · refine Or.inl ⟨⟨vx, hxs, rfl⟩, he.right_mem, ?_⟩
      rintro ⟨vy', hvy's, hvy'eq⟩
      have hvy : vy' = vy := Subtype.ext hvy'eq
      exact Set.disjoint_left.mp hst.disjoint (hvy ▸ hvy's) hyt
    · refine Or.inr ⟨⟨he.left_mem, ?_⟩, ⟨vy, hys, rfl⟩⟩
      rintro ⟨vx', hvx's, hvx'eq⟩
      have hvx : vx' = vx := Subtype.ext hvx'eq
      exact Set.disjoint_left.mp hst.disjoint (hvx ▸ hvx's) hxt

/-- The multigraph associated to a simple graph is simple (loopless and without parallel edges). -/
instance instSimpleOfSimpleGraph (H : SimpleGraph α) : (Graph.ofSimpleGraph H).Simple where
  toLoopless := inferInstance
  eq_of_isLink _ _ _ _ he hf := by
    rw [Graph.ofSimpleGraph_isLink] at he hf
    exact he.1.trans hf.1.symm

/-- For a simple graph `H : SimpleGraph α`, the associated multigraph `Graph.ofSimpleGraph H` is
bipartite if and only if `H` is bipartite. -/
@[simp]
theorem isBipartite_ofSimpleGraph_iff (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).IsBipartite ↔ H.IsBipartite := by
  rw [isBipartite_iff_loopless_and_toSimpleGraph_isBipartite,
    and_iff_right (inferInstance : (Graph.ofSimpleGraph H).Loopless)]
  exact SimpleGraph.colorable_congr (Graph.toSimpleGraphOfSimpleGraphIso H)

/-- Every finite `Graph.IsBipartition` gives a displayed `Graph.IsBipartiteWith` via ambient
coercions. -/
theorem IsBipartition.isBipartiteWith {L R : Finset V(G)} (h : G.IsBipartition L R) :
    G.IsBipartiteWith (Subtype.val '' (L : Set V(G))) (Subtype.val '' (R : Set V(G))) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxL, rfl⟩ ⟨y, hyR, hyx⟩
    exact Finset.disjoint_left.mp h.disjoint hxL (Subtype.ext hyx.symm ▸ hyR)
  vertexSet_subset x hx := by
    rcases h.mem_or_mem ⟨x, hx⟩ with hxL | hxR
    · exact Or.inl ⟨⟨x, hx⟩, hxL, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, hxR, rfl⟩
  mem_of_isLink e x y he := by
    let vx : V(G) := ⟨x, he.left_mem⟩
    let vy : V(G) := ⟨y, he.right_mem⟩
    rcases h.isLink (x := vx) (y := vy) he with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact Or.inl ⟨⟨vx, hxL, rfl⟩, ⟨vy, hyR, rfl⟩⟩
    · exact Or.inr ⟨⟨vx, hxR, rfl⟩, ⟨vy, hyL, rfl⟩⟩

/-- Every finite `Graph.IsBipartition` witnesses `G.IsBipartite`. -/
theorem IsBipartition.isBipartite {L R : Finset V(G)} (h : G.IsBipartition L R) :
    G.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- When `V(G)` is finite, `G` is bipartite if and only if `G` admits a finite
`Graph.IsBipartition`. -/
theorem isBipartite_iff_exists_isBipartition [Finite V(G)] :
    G.IsBipartite ↔ ∃ L R : Finset V(G), G.IsBipartition L R := by
  refine ⟨fun ⟨A, B, h⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ h.isBipartite⟩
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let L : Finset V(G) := Finset.univ.filter fun x : V(G) ↦ (x : α) ∈ A
  let R : Finset V(G) := Finset.univ.filter fun x : V(G) ↦ (x : α) ∈ B
  refine ⟨L, R, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [Finset.mem_filter] at hxL hxR
    exact Set.disjoint_left.mp h.disjoint hxL.2 hxR.2
  · intro x
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.mem_or_mem x.property
  · intro e x y he
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.mem_of_isLink he

/-- A multigraph isomorphism transports a displayed bipartition along `Iso.mapVertexSet`. -/
theorem Iso.isBipartiteWith_mapVertexSet (f : G.Iso H) (h : G.IsBipartiteWith A B) :
    H.IsBipartiteWith (f.mapVertexSet A) (f.mapVertexSet B) where
  disjoint := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    let vy : V(H) := ⟨y, f.mapVertexSet_subset_vertexSet A hyA⟩
    exact Set.disjoint_left.mp h.disjoint
      ((f.mem_mapVertexSet_iff A vy).mp hyA) ((f.mem_mapVertexSet_iff B vy).mp hyB)
  vertexSet_subset y hy := by
    let vy : V(H) := ⟨y, hy⟩
    rcases h.mem_or_mem (f.vertexEquiv.symm vy).property with hA | hB
    · exact Or.inl ((f.mem_mapVertexSet_iff A vy).mpr hA)
    · exact Or.inr ((f.mem_mapVertexSet_iff B vy).mpr hB)
  mem_of_isLink e x y he := by
    let ve : E(H) := ⟨e, he.edge_mem⟩
    let vx : V(H) := ⟨x, he.left_mem⟩
    let vy : V(H) := ⟨y, he.right_mem⟩
    have heG : G.IsLink (f.edgeEquiv.symm ve) (f.vertexEquiv.symm vx) (f.vertexEquiv.symm vy) := by
      simpa using (f.symm.map_isLink_iff ve vx vy).mpr he
    rcases h.mem_of_isLink heG with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · exact Or.inl ⟨(f.mem_mapVertexSet_iff A vx).mpr hxA, (f.mem_mapVertexSet_iff B vy).mpr hyB⟩
    · exact Or.inr ⟨(f.mem_mapVertexSet_iff B vx).mpr hxB, (f.mem_mapVertexSet_iff A vy).mpr hyA⟩

/-- Bipartiteness is invariant under multigraph isomorphism. -/
theorem Iso.isBipartite_iff (f : G.Iso H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨A, B, h⟩ ↦ ⟨f.mapVertexSet A, f.mapVertexSet B, f.isBipartiteWith_mapVertexSet h⟩,
    fun ⟨A, B, h⟩ ↦ ⟨f.symm.mapVertexSet A, f.symm.mapVertexSet B,
      f.symm.isBipartiteWith_mapVertexSet h⟩⟩

/-! ### Walk-Length Alternation and Connected Uniqueness -/

/-- Along any walk `p` in `G` starting at `x ∈ V(G)`, `p.length` is even if and only if the
endpoints `x` and `y` have the same membership status in `A`. -/
theorem IsBipartiteWith.even_length_iff (h : G.IsBipartiteWith A B) {x y : α}
    (hx : x ∈ V(G)) (p : G.Walk x y) :
    Even p.length ↔ (x ∈ A ↔ y ∈ A) := by
  induction p with
  | nil => simp
  | @cons x z y e he q ih =>
    have hstep : x ∈ A ↔ z ∉ A := h.mem_left_iff_notMem_left_of_isLink he
    have hih : Even q.length ↔ (z ∈ A ↔ y ∈ A) := ih he.right_mem
    rw [Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hih,
      hstep]
    tauto

/-- Along any walk `p` in `G` starting at `x ∈ V(G)`, `p.length` is odd if and only if the
endpoints `x` and `y` have opposite membership status in `A`. -/
theorem IsBipartiteWith.odd_length_iff (h : G.IsBipartiteWith A B) {x y : α}
    (hx : x ∈ V(G)) (p : G.Walk x y) :
    Odd p.length ↔ (x ∈ A ↔ y ∉ A) := by
  rw [← Nat.not_even_iff_odd, h.even_length_iff hx p]
  tauto

/-- Every closed walk in a multigraph admitting a displayed bipartition has even length. -/
theorem IsBipartiteWith.even_length_closed_walk (h : G.IsBipartiteWith A B) {u : α}
    (p : G.Walk u u) : Even p.length := by
  rcases p with _ | ⟨e, he, q⟩
  · simp
  · exact (h.even_length_iff he.left_mem (.cons e he q)).mpr Iff.rfl

/-- Every closed walk in a bipartite multigraph has even length. -/
theorem IsBipartite.even_length_closed_walk (hG : G.IsBipartite) {u : α}
    (p : G.Walk u u) : Even p.length :=
  let ⟨_, _, h⟩ := hG
  h.even_length_closed_walk p

/-- On a connected multigraph `G`, any two bipartitions `(A₁, B₁)` and `(A₂, B₂)` with
`A₁, B₁, A₂, B₂ ⊆ V(G)` either coincide or differ by swapping the two parts. -/
theorem Connected.eq_or_eq_swap_of_isBipartiteWith (hG : G.Connected)
    (h₁ : G.IsBipartiteWith A₁ B₁) (h₂ : G.IsBipartiteWith A₂ B₂)
    (hA₁ : A₁ ⊆ V(G)) (hB₁ : B₁ ⊆ V(G)) (hA₂ : A₂ ⊆ V(G)) (hB₂ : B₂ ⊆ V(G)) :
    (A₁ = A₂ ∧ B₁ = B₂) ∨ (A₁ = B₂ ∧ B₁ = A₂) := by
  obtain ⟨u, huG⟩ := hG.nonempty
  have hwalk : ∀ v ∈ V(G), (u ∈ A₁ ↔ v ∈ A₁) ↔ (u ∈ A₂ ↔ v ∈ A₂) := by
    intro v hvG
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hG.reachable huG hvG)
    exact (h₁.even_length_iff huG p).symm.trans (h₂.even_length_iff huG p)
  by_cases hu : u ∈ A₁ ↔ u ∈ A₂
  · left
    have hA : A₁ = A₂ := by
      ext v
      constructor
      · intro hv₁
        have hstep := hwalk v (hA₁ hv₁)
        tauto
      · intro hv₂
        have hstep := hwalk v (hA₂ hv₂)
        tauto
    refine ⟨hA, ?_⟩
    rw [h₁.right_eq_sdiff_vertexSet hB₁, h₂.right_eq_sdiff_vertexSet hB₂, hA]
  · right
    have hAB : A₁ = B₂ := by
      ext v
      constructor
      · intro hv₁
        have hvG := hA₁ hv₁
        rw [← h₂.notMem_left_iff hvG]
        have hstep := hwalk v hvG
        tauto
      · intro hv₂
        have hvG := hB₂ hv₂
        have hv₂' : v ∉ A₂ := (h₂.notMem_left_iff hvG).mpr hv₂
        have hstep := hwalk v hvG
        tauto
    refine ⟨hAB, ?_⟩
    have hBA : B₁ = A₂ := by
      ext v
      constructor
      · intro hv₁
        have hvG := hB₁ hv₁
        have hv₁' : v ∉ A₁ := (h₁.notMem_left_iff hvG).mpr hv₁
        have hstep := hwalk v hvG
        tauto
      · intro hv₂
        have hvG := hA₂ hv₂
        rw [← h₁.notMem_left_iff hvG]
        have hstep := hwalk v hvG
        tauto
    exact hBA

/-! ### Closed-Walk Odd-Cycle Extraction -/

namespace Walk

private theorem isCycle_of_nodup_tail_of_odd {u : α} (p : G.Walk u u)
    (hp : Odd p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  rcases p with _ | @⟨_, x, _, e₁, h₁, p₁⟩
  · simp at hp
  rcases p₁ with _ | @⟨_, y, _, e₂, h₂, p₂⟩
  · rw [← h₁.toWalk_eq_cons]
    exact h₁.isCycle_toWalk
  rcases p₂ with _ | @⟨_, z, _, e₃, h₃, q⟩
  · exfalso
    obtain ⟨k, hk⟩ := hp
    simp only [Walk.length_cons, Walk.length_nil] at hk
    omega
  have hpath : (Walk.cons e₂ h₂ (Walk.cons e₃ h₃ q)).IsPath := by
    rw [Walk.isPath_def]
    simpa only [Walk.support_cons, List.tail_cons] using hnodup
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, ?_⟩
  have hpath₁ : (Walk.cons e₃ h₃ q).IsPath ∧ x ∉ (Walk.cons e₃ h₃ q).support :=
    (Walk.isPath_cons e₂ h₂ (Walk.cons e₃ h₃ q)).mp hpath
  have hpath₂ : q.IsPath ∧ y ∉ q.support :=
    (Walk.isPath_cons e₃ h₃ q).mp hpath₁.1
  intro he₁
  simp only [Walk.edges_cons, List.mem_cons] at he₁
  have hxnot : x ∉ (Walk.cons e₃ h₃ q).support := hpath₁.2
  have hynot : y ∉ q.support := hpath₂.2
  have hy_in : y ∈ (Walk.cons e₃ h₃ q).support := Walk.start_mem_support _
  have hu_in : u ∈ q.support := q.end_mem_support
  rcases he₁ with he₁₂ | he₁₃ | he₁
  · have h₁' : G.IsLink e₂ u x := he₁₂ ▸ h₁
    rcases h₁'.eq_and_eq_or_eq_and_eq h₂ with ⟨_, hxy⟩ | ⟨huy, _⟩
    · exact hxnot (by rwa [hxy])
    · exact hynot (by rwa [← huy])
  · have h₁' : G.IsLink e₃ u x := he₁₃ ▸ h₁
    rcases h₁'.eq_and_eq_or_eq_and_eq h₃ with ⟨huy, _⟩ | ⟨_, hxy⟩
    · exact hynot (by rwa [← huy])
    · exact hxnot (by rwa [hxy])
  · have hmem : x ∈ q.support := q.mem_support_of_isLink_of_mem_edges h₁.symm he₁
    exact hpath₁.2 (by rw [Walk.support_cons]; exact List.mem_cons_of_mem y hmem)

/-- If `G` admits a closed walk `p` of odd length, then `G` admits an actual vertex `w ∈ V(G)` and
an odd-length cycle `c` based at `w` whose traversed edges all appear in `p.edges`. -/
theorem exists_isCycle_odd_of_odd_length {u : α} (p : G.Walk u u) (hp : Odd p.length) :
    ∃ w ∈ V(G), ∃ c : G.Walk w w, c.IsCycle ∧ Odd c.length ∧ ∀ e ∈ c.edges, e ∈ p.edges := by
  classical
  suffices ∀ n, ∀ {u : α} (p : G.Walk u u), p.length = n → Odd p.length →
      ∃ w ∈ V(G), ∃ c : G.Walk w w, c.IsCycle ∧ Odd c.length ∧ ∀ e ∈ c.edges, e ∈ p.edges from
    this p.length p rfl hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p hlen hp
    have hpos : 0 < p.length := Odd.pos hp
    have huG : u ∈ V(G) := p.support_subset_vertexSet_of_pos hpos u p.start_mem_support
    by_cases hnodup : p.support.tail.Nodup
    · exact ⟨u, huG, p, isCycle_of_nodup_tail_of_odd p hp hnodup, hp, fun _ he ↦ he⟩
    · rcases p with _ | ⟨e₁, h₁, q⟩
      · simp at hp
      have hqnot : ¬ q.support.Nodup := by simpa using hnodup
      have hsplit : ∃ w, ∃ (q₁ : G.Walk _ w) (q₂ : G.Walk w w) (q₃ : G.Walk w u),
          0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
        clear hlen hp hpos huG hnodup e₁ h₁
        induction q with
        | nil => simp at hqnot
        | @cons x y z e he r ihr =>
          rw [Walk.support_cons, List.nodup_cons] at hqnot
          by_cases hxr : x ∈ r.support
          · refine ⟨x, .nil, .cons e he (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
            simp [r.takeUntil_append_dropUntil hxr]
          · have hrnot : ¬ r.support.Nodup := fun hr ↦ hqnot ⟨hxr, hr⟩
            obtain ⟨w, r₁, r₂, r₃, hr₂, rfl⟩ := ihr hrnot
            exact ⟨w, .cons e he r₁, r₂, r₃, hr₂, by simp⟩
      obtain ⟨w, q₁, q₂, q₃, hq₂pos, rfl⟩ := hsplit
      let p' : G.Walk u u := Walk.cons e₁ h₁ (q₁.append q₃)
      have hsum : p'.length + q₂.length = n := by
        subst hlen
        simp only [p', Walk.length_cons, Walk.length_append]
        omega
      have hlt₁ : p'.length < n := by omega
      have hlt₂ : q₂.length < n := by
        have : 0 < p'.length := by simp [p']
        omega
      have hodd_or : Odd p'.length ∨ Odd q₂.length := by
        by_contra! hneven
        have heven : Even n := hsum ▸ Even.add hneven.1 hneven.2
        exact (Nat.not_even_iff_odd.mpr (hlen ▸ hp)) heven
      rcases hodd_or with hoddp' | hoddq₂
      · obtain ⟨w', hw'G, c, hc, hcodd, hcedges⟩ := ih p'.length hlt₁ p' rfl hoddp'
        refine ⟨w', hw'G, c, hc, hcodd, fun e he ↦ ?_⟩
        have hep' := hcedges e he
        simp only [p', Walk.edges_cons, Walk.edges_append, List.mem_cons,
          List.mem_append] at hep' ⊢
        tauto
      · obtain ⟨w', hw'G, c, hc, hcodd, hcedges⟩ := ih q₂.length hlt₂ q₂ rfl hoddq₂
        refine ⟨w', hw'G, c, hc, hcodd, fun e he ↦ ?_⟩
        have heq₂ := hcedges e he
        simp only [Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append]
        tauto

end Walk

/-! ### König's Odd-Cycle Theorem on Arbitrary Multigraphs and Simple Graphs -/

/-- Every closed walk in `G` has even length if and only if every cycle in `G` has even length. -/
theorem forall_walk_even_iff_forall_isCycle_even :
    (∀ ⦃u : α⦄ (p : G.Walk u u), Even p.length) ↔
      ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → Even p.length := by
  refine ⟨fun h u p _ ↦ h p, fun h u p ↦ ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨w, _, c, hc, hcodd, _⟩ := p.exists_isCycle_odd_of_odd_length hodd
  exact (Nat.not_even_iff_odd.mpr hcodd) (h c hc)

/-- **König's Odd-Cycle Characterization (Closed Walks)**: a multigraph `G` (without finiteness or
connectivity assumptions) is bipartite if and only if every closed walk in `G` has even length. -/
theorem isBipartite_iff_forall_walk_even :
    G.IsBipartite ↔ ∀ ⦃u : α⦄ (p : G.Walk u u), Even p.length := by
  refine ⟨fun hG _ p ↦ hG.even_length_closed_walk p, fun hwalk ↦ ?_⟩
  classical
  let s : Setoid V(G) := ⟨fun x y ↦ G.Reachable x y, G.reachable_is_equivalence⟩
  let r : ∀ x ∈ V(G), α := fun x hx ↦ (Quotient.out (Quotient.mk s ⟨x, hx⟩) : V(G)).val
  have hr_mem : ∀ x (hx : x ∈ V(G)), r x hx ∈ V(G) :=
    fun x hx ↦ (Quotient.out (Quotient.mk s ⟨x, hx⟩) : V(G)).property
  have hr_reach : ∀ x (hx : x ∈ V(G)), G.Reachable (r x hx) x := fun x hx ↦ by
    have hq : @Quotient.mk _ s (Quotient.out (Quotient.mk s ⟨x, hx⟩)) = Quotient.mk s ⟨x, hx⟩ :=
      Quotient.out_eq (Quotient.mk s ⟨x, hx⟩)
    exact Quotient.exact hq
  have hr_eq : ∀ {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)),
      G.Reachable x y → r x hx = r y hy := by
    intro x y hx hy hxy
    have hmk : Quotient.mk s ⟨x, hx⟩ = Quotient.mk s ⟨y, hy⟩ := Quotient.sound hxy
    exact congrArg (fun q ↦ (Quotient.out q : V(G)).val) hmk
  let A : Set α := {x | ∃ hx : x ∈ V(G), ∃ p : G.Walk (r x hx) x, Even p.length}
  let B : Set α := {x | ∃ hx : x ∈ V(G), ∃ p : G.Walk (r x hx) x, Odd p.length}
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨hx, p, hp⟩ ⟨_, q, hq⟩
    have hlen : Odd (p.append q.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse]
      exact hp.add_odd hq
    exact (Nat.not_even_iff_odd.mpr hlen) (hwalk (p.append q.reverse))
  · intro x hx
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hr_reach x hx)
    rcases Nat.even_or_odd p.length with hp | hp
    · exact Or.inl ⟨hx, p, hp⟩
    · exact Or.inr ⟨hx, p, hp⟩
  · intro e x y he
    have hxG : x ∈ V(G) := he.left_mem
    have hyG : y ∈ V(G) := he.right_mem
    have hreq : r x hxG = r y hyG := hr_eq hxG hyG he.reachable
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hr_reach x hxG)
    let p' : G.Walk (r y hyG) y := (p.append he.toWalk).copy hreq rfl
    have hp'len : p'.length = p.length + 1 := by simp [p']
    rcases Nat.even_or_odd p.length with hp | hp
    · exact Or.inl ⟨⟨hxG, p, hp⟩, ⟨hyG, p', hp'len ▸ hp.add_one⟩⟩
    · exact Or.inr ⟨⟨hxG, p, hp⟩, ⟨hyG, p', hp'len ▸ hp.add_odd odd_one⟩⟩

/-- **König's Odd-Cycle Theorem**: a multigraph `G` (without finiteness or connectivity
assumptions) is bipartite if and only if every cycle in `G` has even length. -/
theorem isBipartite_iff_forall_isCycle_even :
    G.IsBipartite ↔ ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → Even p.length :=
  isBipartite_iff_forall_walk_even.trans forall_walk_even_iff_forall_isCycle_even

/-- **König's Odd-Cycle Theorem (TFAE)**: for any multigraph `G : Graph α β`, the following are
equivalent:
1. `G` is bipartite (`G.IsBipartite`);
2. every closed walk in `G` has even length;
3. every cycle in `G` has even length. -/
theorem tfae_isBipartite (G : Graph α β) :
    List.TFAE
      [G.IsBipartite,
       ∀ ⦃u : α⦄ (p : G.Walk u u), Even p.length,
       ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → Even p.length] := by
  tfae_have 1 ↔ 2 := G.isBipartite_iff_forall_walk_even
  tfae_have 2 ↔ 3 := G.forall_walk_even_iff_forall_isCycle_even
  tfae_finish

/-- Every multigraph forest (acyclic multigraph) is bipartite. -/
theorem IsForest.isBipartite (hG : G.IsForest) : G.IsBipartite :=
  isBipartite_iff_forall_isCycle_even.mpr fun _ p hp ↦ (isForest_def.mp hG p hp).elim

/-! ### Non-Vacuity and Counterexample Witnesses -/

/-- Positive non-vacuity witness: a 2-vertex multigraph on `Bool` with two distinct parallel edges
is bipartite but not simple (parallel edges preserve bipartiteness while violating simplicity). -/
theorem exists_isBipartite_and_not_simple :
    ∃ G : Graph Bool Bool, G.IsBipartite ∧ ¬ G.Simple := by
  refine ⟨Graph.banana false true Set.univ, isBipartite_banana Bool.false_ne_true Set.univ, ?_⟩
  intro hS
  have hlink_f : (Graph.banana false true (Set.univ : Set Bool)).IsLink false false true := by
    simp
  have hlink_t : (Graph.banana false true (Set.univ : Set Bool)).IsLink true false true := by
    simp
  exact Bool.false_ne_true (hS.eq_of_isLink hlink_f hlink_t)

/-- Negative witness on `Bool`: a single loop on `Bool` is not bipartite. -/
theorem exists_not_isBipartite_bool :
    ∃ G : Graph Bool Bool, ¬ G.IsBipartite := by
  refine ⟨Graph.bouquet false {false}, ?_⟩
  apply not_isBipartite_of_isLoopAt (e := false) (x := false)
  simp

/-- Positive and negative separation witness for `Graph.IsBipartiteWith` on `Bool`: the banana
multigraph `Graph.banana false true Set.univ` admits the displayed bipartition `({false}, {true})`
but does not admit the trivial partition `(Set.univ, ∅)`. -/
theorem exists_isBipartiteWith_and_not_isBipartiteWith_bool :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    G.IsBipartiteWith {false} {true} ∧ ¬ G.IsBipartiteWith Set.univ ∅ := by
  refine ⟨isBipartiteWith_banana Bool.false_ne_true Set.univ, fun h ↦ ?_⟩
  have hlink : (Graph.banana false true (Set.univ : Set Bool)).IsLink false false true := by simp
  rcases h.mem_of_isLink hlink with ⟨_, hmem⟩ | ⟨hmem, _⟩ <;> exact hmem

end Graph

namespace SimpleGraph

variable {V : Type u} {H : SimpleGraph V}

/-- Every closed walk in a simple graph `H` has even length if and only if every cycle in `H` has
even length. -/
theorem forall_walk_even_iff_forall_isCycle_even :
    (∀ ⦃u : V⦄ (p : H.Walk u u), Even p.length) ↔
      ∀ ⦃u : V⦄ (p : H.Walk u u), p.IsCycle → Even p.length := by
  refine ⟨fun h u p _ ↦ h p, fun h u p ↦ ?_⟩
  have hG : ∀ ⦃u : V⦄ (q : (Graph.ofSimpleGraph H).Walk u u), q.IsCycle → Even q.length := by
    intro w q hq
    simpa using h q.toSimpleGraph ((Graph.Walk.isCycle_toSimpleGraph_iff q).mpr hq)
  simpa using (Graph.forall_walk_even_iff_forall_isCycle_even.mpr hG) p.toGraph

/-- **König's Odd-Cycle Theorem for Simple Graphs**: a simple graph `H` on an arbitrary vertex type
`V` is bipartite (`2`-colorable) if and only if every cycle in `H` has even length. -/
theorem isBipartite_iff_forall_isCycle_even :
    H.IsBipartite ↔ ∀ ⦃u : V⦄ (p : H.Walk u u), p.IsCycle → Even p.length :=
  isBipartite_iff_forall_walk_even_length.trans forall_walk_even_iff_forall_isCycle_even

/-- **König's Odd-Cycle Theorem for Simple Graphs (TFAE)**: for any simple graph
`H : SimpleGraph V`, the following are equivalent:
1. `H` is bipartite (`H.IsBipartite`);
2. every closed walk in `H` has even length;
3. every cycle in `H` has even length. -/
theorem tfae_isBipartite (H : SimpleGraph V) :
    List.TFAE
      [H.IsBipartite,
       ∀ ⦃u : V⦄ (p : H.Walk u u), Even p.length,
       ∀ ⦃u : V⦄ (p : H.Walk u u), p.IsCycle → Even p.length] := by
  tfae_have 1 ↔ 2 := isBipartite_iff_forall_walk_even_length
  tfae_have 2 ↔ 3 := H.forall_walk_even_iff_forall_isCycle_even
  tfae_finish

/-- Negative non-vacuity witness on `Fin 3`: the complete graph `⊤ : SimpleGraph (Fin 3)` (triangle
`K₃`) is a simple loopless graph that is not bipartite. -/
theorem not_isBipartite_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rw [isBipartite_iff_forall_walk_even_length]
  intro h
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  have hp : Even p.length := h 0 p
  have hlen : p.length = 3 := rfl
  rw [hlen] at hp
  obtain ⟨k, hk⟩ := hp
  omega

end SimpleGraph

namespace Graph

/-- Negative non-vacuity witness on `Fin 3`: the multigraph associated to the triangle `K₃` on
`Fin 3` is a simple (hence loopless) multigraph that is not bipartite. -/
theorem exists_simple_and_not_isBipartite :
    ∃ G : Graph (Fin 3) (Sym2 (Fin 3)), G.Simple ∧ ¬ G.IsBipartite := by
  refine ⟨Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3)), inferInstance, ?_⟩
  rw [isBipartite_ofSimpleGraph_iff]
  exact SimpleGraph.not_isBipartite_top_fin_three

end Graph
