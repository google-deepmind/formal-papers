/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Triangle Factors, Edge-Count Bounds, and Bridge-Triangle Equality

This module develops triangle edge sets, vertex-disjoint triangle factors (`K₃`-factors) in simple
graphs, the sharp edge-count inequality for connected graphs admitting a triangle factor, and the
complete structural characterization of graphs attaining equality.

Given a finite connected graph `G = (V, E)` with a triangle factor `T`, contracting each
triangle `t ∈ T` to a single vertex produces a connected quotient graph `H` on `T` whose edge
count is at most the number of cross-triangle edges `|E| - 3|T| = |E| - |V|`. Since `H` is
connected, `H` has at least `|T| - 1` edges, yielding `4|V| ≤ 3|E| + 3` (equivalently
`|V| ≤ 3 ν(G)` in terms of the cyclomatic number `ν(G)`). When equality `3|E| + 3 = 4|V|` holds,
`H` must be a tree and the quotient map on cross-triangle edges must be bijective, forcing every
cross-triangle edge to be a bridge of `G`. Consequently, every simple cycle of `G` has length `3`
and coincides with one of the triangles in `T`, the triangle factor `T` is unique and equals the
set of all triangles of `G`, and every vertex lies in a unique triangle of `G`.

## Main declarations

* `SimpleGraph.triangleEdges`: unordered non-diagonal vertex pairs supported on a finset, with
  `SimpleGraph.triangleEdges_def`, `SimpleGraph.mem_triangleEdges_iff`,
  `SimpleGraph.triangleEdges_triple`, `SimpleGraph.triangleEdges_subset_edgeFinset_of_isClique`,
  `SimpleGraph.card_triangleEdges_of_card_eq_three`,
  `SimpleGraph.disjoint_triangleEdges_of_disjoint`, and `SimpleGraph.eq_of_triangleEdges_eq`.
* `SimpleGraph.exists_simpleCycle_edges_eq_triangleEdges`,
  `SimpleGraph.isThreeClique_of_simpleCycle_length_eq_three`, and
  `SimpleGraph.simpleCycle_length_eq_three_iff_exists_isNClique`: correspondence between
  `3`-cliques and `3`-cycles.
* `SimpleGraph.IsTriangleFactor` and `SimpleGraph.HasTriangleFactor`: vertex-disjoint
  triangle-factor predicates with `SimpleGraph.isTriangleFactor_def`,
  `SimpleGraph.hasTriangleFactor_def`, `SimpleGraph.isTriangleFactor_iff`,
  `SimpleGraph.hasTriangleFactor_iff`, `SimpleGraph.isTriangleFactor_iff_biUnion`,
  `SimpleGraph.IsTriangleFactor.existsUnique_mem`, `SimpleGraph.IsTriangleFactor.mono`,
  `SimpleGraph.HasTriangleFactor.mono`, `SimpleGraph.IsTriangleFactor.map`,
  `SimpleGraph.Iso.isTriangleFactor_iff`, `SimpleGraph.Iso.hasTriangleFactor_iff`,
  `SimpleGraph.IsTriangleFactor.card_mul_three`, `SimpleGraph.HasTriangleFactor.three_dvd_card`,
  `SimpleGraph.IsTriangleFactor.on_connectedComponent`,
  `SimpleGraph.HasTriangleFactor.connectedComponent_toSimpleGraph`,
  `SimpleGraph.not_hasTriangleFactor_of_cliqueFree_three`, and
  `SimpleGraph.not_hasTriangleFactor_bot`.
* `SimpleGraph.Connected.four_mul_card_le_three_mul_card_edgeFinset_add_three`,
  `SimpleGraph.HasTriangleFactor.four_mul_card_le_three_mul_card_edgeFinset_add_three_mul`,
  and `SimpleGraph.HasTriangleFactor.card_le_three_mul_cyclomaticNumber`: edge-count and
  cyclomatic lower bounds for graphs with a triangle factor.
* Equality-case rigidity theorems (when `3 * G.edgeFinset.card + 3 = 4 * Fintype.card V` and
  `G.Connected`):
  `SimpleGraph.Connected.isBridge_of_mem_sdiff_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.simpleCycle_length_eq_three_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.not_four_le_simpleCycle_length_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.existsUnique_isTriangleFactor_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.existsUnique_threeClique_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.edgeDisjointTriangles_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.three_mul_cyclomaticNumber_eq_card_of_card_edgeFinset_eq`,
  `SimpleGraph.Connected.cyclomaticNumber_eq_card_of_card_edgeFinset_eq`, and
  `SimpleGraph.Connected.card_allSimpleCycles_eq_card_of_card_edgeFinset_eq`.
* Concrete witnesses on `K₃`, `twoTrianglesPlusBridge` on `Fin 6`, disconnected `2K₃`, `K₄`, and
  `cycleGraph 6`.

## References

* Vojtěch Dvořák, *Waiter-Client Triangle-Factor Game on the Edges of the Complete Graph*,
  arXiv:2103.00066 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Triangle Edge Sets and 3-Cycles -/

section TriangleEdgesAndCycles

variable {V : Type*}

/-- The finite set of all non-diagonal unordered pairs of distinct vertices in `s`.
When `s` is a `3`-clique of `G`, `triangleEdges s` is the `3`-element edge set of the triangle. -/
def triangleEdges [DecidableEq V] (s : Finset V) : Finset (Sym2 V) :=
  s.offDiag.image fun p ↦ s(p.1, p.2)

/-- Definitional expansion of `SimpleGraph.triangleEdges`. -/
theorem triangleEdges_def [DecidableEq V] (s : Finset V) :
    triangleEdges s = s.offDiag.image fun p ↦ s(p.1, p.2) := rfl

/-- Membership characterization for `SimpleGraph.triangleEdges`. -/
@[simp, grind =]
theorem mem_triangleEdges_iff [DecidableEq V] (s : Finset V) (e : Sym2 V) :
    e ∈ triangleEdges s ↔ ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ s := by
  rw [triangleEdges_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    refine ⟨Sym2.mk_isDiag_iff.not.mpr hab.2.2, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hab.1
    · exact hab.2.1
  · rintro ⟨hnd, hmem⟩
    induction e using Sym2.ind with | _ a b =>
    refine ⟨(a, b), Finset.mem_offDiag.mpr ⟨hmem a (Sym2.mem_mk_left a b),
      hmem b (Sym2.mem_mk_right a b), Sym2.mk_isDiag_iff.not.mp hnd⟩, rfl⟩

/-- Explicit edge list of `triangleEdges` on a triple `{a, b, c}` of pairwise distinct
vertices. -/
theorem triangleEdges_triple [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    triangleEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  simp only [mem_triangleEdges_iff, Finset.mem_insert, Finset.mem_singleton]
  induction e using Sym2.ind with | _ x y =>
  simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hxy, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all
  · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-- If `s` is a clique in `G`, every pair in `triangleEdges s` is an edge of `G`. -/
theorem triangleEdges_subset_edgeFinset_of_isClique {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {s : Finset V} (hs : G.IsClique (s : Set V)) :
    triangleEdges s ⊆ G.edgeFinset := by
  intro e he
  rw [mem_triangleEdges_iff] at he
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he.1
  have ha : a ∈ s := he.2 a (Sym2.mem_mk_left a b)
  have hb : b ∈ s := he.2 b (Sym2.mem_mk_right a b)
  exact mem_edgeFinset.mpr (hs ha hb hab)

/-- Every `3`-element vertex finset spans exactly `3` edges under `triangleEdges`. -/
theorem card_triangleEdges_of_card_eq_three [DecidableEq V] {s : Finset V} (hs : s.card = 3) :
    (triangleEdges s).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  rw [triangleEdges_triple hab hac hbc, Finset.card_eq_three]
  refine ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, rfl⟩
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction

/-- Disjoint vertex finsets have disjoint `triangleEdges` sets. -/
theorem disjoint_triangleEdges_of_disjoint [DecidableEq V] {s t : Finset V}
    (hst : Disjoint s t) : Disjoint (triangleEdges s) (triangleEdges t) := by
  rw [Finset.disjoint_left]
  intro e hes het
  rw [mem_triangleEdges_iff] at hes het
  induction e using Sym2.ind with | _ a b =>
  exact Finset.disjoint_left.mp hst (hes.2 a (Sym2.mem_mk_left a b))
    (het.2 a (Sym2.mem_mk_left a b))

/-- A vertex finset of cardinality at least `2` is uniquely recovered from its `triangleEdges`. -/
theorem eq_of_triangleEdges_eq [DecidableEq V] {s t : Finset V} (hs : 2 ≤ s.card)
    (ht : 2 ≤ t.card) (heq : triangleEdges s = triangleEdges t) : s = t := by
  have hsub : ∀ {a b : Finset V}, 2 ≤ a.card → triangleEdges a ⊆ triangleEdges b → a ⊆ b := by
    intro a b ha hab x hx
    have hcard : 1 ≤ (a.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    obtain ⟨hyx, hya⟩ := Finset.mem_erase.mp hy
    have he : s(x, y) ∈ triangleEdges b := by
      apply hab
      rw [mem_triangleEdges_iff]
      refine ⟨Sym2.mk_isDiag_iff.not.mpr hyx.symm, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      exacts [hx, hya]
    rw [mem_triangleEdges_iff] at he
    exact he.2 x (Sym2.mem_mk_left x y)
  exact Finset.Subset.antisymm (hsub hs heq.subset) (hsub ht heq.symm.subset)

/-- Every `3`-clique in `G` determines an unoriented simple cycle whose edge set is
`triangleEdges s`. -/
theorem exists_simpleCycle_edges_eq_triangleEdges {G : SimpleGraph V} [DecidableEq V]
    {s : Finset V} (hs : G.IsNClique 3 s) :
    ∃ γ : SimpleCycle G, γ.edges = triangleEdges s := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hs
  let q : G.Walk b a := Walk.cons hbc (Walk.cons hac.symm Walk.nil)
  have hqpath : q.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [q, hbc.ne, hab.ne.symm, hac.ne.symm]
  have hmem : s(a, b) ∉ q.edges := by
    intro h
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at h
    rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact hab.ne h1
    · exact hac.ne h1
    · exact hab.ne h2.symm
    · exact hbc.ne h2
  have hcyc : (Walk.cons hab q).IsCycle := (Walk.cons_isCycle_iff q hab).mpr ⟨hqpath, hmem⟩
  refine ⟨SimpleCycle.ofWalk (Walk.cons hab q) hcyc, ?_⟩
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  ext e
  rw [SimpleCycle.mem_edges_ofWalk_iff]
  simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inr (Or.inl rfl)

/-- Every unoriented simple cycle of length `3` in `G` arises as `triangleEdges s` for a
`3`-clique `s` of `G`. -/
theorem isThreeClique_of_simpleCycle_length_eq_three {G : SimpleGraph V} [DecidableEq V]
    {γ : SimpleCycle G} (hlen : γ.length = 3) :
    ∃ s : Finset V, G.IsNClique 3 s ∧ γ.edges = triangleEdges s := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlen
  cases c with
  | nil => simp at hlen
  | cons h₁ q₁ =>
    cases q₁ with
    | nil => simp at hlen
    | cons h₂ q₂ =>
      cases q₂ with
      | nil => simp at hlen
      | cons h₃ q₃ =>
        cases q₃ with
        | nil =>
          refine ⟨{_, _, _}, is3Clique_triple_iff.mpr ⟨h₁, h₃.symm, h₂⟩, ?_⟩
          rw [triangleEdges_triple h₁.ne h₃.ne.symm h₂.ne]
          ext e
          rw [SimpleCycle.mem_edges_ofWalk_iff]
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact Or.inr (Or.inl rfl)
        | cons _ _ => simp at hlen

/-- An unoriented simple cycle has length `3` if and only if its edge set is `triangleEdges s`
for some `3`-clique `s` of `G`. -/
theorem simpleCycle_length_eq_three_iff_exists_isNClique {G : SimpleGraph V} [DecidableEq V]
    (γ : SimpleCycle G) :
    γ.length = 3 ↔ ∃ s : Finset V, G.IsNClique 3 s ∧ γ.edges = triangleEdges s := by
  refine ⟨isThreeClique_of_simpleCycle_length_eq_three, ?_⟩
  rintro ⟨s, hs, hedges⟩
  rw [SimpleCycle.length_def, hedges, card_triangleEdges_of_card_eq_three hs.card_eq]

end TriangleEdgesAndCycles

/-! ### 2. Triangle Factors -/

section TriangleFactorDefs

variable {V W : Type*}

/-- A *triangle factor* (or `K₃`-factor) of a simple graph `G` is a finite set `T` of pairwise
disjoint `3`-cliques covering every vertex of `G`. -/
def IsTriangleFactor (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ v : V, ∃ t ∈ T, v ∈ t

/-- A simple graph *has a triangle factor* if there exists a triangle factor `T` of `G`. -/
def HasTriangleFactor (G : SimpleGraph V) : Prop :=
  ∃ T : Finset (Finset V), G.IsTriangleFactor T

/-- Definitional expansion of `SimpleGraph.IsTriangleFactor`. -/
theorem isTriangleFactor_def (G : SimpleGraph V) (T : Finset (Finset V)) :
    G.IsTriangleFactor T =
      ((∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ v : V, ∃ t ∈ T, v ∈ t) := rfl

/-- Definitional expansion of `SimpleGraph.HasTriangleFactor`. -/
theorem hasTriangleFactor_def (G : SimpleGraph V) :
    G.HasTriangleFactor = ∃ T : Finset (Finset V), G.IsTriangleFactor T := rfl

/-- Characterization of `SimpleGraph.IsTriangleFactor`. -/
@[simp, grind =]
theorem isTriangleFactor_iff (G : SimpleGraph V) (T : Finset (Finset V)) :
    G.IsTriangleFactor T ↔
      (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ v : V, ∃ t ∈ T, v ∈ t := Iff.rfl

/-- Characterization of `SimpleGraph.HasTriangleFactor`. -/
@[simp]
theorem hasTriangleFactor_iff (G : SimpleGraph V) :
    G.HasTriangleFactor ↔ ∃ T : Finset (Finset V), G.IsTriangleFactor T := Iff.rfl

/-- On a finite decidable vertex type, the vertex coverage condition in `IsTriangleFactor`
is equivalent to `T.biUnion id = Finset.univ`. -/
theorem isTriangleFactor_iff_biUnion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Finset (Finset V)) :
    G.IsTriangleFactor T ↔
      (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
        T.biUnion id = Finset.univ := by
  simp [isTriangleFactor_iff, Finset.ext_iff]

/-- Every vertex belongs to a unique triangle of a given triangle factor `T`. -/
theorem IsTriangleFactor.existsUnique_mem {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (v : V) : ∃! t ∈ T, v ∈ t := by
  obtain ⟨t, ht, hvt⟩ := hT.2.2 v
  refine ⟨t, ⟨ht, hvt⟩, fun t' ⟨ht', hvt'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hT.2.1 ht' ht hne) hvt' hvt

/-- A triangle factor of a spanning subgraph `G ≤ H` is also a triangle factor of `H`. -/
theorem IsTriangleFactor.mono {G H : SimpleGraph V} {T : Finset (Finset V)} (hle : G ≤ H)
    (hT : G.IsTriangleFactor T) : H.IsTriangleFactor T :=
  ⟨fun t ht ↦ (hT.1 t ht).mono hle, hT.2.1, hT.2.2⟩

/-- Existence of a triangle factor is upward monotone with respect to `G ≤ H`. -/
theorem HasTriangleFactor.mono {G H : SimpleGraph V} (hle : G ≤ H) (hG : G.HasTriangleFactor) :
    H.HasTriangleFactor :=
  let ⟨T, hT⟩ := hG; ⟨T, hT.mono hle⟩

/-- Transporting a triangle factor along a graph isomorphism `e : G ≃g H`. -/
theorem IsTriangleFactor.map {G : SimpleGraph V} {H : SimpleGraph W} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (e : G ≃g H) :
    H.IsTriangleFactor (T.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t' ht'
    rw [Finset.mem_map] at ht'
    obtain ⟨t, ht, rfl⟩ := ht'
    refine ⟨?_, by simp [(hT.1 t ht).card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact e.map_adj_iff.mpr ((hT.1 t ht).isClique ha hb fun hab ↦ hxy (by simp [hab]))
  · intro t₁' ht₁' t₂' ht₂' hne
    rw [Finset.mem_coe, Finset.mem_map] at ht₁' ht₂'
    obtain ⟨t₁, ht₁, rfl⟩ := ht₁'
    obtain ⟨t₂, ht₂, rfl⟩ := ht₂'
    have hnet : t₁ ≠ t₂ := fun h ↦ hne (by simp [h])
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [Function.Embedding.coeFn_mk] at hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨b, hb, hba⟩ := hx₂
    exact Finset.disjoint_left.mp (hT.2.1 ht₁ ht₂ hnet) ha
      ((e.toEquiv.toEmbedding.injective hba) ▸ hb)
  · intro w
    obtain ⟨t, ht, hvt⟩ := hT.2.2 (e.symm w)
    refine ⟨t.map e.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm w, hvt, e.apply_symm_apply w⟩

/-- A graph isomorphism preserves `IsTriangleFactor` along the image map on triangle finsets. -/
theorem Iso.isTriangleFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : Finset (Finset V)) :
    H.IsTriangleFactor (T.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩) ↔
      G.IsTriangleFactor T := by
  refine ⟨fun hT' ↦ ?_, fun hT ↦ hT.map e⟩
  have hback := hT'.map e.symm
  have heq :
      (T.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩).map
        ⟨Finset.map e.symm.toEquiv.toEmbedding, Finset.map_injective _⟩ = T := by
    ext t
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t', ⟨s, hs, rfl⟩, rfl⟩
      have hss : (s.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = s := by
        ext v
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ ↦ by
          have : u = v := by simpa [← huw] using hwv
          exact this ▸ hu, fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
      rwa [hss]
    · intro ht
      refine ⟨t.map e.toEquiv.toEmbedding, ⟨t, ht, rfl⟩, ?_⟩
      ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ ↦ by
        have : u = v := by simpa [← huw] using hwv
        exact this ▸ hu, fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  rwa [heq] at hback

/-- Isomorphic simple graphs have triangle factors simultaneously. -/
theorem Iso.hasTriangleFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasTriangleFactor ↔ H.HasTriangleFactor :=
  ⟨fun ⟨_, hT⟩ ↦ ⟨_, hT.map e⟩, fun ⟨_, hT⟩ ↦ ⟨_, hT.map e.symm⟩⟩

/-- In a finite graph, any triangle factor `T` satisfies `3 * T.card = Fintype.card V`. -/
theorem IsTriangleFactor.card_mul_three [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) : 3 * T.card = Fintype.card V := by
  classical
  have hbi := (isTriangleFactor_iff_biUnion G T).mp hT
  have hcard : (T.biUnion id).card = ∑ t ∈ T, t.card := Finset.card_biUnion hT.2.1
  rw [hbi.2.2, Finset.card_univ] at hcard
  have hsum : ∑ t ∈ T, t.card = ∑ _t ∈ T, 3 :=
    Finset.sum_congr rfl fun t ht ↦ (hT.1 t ht).card_eq
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
  exact hcard.symm

/-- If a finite graph has a triangle factor, then `3` divides `Fintype.card V`. -/
theorem HasTriangleFactor.three_dvd_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasTriangleFactor) : 3 ∣ Fintype.card V := by
  obtain ⟨T, hT⟩ := hG
  exact ⟨T.card, hT.card_mul_three.symm⟩

/-- Every triangle factor `T` of `G` restricts to a triangle factor on each connected component
`C.toSimpleGraph`, consisting precisely of those triangles of `T` contained in `C`. -/
theorem IsTriangleFactor.on_connectedComponent {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (C : G.ConnectedComponent) :
    ∃ TC : Finset (Finset C),
      C.toSimpleGraph.IsTriangleFactor TC ∧
        ∀ tC : Finset C, tC ∈ TC ↔ tC.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ T := by
  classical
  let f : Finset C ↪ Finset V :=
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩
  let TC : Finset (Finset C) := T.preimage f (f.injective.injOn)
  refine ⟨TC, ⟨?_, ?_, ?_⟩, fun tC ↦ Finset.mem_preimage⟩
  · intro tC htC
    have hmem : tC.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ T := Finset.mem_preimage.mp htC
    have hcl := hT.1 _ hmem
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [C.toSimpleGraph_adj x.property y.property]
      have hx' : x.val ∈ tC.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hy' : y.val ∈ tC.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact hcl.isClique hx' hy' (Subtype.coe_ne_coe.mpr hxy)
    · rw [← Finset.card_map (s := tC) ⟨Subtype.val, Subtype.val_injective⟩]
      exact hcl.card_eq
  · intro tC₁ htC₁ tC₂ htC₂ hne
    rw [Finset.mem_coe] at htC₁ htC₂
    have hmem₁ : tC₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ T := Finset.mem_preimage.mp htC₁
    have hmem₂ : tC₂.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ T := Finset.mem_preimage.mp htC₂
    have hnef : f tC₁ ≠ f tC₂ := fun h ↦ hne (f.injective h)
    have hdisj := hT.2.1 hmem₁ hmem₂ hnef
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_map.mpr ⟨x, hx₁, rfl⟩)
      (Finset.mem_map.mpr ⟨x, hx₂, rfl⟩)
  · intro v
    obtain ⟨t, ht, hv⟩ := hT.2.2 v.val
    have hsub : ∀ w ∈ t, w ∈ C := by
      intro w hw
      by_cases hwv : w = v.val
      · exact hwv ▸ v.property
      · exact C.mem_supp_of_adj_mem_supp v.property ((hT.1 t ht).isClique hv hw (Ne.symm hwv))
    let tC : Finset C := t.subtype (· ∈ C)
    have htC_map : tC.map ⟨Subtype.val, Subtype.val_injective⟩ = t := by
      ext w
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, tC]
      exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ hx, fun hw ↦ ⟨⟨w, hsub w hw⟩, hw, rfl⟩⟩
    refine ⟨tC, Finset.mem_preimage.mpr (by simpa [f] using htC_map ▸ ht), ?_⟩
    simpa [tC] using hv

/-- If `G` has a triangle factor, then every connected component `C.toSimpleGraph` has a triangle
factor. -/
theorem HasTriangleFactor.connectedComponent_toSimpleGraph {G : SimpleGraph V}
    (hG : G.HasTriangleFactor) (C : G.ConnectedComponent) :
    C.toSimpleGraph.HasTriangleFactor := by
  obtain ⟨T, hT⟩ := hG
  obtain ⟨TC, hTC, _⟩ := hT.on_connectedComponent C
  exact ⟨TC, hTC⟩

/-- A nonempty triangle-free graph has no triangle factor. -/
theorem not_hasTriangleFactor_of_cliqueFree_three [Nonempty V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : ¬G.HasTriangleFactor := by
  rintro ⟨T, hT⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨t, ht, _⟩ := hT.2.2 v
  exact hcf t (hT.1 t ht)

/-- The edgeless graph on a nonempty vertex type has no triangle factor. -/
theorem not_hasTriangleFactor_bot [Nonempty V] : ¬(⊥ : SimpleGraph V).HasTriangleFactor :=
  not_hasTriangleFactor_of_cliqueFree_three (cliqueFree_bot (by decide))

end TriangleFactorDefs

/-! ### 3. Edge-Count Lower Bounds and Equality Structure -/

section TriangleFactorBounds

variable {V : Type*}

private noncomputable def factorBlockOf {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (v : V) : T :=
  ⟨Classical.choose (hT.2.2 v), (Classical.choose_spec (hT.2.2 v)).1⟩

private lemma mem_factorBlockOf {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (v : V) : v ∈ (factorBlockOf hT v).val :=
  (Classical.choose_spec (hT.2.2 v)).2

private lemma factorBlockOf_eq_iff {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (v : V) (t : T) : factorBlockOf hT v = t ↔ v ∈ t.val := by
  refine ⟨fun h ↦ h ▸ mem_factorBlockOf hT v, fun hv ↦ ?_⟩
  apply Subtype.ext
  exact (hT.existsUnique_mem v).unique ⟨(factorBlockOf hT v).property, mem_factorBlockOf hT v⟩
      ⟨t.property, hv⟩

private lemma reachable_map_factorBlockOf_of_walk {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) {a b : V} (p : G.Walk a b) :
    (G.map (factorBlockOf hT)).Reachable (factorBlockOf hT a) (factorBlockOf hT b) := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y _ hadj _ ih =>
    by_cases hxy : factorBlockOf hT x = factorBlockOf hT y
    · rwa [hxy]
    · exact (map_adj_apply' hadj hxy).reachable.trans ih

private lemma connected_map_factorBlockOf {G : SimpleGraph V} {T : Finset (Finset V)}
    (hConn : G.Connected) (hT : G.IsTriangleFactor T) :
    (G.map (factorBlockOf hT)).Connected := by
  obtain ⟨v₀⟩ := hConn.nonempty
  have : Nonempty T := ⟨factorBlockOf hT v₀⟩
  refine ⟨fun t₁ t₂ ↦ ?_⟩
  have hne₁ : t₁.val.Nonempty :=
      Finset.card_pos.mp (by rw [(hT.1 t₁.val t₁.property).card_eq]; omega)
  have hne₂ : t₂.val.Nonempty :=
      Finset.card_pos.mp (by rw [(hT.1 t₂.val t₂.property).card_eq]; omega)
  obtain ⟨v₁, hv₁⟩ := hne₁
  obtain ⟨v₂, hv₂⟩ := hne₂
  obtain ⟨p⟩ := hConn v₁ v₂
  have h1 : factorBlockOf hT v₁ = t₁ := (factorBlockOf_eq_iff hT v₁ t₁).mpr hv₁
  have h2 : factorBlockOf hT v₂ = t₂ := (factorBlockOf_eq_iff hT v₂ t₂).mpr hv₂
  rw [← h1, ← h2]
  exact reachable_map_factorBlockOf_of_walk hT p

private lemma biUnion_triangleEdges_subset_edgeFinset {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {T : Finset (Finset V)} (hT : G.IsTriangleFactor T) :
    T.biUnion triangleEdges ⊆ G.edgeFinset :=
  Finset.biUnion_subset.mpr fun t ht ↦
    triangleEdges_subset_edgeFinset_of_isClique (hT.1 t ht).isClique

private lemma card_biUnion_triangleEdges {G : SimpleGraph V} [DecidableEq V]
    {T : Finset (Finset V)} (hT : G.IsTriangleFactor T) :
    (T.biUnion triangleEdges).card = 3 * T.card := by
  rw [Finset.card_biUnion (t := triangleEdges) (fun t₁ ht₁ t₂ ht₂ hne ↦
    disjoint_triangleEdges_of_disjoint (hT.2.1 ht₁ ht₂ hne))]
  have hsum : ∑ t ∈ T, (triangleEdges t).card = ∑ _t ∈ T, 3 :=
    Finset.sum_congr rfl fun t ht ↦ card_triangleEdges_of_card_eq_three (hT.1 t ht).card_eq
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma mem_biUnion_triangleEdges_iff_of_mem_edgeFinset {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {T : Finset (Finset V)} (hT : G.IsTriangleFactor T) {u v : V}
    (huv : s(u, v) ∈ G.edgeFinset) :
    s(u, v) ∈ T.biUnion triangleEdges ↔ factorBlockOf hT u = factorBlockOf hT v := by
  constructor
  · intro he
    rw [Finset.mem_biUnion] at he
    obtain ⟨t, ht, het⟩ := he
    rw [mem_triangleEdges_iff] at het
    have hu : u ∈ t := het.2 u (Sym2.mem_mk_left u v)
    have hv : v ∈ t := het.2 v (Sym2.mem_mk_right u v)
    exact ((factorBlockOf_eq_iff hT u ⟨t, ht⟩).mpr hu).trans
      ((factorBlockOf_eq_iff hT v ⟨t, ht⟩).mpr hv).symm
  · intro heq
    have hadj : G.Adj u v := mem_edgeFinset.mp huv
    refine Finset.mem_biUnion.mpr ⟨(factorBlockOf hT u).val, (factorBlockOf hT u).property, ?_⟩
    rw [mem_triangleEdges_iff]
    refine ⟨Sym2.mk_isDiag_iff.not.mpr hadj.ne, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with hwu | hwv
    · exact hwu ▸ mem_factorBlockOf hT u
    · exact hwv ▸ heq ▸ mem_factorBlockOf hT v

private lemma image_sdiff_map_factorBlockOf_eq_edgeFinset {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {T : Finset (Finset V)} (hT : G.IsTriangleFactor T)
    [DecidableEq T] [Fintype (G.map (factorBlockOf hT)).edgeSet] :
    (G.edgeFinset \ T.biUnion triangleEdges).image (Sym2.map (factorBlockOf hT)) =
      (G.map (factorBlockOf hT)).edgeFinset := by
  ext eH
  induction eH using Sym2.ind with | _ t₁ t₂ =>
  rw [Finset.mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨e, he, hes⟩
    rw [Finset.mem_sdiff] at he
    induction e using Sym2.ind with | _ u v =>
    have hne : factorBlockOf hT u ≠ factorBlockOf hT v :=
      (mem_biUnion_triangleEdges_iff_of_mem_edgeFinset hT he.1).not.mp he.2
    have hadjH : (G.map (factorBlockOf hT)).Adj (factorBlockOf hT u) (factorBlockOf hT v) :=
      map_adj_apply' (mem_edgeFinset.mp he.1) hne
    rw [← hes, Sym2.map_mk]
    exact hadjH
  · intro hadjH
    rw [mem_edgeSet, map_adj'] at hadjH
    obtain ⟨hne, u, v, hadj, hu, hv⟩ := hadjH
    have huv : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    have hnot : s(u, v) ∉ T.biUnion triangleEdges := by
      rw [mem_biUnion_triangleEdges_iff_of_mem_edgeFinset hT huv]
      exact hu.symm ▸ hv.symm ▸ hne
    refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨huv, hnot⟩, ?_⟩
    simp [Sym2.map_mk, hu, hv]

private lemma isBridge_of_mem_sdiff_of_injOn {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {T : Finset (Finset V)} (hT : G.IsTriangleFactor T)
    (hTree : (G.map (factorBlockOf hT)).IsTree)
    (hinj : Set.InjOn (Sym2.map (factorBlockOf hT))
      (G.edgeFinset \ T.biUnion triangleEdges : Finset (Sym2 V)))
    {e : Sym2 V} (he : e ∈ G.edgeFinset \ T.biUnion triangleEdges) :
    G.IsBridge e := by
  induction e using Sym2.ind with | _ u v =>
  have he' := Finset.mem_sdiff.mp he
  have hadj : G.Adj u v := mem_edgeFinset.mp he'.1
  have hne : factorBlockOf hT u ≠ factorBlockOf hT v :=
    (mem_biUnion_triangleEdges_iff_of_mem_edgeFinset hT he'.1).not.mp he'.2
  let t₁ := factorBlockOf hT u
  let t₂ := factorBlockOf hT v
  have hH_bridge : (G.map (factorBlockOf hT)).IsBridge s(t₁, t₂) :=
    isAcyclic_iff_forall_isBridge.mp hTree.isAcyclic (map_adj_apply' hadj hne)
  rw [isBridge_iff] at hH_bridge ⊢
  intro hreach
  apply hH_bridge
  obtain ⟨p⟩ := hreach
  suffices ∀ {a b : V} (q : (G.deleteEdges {s(u, v)}).Walk a b),
      ((G.map (factorBlockOf hT)).deleteEdges {s(t₁, t₂)}).Reachable
        (factorBlockOf hT a) (factorBlockOf hT b) from this p
  intro a b q
  induction q with
  | nil => exact Reachable.rfl
  | @cons x y _ hxy _ ih =>
    rw [deleteEdges_adj] at hxy
    by_cases hblock : factorBlockOf hT x = factorBlockOf hT y
    · rwa [hblock]
    · have hxy_mem : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr hxy.1
      have hxy_sdiff : s(x, y) ∈ G.edgeFinset \ T.biUnion triangleEdges :=
        Finset.mem_sdiff.mpr ⟨hxy_mem,
          (mem_biUnion_triangleEdges_iff_of_mem_edgeFinset hT hxy_mem).not.mpr hblock⟩
      have hneH : s(factorBlockOf hT x, factorBlockOf hT y) ≠ s(t₁, t₂) := by
        intro heq
        apply hxy.2
        exact hinj hxy_sdiff he (by simpa [Sym2.map_mk] using heq)
      have hadj_del : ((G.map (factorBlockOf hT)).deleteEdges {s(t₁, t₂)}).Adj
          (factorBlockOf hT x) (factorBlockOf hT y) :=
        deleteEdges_adj.mpr ⟨map_adj_apply' hxy.1 hblock, hneH⟩
      exact hadj_del.reachable.trans ih

/-- **Edge-count lower bound for connected graphs with a triangle factor**: every finite
connected simple graph `G = (V, E)` admitting a triangle factor satisfies `4 |V| ≤ 3 |E| + 3`. -/
theorem Connected.four_mul_card_le_three_mul_card_edgeFinset_add_three {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor) :
    4 * Fintype.card V ≤ 3 * G.edgeFinset.card + 3 := by
  classical
  obtain ⟨T, hT⟩ := hFac
  let H := G.map (factorBlockOf hT)
  have hH_conn : H.Connected := connected_map_factorBlockOf hConn hT
  have hH_bound : Nat.card T ≤ Nat.card H.edgeSet + 1 := hH_conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, ← edgeFinset_card]
    at hH_bound
  have himg_eq := image_sdiff_map_factorBlockOf_eq_edgeFinset hT
  have hH_le_sdiff : H.edgeFinset.card ≤ (G.edgeFinset \ T.biUnion triangleEdges).card := by
    rw [← himg_eq]
    exact Finset.card_image_le
  have hsdiff_add :
      (G.edgeFinset \ T.biUnion triangleEdges).card + (T.biUnion triangleEdges).card =
        G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (biUnion_triangleEdges_subset_edgeFinset hT)
  have hin_card := card_biUnion_triangleEdges hT
  have hV_card := hT.card_mul_three
  omega

/-- Generalization of `Connected.four_mul_card_le_three_mul_card_edgeFinset_add_three` to
arbitrary (not necessarily connected) finite graphs with a triangle factor:
`4 |V| ≤ 3 |E| + 3 ω(G)`, where `ω(G)` is the number of connected components. -/
theorem HasTriangleFactor.four_mul_card_le_three_mul_card_edgeFinset_add_three_mul
    {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet] (hFac : G.HasTriangleFactor) :
    4 * Fintype.card V ≤ 3 * G.edgeFinset.card + 3 * Nat.card G.ConnectedComponent := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      4 * C.supp.ncard ≤ 3 * C.toSimpleGraph.edgeSet.ncard + 3 := fun C ↦ by
    have hconnC := C.connected_toSimpleGraph
    have hfacC := hFac.connectedComponent_toSimpleGraph C
    have hle := hconnC.four_mul_card_le_three_mul_card_edgeFinset_add_three hfacC
    rw [← Nat.card_eq_fintype_card, ← C.ncard_supp, edgeFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
    exact hle
  have hsum :
      ∑ C : G.ConnectedComponent, 4 * C.supp.ncard ≤
        ∑ C : G.ConnectedComponent, (3 * C.toSimpleGraph.edgeSet.ncard + 3) :=
    Finset.sum_le_sum fun C _ ↦ hcomp C
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  rw [G.sum_connectedComponent_ncard_supp, G.sum_connectedComponent_ncard_edgeSet,
    ← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hsum
  rw [Nat.card_eq_fintype_card]
  simpa [Nat.mul_comm _ 3] using hsum

/-- Any finite simple graph with a triangle factor satisfies `|V| ≤ 3 ν(G)`, where `ν(G)` is
the cyclomatic number. -/
theorem HasTriangleFactor.card_le_three_mul_cyclomaticNumber {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] (hFac : G.HasTriangleFactor) :
    Fintype.card V ≤ 3 * G.cyclomaticNumber := by
  have hbound :=
    hFac.four_mul_card_le_three_mul_card_edgeFinset_add_three_mul
  have hcyc := G.cyclomaticNumber_add_card_verts
  omega

private lemma simpleCycle_edges_mem_triangleFactor_of_cross_isBridge {G : SimpleGraph V}
    [DecidableEq V] [Fintype G.edgeSet] {T : Finset (Finset V)} (hT : G.IsTriangleFactor T)
    (hbridge : ∀ e ∈ G.edgeFinset \ T.biUnion triangleEdges, G.IsBridge e) (γ : SimpleCycle G) :
    (∃ t ∈ T, γ.edges = triangleEdges t) ∧ γ.length = 3 := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hedges_in : ∀ e ∈ c.edges, e ∈ T.biUnion triangleEdges := by
    intro e he
    by_contra hnot
    have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
    exact (hbridge e (Finset.mem_sdiff.mpr ⟨heG, hnot⟩)).notMem_edges_of_isCycle hc he
  have hwalk_block : ∀ {a b : V} (q : G.Walk a b), (∀ e ∈ q.edges, e ∈ T.biUnion triangleEdges) →
      ∀ v ∈ q.support, factorBlockOf hT v = factorBlockOf hT a := by
    intro a b q hq
    induction q with
    | nil =>
      intro v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      rw [hv]
    | @cons x y _ hxy q' ih =>
      have hxy_in : s(x, y) ∈ T.biUnion triangleEdges := hq _ (by simp)
      have hxy_eq : factorBlockOf hT x = factorBlockOf hT y :=
        (mem_biUnion_triangleEdges_iff_of_mem_edgeFinset hT (mem_edgeFinset.mpr hxy)).mp hxy_in
      have hq' : ∀ e ∈ q'.edges, e ∈ T.biUnion triangleEdges :=
        fun e he ↦ hq e (by simp [he])
      intro v hv
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rfl
      · exact (ih hq' v hv').trans hxy_eq.symm
  let t : Finset V := (factorBlockOf hT u).val
  have ht : t ∈ T := (factorBlockOf hT u).property
  have hsub : (SimpleCycle.ofWalk c hc).edges ⊆ triangleEdges t := by
    intro e he
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    induction e using Sym2.ind with | _ x y =>
    have hx_sup : x ∈ c.support := c.fst_mem_support_of_mem_edges he
    have hy_sup : y ∈ c.support := c.snd_mem_support_of_mem_edges he
    have hx_t : x ∈ t :=
      (factorBlockOf_eq_iff hT x (factorBlockOf hT u)).mp (hwalk_block c hedges_in x hx_sup)
    have hy_t : y ∈ t :=
      (factorBlockOf_eq_iff hT y (factorBlockOf hT u)).mp (hwalk_block c hedges_in y hy_sup)
    have hne : x ≠ y := (c.adj_of_mem_edges he).ne
    rw [mem_triangleEdges_iff]
    refine ⟨Sym2.mk_isDiag_iff.not.mpr hne, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    exacts [hx_t, hy_t]
  have hcard_tri : (triangleEdges t).card = 3 :=
    card_triangleEdges_of_card_eq_three (hT.1 t ht).card_eq
  have hcard_le : (triangleEdges t).card ≤ (SimpleCycle.ofWalk c hc).edges.card := by
    have h3 : 3 ≤ (SimpleCycle.ofWalk c hc).length := (SimpleCycle.ofWalk c hc).three_le_length
    rw [SimpleCycle.length_def] at h3
    omega
  have hedges_eq : (SimpleCycle.ofWalk c hc).edges = triangleEdges t :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  refine ⟨⟨t, ht, hedges_eq⟩, ?_⟩
  rw [SimpleCycle.length_def, hedges_eq, hcard_tri]

/-- **Cross-triangle bridge property at equality**: when a finite connected graph `G` with a
triangle factor `T` attains `3 |E| + 3 = 4 |V|`, every cross-triangle edge in
`G.edgeFinset \ T.biUnion triangleEdges` is a bridge of `G`. -/
theorem Connected.isBridge_of_mem_sdiff_of_card_edgeFinset_eq {G : SimpleGraph V} [DecidableEq V]
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    ∀ e ∈ G.edgeFinset \ T.biUnion triangleEdges, G.IsBridge e := by
  classical
  let H := G.map (factorBlockOf hT)
  have hH_conn : H.Connected := connected_map_factorBlockOf hConn hT
  have hH_bound : Nat.card T ≤ Nat.card H.edgeSet + 1 := hH_conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, ← edgeFinset_card]
    at hH_bound
  have himg_eq := image_sdiff_map_factorBlockOf_eq_edgeFinset hT
  have hH_le_sdiff : H.edgeFinset.card ≤ (G.edgeFinset \ T.biUnion triangleEdges).card := by
    rw [← himg_eq]
    exact Finset.card_image_le
  have hsdiff_add :
      (G.edgeFinset \ T.biUnion triangleEdges).card + (T.biUnion triangleEdges).card =
        G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (biUnion_triangleEdges_subset_edgeFinset hT)
  have hin_card := card_biUnion_triangleEdges hT
  have hV_card := hT.card_mul_three
  have hH_card_eq : H.edgeFinset.card + 1 = T.card := by omega
  have hsdiff_eq : H.edgeFinset.card = (G.edgeFinset \ T.biUnion triangleEdges).card := by omega
  have hH_tree : H.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hH_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, ← edgeFinset_card]
    exact hH_card_eq
  have hinj : Set.InjOn (Sym2.map (factorBlockOf hT))
      (G.edgeFinset \ T.biUnion triangleEdges : Finset (Sym2 V)) := by
    rw [← Finset.card_image_iff, himg_eq, hsdiff_eq]
  exact fun e he ↦ isBridge_of_mem_sdiff_of_injOn hT hH_tree hinj he

/-- **Cycle characterization at equality**: when a finite connected graph `G` with a triangle
factor `T` attains `3 |E| + 3 = 4 |V|`, every unoriented simple cycle of `G` has length `3` and
its edge set is `triangleEdges t` for some `t ∈ T`. -/
theorem Connected.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [Fintype G.edgeSet] (hConn : G.Connected)
    {T : Finset (Finset V)} (hT : G.IsTriangleFactor T)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    (∀ γ : SimpleCycle G, ∃ t ∈ T, γ.edges = triangleEdges t) ∧
      ∀ γ : SimpleCycle G, γ.length = 3 := by
  have hbridge := hConn.isBridge_of_mem_sdiff_of_card_edgeFinset_eq hT hEq
  have h := fun γ ↦ simpleCycle_edges_mem_triangleFactor_of_cross_isBridge hT hbridge γ
  exact ⟨fun γ ↦ (h γ).1, fun γ ↦ (h γ).2⟩

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor, every simple
cycle has length `3`. -/
theorem Connected.simpleCycle_length_eq_three_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) (γ : SimpleCycle G) :
    γ.length = 3 := by
  classical
  obtain ⟨T, hT⟩ := hFac
  exact (hConn.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq hT hEq).2 γ

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor, no simple cycle
has length `≥ 4`. -/
theorem Connected.not_four_le_simpleCycle_length_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) (γ : SimpleCycle G) :
    ¬4 ≤ γ.length := by
  have h3 := hConn.simpleCycle_length_eq_three_of_card_edgeFinset_eq hFac hEq γ
  omega

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph, the members of any triangle factor `T`
are precisely the `3`-cliques of `G`. -/
theorem Connected.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V)
    (s : Finset V) :
    s ∈ T ↔ G.IsNClique 3 s := by
  classical
  refine ⟨fun hs ↦ hT.1 s hs, fun hs ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_simpleCycle_edges_eq_triangleEdges hs
  obtain ⟨t, ht, hγt⟩ :=
    (hConn.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq hT hEq).1 γ
  have hst : triangleEdges s = triangleEdges t := hγ.symm.trans hγt
  have hseq : s = t := eq_of_triangleEdges_eq (by rw [hs.card_eq]; decide)
    (by rw [(hT.1 t ht).card_eq]; decide) hst
  exact hseq ▸ ht

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor, the triangle
factor is unique. -/
theorem Connected.existsUnique_isTriangleFactor_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    ∃! T : Finset (Finset V), G.IsTriangleFactor T := by
  obtain ⟨T, hT⟩ := hFac
  refine ⟨T, hT, fun T' hT' ↦ ?_⟩
  ext s
  rw [hConn.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq hT' hEq s,
    hConn.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq hT hEq s]

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor, every vertex
belongs to a unique `3`-clique of `G`. -/
theorem Connected.existsUnique_threeClique_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) (v : V) :
    ∃! s : Finset V, G.IsNClique 3 s ∧ v ∈ s := by
  obtain ⟨T, hT⟩ := hFac
  simpa only [hConn.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq hT hEq] using
    hT.existsUnique_mem v

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor, all triangles
of `G` are pairwise vertex-disjoint and hence edge-disjoint (`EdgeDisjointTriangles`). -/
theorem Connected.edgeDisjointTriangles_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    G.EdgeDisjointTriangles := by
  obtain ⟨T, hT⟩ := hFac
  intro s hs t ht hst
  rw [mem_cliqueSet_iff, ← hConn.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq
    hT hEq s] at hs
  rw [mem_cliqueSet_iff, ← hConn.mem_isTriangleFactor_iff_isThreeClique_of_card_edgeFinset_eq
    hT hEq t] at ht
  have hdisj : Disjoint (s : Set V) (t : Set V) :=
    Finset.disjoint_coe.mpr (hT.2.1 hs ht hst)
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
  exact Set.subsingleton_empty

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph, the cyclomatic number satisfies
`3 ν(G) = |V|`. -/
theorem Connected.three_mul_cyclomaticNumber_eq_card_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    3 * G.cyclomaticNumber = Fintype.card V := by
  have hcyc := hConn.cyclomaticNumber_add_card_verts
  omega

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor `T`, the
cyclomatic number equals `T.card`. -/
theorem Connected.cyclomaticNumber_eq_card_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected) {T : Finset (Finset V)}
    (hT : G.IsTriangleFactor T) (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    G.cyclomaticNumber = T.card := by
  have h1 := hConn.three_mul_cyclomaticNumber_eq_card_of_card_edgeFinset_eq hEq
  have h2 := hT.card_mul_three
  omega

/-- At equality `3 |E| + 3 = 4 |V|` in a connected graph with a triangle factor `T`, the
unoriented simple cycles of `G` are in bijection with `T`, so
`G.allSimpleCycles.card = T.card`. -/
theorem Connected.card_allSimpleCycles_eq_card_of_card_edgeFinset_eq {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hConn : G.Connected)
    {T : Finset (Finset V)} (hT : G.IsTriangleFactor T)
    (hEq : 3 * G.edgeFinset.card + 3 = 4 * Fintype.card V) :
    G.allSimpleCycles.card = T.card := by
  classical
  have hcycle := (hConn.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq hT hEq).1
  have himg : G.allSimpleCycles.image SimpleCycle.edges = T.image triangleEdges := by
    ext s
    simp only [Finset.mem_image, mem_allSimpleCycles, true_and]
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨t, ht, hγ⟩ := hcycle γ
      exact ⟨t, ht, hγ.symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨γ, hγ⟩ := exists_simpleCycle_edges_eq_triangleEdges (hT.1 t ht)
      exact ⟨γ, hγ⟩
  have hleft : (G.allSimpleCycles.image SimpleCycle.edges).card = G.allSimpleCycles.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ SimpleCycle.ext h
  have hright : (T.image triangleEdges).card = T.card :=
    Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq ↦
      eq_of_triangleEdges_eq (by rw [(hT.1 t₁ ht₁).card_eq]; decide)
        (by rw [(hT.1 t₂ ht₂).card_eq]; decide) heq
  rw [← hleft, himg, hright]

end TriangleFactorBounds

/-! ### 4. Concrete Witnesses -/

section TriangleFactorWitnesses

/-- Two disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6` joined by the single bridge
edge `s(2, 3)`. This connected `6`-vertex, `7`-edge graph attains the sharp triangle-factor
equality `3 * 7 + 3 = 4 * 6`. -/
def twoTrianglesPlusBridge : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by
    rintro u v (⟨hu, hv, hne⟩ | ⟨hu, hv, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hne.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨by
    rintro u (⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [hne rfl, hne rfl, absurd h (by decide), absurd h (by decide)]⟩

/-- Decidable adjacency relation for `SimpleGraph.twoTrianglesPlusBridge`. -/
instance : DecidableRel twoTrianglesPlusBridge.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Definitional expansion of `SimpleGraph.twoTrianglesPlusBridge`. -/
theorem twoTrianglesPlusBridge_def (u v : Fin 6) :
    twoTrianglesPlusBridge.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Characterization of adjacency in `SimpleGraph.twoTrianglesPlusBridge`. -/
@[simp, grind =]
theorem twoTrianglesPlusBridge_adj (u v : Fin 6) :
    twoTrianglesPlusBridge.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- `K₃` (`completeGraph (Fin 3)`) has the unique triangle factor `{Finset.univ}`. -/
theorem isTriangleFactor_top_fin_three :
    (completeGraph (Fin 3)).IsTriangleFactor ({Finset.univ} : Finset (Finset (Fin 3))) := by
  refine ⟨fun t ht ↦ ?_, ?_, fun v ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩⟩
  · rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨fun _ _ _ _ hne ↦ hne, by simp⟩
  · simp

/-- `K₃` (`completeGraph (Fin 3)`) is connected, has the unique triangle factor `{Finset.univ}`,
and attains equality `3 * |E| + 3 = 4 * |V|`. -/
theorem hasTriangleFactor_top_fin_three :
    (completeGraph (Fin 3)).Connected ∧
      (completeGraph (Fin 3)).IsTriangleFactor ({Finset.univ} : Finset (Finset (Fin 3))) ∧
      (∃! T : Finset (Finset (Fin 3)), (completeGraph (Fin 3)).IsTriangleFactor T) ∧
      3 * (completeGraph (Fin 3)).edgeFinset.card + 3 = 4 * Fintype.card (Fin 3) := by
  have hConn : (completeGraph (Fin 3)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  have hEq : 3 * (completeGraph (Fin 3)).edgeFinset.card + 3 = 4 * Fintype.card (Fin 3) := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨hConn, isTriangleFactor_top_fin_three, ?_, hEq⟩
  obtain ⟨T, hT, hUniq⟩ := hConn.existsUnique_isTriangleFactor_of_card_edgeFinset_eq
    ⟨_, isTriangleFactor_top_fin_three⟩ hEq
  refine ⟨{Finset.univ}, isTriangleFactor_top_fin_three, fun T' hT' ↦ ?_⟩
  exact (hUniq T' hT').trans (hUniq {Finset.univ} isTriangleFactor_top_fin_three).symm

/-- `twoTrianglesPlusBridge` is connected. -/
theorem connected_twoTrianglesPlusBridge : twoTrianglesPlusBridge.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨2, fun v ↦ ?_⟩
  fin_cases v
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Reachable.rfl
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : twoTrianglesPlusBridge.Adj 2 3)).trans
      (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : twoTrianglesPlusBridge.Adj 2 3)).trans
      (Adj.reachable (by decide))

/-- `{{0, 1, 2}, {3, 4, 5}}` is a triangle factor of `twoTrianglesPlusBridge`. -/
theorem isTriangleFactor_twoTrianglesPlusBridge :
    twoTrianglesPlusBridge.IsTriangleFactor ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
    · exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    dsimp only [Function.onFun, id]
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · exact absurd rfl hne
    · exact by decide
    · exact by decide
    · exact absurd rfl hne
  · intro v
    fin_cases v
    · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by decide⟩
    · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by decide⟩
    · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by decide⟩
    · exact ⟨{3, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
    · exact ⟨{3, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
    · exact ⟨{3, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩

/-- `twoTrianglesPlusBridge` has a triangle factor. -/
theorem hasTriangleFactor_twoTrianglesPlusBridge : twoTrianglesPlusBridge.HasTriangleFactor :=
  ⟨_, isTriangleFactor_twoTrianglesPlusBridge⟩

/-- `twoTrianglesPlusBridge` has exactly `7` edges, attaining `3 * 7 + 3 = 4 * 6`. -/
theorem card_edgeFinset_twoTrianglesPlusBridge :
    twoTrianglesPlusBridge.edgeFinset.card = 7 ∧
      3 * twoTrianglesPlusBridge.edgeFinset.card + 3 = 4 * Fintype.card (Fin 6) := by
  have hcard : twoTrianglesPlusBridge.edgeFinset.card = 7 := by decide
  rw [hcard, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- Applying the main equality theorem to `twoTrianglesPlusBridge`: its triangle factor
`{{0, 1, 2}, {3, 4, 5}}` is unique and every simple cycle has length `3`. -/
theorem twoTrianglesPlusBridge_unique_factor_and_cycles :
    (∃! T : Finset (Finset (Fin 6)), twoTrianglesPlusBridge.IsTriangleFactor T) ∧
      ∀ γ : SimpleCycle twoTrianglesPlusBridge, γ.length = 3 :=
  ⟨connected_twoTrianglesPlusBridge.existsUnique_isTriangleFactor_of_card_edgeFinset_eq
      hasTriangleFactor_twoTrianglesPlusBridge card_edgeFinset_twoTrianglesPlusBridge.2,
    fun γ ↦ connected_twoTrianglesPlusBridge.simpleCycle_length_eq_three_of_card_edgeFinset_eq
      hasTriangleFactor_twoTrianglesPlusBridge card_edgeFinset_twoTrianglesPlusBridge.2 γ⟩

/-- Combined witness for `twoTrianglesPlusBridge`: connected on `6` vertices with `7` edges,
unique triangle factor `{{0, 1, 2}, {3, 4, 5}}`, equality `3 * 7 + 3 = 4 * 6`, and every simple
cycle of length `3`. -/
theorem twoTrianglesPlusBridge_witness :
    twoTrianglesPlusBridge.Connected ∧
      twoTrianglesPlusBridge.edgeFinset.card = 7 ∧
      twoTrianglesPlusBridge.IsTriangleFactor ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) ∧
      (∃! T : Finset (Finset (Fin 6)), twoTrianglesPlusBridge.IsTriangleFactor T) ∧
      3 * twoTrianglesPlusBridge.edgeFinset.card + 3 = 4 * Fintype.card (Fin 6) ∧
      ∀ γ : SimpleCycle twoTrianglesPlusBridge, γ.length = 3 :=
  ⟨connected_twoTrianglesPlusBridge, card_edgeFinset_twoTrianglesPlusBridge.1,
    isTriangleFactor_twoTrianglesPlusBridge, twoTrianglesPlusBridge_unique_factor_and_cycles.1,
    card_edgeFinset_twoTrianglesPlusBridge.2, twoTrianglesPlusBridge_unique_factor_and_cycles.2⟩

/-- Sharpness of `Connected` in `four_mul_card_le_three_mul_card_edgeFinset_add_three`:
the disconnected graph `2K₃ = completeGraph (Fin 3) ⊕g completeGraph (Fin 3)` on `6` vertices has
a triangle factor, `2` connected components, and only `6 < 7` edges, so
`3 * |E| + 3 = 21 < 24 = 4 * |V|`, while the component-adjusted inequality
`4 * |V| ≤ 3 * |E| + 3 * ω` holds with equality. -/
theorem sum_top_fin_three_witness :
    ¬(completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).Connected ∧
      (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).HasTriangleFactor ∧
      Nat.card (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).ConnectedComponent = 2 ∧
      ∀ [Fintype (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).edgeSet],
        (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).edgeFinset.card = 6 ∧
          3 * (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).edgeFinset.card + 3 <
            4 * Fintype.card (Fin 3 ⊕ Fin 3) ∧
          4 * Fintype.card (Fin 3 ⊕ Fin 3) =
            3 * (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).edgeFinset.card +
              3 * Nat.card (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).ConnectedComponent := by
  classical
  let G2 := completeGraph (Fin 3) ⊕g completeGraph (Fin 3)
  have hno_cross : ∀ x y : Fin 3, ¬G2.Reachable (Sum.inl x) (Sum.inr y) := by
    intro x y ⟨w⟩
    suffices h : ∀ {u v : Fin 3 ⊕ Fin 3},
        G2.Walk u v → (∃ a, u = Sum.inl a) → ∃ b, v = Sum.inl b from
      by rcases h w ⟨x, rfl⟩ with ⟨b, hb⟩; cases hb
    intro u v p
    induction p with
    | nil => exact id
    | @cons u m v hadj _ ih =>
      rintro ⟨a, rfl⟩
      rcases m with b | b
      · exact ih ⟨b, rfl⟩
      · simp [G2] at hadj
  have hcomp2 : Nat.card G2.ConnectedComponent = 2 := by
    let f : Bool → G2.ConnectedComponent := fun b ↦
      G2.connectedComponentMk (if b then Sum.inl 0 else Sum.inr 0)
    have hf_bij : Function.Bijective f := by
      refine ⟨fun b₁ b₂ h ↦ ?_, fun c ↦ ?_⟩
      · cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact absurd (ConnectedComponent.exact h).symm (hno_cross 0 0)
        · exact absurd (ConnectedComponent.exact h) (hno_cross 0 0)
      · obtain ⟨v, rfl⟩ := c.exists_rep
        rcases v with a | a
        · refine ⟨true, ConnectedComponent.sound ?_⟩
          by_cases ha : (0 : Fin 3) = a
          · subst ha; exact Reachable.rfl
          · exact Adj.reachable (by simp [G2, ha])
        · refine ⟨false, ConnectedComponent.sound ?_⟩
          by_cases ha : (0 : Fin 3) = a
          · subst ha; exact Reachable.rfl
          · exact Adj.reachable (by simp [G2, ha])
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij).symm).trans
      ((Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool)
  refine ⟨not_connected_sum, ?_, hcomp2, ?_⟩
  · let t₁ : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let t₂ : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    refine ⟨{t₁, t₂}, ?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · refine ⟨fun x hx y hy hxy ↦ ?_, by simp [t₁]⟩
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.coe_univ, Set.mem_univ, true_and, t₁] at hx hy
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        simpa [sum_adj_inl] using fun h ↦ hxy (by simp [h])
      · refine ⟨fun x hx y hy hxy ↦ ?_, by simp [t₂]⟩
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.coe_univ, Set.mem_univ, true_and, t₂] at hx hy
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        simpa [sum_adj_inr] using fun h ↦ hxy (by simp [h])
    · intro s₁ hs₁ s₂ hs₂ hne
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
      dsimp only [Function.onFun, id]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, true_and,
          t₁, t₂] at hx₁ hx₂
        obtain ⟨a, rfl⟩ := hx₁
        obtain ⟨b, hb⟩ := hx₂
        exact Sum.inr_ne_inl hb
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, true_and,
          t₁, t₂] at hx₁ hx₂
        obtain ⟨a, rfl⟩ := hx₁
        obtain ⟨b, hb⟩ := hx₂
        exact Sum.inl_ne_inr hb
      · exact absurd rfl hne
    · intro v
      rcases v with a | b
      · exact ⟨t₁, Finset.mem_insert_self _ _, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      · exact ⟨t₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
  · intro _
    have hcard : (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).edgeFinset.card = 6 := by
      rw [edgeFinset_card, Fintype.card_congr edgeSetSumEquiv, Fintype.card_sum,
        ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    refine ⟨hcard, ?_, ?_⟩
    · rw [hcard, Fintype.card_sum, Fintype.card_fin]
      decide
    · rw [hcard, hcomp2, Fintype.card_sum, Fintype.card_fin]

/-- Negative witness: `K₄` (`completeGraph (Fin 4)`) has no triangle factor, since `3 ∤ 4`. -/
theorem not_hasTriangleFactor_top_fin_four : ¬(completeGraph (Fin 4)).HasTriangleFactor := by
  intro h
  have hdvd := h.three_dvd_card
  rw [Fintype.card_fin] at hdvd
  exact absurd hdvd (by decide)

/-- Negative witness: `cycleGraph 6` is connected on `6` vertices (`3 ∣ 6`), yet has no
triangle factor. -/
theorem not_hasTriangleFactor_cycleGraph_six : ¬(cycleGraph 6).HasTriangleFactor := by
  apply not_hasTriangleFactor_of_cliqueFree_three
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hs
  revert a b c hab hac hbc
  decide

/-- Sharpness of the equality hypothesis `3 * |E| + 3 = 4 * |V|` for uniqueness: `K₆`
(`completeGraph (Fin 6)`) is connected with `15` edges (`4 * 6 < 3 * 15 + 3`) and admits at
least two distinct triangle factors. -/
theorem nonunique_isTriangleFactor_top_fin_six :
    ∃ T₁ T₂ : Finset (Finset (Fin 6)),
      T₁ ≠ T₂ ∧
        (completeGraph (Fin 6)).IsTriangleFactor T₁ ∧
        (completeGraph (Fin 6)).IsTriangleFactor T₂ ∧
        4 * Fintype.card (Fin 6) < 3 * (completeGraph (Fin 6)).edgeFinset.card + 3 := by
  refine ⟨{{0, 1, 2}, {3, 4, 5}}, {{0, 1, 3}, {2, 4, 5}}, by decide, ?_, ?_, ?_⟩
  · exact isTriangleFactor_twoTrianglesPlusBridge.mono (fun _ _ h ↦ h.ne)
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
      · exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
      dsimp only [Function.onFun, id]
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact absurd rfl hne
      · exact by decide
      · exact by decide
      · exact absurd rfl hne
    · intro v
      fin_cases v
      · exact ⟨{0, 1, 3}, Finset.mem_insert_self _ _, by decide⟩
      · exact ⟨{0, 1, 3}, Finset.mem_insert_self _ _, by decide⟩
      · exact ⟨{2, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
      · exact ⟨{0, 1, 3}, Finset.mem_insert_self _ _, by decide⟩
      · exact ⟨{2, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
      · exact ⟨{2, 4, 5}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide

end TriangleFactorWitnesses

end SimpleGraph
