/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
This revision proves the main theorem using the undirected Menger theorem.
See InfiniteMenger.lean and the repository README for the source of that formalization.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the new main-theorem proof and its integration in this revision.
The pre-existing theorem statements, corollary proofs and examples remain credited
to their original contributors.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import PaperLib.Combinatorics.InfiniteMatching.InfiniteMenger

/-!
# Aharoni's Infinite König Duality Theorem

This module proves Ron Aharoni's infinite König duality theorem (*J. London Math. Soc.* (2) **29**
(1984), no. 1, 1–12, Theorem 4.1) by applying the undirected infinite Menger theorem of
Aharoni and Berger to the two classes of a bipartition. In the authors' manuscript,
Theorem 1.6 is the directed Menger theorem and Theorem 1.7 gives the bipartite result.
The module derives singleton-intersection, cover number and hypergraph consequences.
It also gives a complete bipartite example and a sharpness counterexample.

1. **Aharoni–König duality (`\label{thm:im-aharoni-konig}`)**:
   `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover` asserts that in every bipartite simple
   graph `G` (of arbitrary cardinality), there exist a matching `M : G.Subgraph` and a vertex cover
   `C : Set V` of `G` with `C ⊆ M.verts` such that `C` contains precisely one endpoint of every
   edge of `M`.
2. **Graph and hypergraph König duality corollaries (`\label{thm:im-aharoni-konig}`,
   `\label{cor:im-aharoni-konig-hypergraph}`)**:
   - `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_singleton_inter`: reformulates the
     complementary-slackness endpoint selection as `((e : Set V) ∩ C).encard = 1` for every
     `e ∈ M.edgeSet`.
   - `SimpleGraph.IsBipartite.exists_isMatching_vertexCoverNum_eq`: establishes the equality
     `C.encard = M.edgeSet.encard` and `G.vertexCoverNum = M.edgeSet.encard` in `ℕ∞`.
   - `SimpleGraph.IsBipartite.exists_toHypergraph_isMatching_isVertexCover` and
     `SimpleGraph.IsBipartite.toHypergraph_vertexCoverNum_eq_matchingNum`: transport Aharoni's
     duality to the `2`-uniform hypergraph `G.toHypergraph`.
3. **Companions under standard Lean axioms (`\label{subsec:im-konig-duality}`)**:
   - `SimpleGraph.exists_isMatching_isVertexCover_completeBipartiteGraph_of_equiv`: constructs an
     explicit perfect matching and Aharoni–König vertex cover on `completeBipartiteGraph α β` for
     any equivalence `φ : α ≃ β` (including infinite types).
   - `SimpleGraph.not_exists_isMatching_isVertexCover_selection_completeGraph_fin3`: proves that
     dropping `G.IsBipartite` fails on `completeGraph (Fin 3)` (`K₃`).

## Main results

- `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover`
- `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_singleton_inter`
- `SimpleGraph.IsBipartite.exists_isMatching_vertexCoverNum_eq`
- `SimpleGraph.IsBipartite.exists_toHypergraph_isMatching_isVertexCover`
- `SimpleGraph.IsBipartite.toHypergraph_vertexCoverNum_eq_matchingNum`
- `SimpleGraph.exists_isMatching_isVertexCover_completeBipartiteGraph_of_equiv`
- `SimpleGraph.not_exists_isMatching_isVertexCover_selection_completeGraph_fin3`

The numerical equality uses `ℕ∞`, in which all infinite sets have the same size.
The matching and the choice of one endpoint per edge retain the incidence data.

## References

* R. Aharoni, *König's duality theorem for infinite bipartite graphs*,
  J. London Math. Soc. (2) 29 (1984), no. 1, 1–12, Theorem 4.1. DOI 10.1112/jlms/s2-29.1.1.
* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  See Theorems 1.6 and 1.7 of the authors' manuscript.
-/

public section

open scoped Hypergraph

namespace SimpleGraph

universe u v

/-! ### 1. Auxiliary Matching and Vertex-Cover Bridges (under standard Lean axioms) -/

private lemma coe_sym2_pair {V : Type u} (u v : V) :
    (s(u, v) : Set V) = {u, v} := by
  ext x
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma toEdge_eq_of_mem {V : Type u} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {e : M.edgeSet} {w : V} (hw : w ∈ (e.1 : Sym2 V)) :
    hM.toEdge ⟨w, M.mem_verts_of_mem_edge e.2 hw⟩ = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [Subgraph.mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hM.toEdge_eq_of_adj he
    · exact (hM.toEdge_eq_of_adj he.symm).trans (Subtype.ext Sym2.eq_swap)

private lemma encard_edgeSet_le_of_isVertexCover_aux {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (hM : M.IsMatching) (hC : G.IsVertexCover C) :
    M.edgeSet.encard ≤ C.encard := by
  have hne : ∀ e : M.edgeSet, ((e.1 : Set V) ∩ C).Nonempty := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet] at he
      rcases hC (M.adj_sub he) with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  let f : M.edgeSet → C := fun e ↦ ⟨(hne e).choose, (hne e).choose_spec.2⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    have hw₁ : (f e₁ : V) ∈ (e₁.1 : Sym2 V) := (hne e₁).choose_spec.1
    have hw₂ : (f e₁ : V) ∈ (e₂.1 : Sym2 V) := by
      have hval : (f e₁ : V) = (f e₂ : V) := Subtype.ext_iff.mp heq
      rw [hval]
      exact (hne e₂).choose_spec.1
    exact (toEdge_eq_of_mem hM hw₁).symm.trans (toEdge_eq_of_mem hM hw₂)
  exact ENat.card_le_card_of_injective hfinj

private lemma encard_edgeSet_le_vertexCoverNum_aux {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.vertexCoverNum := by
  obtain ⟨C, hC_card, hC⟩ := vertexCoverNum_exists G
  exact hC_card ▸ encard_edgeSet_le_of_isVertexCover_aux hM hC

private lemma encard_eq_encard_edgeSet_of_sel {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V} (hM : M.IsMatching) (hCM : C ⊆ M.verts)
    (hsel : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    C.encard = M.edgeSet.encard := by
  let f : C → M.edgeSet := fun c ↦ hM.toEdge ⟨c.1, hCM c.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      rcases hfc₁ : f c₁ with ⟨e, he⟩
      have hfc₂ : f c₂ = ⟨e, he⟩ := heq.symm.trans hfc₁
      have hm₁ : c₁.1 ∈ e := by
        have h := hM.mem_coe_toEdge (hCM c₁.2)
        rwa [show hM.toEdge ⟨c₁.1, hCM c₁.2⟩ = f c₁ from rfl, hfc₁] at h
      have hm₂ : c₂.1 ∈ e := by
        have h := hM.mem_coe_toEdge (hCM c₂.2)
        rwa [show hM.toEdge ⟨c₂.1, hCM c₂.2⟩ = f c₂ from rfl, hfc₂] at h
      induction e using Sym2.ind with
      | _ u v =>
        rw [Subgraph.mem_edgeSet] at he
        rcases Sym2.mem_iff.mp hm₁ with h₁ | h₁ <;> rcases Sym2.mem_iff.mp hm₂ with h₂ | h₂
        · exact Subtype.ext (h₁.trans h₂.symm)
        · exfalso
          exact ((hsel he).mp (h₁ ▸ c₁.2)) (h₂ ▸ c₂.2)
        · exfalso
          exact ((hsel he).mp (h₂ ▸ c₂.2)) (h₁ ▸ c₁.2)
        · exact Subtype.ext (h₁.trans h₂.symm)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.Adj u v := Subgraph.mem_edgeSet.mp he
        by_cases hu : u ∈ C
        · exact ⟨⟨u, hu⟩, hM.toEdge_eq_of_adj huv⟩
        · have hv : v ∈ C := by
            by_contra hnv
            exact hu ((hsel huv).mpr hnv)
          exact ⟨⟨v, hv⟩, (hM.toEdge_eq_of_adj huv.symm).trans (Subtype.ext Sym2.eq_swap)⟩
  exact ENat.card_congr (Equiv.ofBijective f hbij)

private lemma singleton_inter_encard_of_sel {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} {C : Set V}
    (hsel : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    ∀ e ∈ M.edgeSet, ((e : Set V) ∩ C).encard = 1 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : M.Adj u v := Subgraph.mem_edgeSet.mp he
    rw [coe_sym2_pair]
    by_cases hu : u ∈ C
    · have hv : v ∉ C := (hsel huv).mp hu
      have heq : ({u, v} : Set V) ∩ C = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.resolve_right fun hxv ↦ hv (hxv ▸ hxC),
          fun hx ↦ ⟨Or.inl hx, hx.symm ▸ hu⟩⟩
      rw [heq, Set.encard_singleton]
    · have hv : v ∈ C := by
        by_contra hnv
        exact hu ((hsel huv).mpr hnv)
      have heq : ({u, v} : Set V) ∩ C = {v} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.resolve_left fun hxu ↦ hu (hxu ▸ hxC),
          fun hx ↦ ⟨Or.inr hx, hx.symm ▸ hv⟩⟩
      rw [heq, Set.encard_singleton]

private lemma toHypergraph_isVertexCover_iff {V : Type u} (G : SimpleGraph V) (C : Set V) :
    G.toHypergraph.IsVertexCover C ↔ G.IsVertexCover C := by
  rw [Hypergraph.isVertexCover_iff]
  constructor
  · intro hC u v huv
    obtain ⟨w, hw_pair, hwC⟩ := hC {u, v} (pair_mem_toHypergraph_edgeSet_iff.mpr huv)
    rcases hw_pair with rfl | rfl
    · exact Or.inl hwC
    · exact Or.inr hwC
  · rintro hC _ ⟨u, v, huv, rfl⟩
    rcases hC huv with hu | hv
    · exact ⟨u, Set.mem_insert u {v}, hu⟩
    · exact ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), hv⟩

private lemma toHypergraph_vertexCoverNum_eq_aux {V : Type u} (G : SimpleGraph V) :
    G.toHypergraph.vertexCoverNum = G.vertexCoverNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_card, hC⟩ := vertexCoverNum_exists G
    exact hC_card ▸ ((toHypergraph_isVertexCover_iff G C).mpr hC).vertexCoverNum_le_encard
  · rw [Hypergraph.vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ((toHypergraph_isVertexCover_iff G C).mp hC).vertexCoverNum_le

private lemma toHypergraph_isMatching_image_edgeSet {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    G.toHypergraph.IsMatching ((fun e : Sym2 V ↦ (e : Set V)) '' M.edgeSet) := by
  rw [Hypergraph.isMatching_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only
      rw [coe_sym2_pair, pair_mem_toHypergraph_edgeSet_iff]
      exact M.adj_sub (Subgraph.mem_edgeSet.mp he)
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    dsimp only at hne ⊢
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have heq_sub : (⟨e₁, he₁⟩ : M.edgeSet) = ⟨e₂, he₂⟩ :=
      (toEdge_eq_of_mem hM hw₁).symm.trans (toEdge_eq_of_mem hM hw₂)
    exact hne (congrArg (fun e : Sym2 V ↦ (e : Set V)) (Subtype.ext_iff.mp heq_sub))

/-! ### 2. Aharoni's Infinite König Duality Theorem -/

/-- Every edge crosses the bipartition, hence gives a path of length one. -/
private lemma isVertexCover_of_separates {V : Type u} {G : SimpleGraph V} {A B C : Set V}
    (hAB : G.IsBipartiteWith A B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ∀ q : G.Walk x y, q.IsPath → ∃ v ∈ q.support, v ∈ C) :
    G.IsVertexCover C := by
  have hit {x y : V} (hx : x ∈ A) (hy : y ∈ B) (e : G.Adj x y) : x ∈ C ∨ y ∈ C := by
    obtain ⟨z, hz, hzC⟩ := hsep x hx y hy e.toWalk e.isPath_toWalk
    rw [e.support_toWalk, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hzC
    · exact Or.inr hzC
  intro x y e
  rcases hAB.mem_of_adj e with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hit hx hy e
  · exact (hit hy hx e.symm).symm

/-- **Aharoni's infinite König duality theorem (1984).** In every bipartite simple graph
there is a matching and a vertex cover consisting of one endpoint of each matching edge.
Apply Menger to the two sides. Every edge is already a path between the sides, so the
separator is a vertex cover. It meets the first edge of each path and hence selects its
unique separator vertex. These first edges are disjoint. -/
theorem IsBipartite.exists_isMatching_isVertexCover {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  obtain ⟨ι, a, b, p, C, ha, hb, _, hdisj, hsub, hone, hsep⟩ :=
    PaperLib.SimpleGraph.infiniteMenger G A B
  have hC := isVertexCover_of_separates hAB hsep
  -- Opposite sides are disjoint, so each chosen path has a first edge.
  let d (i : ι) := (p i).snd
  have hadj (i : ι) : G.Adj (a i) (d i) := by
    apply Walk.adj_snd (p := p i)
    apply Walk.not_nil_of_ne
    exact fun h ↦ Set.disjoint_left.mp hAB.disjoint (ha i) (h.symm ▸ hb i)
  let edge (i : ι) := G.subgraphOfAdj (hadj i)
  have verts (i : ι) : (edge i).verts = {a i, d i} := rfl
  have matching (i : ι) : (edge i).IsMatching := Subgraph.IsMatching.subgraphOfAdj _
  have onPath (i : ι) : (edge i).verts ⊆ {x | x ∈ (p i).support} := by
    rw [verts i]
    exact Set.insert_subset (p i).start_mem_support
      (Set.singleton_subset_iff.mpr ((p i).getVert_mem_support 1))
  refine ⟨⨆ i, edge i, C, Subgraph.IsMatching.iSup matching ?_, hC, ?_, ?_⟩
  · intro i j hij
    rw [(matching i).support_eq_verts, (matching j).support_eq_verts]
    exact (hdisj hij).mono (onPath i) (onPath j)
  -- A cover point on the path must be the unique one on its first edge.
  · intro x hx
    obtain ⟨i, hi⟩ := hsub hx
    rw [Subgraph.verts_iSup]
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [verts i]
    rcases hC (hadj i) with h | h
    · exact Set.mem_insert_iff.mpr
        (Or.inl ((hone i).unique ⟨hx, hi⟩ ⟨h, (p i).start_mem_support⟩))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
        ((hone i).unique ⟨hx, hi⟩ ⟨h, (p i).getVert_mem_support 1⟩))
  · intro x y h
    obtain ⟨i, e⟩ := Subgraph.iSup_adj.mp h
    have hx := onPath i ((edge i).edge_vert e)
    have hy := onPath i ((edge i).edge_vert e.symm)
    have adj := (edge i).adj_sub e
    exact ⟨fun u v ↦ adj.ne ((hone i).unique ⟨u, hx⟩ ⟨v, hy⟩),
      fun v ↦ (hC adj).resolve_right v⟩

/-! ### 3. Corollaries of Aharoni's Infinite König Duality Theorem -/

/-- **Singleton-intersection form of Aharoni's infinite König duality theorem.** In every bipartite
simple graph `G` (of arbitrary cardinality), there exist a matching `M` and a vertex cover `C` of
`G` with `C ⊆ M.verts` such that every edge `e ∈ M.edgeSet` meets `C` in a singleton
(`((e : Set V) ∩ C).encard = 1`). -/
theorem IsBipartite.exists_isMatching_isVertexCover_singleton_inter {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ e ∈ M.edgeSet, ((e : Set V) ∩ C).encard = 1 := by
  obtain ⟨M, C, hM, hC, hCM, hsel⟩ := hbip.exists_isMatching_isVertexCover
  exact ⟨M, C, hM, hC, hCM, singleton_inter_encard_of_sel hsel⟩

/-- **Extended-cardinal form of Aharoni's infinite König duality theorem.** In every bipartite
simple graph `G` (of arbitrary cardinality), there exist a matching `M` and a vertex cover `C` of
`G` such that `C.encard = M.edgeSet.encard` and `G.vertexCoverNum = M.edgeSet.encard`. -/
theorem IsBipartite.exists_isMatching_vertexCoverNum_eq {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C.encard = M.edgeSet.encard ∧
        G.vertexCoverNum = M.edgeSet.encard := by
  obtain ⟨M, C, hM, hC, hCM, hsel⟩ := hbip.exists_isMatching_isVertexCover
  have hcard : C.encard = M.edgeSet.encard := encard_eq_encard_edgeSet_of_sel hM hCM hsel
  refine ⟨M, C, hM, hC, hcard, le_antisymm ?_ (encard_edgeSet_le_vertexCoverNum_aux hM)⟩
  exact hcard ▸ hC.vertexCoverNum_le

/-- **Hypergraph form of Aharoni's infinite König duality theorem.** For every bipartite simple
graph `G` (of arbitrary cardinality), the `2`-uniform hypergraph `G.toHypergraph` admits a matching
`F : Set (Set V)` and a vertex cover `C ⊆ V(G.toHypergraph)` with `C ⊆ ⋃₀ F` such that
`(e ∩ C).encard = 1` for every `e ∈ F`. -/
theorem IsBipartite.exists_toHypergraph_isMatching_isVertexCover {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    ∃ (F : Set (Set V)) (C : Set V),
      G.toHypergraph.IsMatching F ∧ C ⊆ V(G.toHypergraph) ∧
        G.toHypergraph.IsVertexCover C ∧ C ⊆ ⋃₀ F ∧
        ∀ e ∈ F, (e ∩ C).encard = 1 := by
  obtain ⟨M, C, hM, hC, hCM, hcard1⟩ := hbip.exists_isMatching_isVertexCover_singleton_inter
  let F : Set (Set V) := (fun e : Sym2 V ↦ (e : Set V)) '' M.edgeSet
  refine ⟨F, C, toHypergraph_isMatching_image_edgeSet hM, ?_,
    (toHypergraph_isVertexCover_iff G C).mpr hC, ?_, ?_⟩
  · rw [toHypergraph_vertexSet]
    exact Set.subset_univ C
  · intro x hxC
    have hxM : x ∈ M.verts := hCM hxC
    rw [hM.verts_eq_biUnion_edgeSet, Set.mem_iUnion₂] at hxM
    obtain ⟨e, he, hxe⟩ := hxM
    exact Set.mem_sUnion_of_mem hxe (Set.mem_image_of_mem _ he)
  · rintro _ ⟨e, he, rfl⟩
    exact hcard1 e he

/-- **Hypergraph cardinal König duality for infinite bipartite graphs.** For every bipartite simple
graph `G` (of arbitrary cardinality), `G.toHypergraph.vertexCoverNum = G.toHypergraph.matchingNum`
and `G.toHypergraph.vertexCoverNum = G.vertexCoverNum`. -/
theorem IsBipartite.toHypergraph_vertexCoverNum_eq_matchingNum {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    G.toHypergraph.vertexCoverNum = G.toHypergraph.matchingNum ∧
      G.toHypergraph.vertexCoverNum = G.vertexCoverNum := by
  obtain ⟨M, C, hM, _, _, hnum⟩ := hbip.exists_isMatching_vertexCoverNum_eq
  let F : Set (Set V) := (fun e : Sym2 V ↦ (e : Set V)) '' M.edgeSet
  have hF : G.toHypergraph.IsMatching F := toHypergraph_isMatching_image_edgeSet hM
  have hinj : Set.InjOn (fun e : Sym2 V ↦ (e : Set V)) M.edgeSet := by
    intro e₁ he₁ e₂ _ heq
    dsimp only at heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [coe_sym2_pair, coe_sym2_pair] at heq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Set V) := heq ▸ Set.mem_insert u₁ {v₁}
        have hv₁ : v₁ ∈ ({u₂, v₂} : Set V) :=
          heq ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton v₁)
        have hne₁ : u₁ ≠ v₁ := (M.adj_sub (Subgraph.mem_edgeSet.mp he₁)).ne
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (hne₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne₁ rfl).elim
  have hFcard : F.encard = M.edgeSet.encard := hinj.encard_image
  have hvh : G.toHypergraph.vertexCoverNum = G.vertexCoverNum :=
    toHypergraph_vertexCoverNum_eq_aux G
  refine ⟨le_antisymm ?_ G.toHypergraph.matchingNum_le_vertexCoverNum, hvh⟩
  rw [hvh, hnum, ← hFcard]
  exact hF.encard_le_matchingNum

/-! ### 4. Base Case and Hypothesis-Sharpness Counterexample (under standard Lean axioms) -/

/-- **Infinite base case under standard Lean axioms.** For any equivalence `φ : α ≃ β` (including
infinite index types such as `ℕ`), `completeBipartiteGraph α β` admits an explicit perfect matching
`M` and vertex cover `C = Set.range Sum.inl` satisfying the Aharoni–König selection condition
`∀ ⦃u v⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)`. -/
theorem exists_isMatching_isVertexCover_completeBipartiteGraph_of_equiv
    {α : Type u} {β : Type v} (φ : α ≃ β) :
    ∃ (M : (completeBipartiteGraph α β).Subgraph) (C : Set (α ⊕ β)),
      M.IsMatching ∧ (completeBipartiteGraph α β).IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : α ⊕ β⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  let M : (completeBipartiteGraph α β).Subgraph :=
    { verts := Set.univ
      Adj := fun x y ↦ match x, y with
        | .inl a, .inr b => φ a = b
        | .inr b, .inl a => φ a = b
        | _, _ => False
      adj_sub := by
        intro x y hxy
        cases x <;> cases y <;> simp at hxy ⊢
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        intro x y hxy
        cases x <;> cases y
        · simp at hxy
        · exact hxy
        · exact hxy
        · simp at hxy⟩ }
  refine ⟨M, Set.range Sum.inl, ?_, ?_, Set.subset_univ _, ?_⟩
  · rintro (a | b) -
    · refine ⟨.inr (φ a), rfl, ?_⟩
      rintro (a' | b') h
      · exact False.elim h
      · change φ a = b' at h
        exact congrArg Sum.inr (Eq.symm h)
    · refine ⟨.inl (φ.symm b), φ.apply_symm_apply b, ?_⟩
      rintro (a' | b') h
      · change φ a' = b at h
        exact congrArg Sum.inl (φ.symm_apply_eq.mpr (Eq.symm h)).symm
      · exact False.elim h
  · intro x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · simp at hxy
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a', rfl⟩
    · simp at hxy
  · intro x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim hxy
    · simp
    · simp
    · exact False.elim hxy

/-- **Sharpness of bipartiteness (`K₃` counterexample).** Dropping `G.IsBipartite` in
`IsBipartite.exists_isMatching_isVertexCover` fails on the non-bipartite triangle
`completeGraph (Fin 3)`: there exist no matching `M` and vertex cover `C` of `completeGraph (Fin 3)`
with `C ⊆ M.verts` and `∀ ⦃u v⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)`. -/
theorem not_exists_isMatching_isVertexCover_selection_completeGraph_fin3 :
    ¬ ∃ (M : (completeGraph (Fin 3)).Subgraph) (C : Set (Fin 3)),
        M.IsMatching ∧ (completeGraph (Fin 3)).IsVertexCover C ∧ C ⊆ M.verts ∧
          ∀ ⦃u v : Fin 3⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  rintro ⟨M, C, hM, hC, hCM, hsel⟩
  have hCcard : C.encard = M.edgeSet.encard := encard_eq_encard_edgeSet_of_sel hM hCM hsel
  let D : Set (Fin 3) := M.verts \ C
  have hselD : ∀ ⦃u v : Fin 3⦄, M.Adj u v → (u ∈ D ↔ v ∉ D) := by
    intro u v huv
    have huM : u ∈ M.verts := M.edge_vert huv
    have hvM : v ∈ M.verts := M.edge_vert huv.symm
    simp only [D, Set.mem_sdiff, huM, hvM, true_and, not_not]
    exact ⟨fun hu ↦ by_contra fun hv ↦ hu ((hsel huv).mpr hv),
      fun hv hu ↦ ((hsel huv).mp hu) hv⟩
  have hDcard : D.encard = M.edgeSet.encard :=
    encard_eq_encard_edgeSet_of_sel hM Set.sdiff_subset hselD
  have hsum : C.encard + D.encard ≤ 3 := by
    calc
      C.encard + D.encard = (C ∪ D).encard :=
        (Set.encard_union_eq disjoint_sdiff_self_right).symm
      _ = M.verts.encard := by rw [Set.union_sdiff_cancel hCM]
      _ ≤ (Set.univ : Set (Fin 3)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = 3 := by simp
  have h3leC : (3 : ℕ∞) ≤ C.encard + 1 := by
    have hvc := hC.vertexCoverNum_le
    simpa [vertexCoverNum_top] using hvc
  have h3leD : (3 : ℕ∞) ≤ D.encard + 1 := hDcard.trans hCcard.symm ▸ h3leC
  have h6le5 : ((6 : ℕ) : ℕ∞) ≤ ((5 : ℕ) : ℕ∞) := by
    calc
      ((6 : ℕ) : ℕ∞) = (3 : ℕ∞) + 3 := rfl
      _ ≤ (C.encard + 1) + (D.encard + 1) := add_le_add h3leC h3leD
      _ = (C.encard + D.encard) + 2 := add_add_add_comm C.encard 1 D.encard 1
      _ ≤ 3 + 2 := add_le_add hsum le_rfl
      _ = ((5 : ℕ) : ℕ∞) := rfl
  have hnat : (6 : ℕ) ≤ 5 := Nat.cast_le.mp h6le5
  omega

end SimpleGraph
