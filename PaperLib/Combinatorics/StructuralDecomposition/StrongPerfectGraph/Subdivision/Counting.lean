/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Counting edges of subdivisions

A subdivision has at least as many edges as the graph it subdivides, and a proper subgraph of a
3-connected graph has fewer edges than the graph. These two facts turn arguments that choose a
3-connected graph maximal under enlargement into arguments about the number of edges.

## Main results

* `IsSubdivision.edgeSet_ncard_le`: subdividing adds edges
* `edgeSet_ncard_lt_of_ne_top`: proper subgraphs have fewer edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Subdividing cannot decrease the number of edges: `|E(J)| ≤ |E(D)|` whenever `D` is a
subdivision of `J`. -/
theorem IsSubdivision.edgeSet_ncard_le {U W : Type*} [Finite W]
    {J : SimpleGraph U} {D : SimpleGraph W} (hsub : IsSubdivision J D) :
    J.edgeSet.ncard ≤ D.edgeSet.ncard := by
  obtain ⟨ι, T, hS⟩ := hsub
  -- send each edge of `J` to the first edge of its track
  have key : ∀ e : J.edgeSet, ∃ f : D.edgeSet, ∃ u v : U, J.Adj u v ∧ e.val = s(u, v) ∧
      f.val ∈ trackEdges (T u v) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h2 := hS.toSubdivWitness.two_le_track_length he
      exact ⟨⟨_, (hS.track u v he).adj 0 h2⟩, u, v, he, rfl, 0, h2, rfl⟩
  choose f hf using key
  refine Nat.card_le_card_of_injective f fun e e' h => Subtype.ext ?_
  obtain ⟨u, v, huv, he, hfe⟩ := hf e
  obtain ⟨u', v', hu'v', he', hfe'⟩ := hf e'
  rw [he, he']
  exact hS.toSubdivWitness.trackEdges_disjoint u v u' v' huv hu'v' _ hfe (h ▸ hfe')

/-- A proper subgraph of a graph without isolated vertices misses an edge. -/
theorem exists_adj_and_not_adj_of_ne_top {U' : Type*} {J' : SimpleGraph U'}
    (hnbr : ∀ x, ∃ y, J'.Adj x y) {S : J'.Subgraph} (hSne : S ≠ ⊤) :
    ∃ x y, J'.Adj x y ∧ ¬ S.Adj x y := by
  by_contra! h
  refine hSne (SimpleGraph.Subgraph.ext (Set.eq_univ_of_forall fun x => ?_)
    (funext₂ fun x y => propext ⟨S.adj_sub, h x y⟩))
  obtain ⟨y, hxy⟩ := hnbr x
  exact S.edge_vert (h x y hxy)

/-- A proper subgraph of a 3-connected graph `J'` has fewer edges than `J'`. This is stated for any
graph isomorphic to the subgraph. -/
theorem edgeSet_ncard_lt_of_ne_top {U' : Type*} [Finite U'] (J' : SimpleGraph U')
    (hJ' : J'.IsVertexConnected 3) (S : J'.Subgraph) (hSne : S ≠ ⊤)
    {W : Type*} (Dg : SimpleGraph W) (φ : S.coe ≃g Dg) :
    Dg.edgeSet.ncard < J'.edgeSet.ncard := by
  obtain ⟨x, y, hxy, hS⟩ := exists_adj_and_not_adj_of_ne_top hJ'.exists_adj hSne
  rw [← Set.ncard_congr' φ.mapEdgeSet,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    S.image_coe_edgeSet_coe]
  exact Set.ncard_lt_ncard ⟨S.edgeSet_subset, fun h => hS (h (show s(x, y) ∈ J'.edgeSet from hxy))⟩

end PaperLib.PerfectGraph
