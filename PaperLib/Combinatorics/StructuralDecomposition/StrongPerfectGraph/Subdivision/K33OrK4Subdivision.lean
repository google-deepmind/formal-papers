/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.CrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33Subgraph.OutsideComponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33Subgraph.Spanning
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K4SubdivisionSubgraph
import Mathlib.Tactic.TypeStar

/-!
# Bipartite cyclically 3-connected graphs

A bipartite cyclically 3-connected graph is `K₃,₃`, or a subdivision of `K₄`, or it has a subgraph
that is a subdivision of `K₄` with a nondegenerate line graph.

The proof starts from a subdivision of `K₄` in the graph `H`, which exists since `H` is cyclically
3-connected. If it is degenerate, then it gives two disjoint tracks `P` and `Q` with both ends of
`P` adjacent to both ends of `Q`. If no other track joins `P` to `Q`, then `H` is a subdivision of
`K₄`. Otherwise `H` has a `K₃,₃` subgraph. Either this subgraph has all vertices of `H`, and then
`H` is `K₃,₃`, or a component outside it gives a nondegenerate subdivision of `K₄`.

## Main results

* `k33_or_k4Subdivision_or_nondegenerate_subgraph`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `H` be bipartite and cyclically 3-connected. Then `H` is isomorphic to `K₃,₃`, or `H` is a
subdivision of `K₄`, or `H` has a subgraph that is a subdivision of `K₄` whose line graph is
nondegenerate. This is statement 5.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem k33_or_k4Subdivision_or_nondegenerate_subgraph {W : Type*} [Finite W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H ∨
    (∃ S : H.Subgraph,
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe) := by
  by_cases hnd : ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe
  · exact Or.inr (Or.inr hnd)
  -- From now on every subdivision of `K₄` in `H` is degenerate.
  have hdeg : ∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
      DegenerateK4Appearance S.coe := fun S hS =>
    not_not.mp fun h => hnd ⟨S, hS, nondegenerateAppearance_K4_iff.mpr h⟩
  obtain ⟨S, hS⟩ := hc3.exists_k4_subdivision_subgraph
  obtain ⟨P, Q, p₁, p₂, q₁, q₂, hPQ⟩ :=
    exists_endsJoined_of_degenerate_subgraph hbip S hS (hdeg S hS)
  by_cases hno : ∀ (R : List W) (x y : W), IsTrackFrom H R x y → x ∈ P → y ∈ Q →
      ∃ p ∈ ({p₁, p₂} : Set W), ∃ q ∈ ({q₁, q₂} : Set W), s(p, q) ∈ trackEdges R
  · exact Or.inr (Or.inl (hc3.isSubdivision_k4_of_no_cross_track hPQ hno))
  push Not at hno
  obtain ⟨R, x, y, hR, hx, hy, hE⟩ := hno
  obtain ⟨a, b, ha, hb, hadj⟩ := exists_k33_of_cross_track hdeg hPQ hR hx hy hE
  by_cases hspan : ∀ v, v ∈ Set.range a ∪ Set.range b
  · exact Or.inl (iso_k33_of_spanning hbip ha hb hadj hspan)
  · obtain ⟨v, hv⟩ := not_forall.mp hspan
    exact absurd (hc3.exists_nondegenerate_k4_of_k33 ha hb hadj hv) hnd

end PaperLib.PerfectGraph
