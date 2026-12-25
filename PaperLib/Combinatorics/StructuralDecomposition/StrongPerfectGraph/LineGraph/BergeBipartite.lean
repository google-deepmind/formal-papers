/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.TwoTrackHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# A graph without triangles whose line graph is an induced subgraph of a Berge graph

Let the line graph of `H` be isomorphic to an induced subgraph of a Berge graph `G`. A cycle of `H`
with at least four vertices gives an induced cycle of the same length in the line graph, and hence a
hole of `G`. So this cycle is even. If `H` has no triangle, then all its cycles are even, and `H` is
bipartite.

## Main results

* `isBipartite_of_lineGraph_iso`: the graph `H` is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge, let `φ` be an isomorphism from the line graph of `H` to an induced subgraph of
`G`, and let `H` have no triangle. Then `H` is bipartite. -/
theorem isBipartite_of_lineGraph_iso {V W : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj a c) : H.IsBipartite := by
  refine isBipartite_of_odd_tracks fun a b q hab hq he => ?_
  -- a track with only one edge would use the edge `ab`
  have h3 : 3 ≤ q.length := by
    have h2 := hq.two_le_length_iff.mpr hab.ne
    by_contra hc
    exact he ((hq.trackEdges_eq_singleton_of_length_one (by rw [pathLength]; omega)).superset rfl)
  have h4 : q.length ≠ 3 := by
    intro h
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp h
    obtain rfl : x = a := by simpa using hq.head?_eq
    obtain rfl : z = b := by simpa using hq.getLast?_eq
    exact htri _ _ _ (hq.isTrackList.adj 0 (by simp)) (hq.isTrackList.adj 1 (by simp)) hab
  have heven := even_pathLength_add_of_common_ends hG φ (isTrackFrom_pair hab) hq
    (by rwa [trackEdges_pair, Set.disjoint_singleton_left])
    (fun z hz _ => by simpa using hz) (by grind [pathLength])
  rw [show pathLength [a, b] = 1 from rfl, Nat.even_add] at heven
  exact Nat.not_even_iff_odd.mp fun h => absurd (heven.mpr h) (by decide)

end PaperLib.PerfectGraph
