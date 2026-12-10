/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.TwoVertexCoverOutcome
import Mathlib.Tactic.TypeStar

/-!
# When no branch meets every edge of `X`

This file proves the last case of the theorem on edge sets with no even track. If some branch-vertex
has two edges outside `X`, `X` has two disjoint edges, and no branch meets every edge of `X`, then
`X` is the set of edges at two vertices on different sides of the bipartition that are not in a
common branch.

## Main results

* `edgesAtTwoVertices_of_not_someBranchMeetsAll`: with no branch meeting all of `X`, `X` is the set
  of edges at two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. If `X` has two disjoint edges, no branch meets every edge of `X`, and some
branch-vertex has two edges not in `X`, then `EdgesAtTwoVertices` holds. -/
theorem edgesAtTwoVertices_of_not_someBranchMeetsAll [Finite W] (H : SimpleGraph W) (hbip :
    H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotrack : NoEvenTrackBetweenEdges H X) (hdisj : TwoDisjointEdges X)
    (hnoB : ¬ SomeBranchMeetsAll H X) (hnotsat : ¬ SaturatesLineGraph H X) :
    EdgesAtTwoVertices H X := by
  classical
  have := Fintype.ofFinite W
  exact edgesAtTwoVertices_of_not_saturatesLineGraph
    H hbip hc3 X hXE hnotrack hdisj hnoB hnotsat

end PaperLib.PerfectGraph
