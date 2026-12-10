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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.BigBranchVertexCount
import Mathlib.Tactic.TypeStar

/-!
# At most two branch-vertices meet two edges of `X`

This file states the second part of the theorem on edge sets with no even track. Either `X`
saturates `H`, or `X` is the set of edges at two vertices, or at most two branch-vertices meet more
than one edge of `X`. Exactly two do only when `X` sits at both ends of an odd branch.

## Main results

* `noEvenTrackFinalOutcome_of_outcome`: the count of branch-vertices from the six outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be bipartite and cyclically 3-connected. If one of the outcomes in `NoEvenTrackOutcome`
holds, then `NoEvenTrackFinalOutcome` holds. -/
theorem noEvenTrackFinalOutcome_of_outcome [Finite W] (H : SimpleGraph W) (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (h : NoEvenTrackOutcome H X) :
    NoEvenTrackFinalOutcome H X := by
  classical
  have := Fintype.ofFinite W
  exact noEvenTrackFinalOutcome_of_noEvenTrackOutcome H hbip hc3 X hXE h

end PaperLib.PerfectGraph
