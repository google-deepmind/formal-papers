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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEndsParity
import Mathlib.Tactic.TypeStar

/-!
# When one branch meets every edge of `X`

This file proves the case of the theorem on edge sets with no even track where some branch of `H`
meets every edge of `X`. It takes a shortest stretch of that branch that still meets every edge of
`X`, and then splits on whether the two ends of the stretch lie on the same side of the bipartition.

## Main results

* `noEvenTrackOutcome_of_someBranchMeetsAll`: the outcome when one branch meets every edge of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. If `X` has two disjoint edges and some branch of `H` meets every edge of `X`, then one
of the outcomes in `NoEvenTrackOutcome` holds. -/
theorem noEvenTrackOutcome_of_someBranchMeetsAll [Finite W] (H : SimpleGraph W) (hbip :
    H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotrack : NoEvenTrackBetweenEdges H X) (hdisj : TwoDisjointEdges X)
    (hB : SomeBranchMeetsAll H X) :
    NoEvenTrackOutcome H X := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨B, i, j, hi, hj, hbranch, hij, hmeet, hA₁, hA₂, -⟩ :=
    exists_minimal_window H X hXE hdisj hB
  have houtside : X \ trackEdges (trackSlice B i j) ⊆
      incidentEdges H B[i] ∪ incidentEdges H B[j] :=
    edges_outside_window_meet_an_end
      H X hXE hbranch hij hj hmeet
  rcases same_or_different_biparity
      H hbip B[i] B[j] with hsame | hdiff
  · exact (same_biparity_impossible
      H hc3 X hnotrack hdisj hbranch hij hj hA₁ hA₂ houtside hsame).elim
  · have hempty := different_biparity_exhaustion
      H hbip hc3 X hnotrack hbranch hij hj hA₁ hA₂ houtside hdiff
    rcases classify_after_exhaustion
        H X hbranch hij hj hdiff houtside hempty with h₃ | h₄ | h₅
    · exact Or.inr (Or.inr (Or.inl h₃))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h₄)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₅))))

end PaperLib.PerfectGraph
