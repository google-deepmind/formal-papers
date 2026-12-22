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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.BigBranchVertexCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.BranchMeetingAllEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TwoVertexCoverOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoTwoDisjointEdges
import Mathlib.Tactic.TypeStar

/-!
# Edge sets with no even track between their edges

Let `H` be bipartite and cyclically 3-connected, and let `X` be a set of edges such that no track of
even length at least four has its two end edges in `X` and no other edge in `X`. Then `X` saturates
the line graph or has one of five special forms. Moreover, at most two branch-vertices meet two
edges of `X`, and if two do, then `X` consists of the edges at the ends of an odd branch, outside
that branch.

## Main results

* `noEvenTrack_outcomes_and_count`: the six outcomes and the count of branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.7)
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Let `H` be bipartite and cyclically 3-connected, and let `X` be a set of edges such that no
track of even length at least four has its end edges in `X` and no other edge in `X`. Then `X`
saturates `L(H)`, or `X` lies at one branch-vertex, or in one branch, or outside a branch it is the
set of edges at one end, or outside an odd branch it is the set of edges at its two ends, or it is
the set of edges at two vertices of different colours not on a common branch. Unless `X` saturates
`L(H)` or has the last form, at most two branch-vertices meet two edges of `X`, and if exactly two
do, the fifth form holds. This is statement 5.7 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem noEvenTrack_outcomes_and_count {W : Type*} [Finite W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H)
    (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotrack : ¬ ∃ (q : List W) (_hq : 5 ≤ q.length),
      IsTrackList H q ∧ Even (pathLength q) ∧
      s(q[0], q[1]) ∈ X ∧ s(q[q.length - 2], q[q.length - 1]) ∈ X ∧
      ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
        e ≠ s(q[q.length - 2], q[q.length - 1]) → e ∉ X) :
    (SaturatesLineGraph H X ∨
     (∃ b ∈ branchVertices H, X ⊆ H.incidenceSet b) ∨
     (∃ q : List W, IsBranch H q ∧ X ⊆ trackEdges q) ∨
     (∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
       X \ trackEdges q = H.incidenceSet b₁ \ trackEdges q) ∨
     (∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
       Odd (pathLength q) ∧
       X \ trackEdges q = (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q) ∨
     (∃ c₁ c₂ : W, DifferentBiparity H c₁ c₂ ∧
       (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
       X = H.incidenceSet c₁ ∪ H.incidenceSet c₂)) ∧
    ((SaturatesLineGraph H X ∨
      (∃ c₁ c₂ : W, DifferentBiparity H c₁ c₂ ∧
        (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
        X = H.incidenceSet c₁ ∪ H.incidenceSet c₂)) ∨
     ({b ∈ branchVertices H | (H.incidenceSet b ∩ X).Nontrivial}.ncard ≤ 2 ∧
      ({b ∈ branchVertices H | (H.incidenceSet b ∩ X).Nontrivial}.ncard = 2 →
        ∃ (q : List W) (b₁ b₂ : W), IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
          Odd (pathLength q) ∧
          X \ trackEdges q =
            (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q))) := by
  classical
  have hnotrack' : NoEvenTrackBetweenEdges H X := hnotrack
  have hfirst : NoEvenTrackOutcome H X := by
    by_cases hsat : SaturatesLineGraph H X
    · exact Or.inl hsat
    by_cases htwo : TwoDisjointEdges X
    · by_cases hbranch : SomeBranchMeetsAll H X
      · exact noEvenTrackOutcome_of_someBranchMeetsAll
          H hbip hc3 X hXE hnotrack' htwo hbranch
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (edgesAtTwoVertices_of_not_saturatesLineGraph
            H hbip hc3 X hXE hnotrack' htwo hbranch hsat)))))
    · rcases edgesAtBranchVertex_or_edgesInBranch_of_not_twoDisjointEdges
        H hbip hc3 X hXE htwo with h2 | h3
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
  exact ⟨hfirst,
    noEvenTrackFinalOutcome_of_noEvenTrackOutcome H hbip hc3 X hXE hfirst⟩

end PaperLib.PerfectGraph
