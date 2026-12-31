/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.BigBranchVertexCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.BranchMeetingAllEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EdgeCover
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TwoVertexCoverOutcome
import Mathlib.Tactic.TypeStar

/-!
# Edge sets with no even track between their edges

Let `H` be bipartite and cyclically 3-connected, and let `X` be a set of edges such that no track of
even length at least four has its two end edges in `X` and no other edge in `X`. Then `X` saturates
the line graph or has one of five special forms. One of these forms is that `X` is the set of edges
at two vertices that are not in a common branch. Unless `X` has this form or saturates the line
graph, at most two branch-vertices meet two edges of `X`. If exactly two do, then outside some odd
branch `X` is the set of edges at the ends of this branch.

The proof has three cases. If `X` has no two disjoint edges, then by König's theorem all its edges
have a common end. If `X` has two disjoint edges and a branch meets every edge of `X`, then `X` lies
in the branch or contains all other edges at one or both ends. If no branch meets every edge of `X`,
then `X` saturates the line graph or consists of all edges at two vertices.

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

/-- Let `H` be bipartite and cyclically 3-connected. If a set `X` of edges has no two disjoint
edges, then it lies at one branch-vertex or in one branch. By König's theorem all edges of `X` have
a common end. -/
private theorem edgesAtBranchVertex_or_edgesInBranch {W : Type*} [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H) {X : Set (Sym2 W)}
    (hXE : X ⊆ H.edgeSet)
    (hX : ∀ e ∈ X, ∀ f ∈ X, ¬ DisjointEdges e f) : EdgesAtBranchVertex H X ∨ EdgesInBranch H X := by
  obtain ⟨C, hC, hcov⟩ := exists_cover_of_forall_card_le (n := 1) hbip hXE fun M hM hdisj =>
    Finset.card_le_one.mpr fun e he f hf => by_contra fun hef =>
      hX e (hM he) f (hM hf) (hdisj he hf hef)
  rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · obtain ⟨w⟩ := hc3.nonempty
    obtain ⟨q, hq, -⟩ := hc3.exists_branch_of_vertex w
    exact Or.inr ⟨q, hq, Set.empty_subset _⟩
  obtain ⟨c, hc, -⟩ := hcov e he
  refine hc3.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet (w := c) fun f hf => ?_
  obtain ⟨d, hd, hdf⟩ := hcov f hf
  exact ⟨hXE hf, Finset.card_le_one.mp hC c hc d hd ▸ hdf⟩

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
    (hnotrack : NoEvenTrackBetweenEdges H X) :
    NoEvenTrackOutcome H X ∧ NoEvenTrackFinalOutcome H X := by
  have hfirst : NoEvenTrackOutcome H X := by
    refine or_iff_not_imp_left.mpr fun hsat => ?_
    by_cases htwo : ∃ e ∈ X, ∃ f ∈ X, DisjointEdges e f
    · obtain ⟨e, he, f, hf, hef⟩ := htwo
      by_cases hbranch : ∃ q, IsBranch H q ∧ ∀ e ∈ X, ∃ v ∈ q, v ∈ e
      · obtain ⟨q, hq, hmeet⟩ := hbranch
        rcases edgesInBranch_or_of_branch_meets hbip hc3 hXE hnotrack he hf hef hq hmeet with
          h | h | h
        exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (edgesAtTwoVertices_of_not_saturatesLineGraph hbip hc3 hXE hnotrack he hf hef hbranch
            hsat))))
    · push Not at htwo
      exact (edgesAtBranchVertex_or_edgesInBranch hbip hc3 hXE htwo).imp_right Or.inl
  exact ⟨hfirst, noEvenTrackFinalOutcome_of_noEvenTrackOutcome hbip hc3 hfirst⟩

end PaperLib.PerfectGraph
