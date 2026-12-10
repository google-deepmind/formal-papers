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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.MeetingEdgesCommonEnd
import Mathlib.Tactic.TypeStar

/-!
# Edge sets with no two disjoint edges

This file treats the case of the theorem on edge sets with no even track where the edge set `X` has
no two disjoint edges. By König's theorem, one vertex meets all edges of `X`, so `X` lies at one
branch-vertex or in one branch.

## Main results

* `edgesAtBranchVertex_or_edgesInBranch_of_not_twoDisjointEdges`: with no two disjoint edges, `X`
  lies at a branch-vertex or in a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Let `H` be bipartite and cyclically 3-connected, and let `X` be a set of edges of `H` with no
two disjoint edges. Then `X` lies in the edge star of a branch-vertex or in the edge set of a
branch. -/
theorem edgesAtBranchVertex_or_edgesInBranch_of_not_twoDisjointEdges [Finite W] (H : SimpleGraph W)
    (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hno : ¬ TwoDisjointEdges X) :
    EdgesAtBranchVertex H X ∨ EdgesInBranch H X := by
  have := Fintype.ofFinite W
  classical
  by_cases hX : X.Nonempty
  · have hmeet : ∀ e ∈ X, ∀ f ∈ X, ¬ DisjointEdges e f := by
      intro e he f hf hdisj
      exact hno ⟨e, he, f, hf, hdisj⟩
    obtain ⟨b, hb⟩ :=
      exists_common_vertex hbip X hXE hX hmeet
    obtain ⟨n, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hc3
    have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard := fun u ↦
      three_le_degree_of_three_connected J hJ u
    have hbv₁ : Set.range ι ⊆ branchVertices H :=
      range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
    have hbv₂ : branchVertices H ⊆ Set.range ι :=
      branchVertices_subset_range htrack hrev hdisjint hcover hedges
    by_cases hbBV : b ∈ branchVertices H
    · exact Or.inl ⟨b, hbBV, fun e he ↦ ⟨hXE he, hb e he⟩⟩
    · rcases hcover b with ⟨u, rfl⟩ | ⟨u, v, huv, hbint⟩
      · exact absurd (hbv₁ ⟨u, rfl⟩) hbBV
      · right
        have hTint : ∀ w ∈ trackInterior (T u v), w ∉ branchVertices H := by
          intro w hw hwbv
          exact hnew u v huv w hw (hbv₂ hwbv)
        have hbranch : IsBranch H (T u v) :=
          isBranch_of_ends_branch (htrack u v huv)
            (fun h ↦ huv.ne (hι h)) hTint (hbv₁ ⟨u, rfl⟩) (hbv₁ ⟨v, rfl⟩)
        refine ⟨T u v, hbranch, ?_⟩
        intro e he
        exact incidentEdges_subset_trackEdges hrev hdisjint hedges huv hbint
          ⟨hXE he, hb e he⟩
  · obtain ⟨n, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hc3
    have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard := fun u ↦
      three_le_degree_of_three_connected J hJ u
    have hn : 3 < n := by simpa using hJ.1
    left
    refine ⟨ι ⟨0, by omega⟩, ?_, ?_⟩
    · exact range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
        ⟨⟨0, by omega⟩, rfl⟩
    · intro e he
      exact absurd ⟨e, he⟩ hX

end PaperLib.PerfectGraph
