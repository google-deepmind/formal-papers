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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# Edges with a common end are local

A set of edges of `H` with a common end is local. If the common end is a branch-vertex this is the
first case in the definition. Otherwise the common end is internal to a branch, every edge at it
lies on that branch, and the set is local for the second reason.

## Main results

* `localForLineGraph_of_subset_incidenceSet`: a set of edges at one vertex is local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- In a subdivision of a 3-connected graph, a set of edges that all meet one vertex is local. -/
theorem localForLineGraph_of_subset_incidenceSet [Finite W] {m : ℕ} {J : SimpleGraph (Fin m)} {H :
    SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {X : Set (Sym2 W)} {w : W} (hX : X ⊆ H.incidenceSet w) :
    LocalForLineGraph H X := by
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg := three_le_degree_of_three_connected J hJ
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlen hdisj hnew hdeg
  have hbrange : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev hdisj hcover hedges
  rcases hcover w with ⟨u, rfl⟩ | ⟨u, v, huv, hwint⟩
  · exact Or.inl ⟨ι u, hrange ⟨u, rfl⟩, hX⟩
  · have hbranch : IsBranch H (T u v) := by
      apply isBranch_of_ends_branch (htrack u v huv)
      · exact fun hc => huv.ne (hι hc)
      · intro z hz hzb
        exact hnew u v huv z hz (hbrange hzb)
      · exact hrange ⟨u, rfl⟩
      · exact hrange ⟨v, rfl⟩
    obtain ⟨j, hj, hjw⟩ := (mem_interior_iff_exists_getElem_succ (T u v) w).mp hwint
    refine Or.inr ⟨T u v, hbranch, ?_⟩
    have hsub' : H.incidenceSet ((T u v)[j + 1]'(by omega)) ⊆ trackEdges (T u v) :=
      incidenceSet_internal_subset hbranch (by omega) (by omega)
    rw [hjw] at hsub'
    exact hX.trans hsub'

end PaperLib.PerfectGraph
