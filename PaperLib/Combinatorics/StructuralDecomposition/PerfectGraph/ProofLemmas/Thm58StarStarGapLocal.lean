/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm58StarStarBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm57EndgameConnectivity

/-!
# Locality from a common end

The proof of 5.8 (3) applies 5.6, whose last hypothesis is *"no vertex of `V(H)` is incident
with all edges in `A₁ ∪ A₂`"*.  The paper justifies it in one clause: *"Since `X = A₁ ∪ A₂` is
not local, there is no `w ∈ V(J)` with `A₁ ∪ A₂ ⊆ N_w`."*  The step that is left implicit is
that a common end which is *not* a branch-vertex is just as good: such a vertex is internal to
a branch, and then every edge at it is an edge of that branch, so the set is local for the
second reason in the definition.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm58StarStarGapLocal

open PaperLib.PerfectGraph.Types.Core.SPGT PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances.SPGT

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- PAPER, proof of 5.8 (3), printed p. 26: *"Since `X = A₁ ∪ A₂` is not local, there is no
`w ∈ V(J)` with `A₁ ∪ A₂ ⊆ N_w`."*  A set of edges of `H` with a common end is local. -/
theorem local_of_common_vertex [Finite W] {m : ℕ} {J : SimpleGraph (Fin m)} {H : SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {X : Set (Sym2 W)} {w : W} (hX : X ⊆ incidentEdges H w) :
    LocalForLineGraph H X := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg := SubdivisionCounting.three_le_degree_of_three_connected J hJ
  have hrange : Set.range ι ⊆ branchVertices H :=
    SubdivisionCounting.range_subset_branchVertices hι htrack hlen hdisj hnew hdeg
  have hbrange : branchVertices H ⊆ Set.range ι :=
    SubdivisionCounting.branchVertices_subset_range htrack hrev hdisj hcover hedges
  rcases hcover w with ⟨u, rfl⟩ | ⟨u, v, huv, hwint⟩
  · exact Or.inl ⟨ι u, hrange ⟨u, rfl⟩, hX⟩
  · have hbranch : IsBranch H (T u v) := by
      apply Thm82BranchDelta.isBranch_of_ends_branch (htrack u v huv)
      · exact fun hc => huv.ne (hι hc)
      · intro z hz hzb
        exact hnew u v huv z hz (hbrange hzb)
      · exact hrange ⟨u, rfl⟩
      · exact hrange ⟨v, rfl⟩
    obtain ⟨j, hj, hjw⟩ := (SubdivisionCounting.mem_trackInterior_iff (T u v) w).mp hwint
    refine Or.inr ⟨T u v, hbranch, ?_⟩
    have hsub' : incidentEdges H ((T u v)[j + 1]'(by omega)) ⊆ trackEdges (T u v) :=
      Thm57Claim2Structure.incidentEdges_internal_subset hbranch (by omega) (by omega)
    rw [hjw] at hsub'
    exact hX.trans hsub'

end PaperLib.PerfectGraph.ProofLemmas.Thm58StarStarGapLocal
