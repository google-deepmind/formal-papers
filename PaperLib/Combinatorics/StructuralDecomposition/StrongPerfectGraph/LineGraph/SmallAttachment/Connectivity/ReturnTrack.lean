/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar

/-!
# A cycle through a branch avoiding a branch-vertex

A cycle of `H` through a branch is the branch together with a second track that joins the same two
ends and meets the branch only there. This file finds such a second track that avoids a given
branch-vertex, when `H` is cyclically 3-connected.

## Main results

* `CyclicallyThreeConnected.exists_return_track`: the second track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `J` be 3-connected, let `b₁b₂` be an edge, and let `u` be another vertex. Then some track
from `b₁` to `b₂` avoids `u` and does not use the edge `b₁b₂`. -/
private theorem exists_avoiding_track {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {b₁ b₂ u : U} (hb : J.Adj b₁ b₂) (hu₁ : u ≠ b₁) (hu₂ : u ≠ b₂) :
    ∃ t : List U, IsTrackFrom J t b₁ b₂ ∧ u ∉ t ∧ s(b₁, b₂) ∉ trackEdges t ∧ 3 ≤ t.length := by
  obtain ⟨a, hba, hab₂, hau⟩ := hJ.exists_adj_ne_ne b₁ b₂ u
  obtain ⟨R, hR, hRS⟩ := ConnectedSet.exists_isTrackFrom
    (hJ.connected_induce_compl_pair b₁ u).preconnected (not_or.mpr ⟨hba.ne', hau⟩)
    (not_or.mpr ⟨hb.ne', hu₂.symm⟩)
  have ht : IsTrackFrom J (b₁ :: R) b₁ b₂ := hR.cons hba fun h => hRS b₁ h (Or.inl rfl)
  have h3 : 3 ≤ (b₁ :: R).length := Nat.succ_le_succ (hR.two_le_length_iff.mpr hab₂)
  exact ⟨b₁ :: R, ht, fun h => (List.mem_cons.mp h).elim hu₁ fun h => hRS u h (Or.inr rfl),
    ht.ends_edge_notMem h3, h3⟩

variable {W : Type*} {H : SimpleGraph W}

/-- Let `H` be a cyclically 3-connected graph, let `q` be a branch with ends `v₁` and `v₂`,
and let `c` be a branch-vertex not on `q`. Then there is a track from `v₁` to `v₂` with at least
three vertices that avoids `c` and meets `q` only at `v₁` and `v₂`. Together with `q` it forms a
cycle of `H`. -/
theorem CyclicallyThreeConnected.exists_return_track (hc3 : CyclicallyThreeConnected H) {q : List W}
    (hq : IsBranch H q) {v₁ v₂ : W} (hqe : IsTrackFrom H q v₁ v₂) {c : W}
    (hc : c ∈ branchVertices H) (hcq : c ∉ q) : ∃ D : List W, IsTrackFrom H D v₁ v₂ ∧ 3 ≤ D.length ∧
      c ∉ D ∧ ∀ z ∈ D, z ∈ q → z = v₁ ∨ z = v₂ := by
  have hq2 := hc3.two_le_length_of_isBranch hq
  obtain ⟨n, J, hJ, ι, T, hT⟩ := hc3
  have hS : SubdivWitness J H ι T := hT.toSubdivWitness
  obtain ⟨a, b, hab, rfl, rfl, rfl⟩ :=
    hT.exists_eq_track_of_isBranch hJ.three_le_ncard_neighborSet hq hq2 hqe
  -- the branch-vertex `c` is an old vertex `ι u`, with `u` neither `a` nor `b`
  obtain ⟨u, rfl⟩ := hT.branchVertices_subset_range hc
  have hua : u ≠ a := by
    rintro rfl
    exact hcq (List.mem_of_mem_head? hqe.head?_eq)
  have hub : u ≠ b := by
    rintro rfl
    exact hcq (List.mem_of_mem_getLast? hqe.getLast?_eq)
  obtain ⟨t, ht, hut, hedge, ht3⟩ := exists_avoiding_track hJ hab hua hub
  have hch : List.IsChain J.Adj t := ht.isTrackList.isChain
  refine ⟨expandTracks ι T t, hS.isTrackFrom_expandTracks ht,
    ht3.trans (hS.length_le_expandTracks hch), fun hmem => ?_, fun z hz hzq => ?_⟩
  · rcases hS.mem_expandTracks hch hmem with ⟨x, hx, hxe⟩ | ⟨x, y, -, hxy, hint⟩
    · exact hut (hT.inj hxe ▸ hx)
    · exact hT.new x y hxy _ hint ⟨u, rfl⟩
  · exact hS.expandTracks_meet_only_ends ht (isTrackFrom_pair hab)
      (fun z _ hz2 => by simpa using hz2) (Or.inl hedge) z hz (by rwa [hS.expandTracks_pair hab])

end PaperLib.PerfectGraph
