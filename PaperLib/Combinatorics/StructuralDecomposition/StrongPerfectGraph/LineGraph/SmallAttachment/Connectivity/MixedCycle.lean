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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.SplitVertexPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A cycle that uses two kinds of edges at a vertex

Let `q` be a branch and `c` a vertex off `q`, and split the neighbours of `c` into two nonempty
sets. This file finds a cycle of `H` through `q` and `c` that leaves `c` to one neighbour of each
set. The part of the cycle outside `q` consists of two disjoint tracks from the two neighbours to
the ends of `q`, joined through `c`.

## Main results

* `CyclicallyThreeConnected.exists_mixed_track`: the part of the cycle outside the branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `Q` be a branch from `w₁` to `w₂` that misses `c`, and let `R` be a track that misses `w₂`,
starts at a neighbour of `c` and ends at `w₁`. If `R` misses `c`, then `R` meets `Q` only in
`w₁`. -/
private theorem eq_first_of_mem_branch {Q R : List W} {c x w₁ w₂ z : W} (hQbr : IsBranch H Q)
    (hQ : IsTrackFrom H Q w₁ w₂) (hcQ : c ∉ Q) (hcx : H.Adj c x) (hR : IsTrackFrom H R x w₁)
    (hcR : c ∉ R) (hw₂ : w₂ ∉ R) (hzQ : z ∈ Q) (hzR : z ∈ R) : z = w₁ := by
  refine (hQ.eq_or_eq_of_notMem_interior hzQ fun hzi => ?_).resolve_right fun h => hw₂ (h ▸ hzR)
  refine hQbr.notMem_track_of_last_notMem hQ (hR.cons hcx hcR) (fun h => hcQ (interior_subset h))
    (fun h => ((mem_interior_iff_of_nodup hQ.nodup hQ.head?_eq hQ.getLast?_eq).mp h).2.1 rfl)
    (fun h => ?_) z hzi
    (List.mem_cons_of_mem c hzR)
  rcases List.mem_cons.mp h with h | h
  · exact hcQ (h ▸ List.mem_of_mem_getLast? hQ.getLast?_eq)
  · exact hw₂ h

variable [Finite W]

/-- Let `H` be cyclically 3-connected. If `c` is not on the branch `q` and has neighbours in `A` and
outside `A`, then there is a track `D` with the ends of `q` that meets `q` only there, and that
passes through `c` using one edge `c xA` with `xA` in `A` and one edge `c xB` with `xB` not in `A`.
The track `Q` is `q` or its reverse. -/
theorem CyclicallyThreeConnected.exists_mixed_track (hc3 : CyclicallyThreeConnected H) {q : List W}
    (hq : IsBranch H q) {c : W} (hcq : c ∉ q) {A : Set W} (hA : ∃ x, H.Adj c x ∧ x ∈ A)
    (hB : ∃ x, H.Adj c x ∧ x ∉ A) : ∃ (Q D : List W) (w₁ w₂ xA xB : W), (Q = q ∨ Q = q.reverse) ∧
      IsTrackFrom H Q w₁ w₂ ∧ IsTrackFrom H D w₁ w₂ ∧ (∀ z ∈ Q, z ∈ D → z = w₁ ∨ z = w₂) ∧
      xA ∈ A ∧ s(c, xA) ∈ trackEdges D ∧ xB ∉ A ∧ s(c, xB) ∈ trackEdges D := by
  have hq2 := hc3.two_le_length_of_isBranch hq
  have hqfrom := hq.isTrackList.isTrackFrom (by omega)
  obtain ⟨xA, xB, w₁, w₂, RA, RB, ⟨hcA, hxA⟩, ⟨hcB, hxB⟩, hRA, hRB, hcRA, hcRB, hdisj, hends⟩ :=
    hc3.exists_split_paths (hqfrom.two_le_length_iff.mp hq2)
      (fun hc => hcq (by rw [hc]; exact List.getElem_mem _))
      (fun hc => hcq (by rw [hc]; exact List.getElem_mem _)) hA hB
  obtain ⟨Q, hQq, hQbr, hQ, hcQ⟩ : ∃ Q, (Q = q ∨ Q = q.reverse) ∧ IsBranch H Q ∧
      IsTrackFrom H Q w₁ w₂ ∧ c ∉ Q := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨q, Or.inl rfl, hq, hqfrom, hcq⟩
    · exact ⟨q.reverse, Or.inr rfl, hq.reverse, hqfrom.reverse,
        fun h => hcq (List.mem_reverse.mp h)⟩
  have hD := IsTrackFrom.append_tail (hRA.cons hcA hcRA).reverse
    (hRB.cons hcB hcRB) fun z hz hz' => by
      rcases List.mem_cons.mp (List.mem_reverse.mp hz) with h | h
      · exact h
      · exact (List.mem_cons.mp hz').resolve_right fun h' => hdisj h h'
  have hE : trackEdges (c :: RA) ∪ trackEdges (c :: RB) ⊆
      trackEdges ((c :: RA).reverse ++ (c :: RB).tail) := by
    rw [IsTrackFrom.trackEdges_append_tail (hRA.cons hcA hcRA).reverse
      (hRB.cons hcB hcRB), trackEdges_reverse]
  refine ⟨Q, _, w₁, w₂, xA, xB, hQq, hQ, hD, fun z hzQ hzD => ?_,
    hxA, hE (Or.inl (mem_trackEdges_cons_of_head? hRA.head?_eq)),
    hxB, hE (Or.inr (mem_trackEdges_cons_of_head? hRB.head?_eq))⟩
  have hw₁ : w₁ ∉ RB := hdisj (List.mem_of_mem_getLast? hRA.getLast?_eq)
  have hw₂ : w₂ ∉ RA := fun h => hdisj h (List.mem_of_mem_getLast? hRB.getLast?_eq)
  have hzc : z ≠ c := fun h => hcQ (h ▸ hzQ)
  rcases List.mem_append.mp hzD with hz | hz
  · exact Or.inl (eq_first_of_mem_branch hQbr hQ hcQ hcA hRA hcRA hw₂ hzQ
      ((List.mem_cons.mp (List.mem_reverse.mp hz)).resolve_left hzc))
  · exact Or.inr (eq_first_of_mem_branch hQbr.reverse hQ.reverse
      (fun h => hcQ (List.mem_reverse.mp h)) hcB hRB hcRB hw₁ (List.mem_reverse.mpr hzQ) hz)

end PaperLib.PerfectGraph
