/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.MixedCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.ReturnTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.LastEndStar
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarOnBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A branch-vertex and a branch

This file treats the case where the attachments of `P` without `p₂` lie at a branch-vertex `c` and
those of `P` without `p₁` lie in a branch `q`. The outcome is already known if `c` is on `q`, so let
`c` be off `q`.

First, `p₂` sees exactly the clique at an internal vertex `d` of `q`. If `p₁` sees an edge at `c`
that misses `q`, this follows from a cycle through `q` that avoids `c`. If `p₁` sees both edges from
`c` to the ends of `q`, this follows from the cycle formed by `q` and these two edges. If `p₁` sees
only one of the two, then `c` can be replaced by that end of `q`.

Second, `p₁` sees the whole clique at `c`. Otherwise some cycle of `H` through `q` leaves `c` along
one edge that `p₁` sees and one that it misses. The path `P` read from `p₂` attaches to this cycle
at `d`, so `p₁` sees both edges of the cycle at some vertex, which must be `c`.

## Main results

* `StarBranchContext.pathAttachmentOutcome`: the branch-vertex and branch case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}
  {c : W} {q : List W}

namespace StarBranchContext

variable (h : StarBranchContext J φ P p₁ p₂ c q)
include h

/-- Every vertex of the appearance that `p₁` sees is given to an edge from `c` to a vertex of
`seenNeighbours φ p₁ c`. -/
private theorem exists_seenNeighbour {x : V} (hx : x ∈ K) (hadj : G.Adj p₁ x) :
    ∃ y ∈ seenNeighbours φ p₁ c, ∃ hy : s(c, y) ∈ H.edgeSet, x = φ ⟨s(c, y), hy⟩ := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_apply_of_mem_vertexStar (h.first_adj_mem hx hadj)
  exact ⟨y, ⟨hy, hadj⟩, hy, rfl⟩

variable (hcq : c ∉ q)
include hcq

/-- If `p₁` sees no edge at `c` except possibly the edge to an end `v` of `q`, then the outcome
holds, since `c` can be replaced by `v`. -/
private theorem outcome_of_seenNeighbours_subset [Finite U] {v : W}
    (hv : v ∈ branchVertices H)
    (hvq : v ∈ q) (hsub : seenNeighbours φ p₁ c ⊆ {v}) :
    PathAttachmentOutcome φ P p₁ p₂ := by
  have hfirst : attachments G ({x | x ∈ P} \ {p₂}) K ⊆ vertexStar φ v := by
    rintro x ⟨hxK, z, ⟨hzF, hz₂⟩, hxz⟩
    rcases h.edges_of_disjoint (disjoint_vertexStar_edgeImage φ hcq) z hzF x hxK
      hxz.symm with hh | hh
    · obtain ⟨y, hyS, hy, rfl⟩ := h.exists_seenNeighbour hxK (hh.1 ▸ hxz.symm)
      obtain rfl : y = v := hsub hyS
      exact (apply_mem_vertexStar_iff hy).mpr (Sym2.mem_mk_right _ _)
    · exact (hz₂ hh.1).elim
  exact pathAttachmentOutcome_of_mem
    ⟨⟨h.toIsNonlocalAttachmentPath, hfirst, h.last⟩, hv, h.branch⟩ hvq

/-- If `p₁` sees the edges from `c` to both ends of `q`, then `p₂` sees exactly the clique at some
internal vertex of `q`. -/
private theorem exists_star_of_adj_ends {a b : W} (hqe : IsTrackFrom H q a b)
    (ha : a ∈ seenNeighbours φ p₁ c) (hb : b ∈ seenNeighbours φ p₁ c)
    (hp₂ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ G.Adj p₂ (φ ⟨e, he⟩)) :
    ∃ d ∈ interior q, ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d) := by
  obtain ⟨hca, hpa⟩ := ha
  obtain ⟨hcb, hpb⟩ := hb
  -- `p₁` sees both edges of the track `[a, c, b]`
  have hE : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges [a, c, b] →
      c ∈ e ∧ G.Adj p₁ (φ ⟨e, he⟩) := by
    intro e he heD
    rcases (trackEdges_triple a c b).subset heD with rfl | rfl
    · refine ⟨Sym2.mem_mk_right _ _, ?_⟩
      rwa [apply_eq_of_edge_eq φ he hca Sym2.eq_swap]
    · exact ⟨Sym2.mem_mk_left _ _, hpb⟩
  obtain ⟨d, hd, hstar⟩ := h.exists_star_of_tracks (disjoint_vertexStar_edgeImage φ hcq)
    (D := [a, c, b]) (isTrackFrom_triple ((SimpleGraph.mem_edgeSet _).mp hca).symm
      ((SimpleGraph.mem_edgeSet _).mp hcb) (hqe.two_le_length_iff.mp h.branch_two_le_length)) hqe
    (by simp [hcq]) (by simp) hcq
    (fun e he heC => ⟨fun hadj => (h.mem_of_first_adj he hadj).2, fun hce => heC.elim
      (fun heD => (hE e he heD).2) fun heq => (hcq (ends_mem_of_mem_trackEdges heq hce)).elim⟩)
    (fun e he heD hadj => hcq (ends_mem_of_mem_trackEdges (h.mem_of_last_adj he hadj)
      (hE e he heD).1)) hp₂
  exact ⟨d, hd, h.adj_iff_mem_vertexStar h.branch hd hstar⟩

/-- If `p₂` sees exactly the clique at the internal vertex `d` of `q`, then `p₁` sees the whole
clique at `c`. -/
private theorem adj_of_mem_star [Finite U] [Finite W] {d : W} (hd : d ∈ interior q)
    (hstar : ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d)) {x : V} (hx : x ∈ vertexStar φ c) :
    G.Adj p₁ x := by
  by_contra hnx
  obtain ⟨y, he, rfl⟩ := exists_eq_apply_of_mem_vertexStar hx
  obtain ⟨x₀, hx₀, hpx₀⟩ := h.first_outside_branch
  obtain ⟨y₀, hy₀S, hy₀, -⟩ := h.exists_seenNeighbour (vertexStar_subset hx₀.1) hpx₀
  obtain ⟨Q, D, w₁, w₂, xA, xB, hQq, hQ, hD, hQD, ⟨hcA, hpA⟩, hAD, hxB, hBD⟩ :=
    h.cyclicallyThreeConnected.exists_mixed_track h.branch hcq
      ⟨y₀, (SimpleGraph.mem_edgeSet _).mp hy₀, hy₀S⟩
      ⟨y, (SimpleGraph.mem_edgeSet _).mp he, by rintro ⟨_, hpy⟩; exact hnx hpy⟩
  have hdQ : d ∈ interior Q := by
    rcases hQq with hQq | hQq <;> rw [hQq]
    exacts [hd, mem_interior_reverse.mpr hd]
  have hQE : trackEdges Q = trackEdges q := by
    rcases hQq with hQq | hQq <;> rw [hQq]
    exact trackEdges_reverse q
  have hdD : d ∉ D := by
    intro hdD
    obtain ⟨hd, hd₁, hd₂⟩ := (mem_interior_iff_of_nodup hQ.nodup hQ.head?_eq hQ.getLast?_eq).mp hdQ
    exact (hQD d hd hdD).elim hd₁ hd₂
  obtain ⟨d', hd', hseen⟩ := h.reverse.exists_star_of_tracks
    (disjoint_vertexStar_edgeImage φ hcq).symm hQ hD hQD (interior_subset hdQ) hdD
    (fun e he _ => (hstar _ (φ ⟨e, he⟩).property).trans (apply_mem_vertexStar_iff he))
    (fun e he heQ hadj =>
      hcq (ends_mem_of_mem_trackEdges (hQE ▸ heQ) (h.mem_of_first_adj he hadj).2))
    ⟨_, hcA, hAD, hpA⟩
  have hcd : c = d' := by
    obtain ⟨e, heD, f, hfD, hef, hde, hdf⟩ := exists_two_edges_of_mem_interior hD.nodup hd'
    have hmem : ∀ g ∈ trackEdges D, d' ∈ g → c ∈ g := fun g hgD hdg =>
      have hg := hD.isTrackList.trackEdges_subset_edgeSet hgD
      (h.mem_of_first_adj hg ((hseen g hg hgD).mpr hdg)).2
    by_contra hne
    exact hef (((Sym2.mem_and_mem_iff hne).mp ⟨hmem e heD hde, hde⟩).trans
      ((Sym2.mem_and_mem_iff hne).mp ⟨hmem f hfD hdf, hdf⟩).symm)
  have hcB := hD.isTrackList.trackEdges_subset_edgeSet hBD
  exact hxB ⟨hcB, (hseen _ hcB hBD).mpr (by rw [← hcd]; exact Sym2.mem_mk_left _ _)⟩

/-- If `p₂` sees exactly the clique at an internal vertex of `q`, then the first alternative of
`PathAttachmentOutcome` holds. -/
private theorem outcome_of_last_star [Finite U] [Finite W]
    (hlast : ∃ d ∈ interior q, ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d)) :
    PathAttachmentOutcome φ P p₁ p₂ := by
  obtain ⟨d, hd, hstar⟩ := hlast
  refine h.outcome_of_two_stars (disjoint_vertexStar_edgeImage φ hcq) (c₁ := c) ?_
    (fun x hx => ⟨h.first_adj_mem hx, h.adj_of_mem_star hcq hd hstar⟩) hstar
  rintro ⟨Q, hQ, hcQ, hdQ⟩
  refine hcq (mem_of_trackEdges_subset
    (h.cyclicallyThreeConnected.two_le_length_of_isBranch hQ) ?_ hcQ)
  exact (h.cyclicallyThreeConnected.trackEdges_eq_of_mem_interior h.branch hQ hd hdQ).symm.subset

omit hcq in
/-- In the context `StarBranchContext`, `PathAttachmentOutcome` holds for `P`. -/
theorem pathAttachmentOutcome [Finite U] [Finite W] : PathAttachmentOutcome φ P p₁ p₂ := by
  by_cases hcq : c ∈ q
  · exact h.pathAttachmentOutcome_of_mem hcq
  have hq2 := h.branch_two_le_length
  obtain ⟨a, b, hqe⟩ : ∃ a b, IsTrackFrom H q a b :=
    ⟨_, _, h.branch.isTrackList.isTrackFrom (by omega)⟩
  have hends := h.cyclicallyThreeConnected.branchEnds_mem_branchVertices h.branch hqe
  have hp₂ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ G.Adj p₂ (φ ⟨e, he⟩) := by
    obtain ⟨_, ⟨⟨e, he, heq, rfl⟩, -⟩, hadj⟩ := h.last_outside_star
    exact ⟨e, he, heq, hadj⟩
  by_cases hout : ∃ y ∈ seenNeighbours φ p₁ c, y ∉ q
  · obtain ⟨y, ⟨hcy, hpy⟩, hyq⟩ := hout
    obtain ⟨D, hD, hD3, hcD, hDq⟩ :=
      h.cyclicallyThreeConnected.exists_return_track h.branch hqe h.star hcq
    refine h.outcome_of_last_star hcq
      (h.exists_star_of_track h.branch hqe hD hDq hD3 ?_ hcy hcq hyq hcD hpy hp₂)
    rw [edgeImage_union]
    exact Set.disjoint_union_right.mpr
      ⟨disjoint_vertexStar_edgeImage φ hcD, disjoint_vertexStar_edgeImage φ hcq⟩
  · have hsub : ∀ y ∈ seenNeighbours φ p₁ c, y = a ∨ y = b := fun y hy =>
      hqe.eq_or_eq_of_notMem_interior (by_contra fun hyq => hout ⟨y, hy, hyq⟩)
        (h.branch.notMem_interior hy.1 (fun hc => hcq (mem_of_mem_trackEdges hc).1)
          (Sym2.mem_mk_right _ _))
    by_cases h₀ : a ∈ seenNeighbours φ p₁ c
    · by_cases h₁ : b ∈ seenNeighbours φ p₁ c
      · exact h.outcome_of_last_star hcq (h.exists_star_of_adj_ends hcq hqe h₀ h₁ hp₂)
      · exact h.outcome_of_seenNeighbours_subset hcq hends.1 (List.mem_of_mem_head? hqe.head?_eq)
          fun y hy => (hsub y hy).resolve_right fun hc => h₁ (hc ▸ hy)
    · exact h.outcome_of_seenNeighbours_subset hcq hends.2
        (List.mem_of_mem_getLast? hqe.getLast?_eq) fun y hy =>
          (hsub y hy).resolve_left fun hc => h₀ (hc ▸ hy)

end StarBranchContext

end PaperLib.PerfectGraph
