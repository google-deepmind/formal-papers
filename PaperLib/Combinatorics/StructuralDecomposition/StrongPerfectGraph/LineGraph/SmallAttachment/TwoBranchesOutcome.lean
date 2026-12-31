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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.ReturnTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.LastEndStar
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Two branches

This file treats the case where the attachments of `P` without `p₂` lie in a branch `q₁` and those
of `P` without `p₁` lie in a branch `q₂`. The two branches are different, since the attachments of
the path are not local. If one of the two sets of attachments lies at a branch-vertex, the case of a
branch-vertex and a branch applies. Otherwise each end of the path sees an edge of its own branch
that misses the other branch. A cycle through the other branch then shows that each end sees exactly
the clique at an internal vertex of its branch.

## Main results

* `SplitAttachmentPath.pathAttachmentOutcome_of_both_in_branches`: the case of two branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

/-- Let `q₁` and `q₂` be branches with different edges. If the attachments of `P` without `p₂` lie
in the rung of `q₁` but not all at one branch-vertex, and those of `P` without `p₁` lie in the rung
of `q₂`, then `p₂` sees exactly the clique at some internal vertex of `q₂`. -/
private theorem exists_star_of_branches [Finite U] {q₁ q₂ : List W}
    (h : SplitAttachmentPath J φ P p₁ p₂ (edgeImage φ (trackEdges q₁))
      (edgeImage φ (trackEdges q₂)))
    (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂) (hne : trackEdges q₁ ≠ trackEdges q₂)
    (hstar : ∀ c ∈ branchVertices H, ¬ attachments G ({x | x ∈ P} \ {p₂}) K ⊆ vertexStar φ c)
    (hp₂ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q₂ ∧ G.Adj p₂ (φ ⟨e, he⟩)) :
    ∃ d ∈ interior q₂, ∀ x ∈ K, (G.Adj p₂ x ↔ x ∈ vertexStar φ d) := by
  have hc3 := h.cyclicallyThreeConnected
  have hq₁2 := hc3.two_le_length_of_isBranch hq₁
  have hq₂2 := hc3.two_le_length_of_isBranch hq₂
  have hqe₂ := hq₂.isTrackList.isTrackFrom (by omega)
  have hdisjE := hc3.trackEdges_disjoint_of_ne hq₁ hq₂ hne
  -- read the first branch from an end `c` that is off the second branch
  obtain ⟨c, b, Q, hQ, hQe, hQE, hcq₂⟩ : ∃ (c b : W) (Q : List W), IsBranch H Q ∧
      IsTrackFrom H Q c b ∧ trackEdges Q = trackEdges q₁ ∧ c ∉ q₂ := by
    have hqe₁ := hq₁.isTrackList.isTrackFrom (by omega)
    by_cases h₀ : q₁[0] ∈ q₂
    · exact ⟨_, _, q₁.reverse, hq₁.reverse, hqe₁.reverse, trackEdges_reverse q₁,
        fun h₁ => hne (hc3.trackEdges_eq_of_two_common hq₁ hq₂
          (hqe₁.two_le_length_iff.mp hq₁2) (List.getElem_mem _) (List.getElem_mem _) h₀ h₁)⟩
    · exact ⟨_, _, q₁, hq₁, hqe₁, rfl, h₀⟩
  have hQends := hc3.branchEnds_mem_branchVertices hQ hQe
  have hQint : ∀ z ∈ interior Q, z ∉ q₂ := fun z hz hzq =>
    hne (hQE.symm.trans (hc3.trackEdges_eq_of_mem_interior hQ hq₂ hz hzq))
  -- `p₁` sees an edge of the first branch that misses its other end `b`
  obtain ⟨e, he, heQ, hbe, hpe⟩ : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges Q ∧
      b ∉ e ∧ G.Adj p₁ (φ ⟨e, he⟩) := by
    obtain ⟨x, ⟨hxK, z, ⟨hzF, hz₂⟩, hxz⟩, hxb⟩ := Set.not_subset.mp (hstar b hQends.2)
    rcases h.edges_of_disjoint (disjoint_edgeImage φ hdisjE) z hzF x hxK hxz.symm with
      ⟨rfl, e, he, heq, rfl⟩ | hh
    · exact ⟨e, he, hQE ▸ heq, mt (apply_mem_vertexStar_iff he).mpr hxb, hxz.symm⟩
    · exact (hz₂ hh.1).elim
  -- a track that closes the second branch to a cycle and avoids `c` also avoids this edge
  obtain ⟨D, hD, hD3, hcD, hDq⟩ := hc3.exists_return_track hq₂ hqe₂ hQends.1 hcq₂
  have hDint : ∀ z ∈ interior Q, z ∉ D := fun z hz =>
    hQ.reverse.notMem_track_of_last_notMem hQe.reverse hD
      (fun h => hQint _ (mem_interior_reverse.mp h) (List.getElem_mem _))
      (fun h => hQint _ (mem_interior_reverse.mp h) (List.getElem_mem _)) hcD z
      (mem_interior_reverse.mpr hz)
  have hQD : ∀ z ∈ Q, z ≠ b → z ∉ q₂ ∧ z ∉ D := by
    intro z hz hzb
    by_cases hzi : z ∈ interior Q
    · exact ⟨hQint z hzi, hDint z hzi⟩
    · rw [(hQe.eq_or_eq_of_notMem_interior hz hzi).resolve_right hzb]
      exact ⟨hcq₂, hcD⟩
  have hoff : ∀ z ∈ e, z ∉ q₂ ∧ z ∉ D := fun z hz =>
    hQD z (ends_mem_of_mem_trackEdges heQ hz) fun hzb => hbe (hzb ▸ hz)
  have hdisjD : Disjoint (trackEdges Q) (trackEdges D) :=
    hQe.isTrackList.disjoint_trackEdges_of_meet (w := b) fun z hzQ hzD =>
      by_contra fun hzb => (hQD z hzQ hzb).2 hzD
  induction e with | _ x y =>
  exact h.exists_star_of_track hq₂ hqe₂ hD hDq hD3
    (disjoint_edgeImage φ (Set.disjoint_union_right.mpr ⟨hQE ▸ hdisjD, hdisjE⟩)) he
    (hoff x (Sym2.mem_mk_left _ _)).1 (hoff y (Sym2.mem_mk_right _ _)).1
    (hoff x (Sym2.mem_mk_left _ _)).2 hpe hp₂

/-- In the setting of `SplitAttachmentPath`, if the attachments of `P` without `p₂` lie in the
branch `q₁` and those of `P` without `p₁` lie in the branch `q₂`, then `PathAttachmentOutcome` holds
for `P` or for `P` reversed. -/
theorem SplitAttachmentPath.pathAttachmentOutcome_of_both_in_branches [Finite U] [Finite W]
    {q₁ q₂ : List W} (h : SplitAttachmentPath J φ P p₁ p₂ (edgeImage φ (trackEdges q₁))
      (edgeImage φ (trackEdges q₂)))
    (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂) :
    PathAttachmentOutcome φ P p₁ p₂ ∨ PathAttachmentOutcome φ P.reverse p₂ p₁ := by
  by_cases h₁ : ∃ c ∈ branchVertices H, attachments G ({x | x ∈ P} \ {p₂}) K ⊆ vertexStar φ c
  · obtain ⟨c, hc, hsub⟩ := h₁
    exact Or.inl (StarBranchContext.pathAttachmentOutcome
      ⟨⟨h.toIsNonlocalAttachmentPath, hsub, h.last⟩, hc, hq₂⟩)
  by_cases h₂ : ∃ c ∈ branchVertices H,
      attachments G ({x | x ∈ P.reverse} \ {p₁}) K ⊆ vertexStar φ c
  · obtain ⟨c, hc, hsub⟩ := h₂
    exact Or.inr (StarBranchContext.pathAttachmentOutcome
      ⟨⟨h.toIsNonlocalAttachmentPath.reverse, hsub, h.reverse.last⟩, hc, hq₁⟩)
  obtain ⟨_, ⟨⟨e₁, he₁, heq₁, rfl⟩, hne₁⟩, hadj₁⟩ :=
    h.exists_first_adj_notMem (Or.inr ⟨q₂, hq₂, subset_rfl⟩) rfl
  have hne : trackEdges q₁ ≠ trackEdges q₂ := fun heq => hne₁ ⟨e₁, he₁, heq ▸ heq₁, rfl⟩
  obtain ⟨_, ⟨⟨e₂, he₂, heq₂, rfl⟩, -⟩, hadj₂⟩ :=
    h.reverse.exists_first_adj_notMem (Or.inr ⟨q₁, hq₁, subset_rfl⟩) rfl
  obtain ⟨d₁, hd₁, hstar₁⟩ := exists_star_of_branches h.reverse hq₂ hq₁ hne.symm
    (fun c hc hsub => h₂ ⟨c, hc, hsub⟩) ⟨e₁, he₁, heq₁, hadj₁⟩
  obtain ⟨d₂, hd₂, hstar₂⟩ := exists_star_of_branches h hq₁ hq₂ hne
    (fun c hc hsub => h₁ ⟨c, hc, hsub⟩) ⟨e₂, he₂, heq₂, hadj₂⟩
  have hc3 := h.cyclicallyThreeConnected
  refine Or.inl (h.outcome_of_two_stars ?_ ?_ hstar₁ hstar₂)
  · exact disjoint_edgeImage φ (hc3.trackEdges_disjoint_of_ne hq₁ hq₂ hne)
  · rintro ⟨Q, hQ, hd₁Q, hd₂Q⟩
    exact hne ((hc3.trackEdges_eq_of_mem_interior hq₁ hQ hd₁ hd₁Q).trans
      (hc3.trackEdges_eq_of_mem_interior hq₂ hQ hd₂ hd₂Q).symm)

end PaperLib.PerfectGraph
