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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchBetweenStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CompleteToStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Two branch-vertices

This file treats the case where the attachments of `P` without `p₂` lie at a branch-vertex `c₁` and
those of `P` without `p₁` lie at a branch-vertex `c₂`. The two vertices are either nonadjacent in
`J` or adjacent. In the adjacent case two subcases reduce to the branch-vertex and branch case, once
with the ends of the path exchanged, so the outcome holds for one of the two orientations of `P`.

## Main results

* `StarStarContext.pathAttachmentOutcome_or_reverse`: the case of two branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}
  {c₁ c₂ : W}

variable (h : StarStarContext J φ P p₁ p₂ c₁ c₂)
include h

/-- If no branch contains both `c₁` and `c₂`, then the first alternative of `PathAttachmentOutcome`
holds. -/
private theorem outcome_of_no_branch [Finite U] [Finite W]
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    PathAttachmentOutcome φ P p₁ p₂ :=
  have ⟨hadj₁, hadj₂⟩ := h.adj_of_no_branch hnb
  Or.inl ⟨c₁, c₂, hnb, hadj₁, hadj₂, h.edges_of_disjoint (h.disjoint_stars_of_no_branch hnb)⟩

variable {q : List W} (hq : IsBranch H q)
include hq

/-- Suppose the two cliques meet only on the rung of a branch `q` through `c₂`. If `p₂` sees no edge
from `c₂` to a vertex off `q`, then the case of the branch-vertex `c₁` and the branch `q`
applies. -/
private theorem outcome_of_not_adj_last [Finite U] [Finite W]
    (hinter : vertexStar φ c₁ ∩ vertexStar φ c₂ ⊆ edgeImage φ (trackEdges q))
    (hc₂ : c₂ ∈ q) (hA₂ : ¬ (seenNeighbours φ p₂ c₂ \ {x | x ∈ q}).Nonempty) :
    PathAttachmentOutcome φ P p₁ p₂ := by
  refine StarBranchContext.pathAttachmentOutcome (c := c₁) (q := q)
    ⟨⟨h.toIsNonlocalAttachmentPath, h.first, ?_⟩, h.star₁, hq⟩
  rintro x ⟨hxK, z, ⟨hzF, hz₁⟩, hxz⟩
  by_contra hxq
  by_cases hz₂ : z = p₂
  · obtain ⟨y, hy, rfl⟩ := exists_eq_apply_of_mem_vertexStar (h.last ⟨hxK, z, ⟨hzF, hz₁⟩, hxz⟩)
    exact hA₂ ⟨y, ⟨hy, hz₂ ▸ hxz.symm⟩, fun hyq => hxq
      ⟨_, hy, h.cyclicallyThreeConnected.mem_trackEdges_of_adj hq hc₂ hyq hy, rfl⟩⟩
  · exact hxq (hinter (h.mid_adj_mem hzF hz₁ hz₂ hxK hxz.symm))

/-- If a branch joins `c₁` and `c₂`, then the outcome holds for `P` or for `P` reversed. -/
private theorem outcome_of_branch [Finite U] [Finite W] (hfrom : IsTrackFrom H q c₁ c₂) :
    PathAttachmentOutcome φ P p₁ p₂ ∨
      PathAttachmentOutcome φ P.reverse p₂ p₁ := by
  have hinter := h.stars_inter_subset_rung hq hfrom
  by_cases hA₁ : (seenNeighbours φ p₁ c₁ \ {x | x ∈ q}).Nonempty
  · by_cases hA₂ : (seenNeighbours φ p₂ c₂ \ {x | x ∈ q}).Nonempty
    · obtain ⟨hadj₁, hadj₂⟩ := h.adj_of_branch hq hfrom hA₁ hA₂
      -- let `R` be the rung of the branch, with ends `r₁` and `r₂`
      obtain ⟨R, r₁, r₂, hR, hRset, hi₁, hi₂⟩ :=
        exists_rung_meeting_stars_once φ hfrom
          (hfrom.two_le_length_iff.mpr h.stars_ne)
      -- the vertex `p₁` sees the star of `c₁` without `r₁`, and `p₂` sees the star of `c₂` without
      -- `r₂`
      have hB₁ : ∀ x ∈ vertexStar φ c₁ \ {r₁}, G.Adj p₁ x := fun x hx => hadj₁ x ⟨hx.1,
        fun hxq => hx.2 (hi₁.subset ⟨hx.1, hRset.symm.subset hxq⟩)⟩
      have hB₂ : ∀ x ∈ vertexStar φ c₂ \ {r₂}, G.Adj p₂ x := fun x hx => hadj₂ x ⟨hx.1,
        fun hxq => hx.2 (hi₂.subset ⟨hx.1, hRset.symm.subset hxq⟩)⟩
      -- a common vertex of the two stars is equal to `r₁` and to `r₂`
      have hover₁ : vertexStar φ c₁ ∩ vertexStar φ c₂ ⊆ {r₁} := fun x hx =>
        hi₁.subset ⟨hx.1, hRset.symm.subset (hinter hx)⟩
      have hover₂ : vertexStar φ c₁ ∩ vertexStar φ c₂ ⊆ {r₂} := fun x hx =>
        hi₂.subset ⟨hx.2, hRset.symm.subset (hinter hx)⟩
      -- the lengths of `P` and `R` have the same parity
      have hpar : Even (pathLength P) ↔ Even (pathLength R) := by
        have hRlen := rung_length_eq_pathLength φ q hfrom.isTrackList R hR.isPathList hRset
        have hP := h.even_length_iff_of_branch hq hfrom hA₁ hA₂
        have hP2 := h.two_le_length
        have hRpos := hR.isPathList.length_pos
        rw [← hRlen] at hP
        simp only [pathLength, Nat.even_iff] at hP ⊢
        omega
      refine Or.inl (Or.inr ⟨c₁, c₂, q, R, r₁, r₂, h.star₁, h.star₂, hq, hfrom, hR.isPathList,
        hRset, hi₁, hi₂, ?_⟩)
      by_cases hrr : r₁ = r₂
      · -- the branch has only one edge
        have hlen : pathLength R = 0 := by
          by_contra hlen
          exact (hR.ends_ne (by omega)) hrr
        refine Or.inr (Or.inr (Or.inr ⟨hrr, hB₁, hB₂, ?_, ?_⟩))
        · simpa only [hrr] using h.edges_except_overlap hover₂
        · rw [hpar, hlen]
          simp
      · -- the two cliques are disjoint
        refine Or.inr (Or.inl ⟨hB₁, hB₂, fun x hx y hy ha => ?_, hpar⟩)
        rcases h.edges_of_disjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ =>
          hrr ((hover₁ ⟨hz₁, hz₂⟩).symm.trans (hover₂ ⟨hz₁, hz₂⟩))) x hx y hy ha with hh | hh
        · by_cases hyr : y = r₁
          · exact Or.inr (Or.inr (Or.inl ⟨hh.1, hyr⟩))
          · exact Or.inl ⟨hh.1, hh.2, hyr⟩
        · by_cases hyr : y = r₂
          · exact Or.inr (Or.inr (Or.inr ⟨hh.1, hyr⟩))
          · exact Or.inr (Or.inl ⟨hh.1, hh.2, hyr⟩)
    · -- the vertex `p₂` sees no vertex of its star outside the branch
      exact Or.inl (outcome_of_not_adj_last h hq hinter
        (List.mem_of_mem_getLast? hfrom.getLast?_eq) hA₂)
  · -- the vertex `p₁` sees no vertex of its star outside the branch
    exact Or.inr (outcome_of_not_adj_last h.reverse hq
      (by rw [Set.inter_comm]; exact hinter) (List.mem_of_mem_head? hfrom.head?_eq) hA₁)

omit hq in
/-- In the setting of `StarStarContext`, the attachments of `P` without `p₂` lie at the
branch-vertex `c₁` and those of `P` without `p₁` lie at the branch-vertex `c₂`. Then
`PathAttachmentOutcome` holds for `P` or for `P` reversed. -/
theorem StarStarContext.pathAttachmentOutcome_or_reverse [Finite U] [Finite W] :
    PathAttachmentOutcome φ P p₁ p₂ ∨ PathAttachmentOutcome φ P.reverse p₂ p₁ := by
  by_cases hbr : ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q
  · obtain ⟨q, hq, hq₁, hq₂⟩ := hbr
    obtain ⟨Q, hQ, hQfrom⟩ := h.orient_branch hq hq₁ hq₂
    exact outcome_of_branch h hQ hQfrom
  · exact Or.inl (outcome_of_no_branch h hbr)

end PaperLib.PerfectGraph
