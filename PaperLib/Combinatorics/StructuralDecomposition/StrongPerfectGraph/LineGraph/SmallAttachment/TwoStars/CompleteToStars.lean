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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.CompletionsFromTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The ends of the path are complete to the two cliques

In the case of two branch-vertices `c₁` and `c₂`, each end of `P` sees the whole clique at its
branch-vertex, except possibly the edge on a branch that joins `c₁` and `c₂`. The proof applies
`StarStarContext.subset_seenNeighbours` to the set `D` of the vertices of this branch, or to
`D = {c₁, c₂}` if there is no such branch.

## Main results

* `StarStarContext.adj_of_no_branch`: the case where no branch contains both `c₁` and `c₂`
* `StarStarContext.adj_of_branch`: the case where a branch joins `c₁` and `c₂`
* `StarStarContext.even_length_iff_of_branch`: the parity of `P` and of the branch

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

namespace StarStarContext

variable (h : StarStarContext J φ P p₁ p₂ c₁ c₂)
include h

/-! ### No branch joins the two branch-vertices -/

section NoBranch

variable [Finite U] (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
include hnb

/-- In the setting of `StarStarContext`, if no branch contains both `c₁` and `c₂`, then the two
cliques are disjoint. -/
theorem disjoint_stars_of_no_branch : Disjoint (vertexStar φ c₁) (vertexStar φ c₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ =>
  (h.cyclicallyThreeConnected.ne_and_not_adj_of_no_common_branch hnb).2
  (h.adj_of_mem_star_inter ⟨hx₁, hx₂⟩)

/-- In the setting of `StarStarContext`, if no branch contains both `c₁` and `c₂`, then `p₁` is
complete to the clique at `c₁` and `p₂` is complete to the clique at `c₂`. -/
theorem adj_of_no_branch [Finite W] :
    (∀ x ∈ vertexStar φ c₁, G.Adj p₁ x) ∧ ∀ x ∈ vertexStar φ c₂, G.Adj p₂ x := by
  have hc3 := h.cyclicallyThreeConnected
  have hnadj := (hc3.ne_and_not_adj_of_no_common_branch hnb).2
  -- the neighbours of `c₁` and `c₂` lie outside `D = {c₁, c₂}`
  have hoff₁ : ∀ {y}, H.Adj c₁ y → y ∉ ({c₁, c₂} : Set W) := by
    rintro y hy (rfl | rfl)
    exacts [hy.ne rfl, hnadj hy]
  have hoff₂ : ∀ {y}, H.Adj c₂ y → y ∉ ({c₁, c₂} : Set W) := by
    rintro y hy (rfl | rfl)
    exacts [hnadj hy.symm, hy.ne rfl]
  obtain ⟨x₁, hx₁, hp₁⟩ := h.first_outside
  obtain ⟨y₁, hy₁, rfl⟩ := exists_eq_apply_of_mem_vertexStar hx₁.1
  obtain ⟨x₂, hx₂, hp₂⟩ := h.last_outside
  obtain ⟨y₂, hy₂, rfl⟩ := exists_eq_apply_of_mem_vertexStar hx₂.1
  have hY₁ : y₁ ∈ seenNeighbours φ p₁ c₁ \ {c₁, c₂} := ⟨⟨hy₁, hp₁⟩, hoff₁ hy₁⟩
  have hY₂ : y₂ ∈ seenNeighbours φ p₂ c₂ \ {c₁, c₂} := ⟨⟨hy₂, hp₂⟩, hoff₂ hy₂⟩
  have hlarge : (seenNeighbours φ p₁ c₁ \ {c₁, c₂} ∪
      seenNeighbours φ p₂ c₂ \ {c₁, c₂}).Nontrivial := by
    -- otherwise all edges seen by `p₁` or `p₂` contain `y₁`, and the attachments are local
    refine Set.not_subsingleton_iff.mp fun hsub => h.not_local
      (hc3.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet (w := y₁) ?_)
    rintro e ⟨he, hxK, z, hzF, hadj⟩
    refine ⟨he, ?_⟩
    rcases h.edges_of_disjoint (h.disjoint_stars_of_no_branch hnb) z hzF _ hxK hadj.symm with
      ⟨rfl, hN⟩ | ⟨rfl, hN⟩ <;>
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp ((apply_mem_vertexStar_iff he).mp hN)
    · exact hsub (Or.inl ⟨⟨he, hadj.symm⟩, hoff₁ he⟩) (Or.inl hY₁) ▸ Sym2.mem_mk_right _ _
    · exact hsub (Or.inr ⟨⟨he, hadj.symm⟩, hoff₂ he⟩) (Or.inl hY₁) ▸ Sym2.mem_mk_right _ _
  obtain ⟨hs₁, hs₂⟩ := h.subset_seenNeighbours (D := {c₁, c₂}) (by simp) (by simp)
    (hc3.connectedSet_compl_pair_of_no_common_branch hnb) (fun _ hd _ _ _ => hd) ⟨y₁, hY₁⟩ ⟨y₂, hY₂⟩
    hlarge
  constructor <;> intro x hx <;> obtain ⟨y, hy, rfl⟩ := exists_eq_apply_of_mem_vertexStar hx
  exacts [(hs₁ ⟨hy, hoff₁ hy⟩).2, (hs₂ ⟨hy, hoff₂ hy⟩).2]

end NoBranch

/-! ### A branch joins the two branch-vertices -/

variable [Finite U] [Finite W] {q : List W} (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
  (h₁ : (seenNeighbours φ p₁ c₁ \ {x | x ∈ q}).Nonempty)
  (h₂ : (seenNeighbours φ p₂ c₂ \ {x | x ∈ q}).Nonempty)
include hq hfrom h₁ h₂

omit [Finite W] in
/-- In the setting of `StarStarContext`, if a branch `q` joins `c₁` and `c₂`, and each end of `P`
sees an edge from its branch-vertex to a vertex off `q`, then the number of vertices of `P` is even
exactly when the length of `q` is even. -/
theorem even_length_iff_of_branch : Even P.length ↔ Even (pathLength q) := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
  exact (h.even_length_iff_of_connected (List.mem_of_mem_head? hfrom.head?_eq)
    (List.mem_of_mem_getLast? hfrom.getLast?_eq)
    (h.cyclicallyThreeConnected.connectedSet_compl_of_isBranch hq) h₁ h₂ col).trans
    (hfrom.even_pathLength_iff col).symm

/-- In the setting of `StarStarContext`, if a branch `q` joins `c₁` and `c₂`, and each end of `P`
sees an edge from its branch-vertex to a vertex off `q`, then each end of `P` is complete to its
clique outside the rung of `q`. -/
theorem adj_of_branch :
    (∀ x ∈ vertexStar φ c₁ \ edgeImage φ (trackEdges q), G.Adj p₁ x) ∧
      ∀ x ∈ vertexStar φ c₂ \ edgeImage φ (trackEdges q), G.Adj p₂ x := by
  have hc3 := h.cyclicallyThreeConnected
  have hc₁ : c₁ ∈ q := List.mem_of_mem_head? hfrom.head?_eq
  have hc₂ : c₂ ∈ q := List.mem_of_mem_getLast? hfrom.getLast?_eq
  obtain ⟨hs₁, hs₂⟩ := h.subset_seenNeighbours (D := {x | x ∈ q}) hc₁ hc₂
    (hc3.connectedSet_compl_of_isBranch hq)
    (fun d hd v hv hdv => hfrom.eq_or_eq_of_notMem_interior hd (hq.notMem_interior hdv
      (fun he => hv (mem_of_mem_trackEdges he).2) (Sym2.mem_mk_left _ _))) h₁ h₂
    (h.nontrivial_seenNeighbours_off_branch hq hfrom h₁ h₂)
  constructor <;> rintro x ⟨hx, hxq⟩ <;> obtain ⟨y, hy, rfl⟩ := exists_eq_apply_of_mem_vertexStar hx
  · exact (hs₁ ⟨hy, fun hyq => hxq ⟨_, hy, hc3.mem_trackEdges_of_adj hq hc₁ hyq hy, rfl⟩⟩).2
  · exact (hs₂ ⟨hy, fun hyq => hxq ⟨_, hy, hc3.mem_trackEdges_of_adj hq hc₂ hyq hy, rfl⟩⟩).2

end StarStarContext

end PaperLib.PerfectGraph
