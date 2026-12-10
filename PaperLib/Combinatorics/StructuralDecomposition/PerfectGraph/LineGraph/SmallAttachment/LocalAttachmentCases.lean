/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AttachmentOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.EndNeighbourPairs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsOutcome
import Mathlib.Tactic.TypeStar

/-!
# The four combinations of local attachment sets

After a minimal path has been chosen, the attachments of `F \ {p₂}` and of `F \ {p₁}` are both
local. A local set lies at a branch-vertex or in a branch. This file treats the four combinations,
using the case files for two branch-vertices, a branch-vertex and a branch, and two branches.

## Main results

* `pathAttachmentOutcome_of_both_at_branch_vertices`: both attachment sets at branch-vertices
* `pathAttachmentOutcome_of_branch_vertex_and_branch`: one at a branch-vertex and one in a branch
* `pathAttachmentOutcome_of_branch_and_branch_vertex`: one in a branch and one at a branch-vertex
* `pathAttachmentOutcome_of_both_in_branches`: both in branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

section Common

variable
    (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (N : Fin n → Set V)
    (F : Set V)
    (P : List V) (p₁ p₂ : V)

/-- If the attachments of `F \ {p₂}` lie at the branch-vertex `c₁` and those of `F \ {p₁}` lie at
the branch-vertex `c₂`, then `PathAttachmentOutcome` holds for `P` or for `P` reversed. -/
theorem pathAttachmentOutcome_of_both_at_branch_vertices [Finite V]
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (c₁ c₂ : Fin n) (hc₁ : c₁ ∈ branchVertices H) (hc₂ : c₂ ∈ branchVertices H)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K} ⊆ incidentEdges H c₁)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} ⊆ incidentEdges H c₂) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ :=
  pathAttachmentOutcome_or_reverse_of_branch_vertices hready hc₁ hc₂ hX₁ hX₂

/-- If the attachments of `F \ {p₂}` lie at the branch-vertex `c` and those of `F \ {p₁}` lie in the
branch `q`, then `PathAttachmentOutcome` holds for `P`. -/
theorem pathAttachmentOutcome_of_branch_vertex_and_branch [Finite V]
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (c : Fin n) (hc : c ∈ branchVertices H) (q : List (Fin n)) (hq : IsBranch H q)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K} ⊆ incidentEdges H c)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} ⊆ trackEdges q) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  exact pathAttachmentOutcome_of_branch_vertex_branch_attachments hready hc hq hX₁ hX₂

/-- If the attachments of `F \ {p₂}` lie in the branch `q` and those of `F \ {p₁}` lie at the
branch-vertex `c`, then `PathAttachmentOutcome` holds for `P` or for `P` reversed. This is the
previous case with the path reversed. -/
theorem pathAttachmentOutcome_of_branch_and_branch_vertex [Finite V]
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (q : List (Fin n)) (hq : IsBranch H q) (c : Fin n) (hc : c ∈ branchVertices H)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K} ⊆ trackEdges q)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} ⊆ incidentEdges H c) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ :=
  Or.inr (pathAttachmentOutcome_of_branch_vertex_branch_attachments
      (IsNonlocalAttachmentPath.reverse hready) hc hq hX₂ hX₁)

/-- If the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`, then `PathAttachmentOutcome` holds for `P`. -/
theorem pathAttachmentOutcome_of_both_in_branches [Finite V]
    (hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    (q₁ q₂ : List (Fin n)) (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K} ⊆ trackEdges q₁)
    (hX₂ : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K} ⊆ trackEdges q₂) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  apply pathAttachmentOutcome_of_branches_of_star_cases hready q₁ q₂ hq₁ hq₂ hX₁ hX₂
  · intro c hc hstar
    exact pathAttachmentOutcome_of_branch_vertex_and_branch G m J n H K φ N F P p₁ p₂ hready c hc
        q₂ hq₂ hstar hX₂
  · intro c hc hstar
    exact pathAttachmentOutcome_of_branch_vertex_and_branch G m J n H K φ N F P.reverse p₂ p₁
      (IsNonlocalAttachmentPath.reverse hready) c hc q₁ hq₁ hstar hX₁

end Common

end PaperLib.PerfectGraph
