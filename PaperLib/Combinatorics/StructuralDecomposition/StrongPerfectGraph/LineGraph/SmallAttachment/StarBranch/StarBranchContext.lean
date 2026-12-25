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
import Mathlib.Tactic.TypeStar

/-!
# The context of the branch-vertex and branch case

This file restates the hypotheses of the case where the attachments of `P` without `p₂` lie at a
branch-vertex `c` and those of `P` without `p₁` lie in a branch `q`, in terms of vertices of `G`. It
also shows where the ends of the path have neighbours.

## Main results

* `StarBranchContext.first_outside_branch`: `p₁` has a neighbour in the clique outside the branch
* `StarBranchContext.last_outside_star`: `p₂` has a neighbour in the rung outside the clique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

namespace StarBranchContext

variable {c : W} {q : List W} (h : StarBranchContext J φ P p₁ p₂ c q)
include h

/-- Since the attachments are not local, `p₁` has a neighbour in the clique at `c` outside the rung
of `q`. -/
theorem first_outside_branch : ∃ x ∈ vertexStar φ c \ edgeImage φ (trackEdges q), G.Adj p₁ x :=
  h.exists_first_adj_notMem (Or.inr ⟨q, h.branch, subset_rfl⟩) rfl

/-- Since the attachments are not local, `p₂` has a neighbour in the rung of `q` outside the clique
at `c`. -/
theorem last_outside_star : ∃ x ∈ edgeImage φ (trackEdges q) \ vertexStar φ c, G.Adj p₂ x :=
  h.reverse.exists_first_adj_notMem (Or.inl ⟨c, h.star, subset_rfl⟩) rfl

/-- The branch `q` has at least two vertices. -/
theorem branch_two_le_length : 2 ≤ q.length := by
  obtain ⟨x, ⟨⟨e, he, ⟨i, hi, _⟩, _⟩, _⟩, _⟩ := h.last_outside_star
  omega

end StarBranchContext

end PaperLib.PerfectGraph
