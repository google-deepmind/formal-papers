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
# The context of the case of two branch-vertices

This file restates the hypotheses of the case where the attachments of `P` without `p₂` lie in the
clique at a vertex `c₁` and those of `P` without `p₁` lie in the clique at a vertex `c₂`. It records
where the vertices of the path can have neighbours in the appearance, and it shows that a vertex in
both cliques comes from the edge `c₁c₂`.

## Main results

* `StarStarContext.reverse`: the hypotheses are symmetric in the two ends
* `StarStarContext.first_outside`: `p₁` has a neighbour in the first clique outside the second
* `StarStarContext.stars_ne`: the two cliques are at different vertices
* `StarStarContext.adj_of_mem_star_inter`: if the two cliques meet, then `c₁c₂` is an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}

variable {c₁ c₂ : W}

/-- The hypotheses still hold after reversing `P` and exchanging the two branch-vertices. -/
theorem StarStarContext.reverse (h : StarStarContext J φ P p₁ p₂ c₁ c₂) :
    StarStarContext J φ P.reverse p₂ p₁ c₂ c₁ :=
  ⟨h.toSplitAttachmentPath.reverse, h.star₂, h.star₁⟩

namespace StarStarContext

variable (h : StarStarContext J φ P p₁ p₂ c₁ c₂)

include h

/-- Since the attachments are not local, `p₁` has a neighbour in the clique at `c₁` outside the
clique at `c₂`. -/
theorem first_outside : ∃ x ∈ vertexStar φ c₁ \ vertexStar φ c₂, G.Adj p₁ x :=
  h.exists_first_adj_notMem (Or.inl ⟨c₂, h.star₂, subset_rfl⟩) rfl

/-- Since the attachments are not local, `p₂` has a neighbour in the clique at `c₂` outside the
clique at `c₁`. -/
theorem last_outside : ∃ x ∈ vertexStar φ c₂ \ vertexStar φ c₁, G.Adj p₂ x :=
  h.reverse.first_outside

/-- The vertices `c₁` and `c₂` are different, since each end of the path sees a vertex that the
other clique misses. -/
theorem stars_ne : c₁ ≠ c₂ := by
  rintro rfl
  obtain ⟨x, hx, -⟩ := h.first_outside
  exact hx.2 hx.1

/-- A vertex in both cliques is the image of the edge `c₁c₂` of `H`. -/
theorem eq_edge_of_mem_star_inter {x : V} (hx : x ∈ vertexStar φ c₁ ∩ vertexStar φ c₂) :
    ∃ he : s(c₁, c₂) ∈ H.edgeSet, x = (φ ⟨s(c₁, c₂), he⟩ : V) := by
  obtain ⟨e, he, rfl⟩ := exists_edge φ (vertexStar_subset hx.1)
  obtain rfl : e = s(c₁, c₂) := (Sym2.mem_and_mem_iff h.stars_ne).mp
    ⟨(apply_mem_vertexStar_iff he).mp hx.1, (apply_mem_vertexStar_iff he).mp hx.2⟩
  exact ⟨he, rfl⟩

/-- If the two cliques meet, then `c₁c₂` is an edge of `H`. -/
theorem adj_of_mem_star_inter {x : V} (hx : x ∈ vertexStar φ c₁ ∩ vertexStar φ c₂) : H.Adj c₁ c₂ :=
  have ⟨he, _⟩ := h.eq_edge_of_mem_star_inter hx
  he

end StarStarContext

end PaperLib.PerfectGraph
