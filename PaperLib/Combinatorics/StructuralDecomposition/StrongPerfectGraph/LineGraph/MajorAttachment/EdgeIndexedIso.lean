/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ComplementK4Appearance
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.RookThetaModel
import Mathlib.Tactic.TypeStar

/-!
# Labels of an edge-indexed line graph isomorphism

This file records how the isomorphism `lineGraphIsoInduceOfEdgeIndex` acts on labels and which edges
of `rookTheta` meet two given vertices. The `K₃,₃` case of the major attachment theorem needs these
labels to inspect the stars at the ends of the new branch.

## Main results

* `lineGraphIsoInduceOfEdgeIndex_apply_edge`: the isomorphism built from an edge indexing sends each
  edge to its vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W I : Type*}

/-- The isomorphism `lineGraphIsoInduceOfEdgeIndex` sends the `i`-th host edge to the vertex `w i`.
-/
theorem lineGraphIsoInduceOfEdgeIndex_apply_edge (G : SimpleGraph V) (H : SimpleGraph W) (edge : I
    ≃ H.edgeSet) (w : I → V)
    (hwinj : Function.Injective w)
    (hrel : ∀ i j : I, H.lineGraph.Adj (edge i) (edge j) ↔ G.Adj (w i) (w j)) (i : I) :
    (↑(lineGraphIsoInduceOfEdgeIndex G H edge w hwinj hrel (edge i)) : V) = w i := by
  simp only [lineGraphIsoInduceOfEdgeIndex]
  -- unfold the goal: the steps below need this form
  change w (edge.symm (edge i)) = w i
  rw [edge.symm_apply_apply]

/-! ### The two stars of `rookTheta` at the ends of the deleted edge -/

/-- The only edges of `rookTheta` at the vertex `3` are `rookEdge 0` and `rookEdge 4`. -/
theorem rookTheta_edge_incident_three (e : rookTheta.edgeSet) (h : (3 : Fin 6) ∈ (e : Sym2 (Fin
    6))) :
    e = rookEdge 0 ∨ e = rookEdge 4 := by
  obtain ⟨k, rfl⟩ := rookEdge_bijective.2 e
  rcases (rookEdge_mem_three k).1 h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The only edges of `rookTheta` at the vertex `1` are `rookEdge 1` and `rookEdge 3`. -/
theorem rookTheta_edge_incident_one (e : rookTheta.edgeSet) (h : (1 : Fin 6) ∈ (e : Sym2 (Fin 6))) :
    e = rookEdge 1 ∨ e = rookEdge 3 := by
  obtain ⟨k, rfl⟩ := rookEdge_bijective.2 e
  rcases (rookEdge_mem_one k).1 h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end PaperLib.PerfectGraph
