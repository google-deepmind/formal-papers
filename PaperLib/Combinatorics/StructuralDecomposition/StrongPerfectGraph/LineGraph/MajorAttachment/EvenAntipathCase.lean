/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenCaseConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ExtraEdgesMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.PenultimateIncidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TripleJunction
import Mathlib.Tactic.TypeStar

/-!
# The even antipath case

This file proves the major attachment theorem when the antipath `Q` is even. It derives
`ExtraEdgesMeet`, `PenultimateIncidence` and `CompleteAtTripleJunction` in turn, and then runs the
configuration argument.

## Main results

* `majorAttachmentOutcome_of_even_antipath`: the outcome when the antipath is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is even, then `MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_even_antipath
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, VertexComplete G (↑(φ ⟨e, he⟩) : V) Y})
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
          VertexComplete G (↑(φ ⟨e, he⟩) : V) Y₁})
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q)) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  -- Every edge in `X₁` meets every edge in `X₂`.
  have h8 : ExtraEdgesMeet G H K φ Y y₁ y₂ := fun h₁ h₂ hh₁ hh₂ =>
    extraEdges_meet_of_even_antipath G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQeven h₁ h₂ hh₁ hh₂
  -- Every edge in `W` meets a penultimate vertex of `P`.
  have h9 : PenultimateIncidence G H K φ Y y₁ y₂ :=
    penultimateIncidence_of_extraEdgesMeet G hG m J n H K hsub φ Y hYanti hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQeven h8
  -- At least two of the three edges of `P₁ ∪ P₂ ∪ P₃` at `v` belong to `X`.
  have h10 : CompleteAtTripleJunction G H K φ Y :=
    completeAtTripleJunction_of_penultimateIncidence G n H K φ Y
      y₁ y₂ h9
  -- The remaining properties of the even case give the outcome.
  exact majorAttachmentOutcome_of_even_case_properties G hG m J hJ n H K hsub φ Y hYanti hYmajor
    hnotsat hmin y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10

end PaperLib.PerfectGraph
