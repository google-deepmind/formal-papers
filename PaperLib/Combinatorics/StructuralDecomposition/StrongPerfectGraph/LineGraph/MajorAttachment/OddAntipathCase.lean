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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.LongSideBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.LongThirdBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ShortBranchesOddCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ThirdBranchEndTriad
import Mathlib.Tactic.TypeStar

/-!
# The odd antipath case

This file proves the major attachment theorem when the antipath `Q` is odd. It combines the cases of
a long branch at `b` with the final case where all three branches are single edges.

## Main results

* `majorAttachmentOutcome_of_odd_antipath`: the outcome when the antipath is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is odd, then `MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_odd_antipath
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
    (hQodd : Odd (pathLength Q)) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨b, e₁, e₂, e₃, B₁, B₂, B₃, b₁, b₂, b₃, hbc⟩ :=
    exists_branchChoice G m J hJ n H K hsub φ Y hnotsat hmin
      y₁ y₂ Q hQ hQY hy
  obtain ⟨f₁, f₂, f₃, hf⟩ :=
    exists_branchEndEdgeChoice G m J hJ n H K hsub φ Y hmin
      y₁ y₂ Q hQ hQY hy b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  by_cases hcase5 : 1 < trackLength B₃ ∨ ¬ Triad G H K φ Y b
  · exact majorAttachmentOutcome_of_long_third_branch G hG m J hJ n H K hsub φ Y hYmajor
      hmin
      y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
      f₁ f₂ f₃ hf hcase5
  by_cases hcase6 : 1 < trackLength B₁ ∨ 1 < trackLength B₂
  · exact majorAttachmentOutcome_of_long_side_branch G hG m J hJ n H K hsub φ Y hYanti hYmajor
      hmin
      y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
      f₁ f₂ f₃ hf hcase6
  have hbc' := hbc
  rcases hbc' with ⟨-, -, -, -, -, -, -, -, -, -, he₁B₁, -, -, he₂B₂, -, -, he₃B₃, -⟩
  have edge_forces_one_le : ∀ {B : List (Fin n)} {e : Sym2 (Fin n)},
      e ∈ trackEdges B → 1 ≤ trackLength B := by
    intro B e he
    obtain ⟨i, hi, -⟩ := he
    simp only [trackLength]
    omega
  have hB₁ : trackLength B₁ = 1 := by
    have hlo := edge_forces_one_le he₁B₁
    have hhi : ¬ 1 < trackLength B₁ := fun h => hcase6 (Or.inl h)
    omega
  have hB₂ : trackLength B₂ = 1 := by
    have hlo := edge_forces_one_le he₂B₂
    have hhi : ¬ 1 < trackLength B₂ := fun h => hcase6 (Or.inr h)
    omega
  have hB₃ : trackLength B₃ = 1 := by
    have hlo := edge_forces_one_le he₃B₃
    have hhi : ¬ 1 < trackLength B₃ := fun h => hcase5 (Or.inl h)
    omega
  have htriad : Triad G H K φ Y b := by
    by_contra h
    exact hcase5 (Or.inr h)
  have htriad₃ := triad_third_branch_end_of_odd_antipath G hG m J hJ n H K hsub φ Y hYmajor
    hmin y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
    f₁ f₂ f₃ hf
  have hskeleton := shortBranchConfiguration_of_odd G hG m J hJ n H K hsub φ Y hYmajor hmin
    y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
    f₁ f₂ f₃ hf htriad₃ hB₁ hB₂ hB₃
  have hend := majorAttachmentOutcome_of_short_branches G hG m J hJ n H K hsub φ
    Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂ f₃ hf htriad htriad₃
    hB₁ hB₂ hB₃ hskeleton
  exact Or.inr (Or.inr (Or.inl hend))

end PaperLib.PerfectGraph
