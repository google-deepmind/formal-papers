/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.LongestThirdBranch
import Mathlib.Tactic.TypeStar

/-!
# The configuration argument in the even case

This file finishes the even antipath case of the major attachment theorem. It chooses `b` so that
`B₃` is as long as possible, finds complete edges at the ends of `B₁` and `B₂` that miss `e₃`, and
then analyses the few possible shapes of `H`.

## Main results

* `majorAttachmentOutcome_of_even_case_properties`: the outcome from the three even case properties

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is even and `ExtraEdgesMeet`, `PenultimateIncidence` and `CompleteAtTripleJunction` hold,
then `MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_even_case_properties
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  have := Fintype.ofFinite V
  -- Choose `b` with at least two edges of `H` at `b` not in `X`, and with `B₃` as long as
  -- possible.
  obtain ⟨b, e₁, e₂, e₃, B₁, B₂, B₃, b₁, b₂, b₃, hcfg, hmax⟩ :=
    exists_maximal_branchChoice G m J hJ n H K hsub φ Y hnotsat hmin
      y₁ y₂ Q hQ hQY hy
  -- For `i = 1, 2` there is an edge `fᵢ ∈ X` at `bᵢ` that does not meet `e₃`.
  obtain ⟨⟨f₁, hf₁X, hf₁b, hf₁e⟩, ⟨f₂, hf₂X, hf₂b, hf₂e⟩⟩ :=
    exists_complete_edges_missing_third_edge G m J hJ n H K hsub φ Y hYanti hYmajor
      hnotsat hmin y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hcfg hmax
  -- If such `f₁` and `f₂` exist, both different from `b₁b₂`, then the theorem holds.
  by_cases hcase : ∃ g₁ g₂ : Sym2 (Fin n),
      (g₁ ∈ completeEdges G H K φ Y ∧ b₁ ∈ g₁ ∧ ¬ MeetEdges g₁ e₃ ∧ g₁ ≠ s(b₁, b₂)) ∧
        (g₂ ∈ completeEdges G H K φ Y ∧ b₂ ∈ g₂ ∧ ¬ MeetEdges g₂ e₃ ∧ g₂ ≠ s(b₁, b₂))
  · obtain ⟨g₁, g₂, ⟨hg₁X, hg₁b, hg₁e, hg₁ne⟩, ⟨hg₂X, hg₂b, hg₂e, hg₂ne⟩⟩ := hcase
    exact majorAttachmentOutcome_of_complete_edges_missing_third_edge G m J hJ n H K hsub φ Y
        hYmajor
      hmin y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hcfg
      g₁ g₂ hg₁X hg₁b hg₁e hg₂X hg₂b hg₂e hg₁ne hg₂ne
  · -- So `b₁` and `b₂` are adjacent and the edge `b₁b₂` is in `X`. Otherwise the pair `f₁, f₂`
    -- found above would already be such a pair.
    have hor : f₁ = s(b₁, b₂) ∨ f₂ = s(b₁, b₂) := by
      by_contra hcon
      push Not at hcon
      exact hcase ⟨f₁, f₂, ⟨hf₁X, hf₁b, hf₁e, hcon.1⟩, ⟨hf₂X, hf₂b, hf₂e, hcon.2⟩⟩
    have hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y := by
      rcases hor with h | h
      · rw [← h]; exact hf₁X
      · rw [← h]; exact hf₂X
    have hadj : H.Adj b₁ b₂ := by
      obtain ⟨he, -⟩ := hXb
      exact (SimpleGraph.mem_edgeSet H).mp he
    -- The configuration with adjacent far ends gives the outcome.
    exact majorAttachmentOutcome_of_adjacent_far_ends G hG m J hJ n H K hsub φ Y hYanti hYmajor
      hnotsat hmin y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hcfg hmax
      hadj hXb

end PaperLib.PerfectGraph
