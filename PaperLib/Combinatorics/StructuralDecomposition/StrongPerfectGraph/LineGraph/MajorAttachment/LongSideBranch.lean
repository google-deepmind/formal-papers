/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.LongSideBranchOriented
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.LongThirdBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TwoLongSideBranches
import Mathlib.Tactic.TypeStar

/-!
# A long first or second branch

When the antipath `Q` is odd, this file shows that the major attachment theorem holds if `B₁` or
`B₂` has length more than one. Both cannot be long, and the case with one long branch is handled by
orientation.

## Main results

* `majorAttachmentOutcome_of_long_side_branch`: the outcome when a side branch is long

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is odd and one of `B₁` and `B₂` has length more than one, then `MajorAttachmentOutcome`
holds. -/
theorem majorAttachmentOutcome_of_long_side_branch
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃)
    -- One of `B₁` and `B₂` has length greater than one.
    (hcase : 1 < trackLength B₁ ∨ 1 < trackLength B₂) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  rcases hbc with ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩
  rcases hf with ⟨hf₁, hf₂, hf₃⟩
  have hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ :=
    ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
      hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  have hf' : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃ :=
    ⟨hf₁, hf₂, hf₃⟩
  rcases branchChoice_basic
      G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
        b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' with
    ⟨hB₁pos, hB₂pos, hB₃pos, -, -, -, -, -, -, -, -, -, -⟩
  by_cases hlongOrNotTriad : 1 < trackLength B₃ ∨ ¬ Triad G H K φ Y b
  · exact majorAttachmentOutcome_of_long_third_branch
      G hG m J hJ n H K hsub φ Y hYmajor hmin
        y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
        hbc' f₁ f₂ f₃ hf' hlongOrNotTriad
  · have hB₃one : trackLength B₃ = 1 := by
      have hnlong : ¬ 1 < trackLength B₃ := fun h => hlongOrNotTriad (Or.inl h)
      omega
    have hbtri : Triad G H K φ Y b := by
      by_contra hn
      exact hlongOrNotTriad (Or.inr hn)
    by_cases hB₁long : 1 < trackLength B₁
    · by_cases hB₂long : 1 < trackLength B₂
      · exact False.elim (side_branches_not_both_long
          G hG m J hJ n H K hsub φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
            b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' f₁ f₂ f₃ hf'
            hB₁long hB₂long)
      · have hB₂one : trackLength B₂ = 1 := by omega
        have hQrev : IsAntipathFrom G Q.reverse y₂ y₁ :=
          isAntipathFrom_reverse hQ
        have hQYrev : ∀ v : V, v ∈ Q.reverse ↔ v ∈ Y := by
          intro v
          rw [List.mem_reverse]
          exact hQY v
        have hoddrev : Odd (pathLength Q.reverse) := by
          rw [pathLength_reverse]
          exact hQodd
        have hbcSwap : BranchChoice G H K φ Y y₂ y₁
            b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ :=
          ⟨hbV, hnon, he₂inc, he₂X₂, he₁inc, he₁X₁,
            he₃inc, he₃e₂, he₃e₁,
            hB₂, he₂B₂, hfrom₂, hB₁, he₁B₁, hfrom₁, hB₃, he₃B₃, hfrom₃⟩
        have hfSwap : BranchEndEdgeChoice G H K φ Y B₂ B₁ B₃ b₂ b₁ b₃ f₂ f₁ f₃ :=
          ⟨hf₂, hf₁, hf₃⟩
        exact majorAttachmentOutcome_of_long_second_branch
          G hG m J hJ n H K hsub φ Y hYanti hYmajor hmin
            y₂ y₁ Q.reverse hQrev hQYrev hy.symm hoddrev
            b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ hbcSwap f₂ f₁ f₃ hfSwap
            hB₂one hB₁long hB₃one hbtri
    · have hB₁one : trackLength B₁ = 1 := by omega
      have hB₂long : 1 < trackLength B₂ := hcase.resolve_left hB₁long
      exact majorAttachmentOutcome_of_long_second_branch
        G hG m J hJ n H K hsub φ Y hYanti hYmajor hmin
          y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
          hbc' f₁ f₂ f₃ hf' hB₁one hB₂long hB₃one hbtri

end PaperLib.PerfectGraph
