/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.CompleteEdgeExtraPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.LongThirdBranchOriented
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.ShortThirdBranchTriad
import Mathlib.Tactic.TypeStar

/-!
# A long third branch or a non-triad centre

When the antipath `Q` is odd, this file shows that the major attachment theorem holds if `B₃` has
length more than one or `b` is not a triad. It combines the long-branch and short-branch cases.

## Main results

* `majorAttachmentOutcome_of_long_third_branch`: the outcome when the third branch is long

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is odd and either `B₃` has length more than one or `b` is not a triad, then
`MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_long_third_branch
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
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
    -- Either `B₃` has length greater than one or `b` is not a triad.
    (hcase : 1 < trackLength B₃ ∨ ¬ Triad G H K φ Y b) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  have := Fintype.ofFinite V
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
  have hB₃pos : 1 ≤ trackLength B₃ := by
    obtain ⟨i, hi, -⟩ := he₃B₃
    simp only [trackLength]
    omega
  by_cases hlong : 1 < trackLength B₃
  · have hmeet : MeetEdges e₁ e₂ := by
      intro hd
      exact hd b ⟨he₁inc.2, he₂inc.2⟩
    have hm := complete_edge_meets_extra_pair_of_odd_antipath
      G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd
        e₁ e₂ f₃ he₁X₁ he₂X₂ hmeet hf₃.1
    rcases hm with hm | hm
    · exact majorAttachmentOutcome_of_long_third_branch_oriented
        G hG m J hJ n H K hsub φ Y hYmajor hmin
          y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
          hbc' f₁ f₂ f₃ hf' hlong hm
    · have hQrev : IsAntipathFrom G Q.reverse y₂ y₁ :=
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
      exact majorAttachmentOutcome_of_long_third_branch_oriented
        G hG m J hJ n H K hsub φ Y hYmajor hmin
          y₂ y₁ Q.reverse hQrev hQYrev hy.symm hoddrev
          b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ hbcSwap f₂ f₁ f₃ hfSwap hlong hm
  · have hone : trackLength B₃ = 1 := by omega
    have htri := triad_of_short_third_branch
      G hG m J hJ n H K hsub φ Y hYmajor hmin
        y₁ y₂ Q hQ hQY hy hQodd b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
        hbc' f₁ f₂ f₃ hf' hone
    exact False.elim (hcase.elim hlong (fun hn => hn htri))

end PaperLib.PerfectGraph
