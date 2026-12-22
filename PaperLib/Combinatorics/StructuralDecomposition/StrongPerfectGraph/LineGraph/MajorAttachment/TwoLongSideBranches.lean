/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExternalEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgesAtTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The first two branches are not both long

When the antipath `Q` is odd, this file shows that `B₁` and `B₂` cannot both have length at least
two. Otherwise the complete edges at their far ends would contradict the meeting property of the odd
case.

## Main results

* `side_branches_not_both_long`: the two side branches are not both long

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `Q` is odd, then `B₁` and `B₂` do not both have length more than one. -/
theorem side_branches_not_both_long
    {V : Type*} (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃)
    (hB₁long : 1 < pathLength B₁) (hB₂long : 1 < pathLength B₂) : False := by
  classical
  rcases hbc with ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩
  rcases hf with ⟨hf₁, hf₂, hf₃⟩
  have hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ :=
    ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
      hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  rcases branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' with
    ⟨hB₁pos, hB₂pos, -, -, hb₁V, hb₂V, -, hbb₁, hbb₂, -, hb₁b₂, -, -⟩
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₁X : e₁ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₁ he₁X₁
  have he₂X : e₂ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₂ he₂X₂
  have he₁e₂ : e₁ ≠ e₂ := by
    intro h
    exact (Set.disjoint_left.mp hX₁X₂ he₁X₁) (h ▸ he₂X₂)
  have hshape₁ : pathLength B₁ = 2 ∧ f₁ ∈ trackEdges B₁ := by
    have hm := complete_meets_one_of_two_noncomplete
      G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
        b hbV e₁ e₂ he₁inc he₂inc he₁e₂ he₁X he₂X f₁ hf₁.1
    rcases hm with hm | hm
    · exact same_branch_complete_shape J hJ H hsub.1 B₁ b b₁ e₁ f₁
        hB₁ hfrom₁ hB₁long he₁B₁ he₁inc.2 hf₁.2.1
        (fun h => he₁X (h ▸ hf₁.1)) hm
    · have hf₁ne₁ : f₁ ≠ e₁ := fun h => he₁X (h ▸ hf₁.1)
      obtain ⟨hB₂one, -, -⟩ := identify_cross_meeting
        J hJ H hsub.1 hB₂ hfrom₂ hB₁ hfrom₁ hB₂pos hB₁pos
          hb₁V hbb₁.symm hb₁b₂ he₂B₂ he₂inc.2 he₁B₁
          hf₁.1.1 hf₁.2.1.2 hf₁ne₁ hm
      omega
  have hshape₂ : pathLength B₂ = 2 ∧ f₂ ∈ trackEdges B₂ := by
    have hm := complete_meets_one_of_two_noncomplete
      G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
        b hbV e₁ e₂ he₁inc he₂inc he₁e₂ he₁X he₂X f₂ hf₂.1
    rcases hm with hm | hm
    · have hf₂ne₂ : f₂ ≠ e₂ := fun h => he₂X (h ▸ hf₂.1)
      obtain ⟨hB₁one, -, -⟩ := identify_cross_meeting
        J hJ H hsub.1 hB₁ hfrom₁ hB₂ hfrom₂ hB₁pos hB₂pos
          hb₂V hbb₂.symm hb₁b₂.symm he₁B₁ he₁inc.2 he₂B₂
          hf₂.1.1 hf₂.2.1.2 hf₂ne₂ hm
      omega
    · exact same_branch_complete_shape J hJ H hsub.1 B₂ b b₂ e₂ f₂
        hB₂ hfrom₂ hB₂long he₂B₂ he₂inc.2 hf₂.2.1
        (fun h => he₂X (h ▸ hf₂.1)) hm
  have hB₁two := hshape₁.1
  have hf₁B := hshape₁.2
  have hB₂two := hshape₂.1
  have hf₂B := hshape₂.2
  have hb₂tri := chosen_in_branch_is_triad hb₂V hfrom₂ hB₂pos hf₂ hf₂B
  obtain ⟨a, hainc, haX, hmeet⟩ :=
    complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd b₂ hb₂tri f₁ hf₁.1
  have haout : a ∉ trackEdges B₁ := by
    intro haB
    exact branch_edge_avoids_other_branchVertex hB₁ hfrom₁ haB hb₂V
      hbb₂.symm hb₁b₂.symm hainc.2
  obtain ⟨w, hwf, hwa⟩ := exists_common_end hmeet
  rcases external_edge_meets_branch_only_at_ends
      hB₁ hfrom₁ hf₁B hainc.1 haout hwa hwf with hwb | hwb₁
  · have hlist : 2 ≤ B₁.length := by simp only [pathLength] at hB₁pos; omega
    have hfhead := trackEdge_at_head hfrom₁ hlist hf₁B (hwb ▸ hwf)
    have hehead := trackEdge_at_head hfrom₁ hlist he₁B₁ he₁inc.2
    exact he₁X ((hfhead.trans hehead.symm) ▸ hf₁.1)
  · have haeq : a = s(b₁, b₂) :=
      eq_sym2_of_mem_mem hb₁b₂ (hwb₁ ▸ hwa) hainc.2
    have hadj : H.Adj b₁ b₂ := H.mem_edgeSet.mp (haeq ▸ hainc.1)
    obtain ⟨col⟩ :=
      exists_boolColoring_of_isBipartite
          hsub.2
    have hc₁ : col b = col b₁ :=
      (even_pathLength_iff col hfrom₁).mp
        (by rw [hB₁two]; simp)
    have hc₂ : col b = col b₂ :=
      (even_pathLength_iff col hfrom₂).mp
        (by rw [hB₂two]; simp)
    exact col.valid hadj (hc₁.symm.trans hc₂)

end PaperLib.PerfectGraph
