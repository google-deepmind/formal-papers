/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.FinalFourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.FourthBranch
import Mathlib.Tactic.TypeStar

/-!
# The terminal cases at the junction and the last configuration

This file collects two terminal cases of the even antipath argument, where `d₁` and `d₂` meet at
`b₃` or at a vertex of degree three. It also proves the last configuration, where `b₁b₂` is a
`Y`-complete edge, in one orientation.

## Main results

* `majorAttachmentOutcome_of_adjacent_far_ends_oriented`: the outcome when two far ends are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Suppose `B₁` is even and `B₂` is odd. Then there is a branch `B₄` from `b₂` to `b₃` through
an edge `e₄` at `b₂`, `B₃` has length one, `J` is isomorphic to `K₄`, and `B₄` is even. -/
private theorem even_odd_branches_final
    {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (hB₁even : Even (pathLength B₁)) :
    ∃ (e₄ : Sym2 (Fin n)) (B₄ : List (Fin n)) (b₄ : Fin n),
      e₄ ∈ H.incidenceSet b₂ ∧ IsBranch H B₄ ∧ e₄ ∈ trackEdges B₄ ∧
      IsTrackFrom H B₄ b₂ b₄ ∧ b₄ = b₃ ∧ pathLength B₃ = 1 ∧
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Even (pathLength B₄) := by
  classical
  exact fourth_branch_closes_k4
    G m J hJ n H K hsub φ Y hmin
    y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
    hbc hadj hXb hB₁even

/-- The last step of the even case. Let `B₅` be the branch of `H` between `b₁` and `b₃`. Then the
fourth outcome of the major attachment theorem holds. -/
private theorem even_final_closing
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (hB₁even : Even (pathLength B₁))
    (hB₃one : pathLength B₃ = 1)
    (hJiso : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  exact majorAttachmentOutcome_of_final_four_cycle
    G hG m J hJ n H K hsub φ Y hYanti hYmajor hmin
    y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃
    b₁ b₂ b₃ hbc hadj hXb hB₁even
    hB₃one hJiso

/-- In the even case, if `b₁b₂` is a `Y`-complete edge, `B₁` is even and `B₂` is odd, then
`MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_adjacent_far_ends_oriented
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (hB₁even : Even (pathLength B₁)) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨e₄, B₄, b₄, he₄, hB₄, he₄B₄, hfrom₄, hb₄, hB₃one, hJiso, hB₄even⟩ :=
    even_odd_branches_final G m J hJ n H K hsub φ Y hmin
      y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
      hbc hadj hXb hB₁even
  exact even_final_closing G hG m J hJ n H K hsub φ Y hYanti hYmajor hmin
    y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃
    b₁ b₂ b₃ hbc hadj hXb hB₁even
    hB₃one hJiso

end PaperLib.PerfectGraph
