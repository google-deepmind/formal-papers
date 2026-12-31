/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Both ends of a diagonal antipath see the ends of the banister

Let `q₁` see `a₀` and let `q_k` see `b₀`. Then both ends of the banister are complete to the
antipath. The banister is odd, so every vertex of the antipath has a neighbour in the interior of
the banister. If `q₁` were not a left-star, this interior and the antipath would form a 1-breaker.

## Main results

* `IsDiagonalAntipath.isLeftStar_first_of_adj_ends`: `q₁` is a left-star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ q₁ qk : V} {R₀ q : List V}

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker, and let `q₁-⋯-q_k`
be a diagonal antipath of a staircase. If `a₀` sees `q₁` and `b₀` sees `q_k`, then `q₁` is a
left-star. -/
theorem IsDiagonalAntipath.isLeftStar_first_of_adj_ends (hG : OneBreakerFree G)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (ha₀ : G.Adj a₀ q₁) (hb₀ : G.Adj b₀ qk) : IsLeftStar G A C B q₁ := by
  by_contra hnot
  have hS := hK.stepConnected
  have hban := hK.isBanister
  have hF := hban.isStarLink hS hK.three_le_length
  have ha₀Q := h.vertexComplete_of_adj_first (Or.inr rfl) ha₀
  have hb₀Q := h.vertexComplete_of_adj_last (Or.inr rfl) hb₀
  obtain ⟨b, hb, hbq⟩ := h.exists_not_adj_first ha₀
  obtain ⟨a, ha, haq⟩ := h.swap.exists_not_adj_first hb₀
  exact hG.not_isOneBreaker ⟨A, C, B, {z | z ∈ interior R₀}, {z | z ∈ q}, {
    stepConnected := hS
    link_notMem := hF.notMem
    link_connectedSet := hF.connectedSet
    link_anticomplete := hF.anticomplete
    exists_isRightStar := ⟨b₀, hF.isRightStar, hF.exists_adj_right⟩
    notMem := fun z hz hz' => h.notMem hz (hz'.symm.imp_left interior_subset)
    anticonnectedSet := h.isAntipathFrom.isAntipathList.anticonnectedSet_setOf_mem
    exists_not_adj_left := ⟨a, ha, qk, h.last_mem, haq⟩
    exists_not_adj_right := ⟨b, hb, q₁, h.first_mem, hbq⟩
    exists_adj_link := fun z hz => exists_adj_interior_of_odd_pathLength hG.isBerge hban.isPathFrom
      (hban.isPathFrom.not_adj_of_two_le_pathLength (hK.three_le_length.trans' (by omega)))
      (ha₀Q z hz).symm (hb₀Q z hz).symm
      (odd_rungs_and_odd_banister G hG.isBerge hG.not_isEvenPrism A C B hS a₀ b₀ R₀ hban).2
    exists_adj_strip := fun z hz => h.exists_adj_strip hS hz
    exists_isLeftStar := ⟨a₀, hF.isLeftStar, hF.exists_adj_left, ha₀Q⟩
    not_isLeftStar := fun z hz hs => hnot (h.isLeftStar_first hS hz hs) }⟩

end PaperLib.PerfectGraph
