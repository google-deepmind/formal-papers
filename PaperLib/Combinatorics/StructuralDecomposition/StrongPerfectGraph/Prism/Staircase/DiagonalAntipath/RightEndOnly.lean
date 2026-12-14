/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.LeftEndOnly
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.NonadjacentEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Only the last antipath end sees its banister end

This case follows from the case where only the first end sees its banister end, by exchanging the
two ends of the strip and reversing the banister and the antipath.

## Main results

* `stars_of_diagonal_antipath_of_adj_right_end`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be strongly maximal, and let `q₁-⋯-q_k` be an antipath whose interior vertices are
left-diagonal and right-diagonal, with `q₁` left-diagonal and not right-diagonal and `q_k`
right-diagonal and not left-diagonal. If `q₁` misses `a₀` and `q_k` sees `b₀`, then `q₁` is a left
star and `q_k` is a right star. -/
theorem stars_of_diagonal_antipath_of_adj_right_end [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : G.Adj qk b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  classical
  have hKswap :=
    stronglyMaximalStaircase_swap.mp hK
  have hqrev : IsAntipathFrom G q.reverse qk q₁ :=
    isPathFrom_reverse hq
  have hqintSwap : ∀ w ∈ interior q.reverse,
      LeftDiagonal G B C A R₀.reverse a₀ w ∧
        RightDiagonal G B C A b₀ R₀.reverse w := by
    intro w hw
    have ho := hqint w (mem_interior_reverse.mp hw)
    exact ⟨rightDiagonal_swap.mp ho.2,
      leftDiagonal_swap.mp ho.1⟩
  have hqkSwap : LeftDiagonal G B C A R₀.reverse a₀ qk ∧
      ¬ RightDiagonal G B C A b₀ R₀.reverse qk :=
    ⟨rightDiagonal_swap.mp hqk.1,
      fun h => hqk.2 (leftDiagonal_swap.mpr h)⟩
  have hq₁Swap : RightDiagonal G B C A b₀ R₀.reverse q₁ ∧
      ¬ LeftDiagonal G B C A R₀.reverse a₀ q₁ :=
    ⟨leftDiagonal_swap.mp hq₁.1,
      fun h => hq₁.2 (rightDiagonal_swap.mpr h)⟩
  have hs := stars_of_diagonal_antipath_of_adj_left_end G hG hK4 hprism hbreaker
    B C A b₀ a₀ R₀.reverse hKswap q.reverse qk q₁ hqrev hqintSwap hqkSwap hq₁Swap
      hqkb₀ hqa₀
  exact ⟨isLeftStar_swap.mpr hs.2,
    isRightStar_swap.mpr hs.1⟩

end PaperLib.PerfectGraph
