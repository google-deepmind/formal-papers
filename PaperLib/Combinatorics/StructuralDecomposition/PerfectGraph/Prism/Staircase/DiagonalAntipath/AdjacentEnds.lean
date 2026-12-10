/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# Both antipath ends see the banister ends

If `q₁` sees `a₀` and `q_k` sees `b₀`, the antipath ends are stars. Every antipath vertex sees both
ends of the banister, so each has a neighbour in its interior, and the absence of a 1-breaker makes
the ends stars.

## Main results

* `stars_of_diagonal_antipath_of_adj_ends`: the ends are stars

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
right-diagonal and not left-diagonal. If `q₁` sees `a₀` and `q_k` sees `b₀`, then `q₁` is a left
star and `q_k` is a right star. -/
theorem stars_of_diagonal_antipath_of_adj_ends [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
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
    (hqa₀ : G.Adj q₁ a₀) (hqkb₀ : G.Adj qk b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have := Fintype.ofFinite V
  classical
  have hstair : IsStaircase G A C B a₀ R₀ b₀ := hK.1.1
  have hban := hstair.isBanister
  have hodd : Odd (pathLength R₀) :=
    (odd_rungs_and_odd_banister G hG hprism A C B hstair.stepConnected
      a₀ b₀ R₀ hban).2
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have ha₀Q : VertexComplete G a₀ {z : V | z ∈ q} := by
    intro z hz
    by_cases hz₁ : z = q₁
    · simpa [hz₁] using hqa₀.symm
    exact ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 a₀
      (Or.inr rfl)).symm
  have hb₀Q : VertexComplete G b₀ {z : V | z ∈ q} := by
    intro z hz
    by_cases hzk : z = qk
    · simpa [hzk] using hqkb₀.symm
    exact ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2 b₀
      (Or.inr rfl)).symm
  have hmissB : ∃ b ∈ B, ¬ G.Adj q₁ b := by
    by_contra hno
    push Not at hno
    apply hq₁.2
    refine ⟨hq₁.1.1, ?_⟩
    rintro z (hzB | rfl)
    · exact hno z hzB
    · exact hqa₀
  have hmissA : ∃ a ∈ A, ¬ G.Adj qk a := by
    by_contra hno
    push Not at hno
    apply hqk.2
    refine ⟨hqk.1.1, ?_⟩
    rintro z (hzA | rfl)
    · exact hno z hzA
    · exact hqkb₀
  have hqF : ∀ z ∈ q, ∃ f ∈ interior R₀, G.Adj z f := by
    intro z hz
    exact exists_interior_neighbour hG hban hstair.three_le_length hodd
      (fun hzR => not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hz (Or.inl hzR))
      (ha₀Q z hz).symm (hb₀Q z hz).symm
  exact stars_of_complete_ends_and_interior_neighbours G hbreaker A C B a₀ b₀ R₀ hK
    q q₁ qk hq hqint hq₁ hqk ha₀Q hb₀Q hqF hmissB hmissA

end PaperLib.PerfectGraph
