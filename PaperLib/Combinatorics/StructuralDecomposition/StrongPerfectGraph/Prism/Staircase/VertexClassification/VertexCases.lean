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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexCasesSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexMissingBothEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexSeeingBothEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexSeeingLeftEnd
import Mathlib.Tactic.TypeStar

/-!
# At least one case holds for a vertex outside a staircase

For a maximal staircase, a vertex outside it is minor, or major and diagonal or central, or a star
with a neighbour on the banister. The proof splits by the adjacency of the vertex to the two ends of
the banister and uses symmetry for the last case.

## Main results

* `staircase_vertex_cases`: at least one of the three cases holds

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. For a maximal
staircase and a vertex `v` outside it, `v` is minor, and it is a left star or not `A`-complete, and
a right star or not `B`-complete; or `v` is major and left-diagonal, right-diagonal or central; or
`v` is a left star with a neighbour in `R₀ \ a₀` or a right star with a neighbour in `R₀ \ b₀`. -/
theorem staircase_vertex_cases {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  by_cases ha : G.Adj v a₀
  · by_cases hb : G.Adj v b₀
    · exact staircase_vertex_cases_of_adj_both_ends G hG hK4 hprism hbreaker A C B
          a₀ b₀ R₀ hK v hv ha hb
    · exact staircase_vertex_cases_of_adj_left_end_only G hG hK4 hprism A C B
          a₀ b₀ R₀ hK v hv ha hb
  · by_cases hb : G.Adj v b₀
    · -- the case of a vertex seeing `a₀` only, applied with the two ends exchanged
      refine staircase_vertex_cases_of_swap G A C B a₀ b₀ R₀ v ?_
      exact staircase_vertex_cases_of_adj_left_end_only G hG hK4 hprism B C A b₀ a₀
          R₀.reverse
        (maximalStaircase_swap.mp hK) v
        (by rw [staircaseVertices_swap_ends A C B R₀]; exact hv) hb ha
    · exact staircase_vertex_cases_of_nonadj_both_ends G hG hK4 hprism A C B
          a₀ b₀ R₀ hK v hv ha hb

end PaperLib.PerfectGraph
