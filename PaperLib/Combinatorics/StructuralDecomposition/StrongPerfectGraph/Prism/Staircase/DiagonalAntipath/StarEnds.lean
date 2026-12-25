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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AdjacentEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.LeftEndOnly
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.NonadjacentEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Diagonal antipaths end in stars

The first vertex of a diagonal antipath of a strongly maximal staircase is a left-star and its last
vertex is a right-star. There are four cases, by whether `q₁` sees `a₀` and whether `q_k` sees `b₀`.
Exchanging the two ends of the staircase and reversing the antipath leaves three.

## Main results

* `stars_of_diagonal_antipath`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker.
Let `q₁-⋯-q_k` be a diagonal antipath of a strongly maximal staircase. Then `q₁` is a left-star and
`q_k` is a right-star. This is statement 12.5 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem stars_of_diagonal_antipath {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : TwoBreakerFree G) {A C B : Set V} {a₀ b₀ q₁ qk : V} {R₀ q : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have hK' := stronglyMaximalStaircase_swap.mp hK
  by_cases ha₀ : G.Adj a₀ q₁ <;> by_cases hb₀ : G.Adj b₀ qk
  · exact ⟨h.isLeftStar_first_of_adj_ends hG.toOneBreakerFree hK.toIsStaircase ha₀ hb₀,
      isRightStar_swap.mpr
      (h.swap.isLeftStar_first_of_adj_ends hG.toOneBreakerFree hK'.toIsStaircase hb₀ ha₀)⟩
  · exact h.stars_of_adj_left_end hG.toOneBreakerFree hK ha₀ hb₀
  · exact (h.swap.stars_of_adj_left_end hG.toOneBreakerFree hK' hb₀ ha₀).symm.imp
      isLeftStar_swap.mpr isRightStar_swap.mpr
  · exact ⟨isLeftStar_swap.mpr (h.swap.isRightStar_last_of_nonadj_ends hG hK' hb₀ ha₀),
      h.isRightStar_last_of_nonadj_ends hG hK ha₀ hb₀⟩

end PaperLib.PerfectGraph
