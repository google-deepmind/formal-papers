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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexCasesExclusive
import Mathlib.Tactic.TypeStar

/-!
# Vertices outside a maximal staircase

For a maximal staircase in a Berge graph with no appearance of `K₄`, no even prism and no 1-breaker,
a vertex outside the staircase falls in exactly one of three cases. It is minor, or it is major and
diagonal or central, or it is a star with a neighbour on the banister away from its own end.

## Main results

* `existsUnique_staircase_vertex_case`: exactly one case holds

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. For a maximal
staircase and a vertex `v` outside it, exactly one of the following holds: `v` is minor, and it is a
left star or not `A`-complete, and a right star or not `B`-complete; or `v` is major and
left-diagonal, right-diagonal or central; or `v` is a left star with a neighbour in `R₀ \ a₀` or a
right star with a neighbour in `R₀ \ b₀`. This is statement 12.1 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem existsUnique_staircase_vertex_case [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀) :
    ∃! i : Fin 3,
      ![
        MinorForStaircase G A C B a₀ R₀ b₀ v ∧
          (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
          (IsRightStar G A C B v ∨ ¬ VertexComplete G v B),
        MajorForStaircase G A C B R₀ v ∧
          (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
            CentralForStaircase G A C B a₀ R₀ b₀ v),
        (IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
          (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)] i := by
  classical
  have hone :=
    staircase_vertex_cases G hG hK4 hprism hbreaker A C B a₀ b₀
        R₀ hK v hv
  -- the three cases exclude each other by their definitions
  have hexcl :=
    staircase_vertex_cases_exclusive G A C B a₀ b₀ R₀ hK.1 v
  exact existsUnique_fin3 hone hexcl.1 hexcl.2.1
      hexcl.2.2

end PaperLib.PerfectGraph
