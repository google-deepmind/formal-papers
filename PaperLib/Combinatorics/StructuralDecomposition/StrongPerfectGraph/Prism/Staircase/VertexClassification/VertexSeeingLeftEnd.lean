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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.DiagonalVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.LeftEndInteriorLink
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.LeftEndRightDiagonal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.MinorVertex
import Mathlib.Tactic.TypeStar

/-!
# Vertices seeing only the left banister end

A vertex outside the staircase adjacent to `a₀` and not to `b₀` satisfies the theorem on vertices
outside a staircase. If it sees the interior of the banister, it is `B`-complete or a left star.
Otherwise it is minor or right-diagonal.

## Main results

* `staircase_vertex_cases_of_adj_left_end_only`: the outcome for such a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- For a maximal staircase, a vertex outside it adjacent to `a₀` and not to `b₀` is minor, or major
and diagonal or central, or a star with a neighbour on the banister. -/
theorem staircase_vertex_cases_of_adj_left_end_only {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  have hS : StepConnected G A C B := hK.1.stepConnected
  have hban : IsBanister G A C B a₀ R₀ b₀ := hK.1.isBanister
  have hlen : 3 ≤ pathLength R₀ := hK.1.three_le_length
  by_cases hVS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x
  · by_cases hR0 : ∃ x ∈ interior R₀, G.Adj v x
    · -- `v` is `B`-complete or a left star
      rcases vertexComplete_B_or_leftStar_of_adj_interior G hG hK4 A C B a₀ b₀
          R₀ hS hban hlen v hv hVS ha hb hR0 with hBc | hls
      · -- `B`-complete: `v` is right-diagonal
        refine staircase_vertex_cases_of_diagonal G hG A C B a₀ b₀ R₀ hK v hv (Or.inr ⟨hv, ?_⟩)
        rintro x (hx | hx)
        · exact hBc x hx
        · have hx' : x = a₀ := hx
          rw [hx']; exact ha
      · -- a left star: the star outcome holds
        obtain ⟨x, hxint, hvx⟩ := hR0
        exact Or.inr (Or.inr (Or.inl ⟨hls, x,
          interior_subset hxint,
          ((mem_interior_iff_of_pathFrom hban.isPathFrom).mp
              hxint).2.1,
          hvx⟩))
    · by_cases hBC : ∃ x ∈ B ∪ C, G.Adj v x
      · -- `v` is right-diagonal
        exact staircase_vertex_cases_of_diagonal G hG A C B a₀ b₀ R₀ hK v hv
          (Or.inr (rightDiagonal_of_adj_left_end_off_banister G hG hK4 hprism
            A C B a₀ b₀ R₀ hK v hv ha hb (by push Not at hR0; exact hR0) hBC))
      · -- `v` is minor
        exact Or.inl (minor_case_of_no_far_neighbour G A C B a₀ b₀ R₀ hS hban
          v hv (by push Not at hBC; exact hBC) (by push Not at hR0; exact hR0) hb)
  · exact Or.inl (minor_case_of_no_strip_neighbour G A C B a₀ b₀ R₀ hS v hv
      (by push Not at hVS; exact hVS))

end PaperLib.PerfectGraph
