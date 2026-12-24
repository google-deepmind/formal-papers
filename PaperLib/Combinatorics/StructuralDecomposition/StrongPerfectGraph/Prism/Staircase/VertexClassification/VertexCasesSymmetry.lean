/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Exchanging the two ends of a staircase

Exchanging `A` with `B` and reversing the banister maps the three cases for a vertex outside the
staircase to themselves. The basic facts about this exchange are in `Prism.Staircase.Symmetry`.

## Main results

* `staircase_vertex_cases_of_swap`: the cases are kept

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

section Helpers

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}

private theorem minor_swap {a₀ b₀ v : V} {R₀ : List V}
    (h : MinorForStaircase G B C A b₀ R₀.reverse a₀ v) :
    MinorForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨h1, h2⟩ := h
  rw [staircaseVertices_swap_ends A C B R₀] at h1 h2
  simp only [LocalForStaircase] at h2 ⊢
  refine ⟨h1, ?_⟩
  rcases h2 with hh | hh | hh | hh
  · exact Or.inl (by rwa [union3_comm B A C] at hh)
  · refine Or.inr (Or.inl ?_)
    intro x hx
    simpa using hh hx
  · exact Or.inr (Or.inr (Or.inr hh))
  · exact Or.inr (Or.inr (Or.inl hh))

private theorem leftDiag_swap {a₀ v : V} {R₀ : List V}
    (h : LeftDiagonal G B C A R₀.reverse a₀ v) :
    RightDiagonal G A C B a₀ R₀ v := by
  obtain ⟨h1, h2⟩ := h
  rw [staircaseVertices_swap_ends A C B R₀] at h1
  exact ⟨h1, h2⟩

private theorem rightDiag_swap {b₀ v : V} {R₀ : List V}
    (h : RightDiagonal G B C A b₀ R₀.reverse v) :
    LeftDiagonal G A C B R₀ b₀ v := by
  obtain ⟨h1, h2⟩ := h
  rw [staircaseVertices_swap_ends A C B R₀] at h1
  exact ⟨h1, h2⟩

private theorem central_swap {a₀ b₀ v : V} {R₀ : List V}
    (h : CentralForStaircase G B C A b₀ R₀.reverse a₀ v) :
    CentralForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [staircaseVertices_swap_ends A C B R₀] at h1
  refine ⟨h1, ?_, h4, h3⟩
  rw [Set.union_comm A B]
  exact h2

end Helpers

/-- If one of the three cases holds for `v` in the staircase with the two ends exchanged, then one
of the three cases holds for `v` in the original staircase. The exchange fixes the first two cases
and swaps the two parts of the third. -/
theorem staircase_vertex_cases_of_swap {V : Type*} (G : SimpleGraph V)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V) (v : V)
    (h :
      (MinorForStaircase G B C A b₀ R₀.reverse a₀ v ∧
          (IsLeftStar G B C A v ∨ ¬ VertexComplete G v B) ∧
          (IsRightStar G B C A v ∨ ¬ VertexComplete G v A)) ∨
        (MajorForStaircase G B C A R₀.reverse v ∧
          (LeftDiagonal G B C A R₀.reverse a₀ v ∨
            RightDiagonal G B C A b₀ R₀.reverse v ∨
            CentralForStaircase G B C A b₀ R₀.reverse a₀ v)) ∨
        ((IsLeftStar G B C A v ∧ ∃ x ∈ R₀.reverse, x ≠ b₀ ∧ G.Adj v x) ∨
          (IsRightStar G B C A v ∧ ∃ x ∈ R₀.reverse, x ≠ a₀ ∧ G.Adj v x))) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  rcases h with ⟨hmin, h2, h3⟩ | ⟨hmaj, hd⟩ | (⟨hls, hx⟩ | ⟨hrs, hx⟩)
  · exact Or.inl ⟨minor_swap hmin, h3.imp isRightStar_swap.mp id, h2.imp isLeftStar_swap.mp id⟩
  · refine Or.inr (Or.inl ⟨majorForStaircase_swap.mpr hmaj, ?_⟩)
    rcases hd with hd | hd | hd
    · exact Or.inr (Or.inl (leftDiag_swap hd))
    · exact Or.inl (rightDiag_swap hd)
    · exact Or.inr (Or.inr (central_swap hd))
  · refine Or.inr (Or.inr (Or.inr ⟨isLeftStar_swap.mp hls, ?_⟩))
    obtain ⟨x, hx1, hx2, hx3⟩ := hx
    exact ⟨x, List.mem_reverse.mp hx1, hx2, hx3⟩
  · refine Or.inr (Or.inr (Or.inl ⟨isRightStar_swap.mp hrs, ?_⟩))
    obtain ⟨x, hx1, hx2, hx3⟩ := hx
    exact ⟨x, List.mem_reverse.mp hx1, hx2, hx3⟩

end PaperLib.PerfectGraph
