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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Two easy cases of minor vertices

If a vertex outside the staircase has no neighbour in the strip, or has no neighbour in `B ∪ C`, in
the interior of the banister or at `b₀`, then its neighbours in the staircase lie in one local set.
So it is minor and satisfies the first case.

## Main results

* `minor_case_of_no_strip_neighbour`: no neighbour in the strip
* `minor_case_of_no_far_neighbour`: no neighbour in `B ∪ C`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- If `v` is outside the staircase and has no neighbour in `A ∪ B ∪ C`, then `v` is minor, and it
is neither `A`-complete nor `B`-complete. All its neighbours in the staircase lie on the banister.
-/
theorem minor_case_of_no_strip_neighbour (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V)
    (R₀ : List V) (hS : StepConnected G A C B) (v : V)
    (hv : v ∉ staircaseVertices A C B R₀)
    (hno : ∀ x ∈ A ∪ B ∪ C, ¬ G.Adj v x) :
    MinorForStaircase G A C B a₀ R₀ b₀ v ∧
      (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
      (IsRightStar G A C B v ∨ ¬ VertexComplete G v B) := by
  obtain ⟨a, haA⟩ := hS.nonempty.1
  obtain ⟨b, hbB⟩ := hS.nonempty.2
  refine ⟨⟨hv, Or.inr (Or.inl ?_)⟩, Or.inr ?_, Or.inr ?_⟩
  · rintro y ⟨hadj, hy | hy⟩
    · exact hy
    · exact absurd hadj (hno y hy)
  · exact fun hc => hno a (Or.inl (Or.inl haA)) (hc a haA)
  · exact fun hc => hno b (Or.inl (Or.inr hbB)) (hc b hbB)

/-- If `v` is outside the staircase, has no neighbour in `B ∪ C`, no neighbour in the interior of
the banister, and is not adjacent to `b₀`, then `v` is minor, and it is a left star or not
`A`-complete, and it is not `B`-complete. All its neighbours in the staircase lie in `A ∪ {a₀}`. -/
theorem minor_case_of_no_far_neighbour (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V)
    (R₀ : List V) (hS : StepConnected G A C B)
    (hban : IsBanister G A C B a₀ R₀ b₀) (v : V)
    (hv : v ∉ staircaseVertices A C B R₀)
    (hBC : ∀ x ∈ B ∪ C, ¬ G.Adj v x)
    (hint : ∀ x ∈ interior R₀, ¬ G.Adj v x)
    (hb : ¬ G.Adj v b₀) :
    MinorForStaircase G A C B a₀ R₀ b₀ v ∧
      (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
      (IsRightStar G A C B v ∨ ¬ VertexComplete G v B) := by
  classical
  obtain ⟨b, hbB⟩ := hS.nonempty.2
  have hvS : v ∉ A ∪ B ∪ C := fun h => hv (Or.inr h)
  have hanti : VertexAnticomplete G v (B ∪ C) := hBC
  refine ⟨⟨hv, Or.inr (Or.inr (Or.inl ?_))⟩, ?_, Or.inr ?_⟩
  · rintro y ⟨hadj, hy | hy⟩
    · -- a neighbour of `v` on `R₀` is neither in `R₀*` nor `b₀`, hence is `a₀`
      by_cases hya : y = a₀
      · exact Or.inr hya
      · have hyb : y ≠ b₀ := fun h => hb (h ▸ hadj)
        exact absurd hadj
          (hint y
            ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr
              ⟨hy, hya, hyb⟩))
    · rcases hy with hy | hy
      · rcases hy with hy | hy
        · exact Or.inl hy
        · exact absurd hadj (hBC y (Or.inl hy))
      · exact absurd hadj (hBC y (Or.inr hy))
  · by_cases hAc : VertexComplete G v A
    · exact Or.inl ⟨hvS, hAc, hanti⟩
    · exact Or.inr hAc
  · exact fun hc => hBC b (Or.inl hbB) (hc b hbB)

end PaperLib.PerfectGraph
