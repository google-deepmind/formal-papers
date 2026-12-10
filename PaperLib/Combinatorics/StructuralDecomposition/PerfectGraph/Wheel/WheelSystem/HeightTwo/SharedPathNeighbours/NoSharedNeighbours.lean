/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.AdjacentCase.OneSidedResult
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.TwoCases
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Shared path neighbours

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices. Suppose `x₂` is
`Y₀`-complete, or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior
vertices. This file shows that `x₂` and `y` do not both have neighbours among `p₁, …, pₙ`. The case
where `x₂` is adjacent to `x₀` or `x₁` was done before. The rest splits by whether `x₂` is
`Y₀`-complete.

## Main results

* `not_both_adj_path_interior`: `x₂` and `y` do not share the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
Suppose `x₂` is `Y₀`-complete, or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Then `x₂` and `y` do not both have neighbours among `p₁, …, pₙ`. -/
theorem not_both_adj_path_interior [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y}))) :
    ¬ ((∃ w ∈ interior P, G.Adj (x 2) w) ∧ (∃ w ∈ interior P, G.Adj y w)) := by
  classical
  have := Fintype.ofFinite V
  intro hboth
  by_cases h02 : G.Adj (x 0) (x 2)
  · exact not_both_adj_path_interior_of_adj_first G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
      hY0 A hA
      hAmin hcex P hP hPint hPlen hchoice h02 hboth
  by_cases h12 : G.Adj (x 1) (x 2)
  · exact not_both_adj_path_interior_of_adj_second G hG z A₀ hframe x hws Y hHyp ih y hyY
      hyz hY0 A hA hAmin hcex P hP hPint hPlen hchoice h12 hboth
  have hx20 : ¬ G.Adj (x 2) (x 0) := fun h => h02 h.symm
  have hx21 : ¬ G.Adj (x 2) (x 1) := fun h => h12 h.symm
  have ⟨_, _, _, _, hYx2, _⟩ := hHyp
  by_cases hx2c : VertexComplete G (x 2) (Y \ {y})
  · have hx2y : ¬ G.Adj (x 2) y := by
      intro hadj
      apply hYx2
      intro w hwY
      by_cases hwy : w = y
      · rwa [hwy]
      · exact hx2c w ⟨hwY, hwy⟩
    exact false_of_complete_case_nonadjacent_ends G hG z A₀ x hws Y
      hHyp ih y hyY hyz hY0 A hA hcex P hP hPint hPlen hx2c hx2y hx20 hx21 hboth
  · rcases hchoice with hc | ⟨hwheel, htwo⟩
    · exact (hx2c hc).elim
    · exact false_of_wheel_case_nonadjacent_ends G hG z A₀ x
        hws Y hHyp ih y hyY hyz hY0 A hA hcex P hP hPint hPlen hwheel hx2c
        hx20 hx21 hboth

end PaperLib.PerfectGraph
