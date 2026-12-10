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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.AdjacentCase.SubsetIsAll
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.NonadjacentCase
import Mathlib.Tactic.TypeStar

/-!
# No smaller set meets the three terms

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
This file shows that the only connected subset of `A` that contains neighbours of `x₀`, `x₁` and
`x₂` is `A` itself. It combines the cases where `x₂` is adjacent to `y` or not.

## Main results

* `eq_of_connected_subset_with_three_neighbours`: the subset is `A`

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
fails for `Y`. If `F ⊆ A` is connected and contains neighbours of `x₀`, `x₁` and `x₂`, then `F = A`.
-/
theorem eq_of_connected_subset_with_three_neighbours [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y) :
    ∀ F : Set V, F ⊆ A → ConnectedSet G F →
      (∃ a ∈ F, G.Adj (x 0) a) → (∃ a ∈ F, G.Adj (x 1) a) → (∃ a ∈ F, G.Adj (x 2) a) →
      F = A := by
  have := Fintype.ofFinite V
  classical
  by_cases h2y : G.Adj (x 2) y
  · exact eq_of_connected_subset_of_adj_third_term G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
      hY0 A hA hAmin hcex h2y
  · exact eq_of_connected_subset_of_not_adj_third_term G hG z A₀ hframe x hws Y hHyp ih
      y hyY hyz hY0 A hA hAmin hcex h2y

end PaperLib.PerfectGraph
