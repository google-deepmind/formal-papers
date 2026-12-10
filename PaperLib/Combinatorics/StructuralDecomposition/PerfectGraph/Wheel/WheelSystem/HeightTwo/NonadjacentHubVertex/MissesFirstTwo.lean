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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.OneSide
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SwapFirstTwo
import Mathlib.Tactic.TypeStar

/-!
# When `x₂` misses `y`

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
This file shows that if `x₂` is not adjacent to `y`, then `x₂` is adjacent to neither `x₀` nor `x₁`.
By the symmetry between `x₀` and `x₁`, it is enough to rule out an edge `x₀x₂`.

## Main results

* `not_adj_first_two_of_not_adj_hub_vertex`: `x₂` misses `x₀` and `x₁`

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
fails for `Y`. If `x₂` is not adjacent to `y`, then `x₂` is adjacent to neither `x₀` nor `x₁`. -/
theorem not_adj_first_two_of_not_adj_hub_vertex [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z :
    V) (A₀ : Set V)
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
    (h2y : ¬ G.Adj (x 2) y) :
    ¬ G.Adj (x 2) (x 0) ∧ ¬ G.Adj (x 2) (x 1) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hx20
    exact false_of_adj_first_not_adj_hub_vertex G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A
        hA hAmin
      hcex h2y hx20
  · intro hx21
    refine false_of_adj_first_not_adj_hub_vertex G hG z A₀ hframe (swapFirstTwo x)
      (isWheelSystem_swapFirstTwo hws) Y (heightTwoHypothesis_swapFirstTwo hHyp)
          (heightTwoInduction_swapFirstTwo ih)
      y hyY hyz hY0 A (isGoodSet_swapFirstTwo hA) (isGoodSet_min_swapFirstTwo hAmin)
      (fun hc => hcex ?_) (by rw [swapFirstTwo_two]; exact h2y)
      (by rw [swapFirstTwo_two, swapFirstTwo_zero]; exact hx21)
    have h := heightTwoConclusion_swapFirstTwo hc
    rwa [swapFirstTwo_swapFirstTwo] at h

end PaperLib.PerfectGraph
