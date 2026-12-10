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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.FinalContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.GoodSetPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.HubComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.UniqueNeighbours
import Mathlib.Tactic.TypeStar

/-!
# The one-sided statement

This file chains the parts of the case where `x₂` misses `y` but sees `x₀`. First `A` is a path,
then its ends are unique neighbours, then `z` is `Y`-complete, and then the final contradiction
applies.

## Main results

* `false_of_adj_first_not_adj_hub_vertex`: the one-sided statement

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
fails for `Y`. Then `x₂` cannot be nonadjacent to `y` and adjacent to `x₀`. -/
theorem false_of_adj_first_not_adj_hub_vertex [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (A₀ : Set V)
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
    (h2y : ¬ G.Adj (x 2) y) (hx20 : G.Adj (x 2) (x 0)) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨R, f₁, fk, hR, hRA, h0f₁, h2f₁, h1fk, hyfk, hfne⟩ :=
    exists_path_eq_goodSet G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      hAmin hx20 h2y
  obtain ⟨hu2, hu1, hnuy⟩ :=
    unique_neighbours_of_goodSet_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA hAmin
      hcex hx20 h2y R f₁ fk hR hRA h0f₁ h2f₁ h1fk hyfk hfne
  have hzY : VertexComplete G z Y :=
    vertexComplete_z_of_goodSet_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      hx20 h2y R f₁ fk hR hRA h0f₁ h2f₁ h1fk hfne hu2 hu1 hnuy
  exact false_of_goodSet_path G hG z A₀ x hws Y hHyp ih y hyY hyz hY0 A hA
    hcex hx20 R f₁ fk hR hRA h0f₁ h2f₁ h1fk hfne hu2 hu1 hzY

end PaperLib.PerfectGraph
