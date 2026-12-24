/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.AdjacentCase.OtherHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.FirstHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.LastContradiction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermNonadjacent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.BothCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.UniformInduction
import Mathlib.Tactic.TypeStar

/-!
# Wheel systems of height two

This file proves the height-two theorem. For a wheel system `x₀, x₁, x₂` in a graph of the class
`F₇`, a hub `Y` complete from `x₀` and `x₁` whose members missing `x₂` reach `A₁` and `z` gives a
wheel with hub `Y` through `x₀`, `x₁` and `z`. The proof takes a counterexample with `|Y|` minimum
and a good set of minimum size, and runs through the steps in the files of this directory.

## Main results

* `exists_wheel_of_heightTwo`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 19.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Main induction step -/

private theorem core [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard) :
    HeightTwoConclusion G z A₀ x Y := by
  classical
  -- Assume `Y` is a counterexample of minimum size.
  by_contra hcex
  -- Find `y ∈ Y` adjacent to `z` with a neighbour in `A₁` such that `Y \ {y}` is empty or
  -- anticonnected.
  obtain ⟨y, hyY, hyz, hyA1, hY0⟩ := exists_hub_vertex_adj_z G z A₀ x Y hHyp ih
  -- Choose a minimal good subset `A ⊆ A₁`.
  obtain ⟨A, hA, hAmin⟩ := exists_minimal_isGoodSet hframe hws hHyp hyA1
  -- After exchanging `x 0` and `x 1` if needed, `x 2` and `x 1` have only one neighbour in `A`.
  obtain ⟨x', P, f, f₁, -, hws', hHyp', ih', hA', hAmin', hcex', hP, hPint, hPlen, hchoice, hfA,
      hfP, hfadj, hfuniq, hf₁A, hf₁adj, hf₁uniq⟩ :=
    exists_unique_neighbours_of_minimal_isGoodSet hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex
      (eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0
        A hA hAmin hcex)
  -- This gives a hole through `z`, `x 2` and `x 1`, which is impossible.
  obtain ⟨hff₁, Q, hQ, hQA, hC₁⟩ :=
    exists_hole_through_third_term hws' hA' hP hPint hPlen hfA hfP hfadj hfuniq hf₁A hf₁adj hf₁uniq
      (not_adj_third_term_first_two G hG z A₀ hframe x' hws' Y hHyp' ih' y hyY hyz hY0 A hA' hAmin'
        hcex' P hP hPint hPlen hchoice f hfA hfP hfadj hfuniq).2
  exact false_of_hole_through_third_term G hG z A₀ hframe x' hws' Y hHyp' ih' y hyY hyz hY0 A hA'
    hAmin' hcex' P hP hPint hPlen hchoice f hfA hfP hfadj hfuniq f₁ hf₁A hf₁adj hf₁uniq hff₁ Q
    hQ hQA hC₁

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, x₁, x₂` be a wheel system. Let `Y` be
an anticonnected set avoiding `z, x₀, x₁, x₂` such that `x₀` and `x₁` are `Y`-complete, `x₂` is not,
and every member of `Y` nonadjacent to `x₂` has a neighbour in `A₁` and is adjacent to `z`. Then `z`
is `Y`-complete, and there is a wheel with hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in
`{x₀, x₁, z} ∪ A₁`. This is statement 19.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_heightTwo [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V)
    (hYsub : ∀ y ∈ Y, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2)
    (hYanti : AnticonnectedSet G Y)
    (hx0 : VertexComplete G (x 0) Y) (hx1 : VertexComplete G (x 1) Y)
    (hx2 : ¬ VertexComplete G (x 2) Y)
    (hnb : ∀ y ∈ Y, ¬ G.Adj y (x 2) →
      (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z) :
    VertexComplete G z Y ∧
      ∃ C : List V, IsWheel G C Y ∧
        x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
        {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  refine heightTwoConclusion_of_induction_step
    (fun W _ _ G' z' A₀' x' Y' hG' hframe' hws' hHyp' ih' =>
      @core W inferInstance G' hG' z' A₀' hframe' x' hws' Y' hHyp' ih')
    Y.ncard V inferInstance inferInstance G z A₀ x Y hG hframe hws le_rfl
    ⟨hYsub, hYanti, hx0, hx1, hx2, hnb⟩

end PaperLib.PerfectGraph
