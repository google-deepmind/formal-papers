/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.FourNeighbourSubset
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.CaughtTriangles
import Mathlib.Tactic.TypeStar

/-!
# The good set is a path

Two uses of the result on catching a triangle give a vertex of `A` adjacent to `x₀` and `x₂`, and
one adjacent to `x₁` and `y`. A path in `A` between them is connected and meets `x₀`, `x₁`, `x₂` and
`y`. So it is all of `A`, by minimality.

## Main results

* `exists_path_eq_goodSet`: `A` is a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose `x₂` is adjacent to `x₀` but
not to `y`. Then `A` is the vertex set of a path `f₁-⋯-f_k` with `f₁ ≠ f_k`, where `f₁` is adjacent
to `x₀` and `x₂`, and `f_k` is adjacent to `x₁` and `y`. -/
theorem exists_path_eq_goodSet [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y) :
    ∃ R : List V, ∃ f₁ fk : V, IsPathFrom G R f₁ fk ∧ {w : V | w ∈ R} = A ∧
      G.Adj (x 0) f₁ ∧ G.Adj (x 2) f₁ ∧ G.Adj (x 1) fk ∧ G.Adj y fk ∧ f₁ ≠ fk := by
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hAsub, hAconn, hAx0, hAx1, hAx2, _, hAy⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := fun j hj => hws.adj j hj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_nbr (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hyA : y ∉ A := fun hm => hzA _ hm hyz.symm
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := by
    intro g hg hc
    exact not_adj_both_of_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := by
    intro hadj
    refine hws.not_vertexComplete 2 (by omega) (by omega) ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hx20
    · exact hadj
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  have hy0 : G.Adj y (x 0) := (hYx0 y hyY).symm
  have hy1 : G.Adj y (x 1) := (hYx1 y hyY).symm
  have hne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := by
    intro i j hi hj hij he
    exact hij (hws.inj i hi j hj he)
  obtain ⟨_, _, _, hyx2⟩ := hYsub y hyY
  have hx2y : x 2 ≠ y := hyx2.symm
  obtain ⟨g₁, hg₁A, h0g₁, h2g₁⟩ :=
    exists_common_neighbour_first_third G hG z (x 0) (x 1) (x 2) A (hzx 0 (by omega))
      (hzx 1 (by omega)) (hzx 2 (by omega)) hx20 hx21 hx01 (hne 0 1 (by omega) (by omega)
      (by omega)) (hne 1 2 (by omega) (by omega) (by omega)) hAconn hzA hzAmem
      (hxA 0 (by omega)) (hxA 2 (by omega)) hnoc hAx0 hAx1 hAx2
  obtain ⟨g₂, hg₂A, h1g₂, hyg₂⟩ :=
    exists_common_neighbour_second_hub_vertex G hG z (x 0) (x 1) (x 2) y A
      (hzx 1 (by omega)) (hzx 2 (by omega)) hyz.symm hy0 hy1 hx20 hx21 hx01 h2y hx2y
      (hne 1 2 (by omega) (by omega) (by omega)) (hne 0 1 (by omega) (by omega) (by omega))
      hAconn hzA hzAmem (hxA 0 (by omega)) (hxA 1 (by omega)) (hxA 2 (by omega)) hyA hnoc
      hAx1 hAy hAx2
  have hg₁g₂ : g₁ ≠ g₂ := by
    rintro rfl
    exact hnoc g₁ hg₁A ⟨h0g₁, h1g₂⟩
  obtain ⟨R, hR, hRA⟩ :=
    exists_isPathFrom_of_connected hAconn hg₁A hg₂A
  have hg₁R : g₁ ∈ R := List.mem_of_mem_head? hR.2.1
  have hg₂R : g₂ ∈ R := List.mem_of_mem_getLast? hR.2.2
  have hFA : {w : V | w ∈ R} = A := by
    refine eq_of_connected_subset_with_four_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
        hY0 A hA hAmin
      _ (fun w hw => hRA w hw)
      (connectedSet_setOf_mem_of_isPathList hR.1)
      ⟨g₁, hg₁R, h0g₁⟩ ⟨g₂, hg₂R, h1g₂⟩ ⟨g₁, hg₁R, h2g₁⟩ ⟨g₂, hg₂R, hyg₂⟩
  exact ⟨R, g₁, g₂, hR, hFA, h0g₁, h2g₁, h1g₂, hyg₂, hg₁g₂⟩

end PaperLib.PerfectGraph
