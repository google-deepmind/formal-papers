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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.FinalContradictions
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.LastPathVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SwapFirstTwo
import Mathlib.Tactic.TypeStar

/-!
# Shared path neighbours with nonadjacent ends

By the one-sided case and the symmetry between `x₀` and `x₁`, the step on shared path neighbours
reduces to the case where `x₂` is adjacent to neither `x₀` nor `x₁`. This file proves that case.
There are two parts, by whether `x₂` is `Y₀`-complete.

## Main results

* `false_of_wheel_case_nonadjacent_ends`: `x₂` is not `Y₀`-complete
* `false_of_complete_case_nonadjacent_ends`: `x₂` is `Y₀`-complete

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
Suppose `z-P` is the rim of a wheel with hub `Y₀`, `x₂` is not `Y₀`-complete, and `x₂` is adjacent
to neither `x₀` nor `x₁`. Then `x₂` and `y` do not both have neighbours in the interior of `P`. The
proof ends with three antipaths that form a long prism in the complement. -/
theorem false_of_wheel_case_nonadjacent_ends [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (x : ℕ → V)
    (hws : IsWheelSystem G z A₀ x 2) (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hwheel : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hboth : (∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) : False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨_, hnoEdge, _, _⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y hyY
    hyz hY0 A hA hcex P hP hPint hPlen
  obtain ⟨_, _, _, hP5⟩ := rim_path_facts hBerge hws hA.1 hP hPint hPlen
  have hPI := fun w hw => hA.1 (hPint w hw)
  have hzY := vertexComplete_z_of_not_complete hHyp ih hyY hyz hY0 hx2nc
  obtain ⟨hq2, hqc, hqny, hy2⟩ := penultimate_facts_of_wheel_case
    hG hws hHyp hyY hyz hP hPI hP5 hwheel hx2nc hx20 hx21 hzY (hnoEdge hzY) hboth
  -- Apply the same local argument after swapping `x₀,x₁` and reversing `P`.
  have hwsS := isWheelSystem_swapFirstTwo hws
  have hHypS := heightTwoHypothesis_swapFirstTwo hHyp
  have hPS : IsPathFrom G P.reverse (swapFirstTwo x 0) (swapFirstTwo x 1) := by
    simpa only [swapFirstTwo_zero, swapFirstTwo_one] using isPathFrom_reverse
        hP
  have hPIS : ∀ w ∈ interior P.reverse, w ∈ wheelSystemA G z A₀ (swapFirstTwo x) 1 := by
    intro w hw
    rw [wheelSystemA_one_swapFirstTwo]
    exact hPI w (mem_interior_reverse.mp hw)
  have hP5S : 5 ≤ P.reverse.length := by simpa using hP5
  obtain ⟨_, _, hCS, _⟩ := rim_path_facts hBerge hwsS Set.Subset.rfl hPS hPIS (by omega)
  have hWS : IsWheel G (z :: P.reverse) (Y \ {y}) :=
    isWheel_congr hCS (by simp) (fun v => by simp) hwheel
  have hbothS : (∃ w ∈ interior P.reverse, G.Adj (swapFirstTwo x 2) w) ∧
      (∃ w ∈ interior P.reverse, G.Adj y w) := by
    simpa only [swapFirstTwo_two, mem_interior_reverse] using hboth
  have hleft := penultimate_facts_of_wheel_case hG hwsS hHypS hyY hyz
    hPS hPIS hP5S hWS (by simpa only [swapFirstTwo_two] using hx2nc)
    (by simpa only [swapFirstTwo_two, swapFirstTwo_zero] using hx21)
    (by simpa only [swapFirstTwo_two, swapFirstTwo_one] using hx20)
    hzY (no_edge_reverse hP.1 (hnoEdge hzY)) hbothS
  simp only [penultimate_reverse P hPlen, swapFirstTwo_two] at hleft
  obtain ⟨hp2, hpc, hpny, _⟩ := hleft
  exact false_of_wheel_case_ends hG hws hHyp hyY hP hP5 hx2nc
    hx20 hx21 hp2 hq2 hpny hqny hpc hqc hy2

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
Suppose `x₂` is `Y₀`-complete, not adjacent to `y`, and adjacent to neither `x₀` nor `x₁`. Then `x₂`
and `y` do not both have neighbours in the interior of `P`. The proof ends with the result on
catching a triangle in the complement. -/
theorem false_of_complete_case_nonadjacent_ends [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (x : ℕ → V)
    (hws : IsWheelSystem G z A₀ x 2) (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx2y : ¬ G.Adj (x 2) y)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hboth : (∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) : False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨hfirst, hnoEdge, hp1nc, hpnnc⟩ := rim_path_complete_vertices G hG z A₀ x hws Y
    hHyp ih y hyY hyz hY0 A hA hcex P hP hPint hPlen
  obtain ⟨_, _, _, hP5⟩ := rim_path_facts hBerge hws hA.1 hP hPint hPlen
  have hPI := fun w hw => hA.1 (hPint w hw)
  obtain ⟨hq2, hqy⟩ := penultimate_adj_of_complete_case hG hws hHyp hyY hyz
    hY0 hP hPI hP5 hx2c hx2y hx20 hx21 hfirst hnoEdge hboth
  have hwsS := isWheelSystem_swapFirstTwo hws
  have hHypS := heightTwoHypothesis_swapFirstTwo hHyp
  have hPS : IsPathFrom G P.reverse (swapFirstTwo x 0) (swapFirstTwo x 1) := by
    simpa only [swapFirstTwo_zero, swapFirstTwo_one] using isPathFrom_reverse
        hP
  have hPIS : ∀ w ∈ interior P.reverse, w ∈ wheelSystemA G z A₀ (swapFirstTwo x) 1 := by
    intro w hw
    rw [wheelSystemA_one_swapFirstTwo]
    exact hPI w (mem_interior_reverse.mp hw)
  have hP5S : 5 ≤ P.reverse.length := by simpa using hP5
  have hbothS : (∃ w ∈ interior P.reverse, G.Adj (swapFirstTwo x 2) w) ∧
      (∃ w ∈ interior P.reverse, G.Adj y w) := by
    simpa only [swapFirstTwo_two, mem_interior_reverse] using hboth
  have hfirstS : (∃ w ∈ interior P.reverse,
      VertexComplete G w (Y ∪ {swapFirstTwo x 2})) → VertexComplete G z Y := by
    rintro ⟨w, hw, hwc⟩
    exact hfirst ⟨w, mem_interior_reverse.mp hw,
      by simpa only [swapFirstTwo_two] using hwc⟩
  have hendS : ¬ VertexComplete G (P.reverse[P.reverse.length - 2]'(by omega))
      (Y ∪ {swapFirstTwo x 2}) := by
    simpa only [penultimate_reverse P hPlen, swapFirstTwo_two]
      using hp1nc
  have hleft := penultimate_adj_of_complete_case hG hwsS hHypS hyY hyz hY0
    hPS hPIS hP5S (by simpa only [swapFirstTwo_two] using hx2c)
    (by simpa only [swapFirstTwo_two] using hx2y)
    (by simpa only [swapFirstTwo_two, swapFirstTwo_zero] using hx21)
    (by simpa only [swapFirstTwo_two, swapFirstTwo_one] using hx20)
    hfirstS (fun hzY => no_edge_reverse hP.1 (hnoEdge hzY)) hbothS
  simp only [penultimate_reverse P hPlen, swapFirstTwo_two] at hleft
  have hpnc : ¬ VertexComplete G (P[1]'(by omega)) Y := by
    intro hc
    apply hp1nc
    intro w hw
    rcases hw with hw | rfl
    · exact hc w hw
    · exact hleft.1
  have hqnc : ¬ VertexComplete G (P[P.length - 2]'(by omega)) Y := by
    intro hc
    apply hpnnc
    intro w hw
    rcases hw with hw | rfl
    · exact hc w hw
    · exact hq2
  exact false_of_complete_case_ends hG hws hHyp hA.1 hyY hP hPint hP5
    hx2c hx2y hx20 hx21 hleft.1 hq2 hqy hpnc hqnc

end PaperLib.PerfectGraph
