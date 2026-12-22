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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.MissesFirstTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SwapFirstTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermCore
import Mathlib.Tactic.TypeStar

/-!
# The third term misses the first two

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices, such that `x₂`
is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior
vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. This file
shows that `x₂` is adjacent to neither `x₀` nor `x₁`.

## Main results

* `not_adj_third_term_first_two`: `x₂` misses `x₀` and `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Rules out an edge between `x 2` and `x 0` when `f ∉ P` is the unique neighbour of `x 2` in `A`.
-/
private theorem no_adj_zero [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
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
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f) :
    ¬ G.Adj (x 2) (x 0) := by
  classical
  intro hx20
  have h0f : G.Adj (x 0) f :=
    adj_first_term_of_reflection G hG z A₀ x hws Y y A hA
      P hP hPint hPlen f hfA hfadj hfuniq hx20
  have hx21 : ¬ G.Adj (x 2) (x 1) := by
    intro hx21
    have hnot := hws.not_vertexComplete 2 (by omega) (by omega)
    apply hnot
    rw [show 2 - 1 = 1 by omega, wheelSystemX_one]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hx20
    · exact hx21
  have h1f : ¬ G.Adj (x 1) f := by
    intro h1f
    refine wheelSystemA_no_complete (hA.1 hfA) ?_
    rw [wheelSystemX_one]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact h0f.symm
    · exact h1f.symm
  have h2y : G.Adj (x 2) y := by
    by_contra h2y
    have h8 := not_adj_first_two_of_not_adj_hub_vertex G hG z A₀ hframe x hws Y hHyp ih y hyY
        hyz hY0
      A hA hAmin hcex h2y
    exact h8.1 hx20
  have ⟨_, _, _, _, hYx2, _⟩ := hHyp
  have h2Y0 : ¬ VertexComplete G (x 2) (Y \ {y}) := by
    intro h2Y0
    refine hYx2 ?_
    intro w hwY
    by_cases hwy : w = y
    · subst w
      exact h2y
    · exact h2Y0 w ⟨hwY, hwy⟩
  exact false_of_third_term_adj_first_and_y G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
    hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
    hx21 h0f h2y h2Y0

/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Then
`x₂` is adjacent to neither `x₀` nor `x₁`. -/
theorem not_adj_third_term_first_two [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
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
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f) :
    ¬ G.Adj (x 2) (x 0) ∧ ¬ G.Adj (x 2) (x 1) := by
  classical
  have hzero := no_adj_zero G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
  refine ⟨hzero, ?_⟩
  let xs := swapFirstTwo x
  have hws' : IsWheelSystem G z A₀ xs 2 := isWheelSystem_swapFirstTwo hws
  have hHyp' : HeightTwoHypothesis G z A₀ xs Y := heightTwoHypothesis_swapFirstTwo hHyp
  have ih' : (∀ Y' : Set V, Y'.ncard < Y.ncard →
      HeightTwoHypothesis G z A₀ xs Y' → HeightTwoConclusion G z A₀ xs Y') ∧
      HeightTwoInduction G Y.ncard := heightTwoInduction_swapFirstTwo ih
  have hA' : IsGoodSet G z A₀ xs Y y A := isGoodSet_swapFirstTwo hA
  have hAmin' : ∀ B : Set V, IsGoodSet G z A₀ xs Y y B → A.ncard ≤ B.ncard :=
    isGoodSet_min_swapFirstTwo hAmin
  have hcex' : ¬ HeightTwoConclusion G z A₀ xs Y := by
    intro hc
    have hh := heightTwoConclusion_swapFirstTwo hc
    rw [swapFirstTwo_swapFirstTwo] at hh
    exact hcex hh
  have hP' : IsPathFrom G P.reverse (xs 0) (xs 1) := by
    simpa [xs, swapFirstTwo_zero, swapFirstTwo_one] using
      isPathFrom_reverse hP
  have hPint' : ∀ w ∈ interior P.reverse, w ∈ A := by
    intro w hw
    exact hPint w (mem_interior_reverse.mp hw)
  have hznotA : z ∉ A := by
    intro hzA
    refine wheelSystemA_no_complete (hA.1 hzA) ?_
    rw [wheelSystemX_one]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hws.adj 0 (by omega)
    · exact hws.adj 1 (by omega)
  have hznotP : z ∉ P := by
    intro hzP
    by_cases hz0 : z = x 0
    · exact (hws.notMem_and_ne 0 (by omega)).2 hz0.symm
    by_cases hz1 : z = x 1
    · exact (hws.notMem_and_ne 1 (by omega)).2 hz1.symm
    have hzI : z ∈ interior P :=
      (mem_interior_iff_of_pathFrom hP).mpr ⟨hzP, hz0, hz1⟩
    exact hznotA (hPint z hzI)
  have hzanti : ∀ w ∈ interior P.reverse, ¬ G.Adj z w := by
    intro w hw
    exact wheelSystemA_no_nbr (hA.1 (hPint' w hw))
  have hchoice' : VertexComplete G (xs 2) (Y \ {y}) ∨
      (IsWheel G (z :: P.reverse) (Y \ {y}) ∧
        ∃ c ∈ interior P.reverse, ∃ d ∈ interior P.reverse, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})) := by
    rcases hchoice with hleft | ⟨hwheel, c, hc, d, hd, hcd, hcY, hdY⟩
    · left
      simpa [xs, swapFirstTwo_two] using hleft
    · right
      have hrev := isPathFrom_reverse hP
      have hhole : IsHoleList G (z :: P.reverse) :=
        isHoleList_of_path_add_vertex hrev
          (by rw [pathLength, List.length_reverse]; omega)
          (hws.adj 1 (by omega)) (hws.adj 0 (by omega))
          (by simpa using hznotP) hzanti
      refine ⟨isWheel_congr hhole (by simp) (fun v => by simp) hwheel,
        c, ?_, d, ?_, hcd, hcY, hdY⟩
      · exact mem_interior_reverse.mpr hc
      · exact mem_interior_reverse.mpr hd
  have hfC' : f ∉ P.reverse := by simpa using hfC
  have hfadj' : G.Adj (xs 2) f := by simpa [xs, swapFirstTwo_two] using hfadj
  have hfuniq' : ∀ a ∈ A, G.Adj (xs 2) a → a = f := by
    intro a ha hadj
    apply hfuniq a ha
    simpa [xs, swapFirstTwo_two] using hadj
  have hone := no_adj_zero G hG z A₀ hframe xs hws' Y hHyp' ih' y hyY hyz hY0 A hA'
    hAmin' hcex' P.reverse hP' hPint' (by simpa using hPlen) hchoice' f hfA
    hfC' hfadj' hfuniq'
  simpa [xs, swapFirstTwo_zero, swapFirstTwo_two] using hone

end PaperLib.PerfectGraph
