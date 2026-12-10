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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.AdjacentCase.OneSidedResult
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SwapFirstTwo
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The mirror of the one-sided case

The step on shared path neighbours applies the one-sided case at both ends of the path. This file
gives the second application, which reverses the path and swaps `x₀` and `x₁`.

## Main results

* `not_both_adj_path_interior_of_adj_second`: the case where `x₁x₂` is an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Wheel-system bookkeeping used when closing the path through `z`. -/
private theorem adj_z_x {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {j : ℕ} (hj : j ≤ t) : G.Adj z (x j) :=
  hws.adj j hj

omit [Fintype V] [DecidableEq V] in
private theorem x_ne_z {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {j : ℕ} (hj : j ≤ t) : x j ≠ z :=
  (hws.notMem_and_ne j hj).2

omit [DecidableEq V] [Fintype V] in
private theorem z_notMem_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hws : IsWheelSystem G z A₀ x t) : z ∉ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  intro hz
  refine not_vertexComplete_of_mem_wheelSystemA _ hz ?_
  rw [wheelSystemX_one_eq_pair]
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact adj_z_x hws (Nat.zero_le t)
  · exact adj_z_x hws hws.one_le

omit [DecidableEq V] [Fintype V] in
/-- The three wheel-system vertices and `z` lie outside `A₁`, so `z` does not occur on
an `x₀`–`x₁` path whose interior is in a subset of `A₁`. -/
private theorem z_notMem_path [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) : z ∉ P := by
  classical
  have := Fintype.ofFinite V
  intro hz
  by_cases h0 : z = x 0
  · exact x_ne_z hws (Nat.zero_le 2) h0.symm
  by_cases h1 : z = x 1
  · exact x_ne_z hws (by omega) h1.symm
  · exact z_notMem_A1 hws
      (hAsub (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hz, h0, h1⟩)))

omit [DecidableEq V] [Fintype V] in
/-- The hole obtained by closing such a path through `z`. -/
private theorem hole_zP [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length) :
    IsHoleList G (z :: P) := by
  classical
  have := Fintype.ofFinite V
  refine isHoleList_of_path_add_vertex hP ?_ (adj_z_x hws (Nat.zero_le 2))
    (adj_z_x hws (by omega)) (z_notMem_path hws hAsub hP hPint) ?_
  · have := pathLength.eq_1 P
    omega
  · intro w hw
    exact wheelSystemA_no_z _ (hAsub (hPint w hw))

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
Suppose `x₂` is `Y₀`-complete, or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. If `x₁` is adjacent to `x₂`, then `x₂` and `y` do not both have neighbours among
`p₁, …, pₙ`. -/
theorem not_both_adj_path_interior_of_adj_second [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z :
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
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (h12 : G.Adj (x 1) (x 2)) :
    ¬ ((∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) := by
  classical
  have := Fintype.ofFinite V
  have hwsS : IsWheelSystem G z A₀ (swapFirstTwo x) 2 := isWheelSystem_swapFirstTwo hws
  have hHypS : HeightTwoHypothesis G z A₀ (swapFirstTwo x) Y :=
      heightTwoHypothesis_swapFirstTwo hHyp
  have ihS : (∀ Y' : Set V, Y'.ncard < Y.ncard →
      HeightTwoHypothesis G z A₀ (swapFirstTwo x) Y' → HeightTwoConclusion G z A₀ (swapFirstTwo
          x) Y') ∧
      HeightTwoInduction G Y.ncard := heightTwoInduction_swapFirstTwo ih
  have hAS : IsGoodSet G z A₀ (swapFirstTwo x) Y y A := isGoodSet_swapFirstTwo hA
  have hAminS : ∀ B : Set V, IsGoodSet G z A₀ (swapFirstTwo x) Y y B → A.ncard ≤ B.ncard :=
    isGoodSet_min_swapFirstTwo hAmin
  have hcexS : ¬ HeightTwoConclusion G z A₀ (swapFirstTwo x) Y := by
    intro hcon
    have hh := heightTwoConclusion_swapFirstTwo hcon
    rw [swapFirstTwo_swapFirstTwo] at hh
    exact hcex hh
  have hPS : IsPathFrom G P.reverse (swapFirstTwo x 0) (swapFirstTwo x 1) := by
    rw [swapFirstTwo_zero, swapFirstTwo_one]
    exact isPathFrom_reverse hP
  have hPintS : ∀ w ∈ interior P.reverse, w ∈ A := fun w hw =>
    hPint w (mem_interior_reverse.mp hw)
  have hPlenS : 3 ≤ P.reverse.length := by simpa using hPlen
  have hchoiceS : VertexComplete G (swapFirstTwo x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P.reverse) (Y \ {y}) ∧
        ∃ c ∈ interior P.reverse, ∃ d ∈ interior P.reverse, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})) := by
    rcases hchoice with hc | ⟨hw, c, hcI, d, hdI, hcd, hcY, hdY⟩
    · exact Or.inl (by simpa only [swapFirstTwo_two] using hc)
    · refine Or.inr ⟨?_, c, mem_interior_reverse.mpr hcI,
        d, mem_interior_reverse.mpr hdI, hcd, hcY, hdY⟩
      exact isWheel_congr (hole_zP hwsS hAS.1 hPS hPintS hPlenS)
        (by simp) (fun v => by simp) hw
  have h12S : G.Adj (swapFirstTwo x 0) (swapFirstTwo x 2) := by
    rw [swapFirstTwo_zero, swapFirstTwo_two]
    exact h12
  have h6 := not_both_adj_path_interior_of_adj_first G hG z A₀ hframe (swapFirstTwo x) hwsS Y hHypS
      ihS y hyY hyz
    hY0 A hAS hAminS hcexS P.reverse hPS hPintS hPlenS hchoiceS h12S
  intro hboth
  apply h6
  constructor
  · obtain ⟨w, hw, hadj⟩ := hboth.1
    refine ⟨w, mem_interior_reverse.mpr hw, ?_⟩
    rwa [swapFirstTwo_two]
  · obtain ⟨w, hw, hadj⟩ := hboth.2
    exact ⟨w, mem_interior_reverse.mpr hw, hadj⟩

end PaperLib.PerfectGraph
