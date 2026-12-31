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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.DisjointCompleteEdges
import Mathlib.Tactic.TypeStar

/-!
# The hole through the center

Assume the hypotheses of the height-two theorem. There is a path `P` from `x₀` to `x₁` with interior
in `A`, since `A` is connected and contains neighbours of `x₀` and `x₁`. This file shows that `z-P`
is a hole with at least six vertices. If `z` is `Y`-complete and `P` has a `Y`-complete edge, then
`z-P` is the rim of a wheel with hub `Y`, and the conclusion of the theorem holds.

In a counterexample, suppose `z` is `Y`-complete and `x₁` has only one neighbour in `A`. Then this
neighbour is not `Y`-complete.

## Main results

* `HeightTwoHypothesis.exists_path`: the path `P`
* `HeightTwoHypothesis.isHoleList_cons`: the hole `z-P`
* `HeightTwoHypothesis.isWheel_cons`: the wheel with rim `z-P`
* `HeightTwoCounterexample.not_complete_of_unique_neighbour`: the neighbour of `x₁` is not
  `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y : V} {Y A : Set V} {P : List V}

namespace HeightTwoHypothesis

/-- Assume the hypotheses of the height-two theorem. There is a path from `x₀` to `x₁` with interior
in `A`. -/
theorem exists_path (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    ∃ P : List V, IsPathFrom G P x₀ x₁ ∧ ∀ w ∈ interior P, w ∈ A :=
  h.connectedSet.exists_path_interior_in h.exists_adj_x0 h.exists_adj_x1

/-- Assume the hypotheses of the height-two theorem. A path from `x₀` to `x₁` has at least three
vertices. -/
theorem three_le_length (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (hP : IsPathFrom G P x₀ x₁) :
    3 ≤ P.length :=
  hP.three_le_length_of_not_adj h.ne_x0_x1 h.not_adj_x0_x1

/-- Assume the hypotheses of the height-two theorem. Let `P` be a path from `x₀` to `x₁` with
interior in `A`. Then `z-P` is a hole, and it has at least six vertices. -/
theorem isHoleList_cons (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (hP : IsPathFrom G P x₀ x₁)
    (hPA : ∀ w ∈ interior P, w ∈ A) : IsHoleList G (z :: P) ∧ 6 ≤ (z :: P).length := by
  have hP3 := h.three_le_length hP
  have hC : IsHoleList G (z :: P) := hP.isHoleList_cons
    (by rw [pathLength]; omega) h.adj_x0 h.adj_x1
    (fun hz => (hP.mem_ends_or_mem_of_interior_subset hPA hz).elim h.adj_x0.ne fun hz =>
      hz.elim h.adj_x1.ne h.z_notMem) fun w hw => h.not_adj_z w (hPA w hw)
  have heven := h.inF7.isBerge.even_of_isHoleList hC
  -- If `P` had three vertices, then its middle vertex would be adjacent to both `x₀` and `x₁`.
  have hP2 : pathLength P ≠ 2 := fun hlen => by
    obtain ⟨c, rfl, h0c, hc1⟩ := hP.exists_eq_triple_of_length_two hlen
    exact h.not_adj_x1 c (hPA c (by simp [interior])) h0c hc1.symm
  rw [pathLength] at hP2
  rw [List.length_cons, Nat.even_iff] at heven
  exact ⟨hC, by rw [List.length_cons]; omega⟩

/-- Assume the hypotheses of the height-two theorem. Let `P` be a path from `x₀` to `x₁` with
interior in `A`. If `z` is `Y`-complete and `P` has a `Y`-complete edge, then `z-P` is the rim of a
wheel with hub `Y`, since `zx₀` and `zx₁` are also `Y`-complete. -/
theorem isWheel_cons (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (hzY : VertexComplete G z Y)
    (hP : IsPathFrom G P x₀ x₁) (hPA : ∀ w ∈ interior P, w ∈ A)
    (hedge : ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G Y u v) : IsWheel G (z :: P) Y := by
  obtain ⟨hC, hC6⟩ := h.isHoleList_cons hP hPA
  refine hC.isWheel_cons hC6 h.nonempty h.anticonnected (fun c hc => ?_) hP
    ⟨h.adj_x0, hzY, h.complete_x0⟩ ⟨h.adj_x1, hzY, h.complete_x1⟩ hedge
  rcases (List.mem_cons.mp hc).imp_right (hP.mem_ends_or_mem_of_interior_subset hPA) with
    rfl | rfl | rfl | hc
  exacts [h.z_notMem_hub, h.x0_notMem_hub, h.x1_notMem_hub, h.notMem_hub hc]

end HeightTwoHypothesis

/-- In the setting of `HeightTwoCounterexample`, suppose `z` is `Y`-complete. If `p` is the only
neighbour of `x₁` in `A`, then `p` is not `Y`-complete. Otherwise `x₁p` is a `Y`-complete edge of
every path from `x₀` to `x₁` through `A`. -/
theorem HeightTwoCounterexample.not_complete_of_unique_neighbour
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hzY : VertexComplete G z Y) {p : V}
    (hp : ∀ a ∈ A, G.Adj x₁ a → a = p) : ¬ VertexComplete G p Y := by
  intro hpY
  obtain ⟨P, hP, hPA⟩ := h.exists_path
  obtain ⟨a, ha, h1a⟩ := hP.exists_interior_adj_last (h.three_le_length hP)
  obtain rfl := hp a (hPA a ha) h1a
  obtain ⟨h0P, h1P⟩ := hP.ends_mem
  refine h.not_conclusion ⟨hzY, z :: P, h.isWheel_cons hzY hP hPA
    ⟨x₁, h1P, a, interior_subset ha, h1a, h.complete_x1, hpY⟩, List.mem_cons_of_mem _ h0P,
    List.mem_cons_of_mem _ h1P, List.mem_cons_self, fun w hw => ?_⟩
  rcases (List.mem_cons.mp hw).imp_right (hP.mem_ends_or_mem_of_interior_subset hPA) with
    hw | hw | hw | hw
  exacts [Or.inl (Or.inr (Or.inr hw)), Or.inl (Or.inl hw), Or.inl (Or.inr (Or.inl hw)), Or.inr hw]

end PaperLib.PerfectGraph
