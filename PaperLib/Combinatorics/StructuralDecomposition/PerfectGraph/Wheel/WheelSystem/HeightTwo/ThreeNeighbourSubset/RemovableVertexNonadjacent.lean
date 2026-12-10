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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.RemovableVertex
import Mathlib.Tactic.TypeStar

/-!
# A removable vertex when `y` misses `x₂`

This file gives the removable vertex in the form used when `y` is not adjacent to `x₂`. Then the
failure of `A \ {f}` to be good always comes from a vertex of `Y` that misses `x₂`.

## Main results

* `exists_removable_vertex_of_not_adj`: the vertex `f`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `y ∈ Y` be nonadjacent to `x₂`, let `A` be a good set for `y` of minimum size, and let `F ⊆
A` be a connected proper subset that contains neighbours of `x₀`, `x₁` and `x₂`. Then there is `f ∈
A \ F` with `A \ {f}` connected, and some `y₀ ∈ Y` nonadjacent to `x₂` with no neighbour in `A \
{f}`. -/
theorem exists_removable_vertex_of_not_adj [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V) (x :
    ℕ → V)
    (Y : Set V) (y : V) (hyY : y ∈ Y) (h2y : ¬ G.Adj y (x 2))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (F : Set V) (hFA : F ⊆ A) (hFconn : ConnectedSet G F) (hFne : F ≠ A)
    (hF0 : ∃ a ∈ F, G.Adj (x 0) a) (hF1 : ∃ a ∈ F, G.Adj (x 1) a)
    (hF2 : ∃ a ∈ F, G.Adj (x 2) a) :
    ∃ f ∈ A \ F, ConnectedSet G (A \ {f}) ∧
      ∃ y₀ ∈ Y, ¬ G.Adj y₀ (x 2) ∧ VertexAnticomplete G y₀ (A \ {f}) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf, hconn, hdisj⟩ :=
    exists_removable_vertex_of_minimal G z A₀ x Y y A hA hAmin
      F hFA hFconn hFne hF0 hF1 hF2
  refine ⟨f, hf, hconn, ?_⟩
  rcases hdisj with h | h
  · exact h
  · exact ⟨y, hyY, h2y, h⟩

end PaperLib.PerfectGraph
