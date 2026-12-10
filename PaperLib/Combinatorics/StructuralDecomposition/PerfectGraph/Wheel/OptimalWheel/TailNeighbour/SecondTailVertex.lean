/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.SegmentFacts
import Mathlib.Tactic.TypeStar

/-!
# The second vertex of a tail

Let `(C, Y)` be an optimal wheel with no kite, and let `T` be a tail for a rim vertex `z` that
starts `z-y`. For a wheel system with hub `Y ∪ {y}` and height `t + 1`, the vertex `y` has a
neighbour in `A_t ∪ {x_{t+1}}`. The proof assumes otherwise and studies a minimal segment of the
tail.

## Main results

* `exists_adj_second_tail_vertex`: `y` has a neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel with no kite, and let `T = z-y-⋯` be a tail
for the rim vertex `z`, whose rim neighbours are `x₀ = x 0` and `x₁ = x 1`. Let `A₀` be the rim
without `z, x₀, x₁`, and let `x` be a wheel system for the frame `(z, A₀)` with hub `Y ∪ {y}` and
height `t + 1`. Then `y` has a neighbour in `A_t ∪ {x_{t+1}}`. This is statement 22.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_adj_second_tail_vertex [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    (z : V) (x : ℕ → V) (T : List V) (hT : IsTail G C Y z (x 0) (x 1) T)
    (y : V) (R : List V) (hTshape : T = z :: y :: R)
    (A₀ : Set V) (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (t : ℕ) (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y})) :
    ∃ a ∈ (wheelSystemA G z A₀ x t ∪ {x (t + 1)} : Set V), G.Adj y a := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon0
  push Not at hcon0
  have hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}) := hcon0
  obtain ⟨u, hu⟩ := exists_isMinimalTailSegment hT hTshape hA₀ hhub hcon
  have hlen : Even u.length :=
    even_length_of_isMinimalTailSegment hG hopt hnokite hT hTshape hA₀ hhub hcon hu
  have hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v :=
    exists_mem_dropLast_adj_next_term hG hT hTshape hA₀ hhub hcon hu hlen
  have hXt : ∀ v ∈ u.dropLast, ¬ VertexComplete G v (wheelSystemX x t) :=
    not_complete_of_mem_segment_dropLast hG hopt hnokite hT hTshape hA₀ hhub hcon hu hlen
  exact false_of_next_term_adj_segment hG hopt hT hTshape hA₀ hhub hcon hu hlen hadj hXt

end PaperLib.PerfectGraph
