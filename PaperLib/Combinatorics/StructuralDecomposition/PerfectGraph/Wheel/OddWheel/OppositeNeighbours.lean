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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.InteriorNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Outcomes
import Mathlib.Tactic.TypeStar

/-!
# A vertex with neighbours of opposite parity

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off the wheel that is
not `Y`-complete. Suppose `v` has two rim neighbours of opposite wheel parity. Then `v` sees the rim
in one of three ways. It has exactly two rim neighbours, which form a `Y`-complete edge, or it is
complete to three consecutive `Y`-complete rim vertices, or `(C, Y ∪ {v})` is a wheel.

## Main results

* `rim_neighbours_of_opposite_parity`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`, let `(C, Y)` be a wheel, and let `v` be a vertex off `C` and `Y` that is not
`Y`-complete. Let `a` and `b` be rim neighbours of `v` with opposite wheel parity. Then every rim
path between `a` and `b` contains a `(Y ∪ {v})`-complete edge. Moreover one of the following holds.
The rim neighbours of `v` are exactly two adjacent `Y`-complete vertices. Or there are three
consecutive rim vertices `p₁, p₂, p₃`, all `(Y ∪ {v})`-complete, such that every other rim neighbour
of `v` has the same wheel parity as `p₁`. Or `(C, Y ∪ {v})` is a wheel. This is statement 16.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem rim_neighbours_of_opposite_parity [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (Y : Set V) (hwheel : IsWheel G C Y)
    (v : V) (hvC : v ∉ C) (hvY : v ∉ Y) (hv : ¬ VertexComplete G v Y)
    (a b : V) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : OppositeWheelParity G C Y a b) :
    (∀ P : List V, IsPathList G P →
        (∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k) →
        (IsPathFrom G P a b ∨ IsPathFrom G P b a) →
        ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y) ∧
    ((∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ {u : V | u ∈ C ∧ G.Adj v u} = {a₁, a₂} ∧
          G.Adj a₁ a₂ ∧ VertexComplete G a₁ Y ∧ VertexComplete G a₂ Y) ∨
      (∃ p₁ p₂ p₃ : V, IsPathList G [p₁, p₂, p₃] ∧
          (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
          VertexComplete G p₁ (Y ∪ {v}) ∧ VertexComplete G p₂ (Y ∪ {v}) ∧
          VertexComplete G p₃ (Y ∪ {v}) ∧
          ∀ u ∈ C, G.Adj v u → u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → SameWheelParity G C Y u p₁) ∨
      IsWheel G C (Y ∪ {v})) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  exact outcomes_of_arcHasInteriorNeighbour hBerge hwheel
      hvC hvY hv
    (arc_has_interior_neighbour hG hwheel hvC hvY hv) hva hvb hab

end PaperLib.PerfectGraph
