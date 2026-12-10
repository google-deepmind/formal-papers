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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoTail
import Mathlib.Tactic.TypeStar

/-!
# The second vertex does not see both neighbours of `z`

Let `T` be the path from `z` to the rest of the rim, and `y` the second vertex of `T`. If `y` were
adjacent to both `x₀` and `x₁`, then `T` would be a tail for `z`. This is impossible for an optimal
wheel.

## Main results

* `not_adj_both_rim_neighbours`: `y` misses `x₀` or `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Let
`z` be a rim vertex with rim neighbours `x₀, x₁`, all three `Y`-complete, and suppose some
`Y`-complete rim edge avoids `x₀, z, x₁`. Let `T = z-y-⋯` be a path from `z` to another rim vertex
outside `{x₀, x₁}`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. Then `y` is not adjacent to both `x₀` and `x₁`. -/
theorem not_adj_both_rim_neighbours [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (z x₀ x₁ y : V) (T R : List V)
    (hz : z ∈ C) (hnb : IsRimNeighbours G C z x₀ x₁)
    (hc0 : VertexComplete G x₀ Y) (hcz : VertexComplete G z Y)
    (hc1 : VertexComplete G x₁ Y)
    (hedge : ∃ u v : V, u ∈ C ∧ v ∈ C ∧
      (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧ (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧ EdgeComplete G Y u v)
    (hTeq : T = z :: y :: R)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hend : ∃ w : V, IsPathFrom G T z w ∧ w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y) :
    ¬ (G.Adj y x₀ ∧ G.Adj y x₁) := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨hy0, hy1⟩
  have htail : IsTail G C Y z x₀ x₁ T :=
    isTail_mk hopt.1 hz hnb havoid hend hc0 hcz hc1 hedge
      ⟨y, R, hTeq, hy0, hy1⟩ hint
  exact not_exists_tail_of_optimalWheel G hG hbsp C Y hopt z hz
    ⟨x₀, x₁, T, htail⟩

end PaperLib.PerfectGraph
