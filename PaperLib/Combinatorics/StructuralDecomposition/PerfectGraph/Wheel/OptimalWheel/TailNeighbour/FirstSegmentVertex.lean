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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.AntipathConflict
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.LongAntipath
import Mathlib.Tactic.TypeStar

/-!
# The first vertex of the segment

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n`
is even and `x_{t+1}` is adjacent to `u₁`, then `u₁` is complete to `X_t`. Otherwise an antipath
through `X_t` leads to a contradiction.

## Main results

* `vertexComplete_first_of_adj_next_term`: `u₁` is `X_t`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈`, let `(C, Y)` be a wheel, and let `T` be a tail for it that starts `z-y`. Let
`x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no neighbour in
`A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n` is even and
`x_{t+1}` is adjacent to `u₁`, then `u₁` is complete to `X_t`. -/
theorem vertexComplete_first_of_adj_next_term [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C :
    List V} {Y : Set V}
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length) :
    ∀ u₁ ∈ u.head?, G.Adj (x (t + 1)) u₁ → VertexComplete G u₁ (wheelSystemX x t) := by
  have := Fintype.ofFinite V
  classical
  intro u₁ hu₁ hqu₁
  rcases u with _ | ⟨v, vs⟩
  · simp at hu₁
  · simp only [List.head?_cons, Option.mem_some_iff] at hu₁
    subst v
    rcases vs with _ | ⟨u₂, r⟩
    · have he := Nat.even_iff.mp hlen
      simp at he
    · by_contra hu₁notX
      obtain ⟨L, hL, hLint, hext, _hlarge, heven, havoid⟩ :=
        exists_even_antipath_of_not_complete_first
          hG hT hTshape hA₀ hhub hcon hu rfl hqu₁ hu₁notX
      exact
        false_of_antipath_from_first_vertex
          hG hT hTshape hA₀ hhub hcon hu rfl hL hLint hext heven havoid

end PaperLib.PerfectGraph
