/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import Mathlib.Tactic.TypeStar

/-!
# The minimal segment of a tail

Let `T` be a tail of a wheel that starts `z-y`, and let `x` be a wheel system. This file defines the
minimal segment `u₁-⋯-uₙ` of `T` after `y` whose last vertex has a neighbour in `A_t`.

## Main definitions

* `IsMinimalTailSegment`: the minimal segment

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The list `u = u₁, …, uₙ` is a minimal segment of the tail `T` after `y`. That is, `z-y-u₁-⋯-uₙ`
is an initial part of `T`, `u` is nonempty, `uₙ` has a neighbour in `A_t` and is complete to `X_t`,
no earlier `uᵢ` has a neighbour in `A_t`, and no `uᵢ` is `Y`-complete. -/
@[expose] def IsMinimalTailSegment (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (Y
    : Set V)
    (T : List V) (y : V) (u : List V) : Prop :=
  z :: y :: u <+: T ∧
  u ≠ [] ∧
  (∀ un ∈ u.getLast?, (∃ a ∈ wheelSystemA G z A₀ x t, G.Adj un a) ∧
    VertexComplete G un (wheelSystemX x t)) ∧
  (∀ v ∈ u.dropLast, VertexAnticomplete G v (wheelSystemA G z A₀ x t)) ∧
  (∀ v ∈ u, ¬ VertexComplete G v Y)

end PaperLib.PerfectGraph
