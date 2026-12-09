/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm224Claims

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- PAPER: *"Let `y-u₁-⋯-uₙ` be a minimal subpath of `T \ z` such that `uₙ` has a neighbour in
`A_t`; so `n > 0`.  From the maximality of `A_t` it follows that `uₙ` is `X_t`-complete …; and
since `T` is a tail it follows that none of `u₁,…,uₙ` are `Y`-complete."*

`u` is the list `u₁,…,uₙ`; `z :: y :: u` is a prefix of the tail `T`.  Minimality is recorded as
*"none of `u₁,…,u_{n−1}` has a neighbour in `A_t`"*, i.e. as a statement about `u.dropLast`. -/
def IsUPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (Y : Set V)
    (T : List V) (y : V) (u : List V) : Prop :=
  z :: y :: u <+: T ∧
  u ≠ [] ∧
  (∀ un ∈ u.getLast?, (∃ a ∈ wheelSystemA G z A₀ x t, G.Adj un a) ∧
    VertexComplete G un (wheelSystemX x t)) ∧
  (∀ v ∈ u.dropLast, VertexAnticomplete G v (wheelSystemA G z A₀ x t)) ∧
  (∀ v ∈ u, ¬ VertexComplete G v Y)

end PaperLib.PerfectGraph.ProofLemmas.Thm224Claims
