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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.WheelConstruction
import Mathlib.Tactic.TypeStar

/-!
# The last term of a wheel system

This file proves the last-term theorem. Let `G` be in `F₇` with no pseudowheel with hub `Y`, and let
`x₀, …, x_{t+1}` be a wheel system with hub `Y` and `t ≥ 2`. Suppose `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Then there is a wheel with hub `Y`. The hub theorem uses it to move down
the wheel system.

## Main results

* `exists_wheel_of_lastTermHypothesis`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 21.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, and suppose there is no pseudowheel `(X, Y, P)`. Let `(z, A₀)` be a frame,
and let `x₀, …, x_{t+1}` be a wheel system with hub `Y` and `t ≥ 2`. Suppose `x_{t+1}` has no
neighbour in `A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any
such member has a neighbour in `A_t`. Then there is a wheel with hub `Y`. This is statement 21.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_lastTermHypothesis [Finite V] (G : SimpleGraph V) (hG : InF7 G) (Y : Set V)
    (hYpw : ¬ ∃ (X : Set V) (P : List V), IsPseudowheel G X Y P)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (t : ℕ) (ht : 2 ≤ t)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (hxt1 : VertexAnticomplete G (x (t + 1)) (wheelSystemA G z A₀ x (t - 1)))
    (hone : Set.Subsingleton
      {y ∈ Y | VertexAnticomplete G y
        (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)})})
    (hsuch : ∀ y ∈ Y,
      VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) →
        ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  have hsetup : LastTermHypothesis G Y z A₀ x t :=
    ⟨hG, hYpw, hframe, ht, hhub, hxt1, hone, hsuch⟩
  -- No odd leap path joins two terms of `X_t`.
  have hc1 := noOddLeapPath_of_lastTermHypothesis hsetup
  -- Choose an attaching path, favouring one where every member of `Y` sees `A_{t-1} ∪ V(p)`.
  obtain ⟨p, hp, hopt⟩ := exists_isAttachingPath hsetup
  rcases hasWheelWithHub_or_hasCommonNonneighbour hsetup hp with hwheel | hc2
  · exact hwheel
  -- Every vertex in `Y` has a neighbour in `A_{t-1} ∪ V(p)`.
  have hc3 := hubHasNeighbours_of_isAttachingPath hsetup hp hopt hc1 hc2
  -- Extend the attaching path so it sees every member of `X_t`.
  obtain ⟨q, i, s, hext⟩ := exists_isExtendedPath hsetup hp hc2
  -- Construct a wheel with hub `Y` from the extended path.
  exact hasWheelWithHub_of_isExtendedPath hsetup hp hc3 hext

end PaperLib.PerfectGraph
