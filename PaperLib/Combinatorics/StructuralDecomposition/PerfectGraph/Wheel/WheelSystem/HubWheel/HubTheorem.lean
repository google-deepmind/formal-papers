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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HubWheel.MinimalTruncation
import Mathlib.Tactic.TypeStar

/-!
# A wheel from a wheel system

This file states the hub theorem, the main result on wheel systems. In a graph of the class `F₈`, a
wheel system with hub `Y`, where the hub has neighbours at every truncation, gives a wheel with hub
`Y`. The proof is the argument on truncated wheel systems.

## Main results

* `exists_wheel_of_isHubForWheelSystem`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 19.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₈`, let `(z, A₀)` be a frame, and let `x₀, …, x_{t+1}` be a wheel system with
hub `Y` and `t ≥ 1`. Suppose at most one member of `Y` has no neighbour in `A₁`. Suppose also that
for every `r` with `1 ≤ r ≤ t`, if `x₀, …, x_r, x_{t+1}` is a wheel system, then every member of `Y`
has a neighbour in `A_r ∪ {x_{t+1}}`. Then there is a wheel with hub `Y`. This is statement 19.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_isHubForWheelSystem [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (t : ℕ) (Y : Set V)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (ht : 1 ≤ t)
    (hA₁ : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)}.Subsingleton)
    (hstep : ∀ r : ℕ, 1 ≤ r → r ≤ t →
      IsWheelSystem G z A₀ (fun j => if j ≤ r then x j else x (t + 1)) (r + 1) →
      ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x r ∪ {x (t + 1)} : Set V), G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  exact exists_wheel_of_truncations G hG z A₀ hframe x t Y ht hhub hA₁
      hstep

end PaperLib.PerfectGraph
