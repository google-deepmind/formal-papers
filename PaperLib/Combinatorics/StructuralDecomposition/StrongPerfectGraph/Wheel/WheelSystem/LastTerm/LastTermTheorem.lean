/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.WheelConstruction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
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
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, and suppose there is no pseudowheel `(X, Y, P)`. Let `(z, A₀)` be a frame,
and let `x₀, …, x_{t+1}` be a wheel system with hub `Y` and `t ≥ 2`. Suppose `x_{t+1}` has no
neighbour in `A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any
such member has a neighbour in `A_t`. Then there is a wheel with hub `Y`. This is statement 21.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_lastTermHypothesis [Finite V] {G : SimpleGraph V} (hG : InF7 G) {Y : Set V}
    (hYpw : ∀ (X : Set V) (P : List V) (p₁ pₙ : V), ¬ IsPseudowheel G X Y P p₁ pₙ)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} (ht : 2 ≤ t)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (hlast : VertexAnticomplete G (x (t + 1)) (wheelSystemA G z A₀ x (t - 1)))
    (hone : Set.Subsingleton
      {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)})})
    (hadj : ∀ y ∈ Y, VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) →
      ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans ht)
  rw [Nat.add_sub_cancel] at hlast hone hadj
  have hws := hhub.isWheelSystem
  -- The terms up to `x_t` are the terms up to `x_{t−1}` and `x_t`.
  have hX := wheelSystemX_succ x n
  have hterm : ∀ v ∈ wheelSystemX x n ∪ {x (n + 1)}, ∃ i ≤ n + 1, v = x i := fun v hv =>
    mem_wheelSystemX.mp (hX ▸ hv)
  have hsub : wheelSystemA G z A₀ x n ⊆ wheelSystemA G z A₀ x (n + 1) :=
    wheelSystemA_mono (Nat.le_succ n)
  -- the wheel system satisfies the conditions of `LastTermSetup`
  have h : LastTermSetup G Y (wheelSystemX x n) (wheelSystemA G z A₀ x n)
      (wheelSystemA G z A₀ x (n + 1)) z (x (n + 1)) (x (n + 2)) :=
    { inF7 := hG
      not_isPseudowheel := hYpw
      hub_anticonnected := hhub.anticonnected
      center_hub := hhub.vertexComplete_center
      term_hub := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := hterm v hv
        exact hhub.vertexComplete_lt i (Nat.lt_succ_of_le hi)
      not_last_hub := hhub.not_vertexComplete_last
      anticonnected := hws.anticonnectedSet_wheelSystemX n (by omega)
      notMem := fun hm => by
        obtain ⟨i, hi, he⟩ := mem_wheelSystemX.mp hm
        exact hws.term_ne (by omega) (by omega) (by omega) he
      not_vertexComplete := hws.not_vertexComplete (n + 1) (by omega) (by omega)
      not_vertexComplete_last := hX ▸ hws.not_vertexComplete (n + 2) (by omega) le_rfl
      adj_term := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := hterm v hv
        exact hws.adj i (by omega)
      adj_last := hws.adj (n + 2) le_rfl
      connectedSet_left := connectedSet_wheelSystemA hframe.nonempty
      connectedSet_right := connectedSet_wheelSystemA hframe.nonempty
      subset := hsub
      not_adj := fun b hb => wheelSystemA_no_nbr hb
      not_vertexComplete_left := fun a ha => wheelSystemA_no_complete ha
      not_vertexComplete_right := fun b hb => hX ▸ wheelSystemA_no_complete hb
      vertexComplete_of_adj := fun b hb hbA hex =>
        hws.vertexComplete_of_nbr_of_notMem hframe (by omega) (wheelSystemA_no_nbr hb) hbA hex
      exists_adj_term := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := hterm v hv
        exact hws.exists_nbr_wheelSystemA hframe (by omega) (by omega) hi
      not_adj_last := hlast
      exists_adj_last := hws.exists_nbr_wheelSystemA hframe le_rfl (by omega) le_rfl
      subsingleton := hone
      exists_adj_hub := hadj
      exists_wheel := fun hcd hb => (exists_wheel_of_yDiamond_or_ySquare G hG z A₀ hframe Y
        (Or.inr ⟨x, n + 2, { hhub.isYWheelSystem hhub.center_notMem (by omega) with
          adj_last := hcd.symm
          not_adj := hlast
          exists_adj := hb }⟩)).2 }
  -- there is a wheel already, or an attaching path, which extends to a path that gives a wheel
  rcases h.exists_wheel_or_exists_isAttachingPath with hwheel | ⟨p, f, l, hp, hpY, hs⟩
  · exact hwheel
  obtain ⟨q, e, s, hq⟩ := hp.exists_isExtendedPath h hs
  exact hq.exists_wheel hp h hpY

end PaperLib.PerfectGraph
