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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.HeightTwoTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.LastTermTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# A wheel from a wheel system

This file proves the hub theorem, the main result on wheel systems. Let `Y` be a hub for a wheel
system `x₀, …, x_{t+1}` in a graph of the class `F₈`. If the members of `Y` have enough neighbours
in the sets `Aᵢ`, then there is a wheel with hub `Y`.

The proof takes the smallest `r` for which `x₀, …, x_r, x_{t+1}` is a wheel system. If `r = 1`, the
height-two theorem gives the wheel. If `r ≥ 2` and `x_{t+1}` has no neighbour in `A_{r−1}`, the
last-term theorem gives it. Otherwise `x_{t+1}` is `X_{r−1}`-complete by the choice of `r`, so there
is a `Y`-diamond, and the diamond theorem gives the wheel.

## Main results

* `exists_wheel_of_isHubForWheelSystem`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statements 19.1 and 21.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈`, let `(z, A₀)` be a frame, and let `Y` be a hub for `x₀, …, x_{r+1}`. Suppose
at most one member of `Y` has no neighbour in `A₁`, and every member of `Y` has a neighbour in
`A_r ∪ {x_{r+1}}`. If there is no wheel with hub `Y`, then `r ≥ 2`, and `x_{r+1}` has a neighbour in
`A_{r−1}` and is not `X_{r−1}`-complete. -/
private theorem exists_adj_and_not_vertexComplete_of_no_wheel [Finite V] {G : SimpleGraph V}
    (hG : InF8 G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {r : ℕ} (hr : 1 ≤ r)
    {Y : Set V} (hhub : IsHubForWheelSystem G z A₀ x (r + 1) Y)
    (hone : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)}.Subsingleton)
    (hnbr : ∀ y ∈ Y, ∃ a ∈ wheelSystemA G z A₀ x r ∪ {x (r + 1)}, G.Adj y a)
    (hno : ¬ ∃ C : List V, IsWheel G C Y) :
    2 ≤ r ∧ (∃ a ∈ wheelSystemA G z A₀ x (r - 1), G.Adj (x (r + 1)) a) ∧
      ¬ VertexComplete G (x (r + 1)) (wheelSystemX x (r - 1)) := by
  -- A member of `Y` that is not adjacent to `x_{r+1}` has a neighbour in `A_r`.
  have hnbr' : ∀ y ∈ Y, ¬ G.Adj y (x (r + 1)) → ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj y a := by
    intro y hy hn
    obtain ⟨a, ha | rfl, hya⟩ := hnbr y hy
    exacts [⟨a, ha, hya⟩, absurd hya hn]
  obtain rfl | hr2 := hr.eq_or_lt
  · have hne (y : V) (hy : y ∈ Y) (j : ℕ) (hj : j ≤ 2) : y ≠ x j :=
      ne_of_mem_of_not_mem hy (hhub.term_notMem hj)
    obtain ⟨-, C, hC, -⟩ := exists_wheel_of_heightTwo G hG.toInF7 z A₀ hframe x hhub.isWheelSystem Y
      (fun y hy => ⟨(hhub.notMem_and_ne y hy).2, hne y hy 0 (by omega), hne y hy 1 (by omega),
        hne y hy 2 le_rfl⟩) hhub.anticonnected (hhub.vertexComplete_lt 0 (by omega))
      (hhub.vertexComplete_lt 1 (by omega)) hhub.not_vertexComplete_last
      fun y hy hn => ⟨hnbr' y hy hn, (hhub.vertexComplete_center y hy).symm⟩
    exact (hno ⟨C, hC⟩).elim
  have hadj : ∃ a ∈ wheelSystemA G z A₀ x (r - 1), G.Adj (x (r + 1)) a := by
    by_contra! hcon
    have hsub : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x (r - 1) ∪ {x (r + 1)})} ⊆
        {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)} := fun y hy =>
      ⟨hy.1, fun a ha => hy.2 a (Or.inl (wheelSystemA_mono (by omega) ha))⟩
    exact hno (exists_wheel_of_lastTermHypothesis hG.toInF7 (fun X => hG.not_isPseudowheel X Y)
      hframe hr2 hhub hcon (hone.anti hsub) fun y hy hanti => hnbr' y hy (hanti _ (Or.inr rfl)))
  exact ⟨hr2, hadj, fun hc => hno (exists_wheel_of_yDiamond_or_ySquare G hG.toInF7 z A₀ hframe Y
    (Or.inl ⟨x, r + 1, hhub.isYWheelSystem hhub.center_notMem (by omega), hc, hadj⟩)).2⟩

/-- Let `G` be in `F₈`, let `(z, A₀)` be a frame, and let `x₀, …, x_{t+1}` be a wheel system with
hub `Y` and `t ≥ 1`. Suppose at most one member of `Y` has no neighbour in `A₁`. Suppose also that
for every `r` with `1 ≤ r ≤ t`, if `x₀, …, x_r, x_{t+1}` is a wheel system, then every member of `Y`
has a neighbour in `A_r ∪ {x_{t+1}}`. Then there is a wheel with hub `Y`. This is statement 19.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006), which is stated again there as 21.3. -/
theorem exists_wheel_of_isHubForWheelSystem [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (t : ℕ) (Y : Set V)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (ht : 1 ≤ t)
    (hA₁ : {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)}.Subsingleton)
    (hstep : ∀ r : ℕ, 1 ≤ r → r ≤ t →
      IsWheelSystem G z A₀ (truncateWithLast x r t) (r + 1) →
      ∀ y ∈ Y, ∃ a ∈ wheelSystemA G z A₀ x r ∪ {x (t + 1)}, G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  by_contra hno
  have hws := hhub.isWheelSystem
  have ht : t ∈ {r : ℕ | 1 ≤ r ∧ (∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a) ∧
      ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r)} :=
    ⟨ht, hws.exists_nbr_wheelSystemA hframe le_rfl ht le_rfl,
      hws.not_vertexComplete (t + 1) (by omega) le_rfl⟩
  -- Take the smallest `r ≥ 1` such that `x_{t+1}` has a neighbour in `A_r` and is not
  -- `X_r`-complete.
  obtain ⟨r, ⟨hr1, hnb, hnc⟩, hmin⟩ : ∃ r, IsLeast _ r :=
    ⟨_, Nat.sInf_mem ⟨t, ht⟩, fun _ => Nat.sInf_le⟩
  have hrt : r ≤ t := hmin ht
  have hws' := hws.truncateWithLast hr1 hrt hnb hnc
  have h := exists_adj_and_not_vertexComplete_of_no_wheel hG hframe hr1
    (hhub.truncateWithLast hrt hws')
  rw [truncateWithLast_succ, wheelSystemA_truncateWithLast G z A₀ x t hr1,
    wheelSystemA_truncateWithLast G z A₀ x t le_rfl,
    wheelSystemA_truncateWithLast G z A₀ x t (Nat.sub_le r 1),
    wheelSystemX_truncateWithLast x t (Nat.sub_le r 1)] at h
  obtain ⟨hr2, hnb', hnc'⟩ := h hA₁ (hstep r hr1 hrt hws') hno
  have := hmin (a := r - 1) ⟨by omega, hnb', hnc'⟩
  omega

end PaperLib.PerfectGraph
