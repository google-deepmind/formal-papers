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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.HeightTwoTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HubWheel.Truncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.LastTermTheorem
import Mathlib.Tactic.TypeStar

/-!
# Three facts about truncations

In the proof of the hub theorem, choose `r` minimal such that `x₀, …, x_r, x_{t+1}` is a wheel
system. The height-two theorem gives `r > 1` when there is no wheel. The last-term theorem then
gives `x_{t+1}` a neighbour in `A_{r−1}`. The diamond theorem then shows that `x_{t+1}` is not
`X_{r−1}`-complete.

## Main results

* `exists_wheel_of_height_two_truncation`: the case `r = 1`
* `exists_adj_last_term_of_truncation`: a neighbour in `A_{r−1}`
* `not_vertexComplete_last_term_of_truncation`: `x_{t+1}` is not `X_{r−1}`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `Y` be a hub for `x₀, …, x_{t+1}` with `t
≥ 1`. If `x₀, x₁, x_{t+1}` is a wheel system and every member of `Y` has a neighbour in `A₁ ∪
{x_{t+1}}`, then there is a wheel with hub `Y`. This follows from the height-two theorem. -/
theorem exists_wheel_of_height_two_truncation [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V}
    {x : ℕ → V}
    {t : ℕ} {Y : Set V} (hframe : IsFrame G z A₀) (ht : 1 ≤ t)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (x' : ℕ → V) (hagree : ∀ j ≤ 1, x' j = x j) (htop : x' 2 = x (t + 1))
    (hws' : IsWheelSystem G z A₀ x' 2)
    (hnbr : ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x 1 ∪ {x (t + 1)} : Set V), G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hz, hxj⟩ := not_mem_hub_of_isHubForWheelSystem hhub
  obtain ⟨hws, hYne, hYanti, hYsub, hzc, hxc, hxnc⟩ := hhub
  have hA1 : wheelSystemA G z A₀ x' 1 = wheelSystemA G z A₀ x 1 :=
    wheelSystemA_agrees G z A₀ hagree le_rfl
  have hYsub' : ∀ y ∈ Y, y ≠ z ∧ y ≠ x' 0 ∧ y ≠ x' 1 ∧ y ≠ x' 2 := by
    intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hz hy
    · rw [hagree 0 (by omega)]; rintro rfl; exact hxj 0 (by omega) hy
    · rw [hagree 1 le_rfl]; rintro rfl; exact hxj 1 (by omega) hy
    · rw [htop]; rintro rfl; exact hxj (t + 1) le_rfl hy
  have h0 : VertexComplete G (x' 0) Y := by
    rw [hagree 0 (by omega)]; exact hxc 0 (by omega)
  have h1 : VertexComplete G (x' 1) Y := by
    rw [hagree 1 le_rfl]; exact hxc 1 (by omega)
  have h2 : ¬ VertexComplete G (x' 2) Y := by rw [htop]; exact hxnc
  have hnb : ∀ y ∈ Y, ¬ G.Adj y (x' 2) →
      (∃ a ∈ wheelSystemA G z A₀ x' 1, G.Adj y a) ∧ G.Adj y z := by
    intro y hy hne
    rw [htop] at hne
    refine ⟨?_, (hzc y hy).symm⟩
    obtain ⟨a, ha, hya⟩ := hnbr y hy
    rcases ha with ha | ha
    · exact ⟨a, by rw [hA1]; exact ha, hya⟩
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      exact absurd hya hne
  obtain ⟨C, hC, -⟩ :=
    (exists_wheel_of_heightTwo G hG z A₀ hframe x' hws' Y hYsub' hYanti h0
        h1 h2
      hnb).2
  exact ⟨C, hC⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₈`, let `(z, A₀)` be a frame, let `2 ≤ r ≤ t`, and let `Y` be a hub for the
truncation `x₀, …, x_r, x_{t+1}`. Suppose at most one member of `Y` has no neighbour in `A₁`, and
every member of `Y` has a neighbour in `A_r ∪ {x_{t+1}}`. If there is no wheel with hub `Y`, then
`x_{t+1}` has a neighbour in `A_{r−1}`. This follows from the last-term theorem. -/
theorem exists_adj_last_term_of_truncation [Finite V] {G : SimpleGraph V} (hG : InF8 G) {z : V} {A₀
    : Set V} {x : ℕ → V}
    {t r : ℕ} {Y : Set V} (hframe : IsFrame G z A₀) (hr2 : 2 ≤ r)
    (x' : ℕ → V) (hagree : ∀ j ≤ r, x' j = x j) (htop : x' (r + 1) = x (t + 1))
    (hhub' : IsHubForWheelSystem G z A₀ x' (r + 1) Y)
    (hone : Set.Subsingleton
      {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)})
    (hnbr : ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x r ∪ {x (t + 1)} : Set V), G.Adj y a)
    (hno : ¬ ∃ C : List V, IsWheel G C Y) :
    ∃ a ∈ wheelSystemA G z A₀ x (r - 1), G.Adj (x (t + 1)) a := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  have hAprev : wheelSystemA G z A₀ x' (r - 1) = wheelSystemA G z A₀ x (r - 1) :=
    wheelSystemA_agrees G z A₀ hagree (by omega)
  have hAr : wheelSystemA G z A₀ x' r = wheelSystemA G z A₀ x r :=
    wheelSystemA_agrees G z A₀ hagree le_rfl
  have hmono : wheelSystemA G z A₀ x 1 ⊆ wheelSystemA G z A₀ x (r - 1) :=
    wheelSystemA_mono (by omega)
  refine hno (exists_wheel_of_lastTermHypothesis G hG.1 Y ?_ z A₀ hframe x' r hr2
      hhub'
    ?_ ?_ ?_)
  · rintro ⟨X, P, hP⟩
    exact hG.2.1 ⟨X, Y, P, hP⟩
  · rw [hAprev, htop]
    intro a ha
    exact hcon a ha
  · intro y hy y' hy'
    refine hone ⟨hy.1, ?_⟩ ⟨hy'.1, ?_⟩
    · intro a ha
      exact hy.2 a (Or.inl (by rw [hAprev]; exact hmono ha))
    · intro a ha
      exact hy'.2 a (Or.inl (by rw [hAprev]; exact hmono ha))
  · intro y hy hanti
    obtain ⟨a, ha, hya⟩ := hnbr y hy
    rcases ha with ha | ha
    · exact ⟨a, by rw [hAr]; exact ha, hya⟩
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      exact absurd hya (hanti (x (t + 1)) (Or.inr htop.symm))

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, let `2 ≤ r ≤ t`, and let `Y` be a hub for the
truncation `x₀, …, x_r, x_{t+1}`. If `x_{t+1}` has a neighbour in `A_{r−1}` and there is no wheel
with hub `Y`, then `x_{t+1}` is not `X_{r−1}`-complete. Otherwise the truncation would be a
`Y`-diamond, which the diamond theorem rules out. -/
theorem not_vertexComplete_last_term_of_truncation [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z
    : V} {A₀ : Set V}
    {x : ℕ → V}
    {t r : ℕ} {Y : Set V} (hframe : IsFrame G z A₀) (hr2 : 2 ≤ r)
    (x' : ℕ → V) (hagree : ∀ j ≤ r, x' j = x j) (htop : x' (r + 1) = x (t + 1))
    (hhub' : IsHubForWheelSystem G z A₀ x' (r + 1) Y)
    (hprev : ∃ a ∈ wheelSystemA G z A₀ x (r - 1), G.Adj (x (t + 1)) a)
    (hno : ¬ ∃ C : List V, IsWheel G C Y) :
    ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (r - 1)) := by
  classical
  have := Fintype.ofFinite V
  intro hc
  have hidx : r + 1 - 2 = r - 1 := by omega
  have hAprev : wheelSystemA G z A₀ x' (r + 1 - 2) = wheelSystemA G z A₀ x (r - 1) := by
    rw [hidx]; exact wheelSystemA_agrees G z A₀ hagree (by omega)
  have hXprev : wheelSystemX x' (r + 1 - 2) = wheelSystemX x (r - 1) := by
    rw [hidx]; exact wheelSystemX_agrees hagree (by omega)
  obtain ⟨hz, hxj⟩ := not_mem_hub_of_isHubForWheelSystem hhub'
  obtain ⟨hws', hYne, hYanti, hYsub, hzc, hxc, hxnc⟩ := hhub'
  refine hno (exists_wheel_of_yDiamond_or_ySquare G hG z A₀ hframe Y hYsub hYne
      hYanti
    (Or.inl ⟨x', r + 1, hws', hYne, hYanti, ⟨hz, hxj⟩, hxc, hxnc, by omega, ?_, ?_⟩)).2
  · rw [hXprev, htop]; exact hc
  · rw [hAprev, htop]; exact hprev

end PaperLib.PerfectGraph
