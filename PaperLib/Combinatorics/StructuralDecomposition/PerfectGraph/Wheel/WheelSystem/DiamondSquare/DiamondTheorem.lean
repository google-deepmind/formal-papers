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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.WheelOrSmaller
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.HubFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.LowHeight
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.PolishedDescent.SmallerSystem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.SquareDescent
import Mathlib.Tactic.TypeStar

/-!
# Diamonds and squares give wheels

This file proves the diamond theorem: a `Y`-diamond or a `Y`-square in a graph of the class `F₇`
gives a wheel with hub `Y`, and that `z` is then `Y`-complete. The proof is by induction on the
height, using the results on small heights and on descent for diamonds, squares and polished
diamonds.

## Main results

* `exists_wheel_of_yDiamond_or_ySquare`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The hub of a `Y`-diamond automatically avoids `A₀ ∪ {z}`. -/
private theorem hubsub_of_diamond [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (h : IsYDiamond G z A₀ x t Y) :
    ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, -, -, ⟨hzY, -⟩, hcomp, -, ht3, -⟩ := h
  exact hub_avoids_frame_of_wheelSystem hws (by omega) hzY hcomp

omit [DecidableEq V] [Fintype V] in
/-- The same fact for a `Y`-square. -/
private theorem hubsub_of_square [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (h : IsYSquare G z A₀ x t Y) :
    ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, -, -, ⟨hzY, -⟩, hcomp, -, ht3, -⟩ := h
  exact hub_avoids_frame_of_wheelSystem hws (by omega) hzY hcomp

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `Y` be a nonempty anticonnected set
avoiding `A₀ ∪ {z}`. If there is a `Y`-diamond or a `Y`-square in `G`, then `z` is `Y`-complete and
`G` contains a wheel with hub `Y`. This is statement 20.1 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem exists_wheel_of_yDiamond_or_ySquare [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) (hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hDS : (∃ (x : ℕ → V) (t : ℕ), IsYDiamond G z A₀ x t Y) ∨
      (∃ (x : ℕ → V) (t : ℕ), IsYSquare G z A₀ x t Y)) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  suffices key : ∀ t : ℕ, ∀ W : Set V, W.Nonempty → AnticonnectedSet G W →
      (∀ y ∈ W, y ∉ A₀ ∧ y ≠ z) →
      ((∃ x : ℕ → V, IsYDiamond G z A₀ x t W) ∨
        (∃ x : ℕ → V, IsYSquare G z A₀ x t W)) →
      VertexComplete G z W ∧ ∃ C : List V, IsWheel G C W by
    rcases hDS with ⟨x, t, hd⟩ | ⟨x, t, hs⟩
    · exact key t Y hYne hYanti hYsub (Or.inl ⟨x, hd⟩)
    · exact key t Y hYne hYanti hYsub (Or.inr ⟨x, hs⟩)
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro W hWne hWanti hWsub hW
  have ht3 : 3 ≤ t := by
    rcases hW with ⟨x, hd⟩ | ⟨x, hs⟩
    · obtain ⟨-, -, -, -, -, -, ht, -⟩ := hd; exact ht
    · obtain ⟨-, -, -, -, -, -, ht, -⟩ := hs; exact ht
  rcases eq_or_lt_of_le ht3 with ht | ht4
  · subst ht
    have h202 := no_low_ySquare_and_wheel_of_low_yDiamond G hG z A₀ hframe W
    rcases hW with ⟨x, hd⟩ | ⟨x, hs⟩
    · -- Restrict the wheel hub from `W ∪ {z}` to `W`.
      obtain ⟨hzc, C, hwheel⟩ := h202.2.2 x hd
      exact ⟨hzc, C, isWheel_of_subset_hub
        Set.subset_union_left hWne hWanti hwheel⟩
    · exact absurd ⟨x, hs⟩ h202.1
  · have ht : 4 ≤ t := ht4
    have step : (VertexComplete G z W ∧ ∃ C : List V, IsWheel G C W) ∨
        ∃ Y' : Set V, Y'.Nonempty ∧ AnticonnectedSet G Y' ∧
          (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) ∧
          (W ⊆ Y' ∨ ¬ VertexComplete G z Y') ∧
          ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
           (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
           (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) := by
      rcases hW with ⟨x, hd⟩ | ⟨x, hs⟩
      · by_cases hnone : ∃ Y' : Set V, AnticonnectedSet G Y' ∧ W ⊆ Y' ∧
            ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
             (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
             (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y'))
        · obtain ⟨Y', hanti', hsub', halt⟩ := hnone
          refine Or.inr ⟨Y', hWne.mono hsub', hanti', ?_, Or.inl hsub', halt⟩
          rcases halt with ⟨x', hd'⟩ | ⟨x', hs'⟩ | ⟨x', hp'⟩
          · exact hubsub_of_diamond hd'
          · exact hubsub_of_square hs'
          · exact hubsub_of_diamond hp'.isYDiamond
        · exact Or.inl (exists_wheel_of_yDiamond_of_no_smaller G hG z A₀ hframe W
            x t hd ht hnone)
      · obtain ⟨Y', hne', hanti', hsub', hdisj', halt⟩ :=
          exists_smaller_of_ySquare G hG z A₀ hframe W hWsub hWne hWanti x t hs ht
        exact Or.inr ⟨Y', hne', hanti', hsub',
          hdisj'.imp (fun h => h.subset) id, halt⟩
    rcases step with hdone | ⟨Y', hne', hanti', hsub', hdisj', halt⟩
    · exact hdone
    -- The two "easy" cases of the trichotomy.
    have easy : ∀ s, s < t → ∀ Y'' : Set V, Y''.Nonempty → AnticonnectedSet G Y'' →
        (∀ y ∈ Y'', y ∉ A₀ ∧ y ≠ z) →
        ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' s Y'') ∨
          (∃ x' : ℕ → V, IsYSquare G z A₀ x' s Y'')) →
        VertexComplete G z Y'' ∧ ∃ C : List V, IsWheel G C Y'' := fun s hs => IH s hs
    suffices hstep : ∃ Y'' : Set V, Y' ⊆ Y'' ∧ VertexComplete G z Y'' ∧
        ∃ C : List V, IsWheel G C Y'' by
      obtain ⟨Y'', hY'Y'', hzc'', C, hwheel⟩ := hstep
      have hzc' : VertexComplete G z Y' :=
        vertexComplete_mono hY'Y'' hzc''
      have hWY' : W ⊆ Y' := hdisj'.resolve_right (fun hcon => hcon hzc')
      exact ⟨vertexComplete_mono hWY' hzc', C,
        isWheel_of_subset_hub (hWY'.trans hY'Y'') hWne hWanti hwheel⟩
    rcases halt with ⟨x', hd'⟩ | ⟨x', hs'⟩ | ⟨x', hp'⟩
    · -- Induction handles a smaller diamond or square.
      obtain ⟨hzc', C, hwheel⟩ :=
        easy (t - 1) (by omega) Y' hne' hanti' hsub' (Or.inl ⟨x', hd'⟩)
      exact ⟨Y', subset_rfl, hzc', C, hwheel⟩
    · obtain ⟨hzc', C, hwheel⟩ :=
        easy (t - 1) (by omega) Y' hne' hanti' hsub' (Or.inr ⟨x', hs'⟩)
      exact ⟨Y', subset_rfl, hzc', C, hwheel⟩
    · -- No polished diamond has height 4, so `t ≥ 5`.
      have ht5 : 5 ≤ t := by
        by_contra hcon
        have ht4' : t = 4 := by omega
        exact (no_low_ySquare_and_wheel_of_low_yDiamond G hG z A₀ hframe Y').2.1
            ⟨x', ht4' ▸ hp'⟩
      have hp2 : IsPolishedYDiamond G z A₀ x' (t - 1 + 1) Y' := by
        have : t - 1 + 1 = t := by omega
        rw [this]; exact hp'
      obtain ⟨Y'', hne'', hanti'', hsub'', hdisj'', halt''⟩ :=
        exists_smaller_of_polishedYDiamond G hG z A₀ hframe Y' hsub' hne' hanti' x' (t - 1) hp2 (by
            omega)
      have hgot : VertexComplete G z Y'' ∧ ∃ C : List V, IsWheel G C Y'' := by
        rcases halt'' with ⟨x'', hd''⟩ | ⟨x'', hs''⟩ | ⟨x'', hp''⟩
        · exact easy (t - 1 - 1) (by omega) Y'' hne'' hanti'' hsub'' (Or.inl ⟨x'', hd''⟩)
        · exact easy (t - 1 - 1) (by omega) Y'' hne'' hanti'' hsub'' (Or.inr ⟨x'', hs''⟩)
        · exact easy (t - 1) (by omega) Y'' hne'' hanti'' hsub'' (Or.inl ⟨x'', hp''.isYDiamond⟩)
      obtain ⟨hzc'', C, hwheel⟩ := hgot
      have hY'Y'' : Y' ⊆ Y'' := hdisj''.resolve_right (fun hcon => hcon hzc'')
      exact ⟨Y'', hY'Y'', hzc'', C, hwheel⟩

end PaperLib.PerfectGraph
