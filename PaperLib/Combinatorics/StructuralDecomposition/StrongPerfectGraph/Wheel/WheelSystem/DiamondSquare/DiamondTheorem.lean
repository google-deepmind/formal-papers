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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.WheelOrSmaller
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LowHeight
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.PolishedDescent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.SquareDescent
import Mathlib.Tactic.TypeStar

/-!
# Diamonds and squares give wheels

This file proves the diamond theorem: if there is a `Y`-diamond or a `Y`-square in a graph in `F₇`,
then there is a wheel with hub `Y`, and `z` is `Y`-complete. The proof is by induction on the
height. It uses the results on small heights and on descent for diamonds, squares and polished
diamonds.

## Main results

* `exists_wheel_of_yDiamond_or_ySquare`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A wheel with hub `Y'` is also a wheel with hub `Y`, for every nonempty anticonnected `Y ⊆ Y'`.
-/
private theorem isWheel_of_subset_hub {G : SimpleGraph V} {C : List V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (hne : Y.Nonempty) (hanti : AnticonnectedSet G Y)
    (hW : IsWheel G C Y') : IsWheel G C Y := by
  obtain ⟨hhole, h6, -, -, hdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd, hne⟩ := hW
  exact ⟨hhole, h6, ‹_›, hanti, fun v hv hvY => hdisj v hv (hsub hvY), a, b, c, d, ha, hb, hc,
    hd, hab.mono hsub, hcd.mono hsub, hne⟩

/-- Let `G` be in `F₇`, and let `(z, A₀)` be a frame. If there is a `Y`-diamond or a `Y`-square in
`G`, then `z` is `Y`-complete and `G` contains a wheel with hub `Y`. The set `Y` is then nonempty
and anticonnected and avoids `A₀ ∪ {z}`. This is statement 20.1 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem exists_wheel_of_yDiamond_or_ySquare [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀) (Y : Set V)
    (hDS : (∃ (x : ℕ → V) (t : ℕ), IsYDiamond G z A₀ x t Y) ∨
      (∃ (x : ℕ → V) (t : ℕ), IsYSquare G z A₀ x t Y)) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  -- The conclusion passes from a set `Y'` to `Y` if `Y ⊆ Y'` or `z` is not `Y'`-complete.
  have hmono : ∀ {Y Y' : Set V}, Y.Nonempty → AnticonnectedSet G Y →
      (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') → (VertexComplete G z Y' ∧ ∃ C : List V, IsWheel G C Y') →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y :=
    fun hne hanti hsub ⟨hz, C, hC⟩ =>
      have hsub := hsub.resolve_right fun h => h hz
      ⟨hz.mono hsub, C, isWheel_of_subset_hub hsub hne hanti hC⟩
  suffices key : ∀ (t : ℕ) (Y : Set V), (∃ x : ℕ → V, IsYDiamond G z A₀ x t Y) ∨
      (∃ x : ℕ → V, IsYSquare G z A₀ x t Y) →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y by
    rcases hDS with ⟨x, t, h⟩ | ⟨x, t, h⟩
    exacts [key t Y (Or.inl ⟨x, h⟩), key t Y (Or.inr ⟨x, h⟩)]
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro Y hY
  -- A smaller system also gives a wheel. For a polished diamond of height `t` the descent has to be
  -- used once more.
  have hsmaller : 4 ≤ t → ∀ Y' : Set V, HasSmallerSystem G z A₀ t Y' →
      VertexComplete G z Y' ∧ ∃ C : List V, IsWheel G C Y' := by
    rintro ht Y' (h | h | ⟨x, h⟩)
    · exact ih (t - 1) (by omega) Y' (Or.inl h)
    · exact ih (t - 1) (by omega) Y' (Or.inr h)
    obtain rfl | ht5 := ht.eq_or_lt
    · exact absurd ⟨x, h⟩ (no_low_ySquare_and_wheel_of_low_yDiamond G hG z A₀ hframe Y').2.1
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨Y'', hsub, h'⟩ := exists_smaller_of_polishedYDiamond G hG z A₀ hframe Y' x s h ht5
    refine hmono h.nonempty h.anticonnected hsub ?_
    rcases h' with h' | h' | ⟨x', h'⟩
    · exact ih (s - 1) (by omega) Y'' (Or.inl h')
    · exact ih (s - 1) (by omega) Y'' (Or.inr h')
    · exact ih s (Nat.lt_succ_self s) Y'' (Or.inl ⟨x', h'.isYDiamond⟩)
  have ht3 : 3 ≤ t := hY.elim (fun ⟨_, h⟩ => h.three_le) fun ⟨_, h⟩ => h.three_le
  obtain rfl | ht4 := ht3.eq_or_lt
  · obtain ⟨hno, -, hdiam⟩ := no_low_ySquare_and_wheel_of_low_yDiamond G hG z A₀ hframe Y
    obtain ⟨x, h⟩ := hY.resolve_right hno
    obtain ⟨hz, C, hC⟩ := hdiam x h
    exact ⟨hz, C, isWheel_of_subset_hub Set.subset_union_left h.nonempty h.anticonnected hC⟩
  rcases hY with ⟨x, h⟩ | ⟨x, h⟩
  · by_cases hsub : ∃ Y' : Set V, Y ⊆ Y' ∧ HasSmallerSystem G z A₀ t Y'
    · obtain ⟨Y', hYY', h'⟩ := hsub
      exact hmono h.nonempty h.anticonnected (Or.inl hYY') (hsmaller ht4 Y' h')
    · exact exists_wheel_of_yDiamond_of_no_smaller G hG z A₀ hframe Y x t h ht4
        fun Y' hYY' h' => hsub ⟨Y', hYY', h'⟩
  · obtain ⟨Y', hYY', h'⟩ := exists_smaller_of_ySquare G hG z A₀ hframe Y x t h ht4
    exact hmono h.nonempty h.anticonnected (hYY'.imp_left Eq.subset) (hsmaller ht4 Y' h')

end PaperLib.PerfectGraph
