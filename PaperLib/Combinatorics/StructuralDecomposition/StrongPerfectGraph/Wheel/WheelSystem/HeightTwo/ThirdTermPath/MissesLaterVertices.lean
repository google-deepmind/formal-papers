/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermPath.LastNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermPath.OddPathCut
import Mathlib.Tactic.TypeStar

/-!
# The third term and the path

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices. This file shows
that if `x₀` is adjacent to `x₂`, then `x₂` is adjacent to none of `p₂, …, pₙ`.

## Main results

* `not_adj_third_term_of_adj_first`: `x₂` misses `p₂, …, pₙ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
If `x₀` is adjacent to `x₂`, then `x₂` is adjacent to none of `p₂, …, pₙ`. -/
theorem not_adj_third_term_of_adj_first [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (h02 : G.Adj (x 0) (x 2)) :
    ∀ (i : ℕ), 2 ≤ i → ∀ (hi : i + 1 < P.length), ¬ G.Adj (x 2) (P[i]'(by omega)) := by
  classical
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hPA : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1 :=
    fun w hw => hA.1 (hPint w hw)
  obtain ⟨_, _, _, hpnnc⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y hyY hyz
    hY0 A hA hcex P hP hPint hPlen
  have hlast := not_adj_third_term_last_of_adj_first hG hws hHyp hP hPA hPlen h02 hpnnc
  have h21 : ¬ G.Adj (x 2) (x 1) := by
    intro he
    apply hws.not_vertexComplete 2 (by omega) (by omega)
    rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one]
    rintro a (rfl | rfl)
    · exact h02.symm
    · exact he
  intro i hi hiP hadj
  let k := Nat.findGreatest (fun j => ∃ hj : j < P.length, G.Adj (x 2) (P[j]'hj))
    (P.length - 1)
  have hspec : ∃ hk : k < P.length, G.Adj (x 2) (P[k]'hk) :=
    Nat.findGreatest_spec
      (P := fun j => ∃ hj : j < P.length, G.Adj (x 2) (P[j]'hj))
      (m := i) (n := P.length - 1) (by omega) ⟨by omega, hadj⟩
  obtain ⟨hkP, hkadj⟩ := hspec
  have hik : i ≤ k := Nat.le_findGreatest (by omega) ⟨by omega, hadj⟩
  have hk1 : k ≠ P.length - 1 := by
    intro he
    have helem : P[k]'hkP = P[P.length - 1]'(by omega) := hPnd.getElem_inj_iff.mpr he
    rw [helem, getElem_last_of_getLast? hPlast (by omega)] at hkadj
    exact h21 hkadj
  have hk2 : k ≠ P.length - 2 := by
    intro he
    have helem : P[k]'hkP = P[P.length - 2]'(by omega) := hPnd.getElem_inj_iff.mpr he
    exact hlast (helem ▸ hkadj)
  have hmax : ∀ (j : ℕ) (hj : j < P.length), k ≤ j →
      (G.Adj (x 2) (P[j]'hj) ↔ j = k) := by
    intro j hj hkj
    constructor
    · intro hjadj
      by_contra hne
      exact Nat.findGreatest_is_greatest
        (P := fun j => ∃ hj : j < P.length, G.Adj (x 2) (P[j]'hj))
        (n := P.length - 1) (k := j) (by omega)
        (by omega) ⟨hj, hjadj⟩
    · intro he
      subst j
      exact hkadj
  exact false_of_late_last_neighbour hG hws hHyp hcex hP hPA hPlen h02
    (by omega) (by omega) hmax

end PaperLib.PerfectGraph
