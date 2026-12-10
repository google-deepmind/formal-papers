/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.LocalWheel
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.RimPathInSubset
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The third term or a rim path

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z`, and let `A` be a good set of minimum size.
This file shows that either `x₂` is `Y₀`-complete and not adjacent to `y`, or `z` is `Y`-complete
and a path from `x₀` to `x₁` through `A` carries two `Y₀`-complete edges.

## Main results

* `third_term_complete_or_rim_path`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Then either `x₂` is `Y₀`-complete and
not adjacent to `y`, or `z` is `Y`-complete and there is a path from `x₀` to `x₁` with interior in
`A` that contains at least two `Y₀`-complete edges. -/
theorem third_term_complete_or_rim_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A) :
    (VertexComplete G (x 2) (Y \ {y}) ∧ ¬ G.Adj (x 2) y) ∨
    (VertexComplete G z Y ∧
      ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧
        (∀ w ∈ interior P, w ∈ A) ∧
        2 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧
              EdgeComplete G (Y \ {y}) u v}.ncard) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, hYx2, hYnb⟩ := hHyp
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  by_cases hx2c : VertexComplete G (x 2) (Y \ {y})
  · left
    refine ⟨hx2c, ?_⟩
    intro hx2y
    apply hYx2
    intro w hwY
    by_cases hwy : w = y
    · simpa [hwy] using hx2y
    · exact hx2c w ⟨hwY, by simpa using hwy⟩
  · right
    have hY0ne : (Y \ {y}).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hx2c
      rw [hne]
      intro w hw
      exact absurd hw (Set.notMem_empty w)
    have hY0anti : AnticonnectedSet G (Y \ {y}) := by
      rcases hY0 with he | ha
      · exact (Set.nonempty_iff_ne_empty.mp hY0ne he).elim
      · exact ha
    have hcard : (Y \ {y}).ncard < Y.ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hyY]
      have hpos : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y, hyY⟩
      omega
    have hHyp0 : HeightTwoHypothesis G z A₀ x (Y \ {y}) := by
      refine ⟨?_, hY0anti, ?_, ?_, hx2c, ?_⟩
      · intro w hw
        exact hYsub w hw.1
      · intro w hw
        exact hYx0 w hw.1
      · intro w hw
        exact hYx1 w hw.1
      · intro w hw hn2
        exact hYnb w hw.1 hn2
    have hcon0 : HeightTwoConclusion G z A₀ x (Y \ {y}) := ih.1 _ hcard hHyp0
    have hzY : VertexComplete G z Y := by
      intro w hwY
      by_cases hwy : w = y
      · simpa [hwy] using hyz.symm
      · exact hcon0.1 w ⟨hwY, by simpa using hwy⟩
    refine ⟨hzY, ?_⟩
    have hlocal := exists_local_wheel_of_induction
      G hG z A₀ hframe x hws Y hHyp ih y hyY hY0anti A hA hx2c
    exact exists_rim_path_of_inductive_wheel
      G hBerge z A₀ x hws Y y A hA
      (fun w hw => hYx0 w hw.1)
      (fun w hw => hYx1 w hw.1) ⟨hcon0.1, hlocal⟩

end PaperLib.PerfectGraph
