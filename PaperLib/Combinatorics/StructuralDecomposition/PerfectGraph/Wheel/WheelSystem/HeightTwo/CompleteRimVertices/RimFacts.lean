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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.Antihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimHole
import Mathlib.Tactic.TypeStar

/-!
# Complete vertices on the rim

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices. This file
relates complete vertices of `P` to `z`. If some `pᵢ` is `Y ∪ {x₂}`-complete, then `z` is
`Y`-complete. If `z` is `Y`-complete, then no edge of `P` is `Y`-complete. Neither `p₁` nor `pₙ` is
`Y ∪ {x₂}`-complete.

## Main results

* `rim_path_complete_vertices`: the three facts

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
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
If some internal vertex of `P` is `Y ∪ {x₂}`-complete, then `z` is `Y`-complete. If `z` is
`Y`-complete, then no edge of `P` is `Y`-complete. Also neither `p₁` nor `pₙ` is `Y ∪
{x₂}`-complete. -/
theorem rim_path_complete_vertices [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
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
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length) :
    ((∃ w ∈ interior P, VertexComplete G w (Y ∪ {x 2})) → VertexComplete G z Y) ∧
    (VertexComplete G z Y →
      ∀ (i : ℕ) (hi : i + 1 < P.length),
        ¬ EdgeComplete G Y (P[i]'(by omega)) (P[i + 1]'hi)) ∧
    ¬ VertexComplete G (P[1]'(by omega)) (Y ∪ {x 2}) ∧
    ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {x 2}) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨_, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hPl, hPhead, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hPA : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1 :=
    fun w hw => hA.1 (hPint w hw)
  have hfirst : (∃ w ∈ interior P, VertexComplete G w (Y ∪ {x 2})) →
      VertexComplete G z Y := by
    rintro ⟨w, hw, hwc⟩
    exact vertexComplete_z_of_interior_complete hG hws hHyp ih hyY hyz hY0
      hP hPA hPlen hw hwc
  have hsecond : VertexComplete G z Y →
      ∀ (i : ℕ) (hi : i + 1 < P.length),
        ¬ EdgeComplete G Y (P[i]'(by omega)) (P[i + 1]'hi) := by
    intro hz i hi he
    exact hcex (heightTwoConclusion_of_completeEdge hBerge hws hHyp hz hP hPA hPlen
      (List.getElem_mem (by omega)) (List.getElem_mem hi) he)
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · intro hc
    have hi := getElem_mem_interior hPl (k := 1) (by omega) (by omega) (by omega)
    have hz := hfirst ⟨_, hi, hc⟩
    apply hsecond hz 0 (by omega)
    refine ⟨path_adj_succ hPl (by omega), ?_, fun w hw => hc w (Or.inl hw)⟩
    rw [getElem_zero_of_head? hPhead (by omega)]
    exact hYx0
  · intro hc
    have hi := getElem_mem_interior hPl (k := P.length - 2)
      (by omega) (by omega) (by omega)
    have hz := hfirst ⟨_, hi, hc⟩
    apply hsecond hz (P.length - 2) (by omega)
    refine ⟨path_adj_succ hPl (by omega), fun w hw => hc w (Or.inl hw), ?_⟩
    have he : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
      hPnd.getElem_inj_iff.mpr (by omega)
    rw [he, getElem_last_of_getLast? hPlast (by omega)]
    exact hYx1

end PaperLib.PerfectGraph
