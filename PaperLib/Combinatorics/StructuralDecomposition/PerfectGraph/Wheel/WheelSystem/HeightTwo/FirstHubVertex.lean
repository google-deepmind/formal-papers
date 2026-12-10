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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.NonCutVertices
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hub vertex adjacent to `z`

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. This file finds `y ∈ Y` adjacent to `z` with a neighbour in `A₁`, such
that `Y \ {y}` is empty or anticonnected.

## Main results

* `exists_hub_vertex_adj_z`: the vertex `y`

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
also inside induced subgraphs. Then some `y ∈ Y` is adjacent to `z` and has a neighbour in `A₁`, and
`Y \ {y}` is empty or anticonnected. -/
theorem exists_hub_vertex_adj_z [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V)
    (x : ℕ → V)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard) :
    ∃ y ∈ Y, G.Adj y z ∧ (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧
      (Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y})) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hYsub, hYanti, hx0, hx1, hx2, hnb⟩ := hHyp
  have hAY : ∀ w ∈ Y, ¬ G.Adj w (x 2) → ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj w a :=
    fun w hw hnw => (hnb w hw hnw).1
  -- Since `x₂` is not `Y`-complete, some `ystar ∈ Y` is nonadjacent to `x₂`.
  obtain ⟨ystar, hystarY, hystar2⟩ :=
    exists_nonneighbour_x2 (A₀ := A₀) ⟨hYsub, hYanti, hx0, hx1, hx2, hnb⟩
  by_cases hsub : Y.Subsingleton
  · -- When `Y` is a singleton, `ystar` is its only vertex.
    refine ⟨ystar, hystarY, (hnb ystar hystarY hystar2).2, hAY ystar hystarY hystar2, Or.inl ?_⟩
    ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun hw => hsub hw hystarY
  · -- When `|Y| > 1`, pick two distinct non-anticut vertices `y1, y2 ∈ Y`.
    obtain ⟨y1, hy1, y2, hy2, hne, hanti1, hanti2⟩ :=
      exists_two_nonanticut hYanti hsub
    by_cases hc1 : ¬ G.Adj y1 (x 2)
    · exact ⟨y1, hy1, (hnb y1 hy1 hc1).2, hAY y1 hy1 hc1, Or.inr hanti1⟩
    by_cases hc2 : ¬ G.Adj y2 (x 2)
    · exact ⟨y2, hy2, (hnb y2 hy2 hc2).2, hAY y2 hy2 hc2, Or.inr hanti2⟩
    -- Both `y1` and `y2` are adjacent to `x₂`, so `ystar ∉ {y1, y2}` and `x₂` is not
    -- `Y \ {y2}`-complete. Apply the induction hypothesis to `Y \ {y2}`.
    push Not at hc1 hc2
    have hstar1 : ystar ≠ y1 := fun h => hystar2 (h ▸ hc1)
    have hstar2 : ystar ≠ y2 := fun h => hystar2 (h ▸ hc2)
    set Y' : Set V := Y \ {y2} with hY'
    have hstarY' : ystar ∈ Y' := ⟨hystarY, hstar2⟩
    have hY'sub : Y' ⊆ Y := fun w hw => hw.1
    have hcard : Y'.ncard < Y.ncard := by
      have h1 : Y'.ncard = Y.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hy2
      have h2 : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y2, hy2⟩
      omega
    have hHyp' : HeightTwoHypothesis G z A₀ x Y' :=
      ⟨fun w hw => hYsub w (hY'sub hw), hanti2,
        fun w hw => hx0 w (hY'sub hw), fun w hw => hx1 w (hY'sub hw),
        fun hcon => hystar2 (hcon ystar hstarY').symm,
        fun w hw hw2 => hnb w (hY'sub hw) hw2⟩
    obtain ⟨hzY', C, hwheel, -, -, -, hCsub⟩ := ih.1 Y' hcard hHyp'
    have hy1Y' : y1 ∈ Y' := ⟨hy1, fun h => hne (h ▸ rfl)⟩
    refine ⟨y1, hy1, (hzY' y1 hy1Y').symm, ?_, Or.inr hanti1⟩
    obtain ⟨a, haA1, haW⟩ :=
      exists_complete_mem_wheelSystemA_one (A₀ := A₀) (x := x) hwheel hCsub
    exact ⟨a, haA1, (haW y1 hy1Y').symm⟩

end PaperLib.PerfectGraph
