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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.AdjacentCase.FirstNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.AdjacentCase.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.Antihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermPath.MissesLaterVertices
import Mathlib.Tactic.TypeStar

/-!
# Shared path neighbours when `x₀x₂` is an edge

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices. Suppose `x₂` is
`Y₀`-complete, or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior
vertices. This file shows that if `x₀` is adjacent to `x₂`, then `x₂` and `y` do not both have
neighbours among `p₁, …, pₙ`.

## Main results

* `not_both_adj_path_interior_of_adj_first`: the one-sided result

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Rules out the case where `x₂` is `Y \ {y}`-complete by building an antihole from `p₁` to `y`
that meets the shorter hole `z :: x₂ :: P.drop 1` in three vertices. -/
private theorem false_of_adj_first_complete_case [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y A : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hP5 : 5 ≤ P.length)
    (hzP : z ∉ P) (hx2P : x 2 ∉ P) (hYdisj : ∀ w ∈ P, w ∉ Y)
    (hx21 : ¬ G.Adj (x 2) (x 1)) (hx1 : G.Adj (x 2) (P[1]'(by omega)))
    (hxonly : ∀ i (hi : i < P.length), 1 ≤ i → i + 1 < P.length →
      G.Adj (x 2) (P[i]'hi) → i = 1)
    (hp1nc : ¬ VertexComplete G (P[1]'(by omega)) Y)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hyI : ∃ w ∈ interior P, G.Adj y w) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  obtain ⟨hYsub, hYanti, hYx0, hYx1, hYx2, _⟩ := hHyp
  obtain ⟨_, _, _, hyx2⟩ := hYsub y hyY
  have hx2y : ¬ G.Adj (x 2) y := by
    intro hxy
    refine hYx2 fun w hw => ?_
    by_cases hwy : w = y
    · simpa only [hwy] using hxy
    · exact hx2c w ⟨hw, hwy⟩
  have hyp1 : G.Adj y (P[1]'(by omega)) :=
    adj_second_of_first_neighbour hBerge hP (by omega) hzP hx2P
      (fun h => hYdisj y h hyY) (fun w hw => wheelSystemA_no_z w (hAsub (hPint w hw)))
      (hws.adj 2 le_rfl) hyz.symm (hYx0 y hyY).symm hx2y hx1 hxonly hyI
  have hp1nc0 : ¬ VertexComplete G (P[1]'(by omega)) (Y \ {y}) := by
    intro hc
    refine hp1nc fun w hw => ?_
    by_cases hwy : w = y
    · simpa only [hwy] using hyp1.symm
    · exact hc w ⟨hw, hwy⟩
  obtain ⟨Q, hQ, hQI⟩ := exists_antipath_to_removed_vertex hYanti hyY
    hp1nc0
  have hxcut : ∀ k (hk : k < P.length), 1 ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = 1) := by
    intro k hk hk1
    constructor
    · intro h
      by_cases hklast : k = P.length - 1
      · have hlast := getElem_last_of_getLast? hP.2.2 (by omega)
        subst k; rw [hlast] at h; exact (hx21 h).elim
      · exact hxonly k hk hk1 (by omega) h
    · rintro rfl; exact hx1
  have hC1 : IsHoleList G (z :: x 2 :: P.drop 1) :=
    isHoleList_cons_cons_drop hP hPint (fun w hw => wheelSystemA_no_z w (hAsub hw))
      (hws.adj 1 (by omega))
      (hws.adj 2 le_rfl) hzP hx2P (by omega) (by omega) hxcut
  have hp1b : ¬ G.Adj (P[1]'(by omega)) (x 1) := by
    rw [← getElem_last_of_getLast? hP.2.2 (by omega)]
    exact path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
  have hp1I := getElem_mem_interior hP.1 (by omega : 1 < P.length) (by omega) (by omega)
  apply false_of_antihole_extension hF6 hQ hQI hyp1.symm hx1.symm
    (hYx1 y hyY).symm (fun h => hx2y h.symm) hx21 hp1b hyx2
    (fun h => by have := hws.inj 2 le_rfl 1 (by omega) h; omega)
    ((mem_interior_iff_of_pathFrom hP).mp hp1I).2.2 hx2c
    (fun w hw => hYx1 w hw.1) hC1
    (by simp only [holeLength, List.length_cons, List.length_drop]; omega)
  · simp only [List.mem_cons]
    exact Or.inr (Or.inr (by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp only [List.length_drop]; omega, by simp⟩))
  · simp
  · simp only [List.mem_cons]
    right; right
    rw [List.mem_iff_getElem]
    refine ⟨P.length - 2, by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have he : 1 + (P.length - 2) = P.length - 1 := by omega
    simpa only [he] using getElem_last_of_getLast? hP.2.2 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A` and at least three vertices.
Suppose `x₂` is `Y₀`-complete, or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. If `x₀` is adjacent to `x₂`, then `x₂` and `y` do not both have neighbours among
`p₁, …, pₙ`. -/
theorem not_both_adj_path_interior_of_adj_first [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z :
    V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (h02 : G.Adj (x 0) (x 2)) :
    ¬ ((∃ w ∈ interior P, G.Adj (x 2) w) ∧ (∃ w ∈ interior P, G.Adj y w)) := by
  have := Fintype.ofFinite V
  classical
  intro hboth
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hYsub, hYanti, hYx0, _, hYx2, _⟩ := hHyp
  obtain ⟨hzP, hx2P, hC, hP5⟩ := rim_path_facts hBerge hws hA.1 hP hPint hPlen
  have hYdisj := not_mem_hub_of_mem_path hHyp hA.1 hP hPint
  have h5 := not_adj_third_term_of_adj_first G hG z A₀ x hws Y hHyp ih y hyY hyz hY0
    A hA hcex P hP hPint hPlen h02
  obtain ⟨_, _, hp1nc', _⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y hyY hyz
    hY0 A hA hcex P hP hPint hPlen
  have hx21 : ¬ G.Adj (x 2) (x 1) := by
    intro h21
    apply hws.not_vertexComplete 2 (by omega) le_rfl
    rw [show (2 : ℕ) - 1 = 1 by omega, wheelSystemX_one_eq_pair]
    rintro v (rfl | rfl)
    · exact h02.symm
    · exact h21
  have hxonly : ∀ i (hi : i < P.length), 1 ≤ i → i + 1 < P.length →
      G.Adj (x 2) (P[i]'hi) → i = 1 := by
    intro i hi hi1 hin hadj
    by_contra h
    exact h5 i (by omega) hin hadj
  have hx1 : G.Adj (x 2) (P[1]'(by omega)) := by
    obtain ⟨w, hw, hadj⟩ := hboth.1
    obtain ⟨i, hi, hi1, hin, hwi⟩ := exists_getElem_of_mem_interior hP.1 hw
    have he := hxonly i hi hi1 (by omega) (by rwa [hwi])
    subst i; rwa [hwi]
  have hp1nc : ¬ VertexComplete G (P[1]'(by omega)) Y := by
    intro hc
    refine hp1nc' fun w hw => ?_
    rcases hw with hw | rfl
    · exact hc w hw
    · exact hx1.symm
  by_cases hx2c : VertexComplete G (x 2) (Y \ {y})
  · exact false_of_adj_first_complete_case hG hws hHyp hA.1 hyY hyz hP hPint hP5 hzP hx2P hYdisj
      hx21 hx1 hxonly hp1nc hx2c hboth.2
  · obtain ⟨_, c, hcI, _, _, _, hc0, _⟩ := hchoice.resolve_left hx2c
    have hzY := vertexComplete_z_of_not_complete hHyp ih hyY hyz hY0 hx2c
    apply false_of_hat_or_leap hBerge (anticonnectedSet_union_singleton hYanti hYx2) hP hC hP5
    · rintro w hw (hwY | rfl)
      · rcases List.mem_cons.mp hw with he | hwP
        · exact (hYsub w hwY).1 he
        · exact hYdisj w hwP hwY
      · rcases List.mem_cons.mp hw with he | hmem
        · exact (hws.notMem_and_ne 2 le_rfl).2 he
        · exact hx2P hmem
    · exact hws.adj 0 (by omega)
    · rintro w (hw | rfl)
      · exact hzY w hw
      · exact hws.adj 2 le_rfl
    · rintro w (hw | rfl)
      · exact hYx0 w hw
      · exact h02
    · intro w hw hwS
      rcases List.mem_cons.mp hw with rfl | hwP
      · exact Or.inl rfl
      by_cases hw0 : w = x 0
      · exact Or.inr hw0
      by_cases hw1 : w = x 1
      · exact (hx21 (hw1 ▸ (hwS (x 2) (Or.inr rfl)).symm)).elim
      have hwI := (mem_interior_iff_of_pathFrom hP).mpr ⟨hwP, hw0, hw1⟩
      obtain ⟨i, hi, hi1, hin, hiw⟩ := exists_getElem_of_mem_interior hP.1 hwI
      have he := hxonly i hi hi1 (by omega) (by rw [hiw]; exact (hwS _ (Or.inr rfl)).symm)
      subst i
      exact (hp1nc (by rw [hiw]; exact fun v hv => hwS v (Or.inl hv))).elim
    · rintro w (hw | rfl)
      · by_cases hwy : w = y
        · simpa only [hwy] using hboth.2
        · exact ⟨c, hcI, (hc0 w ⟨hw, hwy⟩).symm⟩
      · exact hboth.1

end PaperLib.PerfectGraph
