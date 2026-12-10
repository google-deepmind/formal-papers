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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.Antihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.LastNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.UniqueCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar

/-!
# The vertex `pₙ`

This file proves the facts about `pₙ` used in the two final contradictions. In both cases `x₂` is
adjacent to `pₙ`. If `x₂` is `Y₀`-complete, then `pₙ` is adjacent to `y`. Otherwise `pₙ` is
`Y₀`-complete and not adjacent to `y`, and `y` is adjacent to `x₂`. It also has two facts about
reversing a path.

## Main results

* `penultimate_adj_of_complete_case`: the case where `x₂` is `Y₀`-complete
* `penultimate_facts_of_wheel_case`: the other case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Finds the largest interior index `i` of `P` whose vertex is adjacent to `u`, given that `u`
misses the end `b` and has some interior neighbour on `P`. -/
private theorem last_neighbour {G : SimpleGraph V} {P : List V} {a b u : V}
    (hP : IsPathFrom G P a b) (hub : ¬ G.Adj u b)
    (hnb : ∃ w ∈ interior P, G.Adj u w) :
    ∃ (i : ℕ) (hi : i + 1 < P.length), 0 < i ∧ G.Adj u (P[i]'(by omega)) ∧
      ∀ k (hk : k < P.length), i ≤ k → (G.Adj u (P[k]'hk) ↔ k = i) := by
  classical
  obtain ⟨w, hw, huw⟩ := hnb
  obtain ⟨j, hj, hj1, hjn, hjw⟩ := exists_getElem_of_mem_interior hP.1 hw
  let pred := fun k => ∃ hk : k + 1 < P.length, 0 < k ∧ G.Adj u (P[k]'(by omega))
  have hpred : pred j := ⟨by omega, by omega, by rwa [hjw]⟩
  have hspec := Nat.findGreatest_spec (P := pred) (by omega : j ≤ P.length - 2) hpred
  obtain ⟨hi, hi0, hiadj⟩ := hspec
  refine ⟨Nat.findGreatest pred (P.length - 2), hi, hi0, hiadj, ?_⟩
  intro k hk hik
  constructor
  · intro hadj
    by_cases hki : k = Nat.findGreatest pred (P.length - 2)
    · exact hki
    by_cases hkl : k = P.length - 1
    · have hlast := getElem_last_of_getLast? hP.2.2 (by omega)
      subst k
      rw [hlast] at hadj
      exact (hub hadj).elim
    · exact (Nat.findGreatest_is_greatest (P := pred) (n := P.length - 2)
        (by omega) (by omega) ⟨by omega, by omega, hadj⟩).elim
  · rintro rfl
    exact hiadj

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `x₂` is `Y₀`-complete and adjacent to none
of `y`, `x₀` and `x₁`, and that `x₂` and `y` both have neighbours in the interior of `P`. Assume the
conclusions of the step on complete rim vertices. Then `pₙ` is adjacent to `x₂` and to `y`. -/
theorem penultimate_adj_of_complete_case [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hyz : G.Adj y z) (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx2y : ¬ G.Adj (x 2) y)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hfirst : (∃ w ∈ interior P, VertexComplete G w (Y ∪ {x 2})) → VertexComplete G z Y)
    (hno : VertexComplete G z Y → ∀ k (hk : k + 1 < P.length),
      ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hboth : (∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) :
    G.Adj (P[P.length - 2]'(by omega)) (x 2) ∧ G.Adj (P[P.length - 2]'(by omega)) y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hin, hi, hxI, hlast⟩ := last_neighbour hP hx21 hboth.1
  have hyI := adj_last_neighbour_of_complete_case hG hws hHyp hyY hyz
    hY0 hP hPI hP5 hx2c hx2y hx20 hx21 hno hboth.2 hi hin hxI hlast
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, hYanti, _, hYx1, hYx2, _⟩ := hHyp
  obtain ⟨hzP, hx2P, _, _⟩ := rim_path_facts hBerge hws Set.Subset.rfl
    hP hPI (by omega)
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hpiI := getElem_mem_interior hP.1 (by omega : i < P.length) hi hin
  have hpiP := interior_subset hpiI
  have hC1 : IsHoleList G (z :: x 2 :: P.drop i) :=
    isHoleList_cons_cons_drop hP hPI (fun w hw => wheelSystemA_no_z w hw)
      (hws.adj 1 (by omega))
      (hws.adj 2 le_rfl) hzP hx2P hi (by omega) hlast
  have hpiC : (P[i]'(by omega)) ∈ z :: x 2 :: P.drop i := by
    simp only [List.mem_cons]
    right; right
    rw [List.mem_iff_getElem]
    exact ⟨0, by rw [List.length_drop]; omega, by simp⟩
  have hbC : x 1 ∈ z :: x 2 :: P.drop i := by
    simp only [List.mem_cons]
    right; right
    rw [List.mem_iff_getElem]
    refine ⟨P.length - 1 - i, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have he : i + (P.length - 1 - i) = P.length - 1 := by omega
    simpa only [he] using getElem_last_of_getLast? hP.2.2 (by omega)
  have hinend : i = P.length - 2 := by
    by_contra hine
    have hClen : 4 < holeLength (z :: x 2 :: P.drop i) := by
      simp only [holeLength, List.length_cons, List.length_drop]
      omega
    have hpic : VertexComplete G (P[i]'(by omega)) Y := by
      by_contra hpinc
      have hpinc0 : ¬ VertexComplete G (P[i]'(by omega)) (Y \ {y}) := by
        intro hc
        apply hpinc
        intro v hv
        by_cases hvy : v = y
        · simpa only [hvy] using hyI.symm
        · exact hc v ⟨hv, hvy⟩
      obtain ⟨Q, hQ, hQI⟩ := exists_antipath_to_removed_vertex hYanti hyY
        hpinc0
      have hpib : ¬ G.Adj (P[i]'(by omega)) (x 1) := by
        rw [← getElem_last_of_getLast? hP.2.2 (by omega)]
        exact path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
      have ⟨_, _, _, hyne2⟩ := hYsub y hyY
      exact false_of_antihole_extension hF6 hQ hQI hyI.symm hxI.symm
        (hYx1 y hyY).symm (fun h => hx2y h.symm) hx21 hpib hyne2
        (fun h => by have := hws.inj 2 le_rfl 1 (by omega) h; omega)
        ((mem_interior_iff_of_pathFrom hP).mp hpiI).2.2 hx2c
        (fun v hv => hYx1 v hv.1) hC1 hClen hpiC (by simp) hbC
    have hzY : VertexComplete G z Y := hfirst ⟨_, hpiI, by
      intro v hv
      rcases hv with hv | rfl
      · exact hpic v hv
      · exact hxI.symm⟩
    have hCY : ∀ w ∈ z :: x 2 :: P.drop i, w ∉ Y := by
      intro w hw hwY
      have ⟨hwz, _, _, hwx2⟩ := hYsub w hwY
      rcases List.mem_cons.mp hw with hw | hw
      · exact hwz hw
      rcases List.mem_cons.mp hw with hw | hw
      · exact hwx2 hw
      · exact hYout w (List.mem_of_mem_drop hw) hwY
    have hclass := complete_vertices_of_shorter_hole hBerge hYanti hP hi hin
      hC1 hCY hzY hYx1 hYx2 (hws.adj 1 (by omega))
      (fun w hw => wheelSystemA_no_z w (hPI w hw)) (hno hzY) _ hpiC hpic
    rcases hclass with hpiz | hpib
    · exact hzP (hpiz ▸ hpiP)
    · exact ((mem_interior_iff_of_pathFrom hP).mp hpiI).2.2 hpib
  subst i
  exact ⟨hxI.symm, hyI.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `z-P` is the rim of a wheel with hub `Y₀`,
`x₂` is not `Y₀`-complete and is adjacent to neither `x₀` nor `x₁`, `z` is `Y`-complete, and `P` has
no `Y`-complete edge. If `x₂` and `y` both have neighbours in the interior of `P`, then `pₙ` is
adjacent to `x₂`, is `Y₀`-complete and is not adjacent to `y`, and `y` is adjacent to `x₂`. -/
theorem penultimate_facts_of_wheel_case [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hyz : G.Adj y z) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length) (hW : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hzY : VertexComplete G z Y)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hboth : (∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) :
    G.Adj (P[P.length - 2]'(by omega)) (x 2) ∧
    VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}) ∧
    ¬ G.Adj (P[P.length - 2]'(by omega)) y ∧ G.Adj y (x 2) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  obtain ⟨i, hin, hi, hxI, hlast⟩ := last_neighbour hP hx21 hboth.1
  obtain ⟨hiend, hpc, hyx⟩ := last_neighbour_eq_last_of_wheel_case hG hws hHyp hyY
    hyz hP hPI hP5 hW hx2nc hx20 hx21 hzY hno hboth.2 hi hin hxI hlast
  subst i
  refine ⟨hxI.symm, hpc, ?_, hyx⟩
  intro hpny
  apply hno (P.length - 2) (by omega)
  refine ⟨path_adj_succ hP.1 (by omega), ?_, ?_⟩
  · intro v hv
    by_cases hvy : v = y
    · simpa only [hvy] using hpny
    · exact hpc v ⟨hv, hvy⟩
  · have hidx : (P.length - 2) + 1 = P.length - 1 := by omega
    have he : (P[(P.length - 2) + 1]'(by omega)) = x 1 := by
      simpa only [hidx] using getElem_last_of_getLast? hP.2.2 (by omega)
    rw [he]
    exact hYx1

omit [Fintype V] [DecidableEq V] in
/-- The second to last entry of the reverse of a list with at least three entries is its second
entry. -/
theorem penultimate_reverse (P : List V) (hP : 3 ≤ P.length) :
    (P.reverse[P.reverse.length - 2]'(by rw [List.length_reverse]; omega)) = (P[1]'(by omega)) := by
  simp only [List.getElem_reverse, List.length_reverse]
  congr 1
  omega

omit [DecidableEq V] [Fintype V] in
/-- If no two consecutive vertices of a path form a `Y`-complete edge, the same holds for the
reversed path. -/
theorem no_edge_reverse [Finite V] {G : SimpleGraph V} {Y : Set V} {P : List V}
    (hP : IsPathList G P)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk)) :
    ∀ k (hk : k + 1 < P.reverse.length),
      ¬ EdgeComplete G Y (P.reverse[k]'(by omega)) (P.reverse[k+1]'hk) := by
  classical
  have := Fintype.ofFinite V
  intro k hk hE
  exact not_edgeComplete_of_no_consecutive hP hno _
    (List.mem_reverse.mp (List.getElem_mem (by omega))) _
    (List.mem_reverse.mp (List.getElem_mem hk)) hE

end PaperLib.PerfectGraph
