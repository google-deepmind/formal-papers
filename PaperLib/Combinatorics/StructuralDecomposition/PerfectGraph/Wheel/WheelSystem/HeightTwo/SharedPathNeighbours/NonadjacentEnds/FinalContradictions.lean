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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.CaughtTriangle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.LongPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The two final contradictions

Once the facts about `p₁` and `pₙ` are known, this file finishes the two cases of shared path
neighbours. If `x₂` is `Y₀`-complete, the connected set `Y ∪ {p₁, pₙ}` catches the triangle `{x₀,
x₁, x₂}` in the complement, which is impossible. Otherwise three antipaths form a long prism in the
complement.

## Main results

* `false_of_complete_case_ends`: the case where `x₂` is `Y₀`-complete
* `false_of_wheel_case_ends`: the other case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The four end-to-interior incidences of `x₀-p₁-⋯-pₙ-x₁`. -/
private theorem endpoint_facts {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hP5 : 5 ≤ P.length) :
    G.Adj (P[1]'(by omega)) a ∧ G.Adj (P[P.length - 2]'(by omega)) b ∧
    ¬ G.Adj (P[1]'(by omega)) b ∧ ¬ G.Adj (P[P.length - 2]'(by omega)) a ∧
    (P[1]'(by omega)) ≠ (P[P.length - 2]'(by omega)) := by
  have h0 := getElem_zero_of_head? hP.2.1 (by omega)
  have hN := getElem_last_of_getLast? hP.2.2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]
    exact (path_adj_iff hP.1 (by omega) (by omega)).mpr (by omega)
  · rw [← hN]
    exact (path_adj_iff hP.1 (by omega) (by omega)).mpr (by omega)
  · rw [← hN]
    exact path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
  · rw [← h0]
    exact path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
  · exact path_ne_of_ne_index hP.1 (by omega) (by omega) (by omega)

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `x₂` is `Y₀`-complete and adjacent to none
of `y`, `x₀` and `x₁`. If `p₁` and `pₙ` are both adjacent to `x₂` and to `y`, and neither is
`Y`-complete, then we get a contradiction. -/
theorem false_of_complete_case_ends [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y A : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) (hA : A ⊆ wheelSystemA G z A₀ x 1)
    {y : V} (hyY : y ∈ Y) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ A) (hP5 : 5 ≤ P.length)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx2y : ¬ G.Adj (x 2) y)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hp1x : G.Adj (P[1]'(by omega)) (x 2))
    (hpnx : G.Adj (P[P.length - 2]'(by omega)) (x 2))
    (hpny : G.Adj (P[P.length - 2]'(by omega)) y)
    (hp1nc : ¬ VertexComplete G (P[1]'(by omega)) Y)
    (hpnnc : ¬ VertexComplete G (P[P.length - 2]'(by omega)) Y) : False := by
  classical
  have := Fintype.ofFinite V
  have ⟨hYsub, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  set p := P[1]'(by omega)
  set q := P[P.length - 2]'(by omega)
  have hpI : p ∈ interior P := getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
  have hqI : q ∈ interior P := getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
  obtain ⟨hp0, hq1, hpn1, hqn0, hpq⟩ := endpoint_facts hP hP5
  have hYout := not_mem_hub_of_mem_path hHyp hA hP hPI
  have hpY : p ∉ Y := hYout p (interior_subset hpI)
  have hqY : q ∉ Y := hYout q (interior_subset hqI)
  have hpy : p ≠ y := fun he => hpY (he ▸ hyY)
  have hqy : q ≠ y := fun he => hqY (he ▸ hyY)
  have hpends := ((mem_interior_iff_of_pathFrom hP).mp hpI).2
  have hqends := ((mem_interior_iff_of_pathFrom hP).mp hqI).2
  let F : Set V := (Y ∪ {p}) ∪ {q}
  have hFconn : AnticonnectedSet G F :=
    anticonnectedSet_union_singleton
      (anticonnectedSet_union_singleton hYanti hp1nc)
      (fun h => hpnnc (fun v hv => h v (Or.inl hv)))
  have hdisj : Disjoint F ({x 0, x 1, x 2} : Set V) := by
    apply Set.disjoint_left.mpr
    intro v hv hvT
    have hv' : v ∈ Y ∨ v = p ∨ v = q :=
      by simpa only [F, Set.mem_union, Set.mem_singleton_iff, or_assoc] using hv
    rcases hv' with hvY | hv | hv
    · obtain ⟨_, hv0, hv1, hv2⟩ := hYsub v hvY
      rcases hvT with rfl | rfl | rfl
      · exact hv0 rfl
      · exact hv1 rfl
      · exact hv2 rfl
    · rw [hv] at hvT
      rcases hvT with hv0 | hv1 | hv2
      · exact hpends.1 hv0
      · exact hpends.2 hv1
      · exact hp1x.ne hv2
    · rw [hv] at hvT
      rcases hvT with hv0 | hv1 | hv2
      · exact hqends.1 hv0
      · exact hqends.2 hv1
      · exact hpnx.ne hv2
  have hxne : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := by
    intro i hi j hj hij heq
    exact hij (hws.inj i hi j hj heq)
  obtain ⟨_, _, _, hyx2⟩ := hYsub y hyY
  have hqycomp : Gᶜ.Adj q y := unique_neighbours_adjacent
    (inF7_compl.mpr hG)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 0 (by omega) 1 (by omega) (by omega),
        x0_not_adj_x1 hws⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 0 (by omega) 2 le_rfl (by omega), fun h =>
        hx20 h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 1 (by omega) 2 le_rfl (by omega), fun h =>
        hx21 h.symm⟩)
    hFconn hdisj (Or.inr rfl) (Or.inl (Or.inr rfl)) (Or.inl (Or.inl hyY))
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hqends.1.symm, fun h => hqn0 h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hpends.2.symm, fun h => hpn1 h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hyx2.symm, hx2y⟩)
    (by
      intro v hv hadj
      have hn := ((SimpleGraph.compl_adj G _ _).mp hadj).2
      have hv' : v ∈ Y ∨ v = p ∨ v = q :=
        by simpa only [F, Set.mem_union, Set.mem_singleton_iff, or_assoc] using hv
      rcases hv' with hv | hv | hv
      · exact (hn (hYx0 v hv)).elim
      · exact (hn (hv ▸ hp0.symm)).elim
      · exact hv)
    (by
      intro v hv hadj
      have hn := ((SimpleGraph.compl_adj G _ _).mp hadj).2
      have hv' : v ∈ Y ∨ v = p ∨ v = q :=
        by simpa only [F, Set.mem_union, Set.mem_singleton_iff, or_assoc] using hv
      rcases hv' with hv | hv | hv
      · exact (hn (hYx1 v hv)).elim
      · exact hv
      · exact (hn (hv ▸ hq1.symm)).elim)
    (by
      intro v hv hadj
      have hn := ((SimpleGraph.compl_adj G _ _).mp hadj).2
      have hv' : v ∈ Y ∨ v = p ∨ v = q :=
        by simpa only [F, Set.mem_union, Set.mem_singleton_iff, or_assoc] using hv
      rcases hv' with hv | hv | hv
      · by_contra hvy
        exact hn (hx2c v ⟨hv, hvy⟩)
      · exact (hn (hv ▸ hp1x.symm)).elim
      · exact (hn (hv ▸ hpnx.symm)).elim)
    hpq.symm hqy hpy
  exact ((SimpleGraph.compl_adj G q y).mp hqycomp).2 hpny

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `x₂` is not `Y₀`-complete, is adjacent to
`y`, and is adjacent to neither `x₀` nor `x₁`. If `p₁` and `pₙ` are both adjacent to `x₂`, both
`Y₀`-complete, and both nonadjacent to `y`, then we get a contradiction. -/
theorem false_of_wheel_case_ends [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1)) (hP5 : 5 ≤ P.length)
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hp1x : G.Adj (P[1]'(by omega)) (x 2))
    (hpnx : G.Adj (P[P.length - 2]'(by omega)) (x 2))
    (hp1y : ¬ G.Adj (P[1]'(by omega)) y)
    (hpny : ¬ G.Adj (P[P.length - 2]'(by omega)) y)
    (hp1c : VertexComplete G (P[1]'(by omega)) (Y \ {y}))
    (hpnc : VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}))
    (hyx : G.Adj y (x 2)) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hYsub, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  have hx2Y : x 2 ∉ Y := fun h => (hYsub _ h).2.2.2 rfl
  obtain ⟨Q, hQ, hQI⟩ := exists_antipath_to_removed_vertex hYanti hyY hx2nc
  obtain ⟨hp0, hq1, hpn1, hqn0, hpq⟩ := endpoint_facts hP hP5
  have hpI := getElem_mem_interior hP.1 (by omega : 1 < P.length) (by omega) (by omega)
  have hqI := getElem_mem_interior hP.1
    (by omega : P.length - 2 < P.length) (by omega) (by omega)
  have hpends := ((mem_interior_iff_of_pathFrom hP).mp hpI).2
  have hqends := ((mem_interior_iff_of_pathFrom hP).mp hqI).2
  have hpqna : ¬ G.Adj (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
    path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
  have hpyne : (P[1]'(by omega)) ≠ y := by
    intro he
    have hh : G.Adj (P[1]'(by omega)) (x 1) := he ▸ (hYx1 y hyY).symm
    exact hpn1 hh
  have hqyne : (P[P.length - 2]'(by omega)) ≠ y := by
    intro he
    have hh : G.Adj (P[P.length - 2]'(by omega)) (x 0) := he ▸ (hYx0 y hyY).symm
    exact hqn0 hh
  have hxne : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := by
    intro i hi j hj hij heq
    exact hij (hws.inj i hi j hj heq)
  exact false_of_complement_long_prism hG (isPathFrom_reverse hQ)
    (fun v hv => hQI v (mem_interior_reverse.mp hv)) hp1c hpnc
    (fun v hv => hYx0 v hv.1) (fun v hv => hYx1 v hv.1)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hpq, hpqna⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hpyne, hp1y⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hqyne, hpny⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 1 (by omega) 0 (by omega) (by omega),
      fun h => x0_not_adj_x1 hws h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 1 (by omega) 2 le_rfl (by omega), fun h =>
        hx21 h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hxne 0 (by omega) 2 le_rfl (by omega), fun h =>
        hx20 h.symm⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hpends.2, hpn1⟩)
    ((SimpleGraph.compl_adj G _ _).mpr ⟨hqends.1, hqn0⟩)
    hp0 hp1x hq1 hpnx (hYx1 y hyY) (hYx0 y hyY) hyx

end PaperLib.PerfectGraph
