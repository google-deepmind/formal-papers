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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.TypeStar

/-!
# Basic facts about the path

This file collects small facts used in both steps on shared path neighbours. The hole `z-P` has at
least six vertices, the hub misses `P`, and an antipath reaches `y` through `Y₀`. It also records
that `z` is `Y`-complete when `x₂` is not `Y₀`-complete, by the minimality of `|Y|`.

## Main results

* `rim_path_facts`: the hole `z-P`
* `vertexComplete_z_of_not_complete`: `z` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The vertex `z` does not lie in `A₁`. -/
private theorem z_not_mem_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) : z ∉ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  intro hz
  apply not_vertexComplete_of_mem_wheelSystemA z hz
  rw [wheelSystemX_one_eq_pair]
  intro w hw
  rcases hw with rfl | rfl
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- If `A ⊆ A₁`, then no vertex of `A` is adjacent to both `x₀` and `x₁`. -/
theorem not_adj_both_of_subset_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x
    : ℕ → V}
    {A : Set V} (hA : A ⊆ wheelSystemA G z A₀ x 1) :
    ∀ w ∈ A, ¬ (G.Adj w (x 0) ∧ G.Adj w (x 1)) := by
  classical
  have := Fintype.ofFinite V
  rintro w hw ⟨h0, h1⟩
  apply not_vertexComplete_of_mem_wheelSystemA w (hA hw)
  rw [wheelSystemX_one_eq_pair]
  intro v hv
  rcases hv with rfl | rfl
  · exact h0
  · exact h1

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `A ⊆ A₁`, and let `P` be a path from `x₀` to `x₁` with interior in `A` and
at least three vertices. Then `z` and `x₂` are not on `P`, `z-P` is a hole, and `P` has at least
five vertices. -/
theorem rim_path_facts [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hA : A ⊆ wheelSystemA G z A₀ x 1) {P : List V}
    (hP : IsPathFrom G P (x 0) (x 1)) (hPI : ∀ w ∈ interior P, w ∈ A)
    (hlen : 3 ≤ P.length) :
    z ∉ P ∧ x 2 ∉ P ∧ IsHoleList G (z :: P) ∧ 5 ≤ P.length := by
  classical
  have := Fintype.ofFinite V
  have hout : ∀ v, v ∉ A → v ≠ x 0 → v ≠ x 1 → v ∉ P := by
    intro v hv h0 h1 hvP
    exact hv (hPI v ((mem_interior_iff_of_pathFrom hP).mpr ⟨hvP, h0, h1⟩))
  have hzP : z ∉ P := hout z (fun h => z_not_mem_A1 hws (hA h))
    (hws.notMem_and_ne 0 (by omega)).2.symm (hws.notMem_and_ne 1 (by omega)).2.symm
  have hx2P : x 2 ∉ P := hout (x 2)
    (fun h => wheelSystemA_no_z _ (hA h) (hws.adj 2 le_rfl))
    (fun h => by have := hws.inj 2 le_rfl 0 (by omega) h; omega)
    (fun h => by have := hws.inj 2 le_rfl 1 (by omega) h; omega)
  have hC : IsHoleList G (z :: P) := isHoleList_of_path_add_vertex hP
    (by simp only [pathLength]; omega) (hws.adj 0 (by omega))
    (hws.adj 1 (by omega)) hzP
    (fun w hw => wheelSystemA_no_z w (hA (hPI w hw)))
  refine ⟨hzP, hx2P, hC, ?_⟩
  have heven := hG.even_of_isHoleList hC
  rw [Nat.even_iff] at heven
  simp only [holeLength, List.length_cons] at heven
  have hnot3 : P.length ≠ 3 := by
    intro h3
    have h0 := getElem_zero_of_head? hP.2.1 (by omega)
    have h1 := getElem_last_of_getLast? hP.2.2 (by omega)
    have ha0 : G.Adj (P[1]'(by omega)) (x 0) := by
      rw [← h0]
      exact (path_adj_iff hP.1 (by omega) (by omega)).mpr (by omega)
    have ha1 : G.Adj (P[1]'(by omega)) (x 1) := by
      rw [← h1]
      exact (path_adj_iff hP.1 (by omega) (by omega)).mpr (by omega)
    exact not_adj_both_of_subset_wheelSystemA hA _
      (hPI _ (getElem_mem_interior hP.1 (by omega) (by omega) (by omega)))
      ⟨ha0, ha1⟩
  omega

omit [DecidableEq V] [Fintype V] in
/-- If `Y` satisfies the hypotheses of the height-two theorem, `A ⊆ A₁`, and `P` is a path from `x₀`
to `x₁` with interior in `A`, then no vertex of `P` lies in `Y`. -/
theorem not_mem_hub_of_mem_path [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y A : Set V} (hH : HeightTwoHypothesis G z A₀ x Y) (hA : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ A) : ∀ w ∈ P, w ∉ Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hH
  intro w hw hwY
  obtain ⟨_, h0, h1, _⟩ := hYsub w hwY
  exact not_adj_both_of_subset_wheelSystemA hA w
    (hPI w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h0, h1⟩))
    ⟨(hYx0 w hwY).symm, (hYx1 w hwY).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `Y` be anticonnected with `y ∈ Y`, and let `u ∉ Y` be a vertex that is not `Y \
{y}`-complete. Then there is an antipath from `u` to `y` with interior in `Y \ {y}`. -/
theorem exists_antipath_to_removed_vertex [Finite V] {G : SimpleGraph V} {Y : Set V} {y u : V}
    (hY : AnticonnectedSet G Y) (hyY : y ∈ Y)
    (hu : ¬ VertexComplete G u (Y \ {y})) :
    ∃ Q : List V, IsAntipathFrom G Q u y ∧
      ∀ w ∈ interior Q, w ∈ Y \ {y} := by
  classical
  have := Fintype.ofFinite V
  have hUY : AnticonnectedSet G (Y ∪ {u}) :=
    anticonnectedSet_union_singleton hY (fun h => hu (fun w hw => h w hw.1))
  obtain ⟨Q, hQ, hQsub⟩ := exists_isAntipathFrom_of_anticonnected
    hUY (Or.inr rfl) (Or.inl hyY)
  refine ⟨Q, hQ, ?_⟩
  intro w hw
  obtain ⟨hwQ, hwu, hwy⟩ := (mem_interior_iff_of_pathFrom hQ).mp hw
  refine ⟨?_, hwy⟩
  rcases hQsub w hwQ with hwY | hwU
  · exact hwY
  · exact (hwu hwU).elim

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y \ {y}` empty or anticonnected.
If `x₂` is not `Y \ {y}`-complete, then `z` is `Y`-complete. This uses the theorem for the smaller
hub `Y \ {y}`. -/
theorem vertexComplete_z_of_not_complete [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hH : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y})) : VertexComplete G z Y := by
  classical
  have := Fintype.ofFinite V
  have hY0a : AnticonnectedSet G (Y \ {y}) := by
    rcases hY0 with h | h
    · exact (hx2nc (by rw [h]; intro v hv; exact (Set.notMem_empty v hv).elim)).elim
    · exact h
  have hcard : (Y \ {y}).ncard < Y.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hyY]
    have hpos := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y, hyY⟩
    omega
  obtain ⟨hYsub, _, hYx0, hYx1, _, hYnb⟩ := hH
  have hH0 : HeightTwoHypothesis G z A₀ x (Y \ {y}) :=
    ⟨fun v hv => hYsub v hv.1, hY0a, fun v hv => hYx0 v hv.1,
      fun v hv => hYx1 v hv.1, hx2nc, fun v hv hn => hYnb v hv.1 hn⟩
  have hz0 := (ih.1 _ hcard hH0).1
  intro v hv
  by_cases hvy : v = y
  · simpa only [hvy] using hyz.symm
  · exact hz0 v ⟨hv, hvy⟩

end PaperLib.PerfectGraph
