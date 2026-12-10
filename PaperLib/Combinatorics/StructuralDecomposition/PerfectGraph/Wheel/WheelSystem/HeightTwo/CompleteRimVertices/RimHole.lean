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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The hole through `z`

Let `P` be a path from `x₀` to `x₁` with interior in `A₁`. This file shows that `z-P` is a hole of
length at least six, and that a `Y`-complete edge of `P` gives the conclusion of the height-two
theorem when `z` is `Y`-complete.

## Main results

* `isHoleList_rim_of_path`: the hole `z-P`
* `heightTwoConclusion_of_completeEdge`: a complete edge gives the conclusion

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `A₁` is adjacent to both `x₀` and `x₁`. -/
theorem not_adj_both_of_mem_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {a : V} (ha : a ∈ wheelSystemA G z A₀ x 1) :
    ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1)) := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨h0, h1⟩
  apply not_vertexComplete_of_mem_wheelSystemA a ha
  rw [wheelSystemX_one_eq_pair]
  rintro b (rfl | rfl)
  · exact h0
  · exact h1

omit [DecidableEq V] [Fintype V] in
/-- If `Y` satisfies the hypotheses of the height-two theorem, then no vertex of `A₁` lies in `Y`,
since every vertex of `Y` is adjacent to both `x₀` and `x₁`. -/
theorem not_mem_hub_of_mem_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {a : V}
    (ha : a ∈ wheelSystemA G z A₀ x 1) : a ∉ Y := by
  classical
  have := Fintype.ofFinite V
  intro haY
  have ⟨_, _, hYx0, hYx1, _, _⟩ := hHyp
  exact not_adj_both_of_mem_wheelSystemA ha ⟨(hYx0 a haY).symm, (hYx1 a haY).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `P` be a path from `x₀` to `x₁` with interior in `A₁` and at least
three vertices. Then `z-P` is a hole of length at least six. A hole of length four would give a
common neighbour of `x₀` and `x₁` in `A₁`, and the length is even because `G` is Berge. -/
theorem isHoleList_rim_of_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {z : V} {A₀ : Set V}
    {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {P : List V}
    (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length) :
    IsHoleList G (z :: P) ∧ 6 ≤ holeLength (z :: P) := by
  classical
  have := Fintype.ofFinite V
  have hz0 := hws.adj 0 (by omega)
  have hz1 := hws.adj 1 (by omega)
  have hzP : z ∉ P := by
    intro hz
    have hzi := (mem_interior_iff_of_pathFrom hP).mpr ⟨hz, hz0.ne, hz1.ne⟩
    exact not_adj_both_of_mem_wheelSystemA (hPint z hzi) ⟨hz0, hz1⟩
  have hC : IsHoleList G (z :: P) :=
    isHoleList_of_path_add_vertex hP (by simp only [pathLength]; omega)
      hz0 hz1 hzP (fun w hw => wheelSystemA_no_z w (hPint w hw))
  refine ⟨hC, ?_⟩
  have hnot3 : P.length ≠ 3 := by
    intro h3
    have h0 := getElem_zero_of_head? hP.2.1 (by omega)
    have h1 := getElem_last_of_getLast? hP.2.2 (by omega)
    have hi := getElem_mem_interior hP.1 (k := 1) (by omega) (by omega) (by omega)
    apply not_adj_both_of_mem_wheelSystemA (hPint _ hi)
    constructor
    · rw [← h0]
      exact (path_adj_succ hP.1 (i := 0) (by omega)).symm
    · rw [← h1]
      exact (path_adj_iff hP.1 (by omega) (by omega)).mpr (Or.inl (by omega))
  obtain ⟨k, hk⟩ := hG.even_of_isHoleList hC
  simp only [holeLength, List.length_cons] at hk ⊢
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `Y` satisfy the hypotheses of the height-two theorem with `z`
`Y`-complete, and let `P` be a path from `x₀` to `x₁` with interior in `A₁` and at least three
vertices. If `P` has a `Y`-complete edge, then the conclusion of the theorem holds for `Y`. Such an
edge is disjoint from one of `zx₀` and `zx₁`, so `(z-P, Y)` is a wheel. -/
theorem heightTwoConclusion_of_completeEdge [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) (hzY : VertexComplete G z Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length)
    {u v : V} (hu : u ∈ P) (hv : v ∈ P) (he : EdgeComplete G Y u v) :
    HeightTwoConclusion G z A₀ x Y := by
  classical
  have := Fintype.ofFinite V
  have ⟨hYsub, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  obtain ⟨hC, hC6⟩ := isHoleList_rim_of_path hG hws hP hPint hPlen
  have ⟨_, hCnd, _⟩ := hC
  have hzP : z ∉ P := (List.nodup_cons.mp hCnd).1
  have h0 := mem_of_head?_eq_some hP.2.1
  have h1 := mem_of_getLast?_eq_some hP.2.2
  have hdisj : ∀ w ∈ z :: P, w ∉ Y := by
    intro w hw hwY
    obtain ⟨hwz, hw0, hw1, _⟩ := hYsub w hwY
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hwz rfl
    · have hint := (mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hw0, hw1⟩
      exact not_mem_hub_of_mem_wheelSystemA hHyp (hPint w hint) hwY
  have hsub : {w : V | w ∈ z :: P} ⊆
      ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl (by simp)
    · by_cases hw0 : w = x 0
      · exact Or.inl (by simp [hw0])
      by_cases hw1 : w = x 1
      · exact Or.inl (by simp [hw1])
      · exact Or.inr (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hw0, hw1⟩))
  refine ⟨hzY, z :: P, ?_, List.mem_cons_of_mem _ h0, List.mem_cons_of_mem _ h1,
    List.mem_cons_self, hsub⟩
  refine ⟨hC, hC6, nonempty_of_heightTwoHypothesis hHyp, hYanti, hdisj, ?_⟩
  have hzU : z ≠ u := fun heq => hzP (heq ▸ hu)
  have hzV : z ≠ v := fun heq => hzP (heq ▸ hv)
  have h01 := x0_not_adj_x1 hws
  have choose_end : (x 0 ≠ u ∧ x 0 ≠ v) ∨ (x 1 ≠ u ∧ x 1 ≠ v) := by
    by_cases h0u : x 0 = u
    · right
      constructor
      · intro h1u
        have := hws.inj 0 (by omega) 1 (by omega) (h0u.trans h1u.symm)
        omega
      · intro h1v
        exact h01 (by rw [h0u, h1v]; exact he.1)
    by_cases h0v : x 0 = v
    · right
      constructor
      · intro h1u
        exact h01 (by rw [h0v, h1u]; exact he.1.symm)
      · intro h1v
        have := hws.inj 0 (by omega) 1 (by omega) (h0v.trans h1v.symm)
        omega
    · exact Or.inl ⟨h0u, h0v⟩
  rcases choose_end with hh | hh
  · exact ⟨z, x 0, u, v, List.mem_cons_self, List.mem_cons_of_mem _ h0,
      List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv,
      ⟨hws.adj 0 (by omega), hzY, hYx0⟩, he, hzU, hzV, hh.1, hh.2⟩
  · exact ⟨z, x 1, u, v, List.mem_cons_self, List.mem_cons_of_mem _ h1,
      List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv,
      ⟨hws.adj 1 (by omega), hzY, hYx1⟩, he, hzU, hzV, hh.1, hh.2⟩

end PaperLib.PerfectGraph
