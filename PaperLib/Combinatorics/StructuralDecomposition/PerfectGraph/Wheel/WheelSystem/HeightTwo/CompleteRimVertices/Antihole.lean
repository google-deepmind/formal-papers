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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimHole
import Mathlib.Tactic.TypeStar

/-!
# A complete interior vertex

This file proves the first part of the step on complete rim vertices. If some `pᵢ` is `Y ∪
{x₂}`-complete but `z` is not `Y`-complete, the proof builds an antihole through `z`, `y`, `x₂` and
`pᵢ`. It has length at least five and meets the hole `z-P` in at least three vertices, which is
impossible.

## Main results

* `vertexComplete_z_of_interior_complete`: `z` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If `z` is not `Y`-complete, the induction hypothesis forces `x₂` to be `Y \ {y}`-complete and
not adjacent to `y`. -/
private theorem x2_complete_of_z_not_complete [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (hzY : ¬ VertexComplete G z Y) :
    VertexComplete G (x 2) (Y \ {y}) ∧ ¬ G.Adj (x 2) y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hYsub, _, hYx0, hYx1, hYx2, hYnb⟩ := hHyp
  have hx2 : VertexComplete G (x 2) (Y \ {y}) := by
    by_contra hn
    have ha : AnticonnectedSet G (Y \ {y}) := by
      rcases hY0 with he | ha
      · exact (hn (by rw [he]; intro w hw; exact hw.elim)).elim
      · exact ha
    have hcard : (Y \ {y}).ncard < Y.ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hyY]
      have := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y, hyY⟩
      omega
    have hh : HeightTwoHypothesis G z A₀ x (Y \ {y}) :=
      ⟨fun w hw => hYsub w hw.1, ha,
        (fun w hw => hYx0 w hw.1),
        (fun w hw => hYx1 w hw.1), hn,
        fun w hw => hYnb w hw.1⟩
    have hz0 := (ih.1 _ hcard hh).1
    apply hzY
    intro w hw
    by_cases he : w = y
    · simpa [he] using hyz.symm
    · exact hz0 w ⟨hw, he⟩
  refine ⟨hx2, ?_⟩
  intro hxy
  apply hYx2
  intro w hw
  by_cases he : w = y
  · simpa [he] using hxy
  · exact hx2 w ⟨hw, he⟩

omit [Fintype V] [DecidableEq V] in
/-- A vertex outside an anticonnected set `Y` that is not `Y`-complete has an antipath to any
`y ∈ Y` with interior in `Y \ {y}`. -/
private theorem antipath_to_member {G : SimpleGraph V} {Y : Set V}
    (hY : AnticonnectedSet G Y) {z y : V} (hz : z ∉ Y) (hy : y ∈ Y)
    (hn : ¬ VertexComplete G z Y) :
    ∃ Q : List V, IsAntipathFrom G Q z y ∧ ∀ w ∈ interior Q, w ∈ Y \ {y} := by
  classical
  obtain ⟨w, hw, hnw⟩ : ∃ w ∈ Y, ¬ G.Adj z w := by
    simpa only [VertexComplete, not_forall, exists_prop] using hn
  have hconn : AnticonnectedSet G (Y ∪ {z}) :=
    connectedSet_union_singleton hY
      ⟨w, hw, ⟨fun he => hz (he ▸ hw), hnw⟩⟩
  obtain ⟨Q, hQ, hQsub⟩ :=
    exists_isAntipathFrom_of_anticonnected hconn (Or.inr rfl) (Or.inl hy)
  refine ⟨Q, hQ, ?_⟩
  intro w hw
  have hi := (mem_interior_iff_of_pathFrom hQ).mp hw
  refine ⟨?_, hi.2.2⟩
  rcases hQsub w hi.1 with hwY | hwz
  · exact hwY
  · exact (hi.2.1 hwz).elim

omit [DecidableEq V] [Fintype V] in
/-- For an internal vertex `w` of a path from `x 0` to `x 1` with interior in `A₁` that is
adjacent to `x 2`, there is an antipath from `x 2` to `w` of length at least 3 with interior in
`{x 0, x 1}`. -/
private theorem exists_antipath_x2_to_interior [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    {w : V} (hw : w ∈ interior P) (hw2 : G.Adj w (x 2)) :
    ∃ R : List V, IsAntipathFrom G R (x 2) w ∧
      (∀ a ∈ interior R, a ∈ ({x 0, x 1} : Set V)) ∧ 3 ≤ R.length := by
  have := Fintype.ofFinite V
  classical
  have hwends := (mem_interior_iff_of_pathFrom hP).mp hw
  have hx01 : x 0 ≠ x 1 := by
    intro he
    have := hws.inj 0 (by omega) 1 (by omega) he
    omega
  have hX : AnticonnectedSet G ({x 0, x 1} : Set V) := by
    have hp := isPathList_pair (G := Gᶜ) ⟨hx01, x0_not_adj_x1 hws⟩
    have h := connectedSet_setOf_mem_of_isPathList hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h
  have hx2X : x 2 ∉ ({x 0, x 1} : Set V) := by
    rintro (he | he)
    · have := hws.inj 2 (by omega) 0 (by omega) he; omega
    · have := hws.inj 2 (by omega) 1 (by omega) he; omega
  have hwX : w ∉ ({x 0, x 1} : Set V) := by
    rintro (he | he)
    · exact hwends.2.1 he
    · exact hwends.2.2 he
  have h2n : ∃ a ∈ ({x 0, x 1} : Set V), ¬ G.Adj (x 2) a := by
    have hn := hws.not_vertexComplete 2 (by omega) (by omega)
    rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one_eq_pair] at hn
    simpa only [VertexComplete, not_forall, exists_prop] using hn
  have hwn : ∃ a ∈ ({x 0, x 1} : Set V), ¬ G.Adj w a := by
    by_cases h0 : G.Adj w (x 0)
    · exact ⟨x 1, Or.inr rfl, fun h1 => not_adj_both_of_mem_wheelSystemA (hPint w hw) ⟨h0, h1⟩⟩
    · exact ⟨x 0, Or.inl rfl, h0⟩
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hX hx2X hwX h2n hwn
  exact ⟨R, hR, hRint, three_le_length_of_antipath hR hw2.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y \ {y}` empty or anticonnected,
and let `P` be a path from `x₀` to `x₁` with interior in `A₁` and at least three vertices. If some
internal vertex of `P` is `Y ∪ {x₂}`-complete, then `z` is `Y`-complete. -/
theorem vertexComplete_z_of_interior_complete [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length)
    {w : V} (hw : w ∈ interior P) (hwc : VertexComplete G w (Y ∪ {x 2})) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  obtain ⟨_, hyx0, hyx1, hyx2⟩ := hYsub y hyY
  by_contra hzY
  obtain ⟨h2c, h2y⟩ := x2_complete_of_z_not_complete hHyp ih hyY hyz hY0 hzY
  obtain ⟨Q, hQ, hQint⟩ := antipath_to_member hYanti (fun hz => (hYsub z hz).1 rfl) hyY hzY
  obtain ⟨hC, hC6⟩ := isHoleList_rim_of_path hBerge hws hP hPint hPlen
  have ⟨_, hCnd, _⟩ := hC
  have hzP : z ∉ P := (List.nodup_cons.mp hCnd).1
  have hwP := interior_subset hw
  have hwends := (mem_interior_iff_of_pathFrom hP).mp hw
  have hwX : w ∉ ({x 0, x 1} : Set V) := by
    rintro (he | he)
    · exact hwends.2.1 he
    · exact hwends.2.2 he
  have hw2 := hwc (x 2) (Or.inr rfl)
  obtain ⟨R, hR, hRint, hR3⟩ := exists_antipath_x2_to_interior hws hP hPint hw hw2
  have hRmem : ∀ a ∈ R, a = x 2 ∨ a = w ∨ a ∈ ({x 0, x 1} : Set V) := by
    intro a ha
    by_cases h2 : a = x 2
    · exact Or.inl h2
    by_cases he : a = w
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hRint a ((mem_interior_iff_of_pathFrom hR).mpr ⟨ha, h2, he⟩)))
  have hyR : y ∉ R := by
    intro hy
    rcases hRmem y hy with he | he | he | he
    · exact hyx2 he
    · exact (hwc y (Or.inl hyY)).ne he.symm
    · exact hyx0 he
    · exact hyx1 he
  have hzR : z ∉ R := by
    intro hz
    rcases hRmem z hz with he | he | he | he
    · exact (hws.adj 2 (by omega)).ne he
    · exact hzP (he ▸ hwP)
    · exact (hws.adj 0 (by omega)).ne he
    · exact (hws.adj 1 (by omega)).ne he
  have hS : IsAntipathFrom G (y :: (R ++ [z])) y z := by
    apply isPathFrom_cons_concat hR
    · exact ⟨hyx2, fun h => h2y h.symm⟩
    · exact ⟨fun he => hzP (he ▸ hwP), wheelSystemA_no_z w (hPint w hw)⟩
    · exact fun h => h.2 hyz
    · exact hyz.ne
    · exact hyR
    · exact hzR
    · intro a ha hn hcon
      apply hcon.2
      rcases hRmem a ha with he | he | he | he
      · exact (hn he).elim
      · rw [he]; exact (hwc y (Or.inl hyY)).symm
      · rw [he]; exact (hYx0 y hyY).symm
      · rw [he]; exact (hYx1 y hyY).symm
    · intro a ha hn hcon
      apply hcon.2
      rcases hRmem a ha with he | he | he | he
      · rw [he]; exact hws.adj 2 (by omega)
      · exact (hn he).elim
      · rw [he]; exact hws.adj 0 (by omega)
      · rw [he]; exact hws.adj 1 (by omega)
  have hSint : interior (y :: (R ++ [z])) = R := by simp [interior]
  have hSc : ∀ a ∈ interior (y :: (R ++ [z])), VertexComplete G a (Y \ {y}) := by
    rw [hSint]
    intro a ha b hb
    rcases hRmem a ha with he | he | he | he
    · rw [he]; exact h2c b hb
    · rw [he]; exact hwc b (Or.inl hb.1)
    · rw [he]; exact hYx0 b hb.1
    · rw [he]; exact hYx1 b hb.1
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (interior_ne_nil hR.1 hR3)
  have hrX := hRint r hr
  have hrP : r ∈ P := by
    rcases hrX with he | he
    · rw [he]; exact mem_of_head?_eq_some hP.2.1
    · rw [he]; exact mem_of_getLast?_eq_some hP.2.2
  have hwr : w ≠ r := fun he => hwX (he ▸ hrX)
  apply false_of_antihole_meets_hole hF6 hyz.symm hQ hQint hS
    (by simp only [List.length_cons, List.length_append]; omega)
    hSc hC (by omega)
    (c₀ := z) (c₁ := w) (c₂ := r)
    (fun he => hzP (he ▸ hwP)) (fun he => hzP (he ▸ hrP)) hwr
    List.mem_cons_self (List.mem_cons_of_mem _ hwP) (List.mem_cons_of_mem _ hrP)
  · exact List.mem_append_left _ (mem_of_head?_eq_some hQ.2.1)
  · rw [hSint]; exact List.mem_append_right _ (mem_of_getLast?_eq_some hR.2.2)
  · rw [hSint]; exact List.mem_append_right _ (interior_subset hr)

end PaperLib.PerfectGraph
