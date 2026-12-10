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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.UniqueNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The vertex `z` is complete to the hub

When `A` is the path `f₁-⋯-f_k` with unique neighbours at its ends, this file shows that `z` is
`Y`-complete.

## Main results

* `vertexComplete_z_of_goodSet_path`: `z` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A five-element list with exactly its four consecutive edges is an induced path. -/
private theorem isPathList_five {G : SimpleGraph V} {a b c d e : V}
    (hnd : [a, b, c, d, e].Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj a e)
    (n4 : ¬ G.Adj b d) (n5 : ¬ G.Adj b e) (n6 : ¬ G.Adj c e) :
    IsPathList G [a, b, c, d, e] := by
  have key : ∀ i j : ℕ, i < 5 → j < 5 →
      ∀ (hi : i < [a, b, c, d, e].length) (hj : j < [a, b, c, d, e].length),
        (G.Adj ([a, b, c, d, e][i]'hi) ([a, b, c, d, e][j]'hj) ↔
          (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi5 hj5
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h3 (by decide)
      | exact iff_of_true h4 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_true h3.symm (by decide)
      | exact iff_of_true h4.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false n2 (by decide)
      | exact iff_of_false n3 (by decide)
      | exact iff_of_false n4 (by decide)
      | exact iff_of_false n5 (by decide)
      | exact iff_of_false n6 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
      | exact iff_of_false (fun h => n2 h.symm) (by decide)
      | exact iff_of_false (fun h => n3 h.symm) (by decide)
      | exact iff_of_false (fun h => n4 h.symm) (by decide)
      | exact iff_of_false (fun h => n5 h.symm) (by decide)
      | exact iff_of_false (fun h => n6 h.symm) (by decide)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

omit [Fintype V] [DecidableEq V] in
/-- In a height-two wheel system, `x 2` cannot be adjacent to both `x 0` and `x 1`. -/
private theorem not_adj_x2_x1 {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) (hx20 : G.Adj (x 2) (x 0)) : ¬ G.Adj (x 2) (x 1) := by
  intro hadj
  refine hws.not_vertexComplete 2 (by omega) (by omega) ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hx20
  · exact hadj

omit [DecidableEq V] [Fintype V] in
/-- Rules out `G.Adj y f₁` when `z` has a nonneighbour `y' ∈ Y \ {y}`, by building a four- or
five-vertex antipath that extends through `Y \ {y}` to an antihole meeting `x 1 :: z :: x 2 :: R`.
-/
private theorem false_of_adj_hub_first_goodSet [Finite V] {G : SimpleGraph V} (hF6 : InF6 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y y' w₀ : V}
    (hyY : y ∈ Y) (hyz : G.Adj y z) (hY0anti : AnticonnectedSet G (Y \ {y}))
    (hy'0 : y' ∈ Y \ {y}) (hzy' : ¬ G.Adj z y') (hw₀0 : w₀ ∈ Y \ {y}) (hyw₀ : ¬ G.Adj y w₀)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {R : List V} {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁R : f₁ ∈ R)
    (hD : IsHoleList G (x 1 :: z :: (x 2 :: R))) (hDlen4 : 4 < holeLength (x 1 :: z :: (x 2 :: R)))
    (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y) (h0f₁ : G.Adj (x 0) f₁)
    (h2f₁ : G.Adj (x 2) f₁) (h2Y0 : VertexComplete G (x 2) (Y \ {y})) (hyf₁ : G.Adj y f₁) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz_ne, _, hy1_ne, hy2_ne⟩ := hYsub y hyY
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hyA : y ∉ A := fun hm => hzA _ hm hyz.symm
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hYA : ∀ w ∈ Y, w ∉ A := fun w hwY hwA => hnoc w hwA ⟨hYx0 w hwY, hYx1 w hwY⟩
  have h1f₁ : ¬ G.Adj (x 1) f₁ := fun h => hnoc f₁ hf₁A ⟨h0f₁, h⟩
  have hy1 : G.Adj y (x 1) := (hYx1 y hyY).symm
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hzY0 : z ∉ Y \ {y} := fun hc => (hYsub z hc.1).1 rfl
  have hyY0 : y ∉ Y \ {y} := fun hc => hc.2 rfl
  have hf₁Y0 : f₁ ∉ Y \ {y} := fun hc => hYA f₁ hc.1 hf₁A
  have hx1Y0 : VertexComplete G (x 1) (Y \ {y}) := fun w hw => hYx1 w hw.1
  have hx1D : x 1 ∈ (x 1 :: z :: (x 2 :: R)) := List.mem_cons_self
  have hx2D : x 2 ∈ (x 1 :: z :: (x 2 :: R)) := by simp
  have hf₁D : f₁ ∈ (x 1 :: z :: (x 2 :: R)) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf₁R))
  by_cases hcase : VertexComplete G f₁ (Y \ {y})
  · obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hY0anti
      hzY0 hyY0 ⟨y', hy'0, hzy'⟩ ⟨w₀, hw₀0, hyw₀⟩
    have hR₅ : IsAntipathFrom G [y, x 2, x 1, f₁, z] y z := by
      refine ⟨isPathList_five (G := Gᶜ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or, not_false_eq_true, or_false]
        exact ⟨⟨hy2_ne, hy1_ne, fun h => hyA (h ▸ hf₁A), hyz_ne⟩,
          ⟨hxne 2 1 (by omega) (by omega) (by omega), fun h => hxA 2 (by omega) (h ▸ hf₁A),
            hxz 2 (by omega)⟩,
          ⟨fun h => hxA 1 (by omega) (h ▸ hf₁A), hxz 1 (by omega)⟩,
          fun h => hzAmem (h ▸ hf₁A)⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hy2_ne, fun h => h2y h.symm⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hxne 2 1 (by omega) (by omega) (by omega), hx21⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨fun h => hxA 1 (by omega) (h ▸ hf₁A), h1f₁⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr
          ⟨fun h => hzAmem (h ▸ hf₁A), fun h => hzA f₁ hf₁A h.symm⟩
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 hy1
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 hyf₁
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 hyz
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 h2f₁
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 (hzx 2 (by omega)).symm
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 (hzx 1 (by omega)).symm
    refine false_of_antihole_meets_hole hF6 hyz.symm hQ hQint hR₅ (by simp) ?_
      hD hDlen4 (c₀ := x 2) (c₁ := x 1) (c₂ := f₁)
      (hxne 2 1 (by omega) (by omega) (by omega))
      (fun h => hxA 2 (by omega) (h ▸ hf₁A)) (fun h => hxA 1 (by omega) (h ▸ hf₁A))
      hx2D hx1D hf₁D (List.mem_append_right _ (by simp [interior]))
      (List.mem_append_right _ (by simp [interior]))
      (List.mem_append_right _ (by simp [interior]))
    intro w hw
    simp only [interior, List.tail_cons, List.dropLast_cons_cons,
      List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact h2Y0
    · exact hx1Y0
    · exact hcase
  · have hf₁w : ∃ w ∈ Y \ {y}, ¬ G.Adj f₁ w := by
      simpa only [VertexComplete, not_forall, exists_prop] using hcase
    obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hY0anti hf₁Y0 hyY0 hf₁w ⟨w₀, hw₀0, hyw₀⟩
    have hR₄ : IsAntipathFrom G [y, x 2, x 1, f₁] y f₁ := by
      refine ⟨isPathList_four (G := Gᶜ) ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or, not_false_eq_true, or_false]
        exact ⟨⟨hy2_ne, hy1_ne, fun h => hyA (h ▸ hf₁A)⟩,
          ⟨hxne 2 1 (by omega) (by omega) (by omega), fun h => hxA 2 (by omega) (h ▸ hf₁A)⟩,
          fun h => hxA 1 (by omega) (h ▸ hf₁A)⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hy2_ne, fun h => h2y h.symm⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hxne 2 1 (by omega) (by omega) (by omega), hx21⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨fun h => hxA 1 (by omega) (h ▸ hf₁A), h1f₁⟩
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 hy1
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 hyf₁
      · exact fun h => ((SimpleGraph.compl_adj G _ _).mp h).2 h2f₁
    refine false_of_antihole_meets_hole hF6 hyf₁.symm hQ hQint hR₄ (by simp) ?_
      hD hDlen4 (c₀ := x 2) (c₁ := x 1) (c₂ := f₁)
      (hxne 2 1 (by omega) (by omega) (by omega))
      (fun h => hxA 2 (by omega) (h ▸ hf₁A)) (fun h => hxA 1 (by omega) (h ▸ hf₁A))
      hx2D hx1D hf₁D (List.mem_append_right _ (by simp [interior]))
      (List.mem_append_right _ (by simp [interior]))
      (List.mem_append_left _ (mem_of_head?_eq_some hQ.2.1))
    intro w hw
    simp only [interior, List.tail_cons, List.dropLast_cons_cons,
      List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h2Y0
    · exact hx1Y0

omit [DecidableEq V] [Fintype V] in
/-- For a positive first neighbour index `i₀` of `y` on `R`, the path
`x 2 :: ((R.drop 0).take (i₀ - 0 + 1) ++ [y])` is induced and `i₀` is even. -/
private theorem path_and_even_of_min_hub_neighbour_goodSet [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {R : List V} {f₁ fk : V} (hR : IsPathFrom G R f₁ fk) (hRA : {w : V | w ∈ R} = A)
    (h2y : ¬ G.Adj (x 2) y) (h2f₁ : G.Adj (x 2) f₁)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁)
    {i₀ : ℕ} (hi₀pos : 0 < i₀) (hi₀lt : i₀ < R.length) (hyi₀ : G.Adj y (R[i₀]'hi₀lt))
    (hmin : ∀ j, j < i₀ → ∀ hj : j < R.length, ¬ G.Adj y (R[j]'hj)) :
    let P₀ : List V := (R.drop 0).take (i₀ - 0 + 1)
    IsPathFrom G (x 2 :: (P₀ ++ [y])) (x 2) y ∧ (x 2 :: (P₀ ++ [y])).length = i₀ + 3 ∧
      (∀ w ∈ P₀, w ∈ A) ∧ (∀ w ∈ P₀, ∃ (k : ℕ) (hk : k < R.length), k ≤ i₀ ∧ R[k]'hk = w) ∧
      Even i₀ := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨hyz_ne, _, _, hy2_ne⟩ := hYsub y hyY
  have ⟨hRl, hRhead, _⟩ := hR
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hyA : y ∉ A := fun hm => hzA _ hm hyz.symm
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hRmemA : ∀ w ∈ R, w ∈ A := fun w hw => hRA ▸ hw
  have h0R : R[0]'(by omega) = f₁ := getElem_zero_of_head? hRhead (by omega)
  set P₀ : List V := (R.drop 0).take (i₀ - 0 + 1)
  have hp0 : IsPathFrom G P₀ f₁ (R[i₀]'hi₀lt) := by
    have h := isPathFrom_slice hRl hi₀pos hi₀lt; rwa [h0R] at h
  have hp0mem : ∀ w ∈ P₀, ∃ (k : ℕ) (hk : k < R.length), k ≤ i₀ ∧ R[k]'hk = w := by
    intro w hw; obtain ⟨k, hk, -, h2, h3⟩ := (mem_slice_iff R (by omega) hi₀lt).mp hw
    exact ⟨k, hk, h2, h3⟩
  have hp0A : ∀ w ∈ P₀, w ∈ A := fun w hw => by
    obtain ⟨k, hk, -, rfl⟩ := hp0mem w hw; exact hRmemA _ (List.getElem_mem hk)
  have hp0y : ∀ w ∈ P₀, w ≠ R[i₀]'hi₀lt → ¬ G.Adj y w := by
    intro w hw hwne hadj
    obtain ⟨k, hk, hki, rfl⟩ := hp0mem w hw
    rcases Nat.lt_or_ge k i₀ with h | h
    · exact hmin k h hk hadj
    · exact hwne (getElem_congr_idx R _ _ (by omega))
  have hQ1 : IsPathFrom G (x 2 :: (P₀ ++ [y])) (x 2) y :=
    isPathFrom_cons_concat hp0 h2f₁ hyi₀ h2y hy2_ne.symm
      (fun hc => hxA 2 (by omega) (hp0A _ hc)) (fun hc => hyA (hp0A _ hc))
      (fun w hw hwne hadj => hwne (hu2 w (hp0A w hw) hadj)) hp0y
  have hQ1len : (x 2 :: (P₀ ++ [y])).length = i₀ + 3 := by
    rw [length_cons_append_singleton, length_slice R (by omega) hi₀lt]; omega
  have hzQ1 : z ∉ (x 2 :: (P₀ ++ [y])) := by
    intro hc
    rcases mem_cons_append_singleton.mp hc with h | h | h
    · exact hxz 2 (by omega) h.symm
    · exact hzAmem (hp0A z h)
    · exact hyz_ne h.symm
  have hhole : IsHoleList G (z :: (x 2 :: (P₀ ++ [y]))) := by
    refine isHoleList_of_path_add_vertex hQ1 (by rw [pathLength.eq_1, hQ1len]; omega)
      (hzx 2 (by omega)) hyz.symm hzQ1 ?_
    intro w hw; simp only [interior, List.tail_cons, List.dropLast_concat] at hw
    exact hzA w (hp0A w hw)
  have hi₀even : Even i₀ := by
    have heven := hBerge.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons, hQ1len] at heven
    obtain ⟨m, hm⟩ := heven; exact ⟨m - 2, by omega⟩
  exact ⟨hQ1, hQ1len, hp0A, hp0mem, hi₀even⟩

omit [DecidableEq V] [Fintype V] in
/-- An odd path from `x 2` to `x 1` of length greater than three through `A ∪ {y}` contradicts
completeness of its ends to `(Y \ {y}) ∪ {z}`. -/
private theorem false_of_odd_x2_x1_path_goodSet [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y y' w₀ : V}
    (hyY : y ∈ Y) (hY0anti : AnticonnectedSet G (Y \ {y}))
    (hy'0 : y' ∈ Y \ {y}) (hzy' : ¬ G.Adj z y') (hw₀0 : w₀ ∈ Y \ {y}) (hyw₀ : ¬ G.Adj y w₀)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    (hx20 : G.Adj (x 2) (x 0)) (h2Y0 : VertexComplete G (x 2) (Y \ {y}))
    {Q₂ : List V} (hQ2 : IsPathFrom G Q₂ (x 2) (x 1)) (hQ2odd : Odd (pathLength Q₂))
    (hQ2len : 3 < pathLength Q₂)
    (hQ2mem : ∀ w ∈ Q₂, w = x 2 ∨ w ∈ A ∨ w = y ∨ w = x 1) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz_ne, _, _, _⟩ := hYsub y hyY
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hYA : ∀ w ∈ Y, w ∉ A := fun w hwY hwA => hnoc w hwA ⟨hYx0 w hwY, hYx1 w hwY⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hXanti : AnticonnectedSet G ((Y \ {y}) ∪ {z}) :=
    connectedSet_union_singleton (G := Gᶜ) hY0anti
      ⟨y', hy'0, (SimpleGraph.compl_adj G _ _).mpr ⟨fun h => (hYsub z (h ▸ hy'0.1)).1 rfl, hzy'⟩⟩
  have hXP : ((Y \ {y}) ∪ {z}) ⊆ {v : V | v ∈ Q₂}ᶜ := by
    rintro v (hv | hv) hmem
    · have ⟨_, _, hv1, hv2⟩ := hYsub v hv.1
      rcases hQ2mem v hmem with h | h | h | h
      · exact hv2 h
      · exact hYA v hv.1 h
      · exact hv.2 h
      · exact hv1 h
    · rw [Set.mem_singleton_iff] at hv; subst hv
      rcases hQ2mem v hmem with h | h | h | h
      · exact hxz 2 (by omega) h.symm
      · exact hzAmem h
      · exact hyz_ne h.symm
      · exact hxz 1 (by omega) h.symm
  have hcompl : ∀ w : V, VertexComplete G w (Y \ {y}) → G.Adj w z →
      VertexComplete G w ((Y \ {y}) ∪ {z}) := by
    rintro w hw hz v (hv | hv)
    · exact hw v hv
    · rw [Set.mem_singleton_iff.mp hv]; exact hz
  rcases complete_edge_or_short_of_odd_path G hF5 _ (x 2) (x 1) hQ2 hQ2odd
      ((Y \ {y}) ∪ {z}) hXP hXanti (hcompl _ h2Y0 (hzx 2 (by omega)).symm)
      (hcompl _ (fun w hw => hYx1 w hw.1) (hzx 1 (by omega)).symm) with
    ⟨u, hu, v, hv, hedge⟩ | ⟨h3, -⟩
  · have hXc : ∀ w ∈ Q₂,
        VertexComplete G w ((Y \ {y}) ∪ {z}) → w = x 2 ∨ w = x 1 := by
      intro w hw hwc
      have hwz : G.Adj w z := hwc z (Or.inr rfl)
      rcases hQ2mem w hw with h | h | h | h
      · exact Or.inl h
      · exact absurd hwz (fun hc => hzA w h hc.symm)
      · exact absurd (hwc w₀ (Or.inl hw₀0)) (h ▸ hyw₀)
      · exact Or.inr h
    rcases hXc u hu hedge.2.1 with h | h <;> rcases hXc v hv hedge.2.2 with h' | h'
    · exact G.irrefl (h ▸ h' ▸ hedge.1)
    · exact hx21 (h ▸ h' ▸ hedge.1)
    · exact hx21 (h ▸ h' ▸ hedge.1).symm
    · exact G.irrefl (h ▸ h' ▸ hedge.1)
  · omega

omit [DecidableEq V] [Fintype V] in
/-- Shows that the first neighbour of `y` on `R` before `fk` must be `R[0]`, using the hole
`z :: x 2 :: prefix ++ [y]` and the odd path `(x 2 :: prefix ++ [y]) ++ [x 1]`. -/
private theorem min_hub_neighbour_eq_zero_goodSet [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y y' w₀ : V}
    (hyY : y ∈ Y) (hyz : G.Adj y z) (hY0anti : AnticonnectedSet G (Y \ {y}))
    (hy'0 : y' ∈ Y \ {y}) (hzy' : ¬ G.Adj z y') (hw₀0 : w₀ ∈ Y \ {y}) (hyw₀ : ¬ G.Adj y w₀)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {R : List V} {f₁ fk : V} (hR : IsPathFrom G R f₁ fk) (hRA : {w : V | w ∈ R} = A)
    (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y) (h2f₁ : G.Adj (x 2) f₁)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁) (hu1 : ∀ a ∈ A, G.Adj (x 1) a → a = fk)
    (h2Y0 : VertexComplete G (x 2) (Y \ {y}))
    {i₀ : ℕ} (hi₀lt : i₀ < R.length) (hi₀k : i₀ < R.length - 1) (hyi₀ : G.Adj y (R[i₀]'hi₀lt))
    (hmin : ∀ j, j < i₀ → ∀ hj : j < R.length, ¬ G.Adj y (R[j]'hj)) :
    i₀ = 0 := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have ⟨_, _, hy1_ne, _⟩ := hYsub y hyY
  have ⟨hRl, _, hRlast⟩ := hR
  have ⟨_, hnd, _⟩ := hRl
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hws.adj j hj)
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hlR : R[R.length - 1]'(by omega) = fk := getElem_last_of_getLast? hRlast (by omega)
  by_contra hne0
  have hi₀pos : 0 < i₀ := Nat.pos_of_ne_zero hne0
  let P₀ : List V := (R.drop 0).take (i₀ - 0 + 1)
  obtain ⟨hQ1, hQ1len, hp0A, hp0mem, hi₀even⟩ :=
    path_and_even_of_min_hub_neighbour_goodSet hBerge hws hHyp hyY hyz hAsub hR hRA h2y h2f₁ hu2
      hi₀pos hi₀lt hyi₀ hmin
  have hp0nefk : ∀ w ∈ P₀, w ≠ fk := by
    intro w hw he
    obtain ⟨k, hk, hki, rfl⟩ := hp0mem w hw
    have : k = R.length - 1 := hnd.getElem_inj_iff.mp (he.trans hlR.symm)
    omega
  have hQ1mem : ∀ w ∈ (x 2 :: (P₀ ++ [y])), w = x 2 ∨ w ∈ A ∨ w = y := by
    intro w hw
    rcases mem_cons_append_singleton.mp hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hp0A w h))
    · exact Or.inr (Or.inr h)
  have hx1Q1 : x 1 ∉ (x 2 :: (P₀ ++ [y])) := by
    intro hc; rcases hQ1mem (x 1) hc with h | h | h
    · exact hxne 1 2 (by omega) (by omega) (by omega) h
    · exact hxA 1 (by omega) h
    · exact hy1_ne h.symm
  have hQ2 : IsPathFrom G ((x 2 :: (P₀ ++ [y])) ++ [x 1]) (x 2) (x 1) := by
    refine isPathFrom_concat hQ1 (hYx1 y hyY) hx1Q1 ?_
    intro w hw hwne hadj
    rcases hQ1mem w hw with h | h | h
    · exact hx21 (h ▸ hadj.symm)
    · refine hp0nefk w ?_ (hu1 w h hadj)
      rcases mem_cons_append_singleton.mp hw with h' | h' | h'
      · exact absurd (h' ▸ h) (hxA 2 (by omega))
      · exact h'
      · exact absurd h' hwne
    · exact hwne h
  have hQ2len : pathLength ((x 2 :: (P₀ ++ [y])) ++ [x 1]) = i₀ + 3 := by
    have hlen : (x 2 :: (P₀ ++ [y])).length = i₀ + 3 := hQ1len
    simp only [pathLength, List.length_append, List.length_singleton]; omega
  have hQ2odd : Odd (pathLength ((x 2 :: (P₀ ++ [y])) ++ [x 1])) := by
    rw [hQ2len]; obtain ⟨m, hm⟩ := hi₀even; exact ⟨m + 1, by omega⟩
  have hQ2mem : ∀ w ∈ ((x 2 :: (P₀ ++ [y])) ++ [x 1]), w = x 2 ∨ w ∈ A ∨ w = y ∨ w = x 1 := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · rcases hQ1mem w h with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h)))
  exact false_of_odd_x2_x1_path_goodSet hF5 hws hHyp hyY hY0anti hy'0 hzy' hw₀0 hyw₀ hAsub hx20
    h2Y0 hQ2 hQ2odd (by omega) hQ2mem

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose `x₂` is adjacent to `x₀` but
not to `y`, and `A` is the vertex set of a path `f₁-⋯-f_k` with `f₁` adjacent to `x₀` and `x₂`, and
`f_k` adjacent to `x₁` and `y`. Suppose `f₁` is the only neighbour of `x₂` in `A`, `f_k` is the only
neighbour of `x₁` in `A`, and `y` has a neighbour in `A` other than `f_k`. Then `z` is `Y`-complete.
-/
theorem vertexComplete_z_of_goodSet_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y)
    (R : List V) (f₁ fk : V) (hR : IsPathFrom G R f₁ fk) (hRA : {w : V | w ∈ R} = A)
    (h0f₁ : G.Adj (x 0) f₁) (h2f₁ : G.Adj (x 2) f₁) (h1fk : G.Adj (x 1) fk)
    (hfne : f₁ ≠ fk)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁) (hu1 : ∀ a ∈ A, G.Adj (x 1) a → a = fk)
    (hnuy : ∃ a ∈ A, a ≠ fk ∧ G.Adj y a) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨hF5, _⟩ := hF6
  have ⟨_, hYanti, _, _, _, _⟩ := hHyp
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hf₁R : f₁ ∈ R := List.mem_of_mem_head? hR.2.1
  have hf₁A : f₁ ∈ A := hRA ▸ hf₁R
  have hfkA : fk ∈ A := hRA ▸ List.mem_of_mem_getLast? hR.2.2
  have hRmemA : ∀ w ∈ R, w ∈ A := fun w hw => hRA ▸ hw
  have hAmemR : ∀ w ∈ A, w ∈ R := fun w hw => by rw [← hRA] at hw; exact hw
  have hpos : 0 < R.length := List.length_pos_iff.mpr hR.1.1
  have h0R : R[0]'hpos = f₁ := getElem_zero_of_head? hR.2.1 hpos
  have hlR : R[R.length - 1]'(by omega) = fk := getElem_last_of_getLast? hR.2.2 hpos
  have hlen2 : 2 ≤ R.length := by
    by_contra hcon
    exact hfne (h0R.symm.trans ((getElem_congr_idx R _ _ (by omega)).symm.trans hlR))
  have hS : IsPathFrom G (x 2 :: R) (x 2) fk :=
    isPathFrom_cons hR h2f₁ (fun h => hxA 2 (by omega) (hRmemA _ h))
      (fun w hw hwne hadj => hwne (hu2 w (hRmemA w hw) hadj))
  have hSmem : ∀ w ∈ (x 2 :: R), w = x 2 ∨ w ∈ A := fun w hw =>
    (List.mem_cons.mp hw).imp_right (hRmemA w)
  have hintSA : ∀ w ∈ interior (x 2 :: R), w ∈ A ∧ w ≠ fk := by
    intro w hw
    simp only [interior, List.tail_cons] at hw
    have hdl : R.dropLast = (R.drop 0).take (R.length - 2 - 0 + 1) := by
      rw [List.dropLast_eq_take]; simp only [List.drop_zero]; congr 1; omega
    rw [hdl] at hw
    have hmem : w ∈ {w : V | w ∈ R} \ {fk} := by
      rw [← setOf_mem_take_eq_diff_last hR hlen2]; exact hw
    exact ⟨hRmemA w hmem.1, hmem.2⟩
  have hzS : z ∉ (x 2 :: R) := by
    intro hc; rcases hSmem z hc with h | h
    · exact hxz 2 (by omega) h.symm
    · exact hzAmem h
  have hx1S : x 1 ∉ (x 2 :: R) := by
    intro hc; rcases hSmem (x 1) hc with h | h
    · exact hxne 1 2 (by omega) (by omega) (by omega) h
    · exact hxA 1 (by omega) h
  have hD : IsHoleList G (x 1 :: z :: (x 2 :: R)) := by
    refine isHoleList_of_path_add_two_vertices hS ?_ (hzx 2 (by omega)) h1fk
      (hzx 1 (by omega)) hzS hx1S (hzA fk hfkA) (fun hc => hx21 hc.symm)
      (fun w hw => hzA w (hintSA w hw).1)
      (fun w hw hadj => (hintSA w hw).2 (hu1 w (hintSA w hw).1 hadj))
    rw [pathLength.eq_1]; simp only [List.length_cons]; omega
  have hDlen4 : 4 < holeLength (x 1 :: z :: (x 2 :: R)) := by
    simp only [holeLength, List.length_cons]; omega
  by_contra hzYc
  obtain ⟨y', hy'Y, hzy'⟩ : ∃ w ∈ Y, ¬ G.Adj z w := by
    simpa only [VertexComplete, not_forall, exists_prop] using hzYc
  have hy'ney : y' ≠ y := fun he => hzy' (he ▸ hyz.symm)
  have hy'0 : y' ∈ Y \ {y} := ⟨hy'Y, hy'ney⟩
  have hY0anti : AnticonnectedSet G (Y \ {y}) :=
    hY0.resolve_left (fun he => by rw [he] at hy'0; exact hy'0)
  have h2Y0 : VertexComplete G (x 2) (Y \ {y}) := by
    rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
        with hL | hRt
    · exact hL.1
    · exact absurd hRt.1 hzYc
  obtain ⟨w₀, hw₀Y, hw₀ney, hyw₀⟩ :=
    exists_nonadj_of_anticonnected hYanti hyY hy'Y (Ne.symm hy'ney)
  have hw₀0 : w₀ ∈ Y \ {y} := ⟨hw₀Y, hw₀ney⟩
  -- Choose the first index before `fk` whose vertex on `R` is adjacent to `y`.
  have hex : ∃ i : ℕ, ∃ hi : i < R.length, i < R.length - 1 ∧ G.Adj y (R[i]'hi) := by
    obtain ⟨a, haA, hane, hya⟩ := hnuy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hAmemR a haA)
    refine ⟨k, hk, ?_, hya⟩
    rcases Nat.lt_or_ge k (R.length - 1) with h | h
    · exact h
    · exact absurd (hlR ▸ getElem_congr_idx R _ _ (by omega)) hane
  obtain ⟨hi₀lt, hi₀k, hyi₀⟩ := Nat.find_spec hex
  set i₀ := Nat.find hex
  have hmin : ∀ j, j < i₀ → ∀ hj : j < R.length, ¬ G.Adj y (R[j]'hj) :=
    fun j hj hjl hadj => Nat.find_min hex hj ⟨hjl, by omega, hadj⟩
  have hi₀zero : i₀ = 0 := min_hub_neighbour_eq_zero_goodSet hF5 hws hHyp hyY hyz hY0anti
    hy'0 hzy' hw₀0 hyw₀ hAsub hR hRA hx20 h2y h2f₁ hu2 hu1 h2Y0 hi₀lt hi₀k hyi₀ hmin
  refine false_of_adj_hub_first_goodSet hF6 hws hHyp hyY hyz hY0anti hy'0 hzy' hw₀0 hyw₀
    hAsub hf₁A hf₁R hD hDlen4 hx20 h2y h0f₁ h2f₁ h2Y0 ?_
  rw [← h0R, ← getElem_congr_idx R hi₀lt hpos hi₀zero]
  exact hyi₀

end PaperLib.PerfectGraph
