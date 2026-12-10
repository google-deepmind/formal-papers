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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.OddOrShortAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.NoReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.ShorterHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.ParityTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A later neighbour of `y`

In the case where `x₂` is `Y₀`-complete, let `pᵢ` be the last neighbour of `x₂` on `P`, and let `pⱼ`
be the first neighbour of `y` after it. This file shows that `j > i` is impossible, by a parity
argument on holes through `pᵢ, …, pⱼ`.

## Main results

* `false_of_separated_neighbour`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Proves that `z` is `Y`-complete using the even path `W = (x 2 :: sl) ++ [y]` between
`(Y \ {y}) ∪ {z}` and `{x 0, x 1}`. -/
private theorem vertexComplete_z_of_separated [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx20 : ¬ G.Adj (x 2) (x 0))
    {i j : ℕ} (hi : 0 < i) (hj : j + 1 < P.length) (hij : i < j) (hjieven : Even (j - i))
    (hWp : IsPathFrom G ((x 2 :: (P.drop i).take (j - i + 1)) ++ [y]) (x 2) y) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, hYanti, hYx0, hYx1, _, _⟩ := hHyp
  have hzx0 : G.Adj z (x 0) := hws.adj 0 (by omega)
  have hzx1 : G.Adj z (x 1) := hws.adj 1 (by omega)
  have hzx2 : G.Adj z (x 2) := hws.adj 2 le_rfl
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z w (hPI w hw)
  have hnopair : ∀ m (hm : m < P.length), 0 < m → m + 1 < P.length →
      ¬ (G.Adj (P[m]'hm) (x 0) ∧ G.Adj (P[m]'hm) (x 1)) :=
    fun m hm h1 h2 => not_adj_both_of_subset_wheelSystemA (A := wheelSystemA G z A₀ x 1)
      Set.Subset.rfl _ (hPI _ (getElem_mem_interior hP.1 hm h1 h2))
  set sl : List V := (P.drop i).take (j - i + 1)
  set W : List V := (x 2 :: sl) ++ [y]
  have hslmem : ∀ w ∈ sl, ∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ j ∧ (P[m]'hm) = w :=
    fun w hw => (mem_slice_iff P (le_of_lt hij) (by omega : j < P.length)).mp hw
  have hslen : sl.length = j - i + 1 := length_slice P (le_of_lt hij) (by omega)
  have hWlen : W.length = j - i + 3 := by
    simp only [W, List.length_append, List.length_cons, List.length_nil, hslen]
  have hX01 : AnticonnectedSet G ({x 0, x 1} : Set V) :=
    anticonnectedSet_pair (fun he => by have := hws.inj 0 (by omega) 1 (by omega) he; omega)
      (x0_not_adj_x1 hws)
  have hYx01 : ∀ w ∈ Y, VertexComplete G w ({x 0, x 1} : Set V) := by
    rintro w hw v (rfl | rfl)
    · exact (hYx0 w hw).symm
    · exact (hYx1 w hw).symm
  by_contra hzn
  have hY0e : (Y \ {y}).Nonempty := by
    rcases Set.eq_empty_or_nonempty (Y \ {y}) with he | hne
    · refine absurd (fun w hw => ?_) hzn
      by_cases hwy : w = y
      · exact hwy ▸ hyz.symm
      · exact (Set.eq_empty_iff_forall_notMem.mp he w ⟨hw, hwy⟩).elim
    · exact hne
  have hY0a : AnticonnectedSet G (Y \ {y}) := hY0.resolve_left hY0e.ne_empty
  have hzn0 : ¬ VertexComplete G z (Y \ {y}) := fun hc => hzn fun w hw => by
    by_cases hwy : w = y
    · exact hwy ▸ hyz.symm
    · exact hc w ⟨hw, hwy⟩
  have hXa : AnticonnectedSet G ((Y \ {y}) ∪ {z}) := anticonnectedSet_union_singleton hY0a hzn0
  have hyY0 : ¬ VertexComplete G y (Y \ {y}) :=
    exists_nonneighbour_of_anticonnected hYanti hyY hY0e
  have hWmem : ∀ w ∈ W, w = x 2 ∨ (∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ j ∧
      (P[m]'hm) = w) ∨ w = y := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · exact Or.inr (Or.inl (hslmem w hw))
    · exact Or.inr (Or.inr (List.mem_singleton.mp hw))
  have hx2Xc : VertexComplete G (x 2) ((Y \ {y}) ∪ {z}) := by
    rintro w (hw | hw)
    · exact hx2c w hw
    · exact (Set.mem_singleton_iff.mp hw) ▸ hzx2.symm
  have hXuniq : ∀ u ∈ W, (VertexComplete G u ((Y \ {y}) ∪ {z}) ↔ u = x 2) := by
    intro u hu
    refine ⟨fun hc => ?_, fun he => he ▸ hx2Xc⟩
    rcases hWmem u hu with he | ⟨m, hm, him, hmj, rfl⟩ | he
    · exact he
    · exact absurd (hc z (Or.inr rfl)).symm
        (hzint _ (getElem_mem_interior hP.1 hm (by omega) (by omega)))
    · exact absurd (fun w hw => he ▸ hc w (Or.inl hw)) hyY0
  have hYuniq : ∀ u ∈ W, (VertexComplete G u ({x 0, x 1} : Set V) ↔ u = y) := by
    intro u hu
    refine ⟨fun hc => ?_, fun he => he ▸ hYx01 y hyY⟩
    rcases hWmem u hu with he | ⟨m, hm, him, hmj, rfl⟩ | he
    · exact absurd (he ▸ hc (x 0) (by simp)) hx20
    · exact absurd ⟨hc (x 0) (by simp), hc (x 1) (by simp)⟩ (hnopair m hm (by omega) (by omega))
    · exact he
  have hdisj : Disjoint ((Y \ {y}) ∪ {z}) ({x 0, x 1} : Set V) := by
    rw [Set.disjoint_left]
    rintro w (hw | hw) hv
    · have ⟨_, hw0, hw1, _⟩ := hYsub w hw.1
      rcases hv with rfl | rfl
      · exact hw0 rfl
      · exact hw1 rfl
    · rw [Set.mem_singleton_iff] at hw; subst hw
      rcases hv with h | h
      · exact (hws.notMem_and_ne 0 (by omega)).2 h.symm
      · exact (hws.notMem_and_ne 1 (by omega)).2 h.symm
  have hcompl : G.IsCompleteBetween ((Y \ {y}) ∪ {z}) ({x 0, x 1} : Set V) := by
    rintro w (hw | hw)
    · exact hYx01 w hw.1
    · rw [Set.mem_singleton_iff] at hw; subst hw
      rintro v (rfl | rfl)
      · exact hzx0
      · exact hzx1
  have h137 := length_two_and_antipaths_of_even_path G hF5 _ _ hdisj
    hXa hX01 hcompl W (x 2) y hWp.1
    (by rw [pathLength.eq_1, hWlen]; obtain ⟨r, hr⟩ := hjieven; exact ⟨r + 1, by omega⟩)
    (by rw [pathLength.eq_1, hWlen]; omega) hWp.2.1 hWp.2.2 hXuniq hYuniq
  have hlen2 := h137.1
  rw [pathLength.eq_1, hWlen] at hlen2
  obtain ⟨r, hr⟩ := hjieven
  omega

omit [DecidableEq V] [Fintype V] in
/-- Shows that `Y \ {y}` is nonempty and anticonnected, and none of `y`, `P[j]`, or
`P[P.length - 2]` is `Y \ {y}`-complete. -/
private theorem not_vertexComplete_j_and_penultimate [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hP5 : 5 ≤ P.length)
    (hx2y : ¬ G.Adj (x 2) y) (hx21 : ¬ G.Adj (x 2) (x 1)) (hzY : VertexComplete G z Y)
    (hnoP : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hyI : ∃ w ∈ interior P, G.Adj y w)
    {i j : ℕ} (hi : 0 < i) (hin : i + 1 < P.length) (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hj : j + 1 < P.length) (hij : i < j) (hyj : G.Adj y (P[j]'(by omega)))
    (hjieven : Even (j - i)) (hnieven : Even (P.length - i)) :
    (Y \ {y}).Nonempty ∧ AnticonnectedSet G (Y \ {y}) ∧
      ¬ VertexComplete G y (Y \ {y}) ∧
      ¬ VertexComplete G (P[j]'(by omega)) (Y \ {y}) ∧
      ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}) := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨_, hYanti, _, hYx1, _, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hPlast (by omega)
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z w (hPI w hw)
  have hpjY : ¬ VertexComplete G (P[j]'(by omega)) Y := by
    intro hpj
    have hdrop : IsPathFrom G (P.drop j) (P[j]'(by omega)) (P[P.length - 1]'(by omega)) :=
      isPathFrom_drop_getElem hPl hj
    have hnoedge : ¬ ∃ u ∈ P.drop j, ∃ v ∈ P.drop j, EdgeComplete G Y u v := by
      rintro ⟨u, hu, v, hv, hE⟩
      obtain ⟨a, ha, hja, rfl⟩ := mem_drop_index hu
      obtain ⟨b, hb, hjb, rfl⟩ := mem_drop_index hv
      rcases (path_adj_iff hPl ha hb).mp hE.1 with rfl | rfl
      · exact hnoP a hb hE
      · exact hnoP b ha (edgeComplete_symm hE)
    obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_vertexComplete G hBerge Y hYanti
      (P.drop j) _ _ hdrop (fun w hw => hYout w (List.mem_of_mem_drop hw))
      (by rw [pathLength.eq_1, List.length_drop]
          obtain ⟨r, hr⟩ := hnieven; obtain ⟨s, hs⟩ := hjieven; exact ⟨r - s - 1, by omega⟩)
      hpj (by rw [hlastP]; exact hYx1) hnoedge z hzY
    rw [mem_interior_iff_of_pathFrom hdrop] at hw
    obtain ⟨m, hm, hjm, rfl⟩ := mem_drop_index hw.1
    refine hzint _ (getElem_mem_interior hPl hm (by omega) ?_) hzw
    by_contra hcon
    exact hw.2.2 (hPnd.getElem_inj_iff.mpr (by omega))
  have hY0e : (Y \ {y}).Nonempty := by
    rcases Set.eq_empty_or_nonempty (Y \ {y}) with he | hne
    · refine absurd (fun w hw => ?_) hpjY
      by_cases hwy : w = y
      · exact hwy ▸ hyj.symm
      · exact (Set.eq_empty_iff_forall_notMem.mp he w ⟨hw, hwy⟩).elim
    · exact hne
  have hY0a : AnticonnectedSet G (Y \ {y}) := hY0.resolve_left hY0e.ne_empty
  have hyY0 : ¬ VertexComplete G y (Y \ {y}) :=
    exists_nonneighbour_of_anticonnected hYanti hyY hY0e
  have hpjY0 : ¬ VertexComplete G (P[j]'(by omega)) (Y \ {y}) := fun hc => hpjY fun w hw => by
    by_cases hwy : w = y
    · exact hwy ▸ hyj.symm
    · exact hc w ⟨hw, hwy⟩
  have hypn : G.Adj y (P[P.length - 2]'(by omega)) := by
    rcases adj_third_term_or_last hG hws hHyp hyY hyz hP hP5 hPI hx21
      ⟨⟨_, getElem_mem_interior hPl (by omega) hi hin, hxI⟩, hyI⟩ with h | h
    · exact absurd h.symm hx2y
    · exact h
  have hpnY : ¬ VertexComplete G (P[P.length - 2]'(by omega)) Y := by
    intro hc
    refine hnoP (P.length - 2) (by omega) ⟨path_adj_succ hPl (by omega), hc, ?_⟩
    rw [getElem_idx_congr (l := P) (by omega : P.length - 2 + 1 = P.length - 1) (by omega)
      (by omega), hlastP]
    exact hYx1
  have hpnY0 : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}) := fun hc =>
    hpnY fun w hw => by
      by_cases hwy : w = y
      · exact hwy ▸ hypn.symm
      · exact hc w ⟨hw, hwy⟩
  exact ⟨hY0e, hY0a, hyY0, hpjY0, hpnY0⟩

omit [DecidableEq V] [Fintype V] in
/-- Dropping a last vertex `y` that is not `Z`-complete leaves the set of `Z`-complete edge indices
unchanged. -/
private theorem completeEdge_indices_append_singleton {G : SimpleGraph V} {Z : Set V}
    {Q : List V} {y : V} (hyZ : ¬ VertexComplete G y Z) :
    {t : ℕ | ∃ h : t + 1 < (Q ++ [y]).length,
        EdgeComplete G Z ((Q ++ [y])[t]'(by omega)) ((Q ++ [y])[t + 1]'h)} =
      {t : ℕ | ∃ h : t + 1 < Q.length,
        EdgeComplete G Z (Q[t]'(by omega)) (Q[t + 1]'h)} := by
  have hWlen : (Q ++ [y]).length = Q.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hWy : ∀ (h : Q.length < (Q ++ [y]).length), ((Q ++ [y])[Q.length]'h) = y := fun _ => by
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  ext t; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hE⟩
    have ht : t + 1 < Q.length := by
      by_contra hcon
      have hteq : t + 1 = Q.length := by omega
      have hv : ((Q ++ [y])[t + 1]'h) = y := by
        rw [getElem_idx_congr (l := Q ++ [y]) hteq h (by omega)]; exact hWy _
      exact hyZ (hv ▸ hE.2.2)
    rw [List.getElem_append_left (by omega : t < Q.length), List.getElem_append_left ht] at hE
    exact ⟨ht, hE⟩
  · rintro ⟨h, hE⟩
    have h' : t + 1 < (Q ++ [y]).length := by omega
    refine ⟨h', ?_⟩
    rwa [List.getElem_append_left (by omega : t < Q.length), List.getElem_append_left h]

omit [DecidableEq V] [Fintype V] in
/-- Proves that `Q = x 2 :: sl` has an odd number of `(Y \ {y})`-complete edges by applying
`odd_completeEdges_or_short_antipath` to `W = Q ++ [y]`. -/
private theorem odd_completeEdges_Q_of_separated [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hY0a : AnticonnectedSet G (Y \ {y})) (hyY0 : ¬ VertexComplete G y (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx20 : ¬ G.Adj (x 2) (x 0))
    {i j : ℕ} (hi : 0 < i) (hj : j + 1 < P.length) (hij : i < j) (hjieven : Even (j - i))
    (hQp : IsPathFrom G (x 2 :: (P.drop i).take (j - i + 1)) (x 2) (P[j]'(by omega)))
    (hWp : IsPathFrom G ((x 2 :: (P.drop i).take (j - i + 1)) ++ [y]) (x 2) y) :
    Odd {t : ℕ | ∃ h : t + 1 < (x 2 :: (P.drop i).take (j - i + 1)).length,
      EdgeComplete G (Y \ {y}) ((x 2 :: (P.drop i).take (j - i + 1))[t]'(by omega))
        ((x 2 :: (P.drop i).take (j - i + 1))[t + 1]'h)}.ncard := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have hzx0 : G.Adj z (x 0) := hws.adj 0 (by omega)
  have hzx1 : G.Adj z (x 1) := hws.adj 1 (by omega)
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z w (hPI w hw)
  have hnopair : ∀ m (hm : m < P.length), 0 < m → m + 1 < P.length →
      ¬ (G.Adj (P[m]'hm) (x 0) ∧ G.Adj (P[m]'hm) (x 1)) :=
    fun m hm h1 h2 => not_adj_both_of_subset_wheelSystemA (A := wheelSystemA G z A₀ x 1)
      Set.Subset.rfl _ (hPI _ (getElem_mem_interior hP.1 hm h1 h2))
  set sl : List V := (P.drop i).take (j - i + 1)
  set Q : List V := x 2 :: sl with hQdef
  set W : List V := Q ++ [y] with hWdef
  have hslmem : ∀ w ∈ sl, ∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ j ∧ (P[m]'hm) = w :=
    fun w hw => (mem_slice_iff P (le_of_lt hij) (by omega : j < P.length)).mp hw
  have hslen : sl.length = j - i + 1 := length_slice P (le_of_lt hij) (by omega)
  have hQlen : Q.length = j - i + 2 := by
    simp only [hQdef, List.length_cons, hslen]
  have hWlen : W.length = j - i + 3 := by
    simp only [hWdef, List.length_append, List.length_singleton, hQlen]
  have hji2 : i + 2 ≤ j := by obtain ⟨r, hr⟩ := hjieven; omega
  have hQP : ∀ s (hs : s + 1 < Q.length) {m : ℕ} (h : m < P.length), m = i + s →
      (Q[s + 1]'hs) = (P[m]'h) := fun s hs m h he => by
    rw [show (Q[s + 1]'hs) = sl[s]'(by simp only [hQdef, List.length_cons] at hs; omega) from rfl]
    exact getElem_slice' P _ h he
  have hidx := completeEdge_indices_append_singleton (G := G) (Q := Q) hyY0
  have hX01 : AnticonnectedSet G ({x 0, x 1} : Set V) :=
    anticonnectedSet_pair (fun he => by have := hws.inj 0 (by omega) 1 (by omega) he; omega)
      (x0_not_adj_x1 hws)
  have hYx01 : ∀ w ∈ Y, VertexComplete G w ({x 0, x 1} : Set V) := by
    rintro w hw v (rfl | rfl)
    · exact (hYx0 w hw).symm
    · exact (hYx1 w hw).symm
  have hdisj2 : Disjoint (Y \ {y}) ({x 0, x 1} : Set V) := by
    rw [Set.disjoint_left]
    intro w hw hv
    have ⟨_, hw0, hw1, _⟩ := hYsub w hw.1
    rcases hv with rfl | rfl
    · exact hw0 rfl
    · exact hw1 rfl
  have hWmem : ∀ w ∈ W, w = x 2 ∨ (∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ j ∧
      (P[m]'hm) = w) ∨ w = y := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · exact Or.inr (Or.inl (hslmem w hw))
    · exact Or.inr (Or.inr (List.mem_singleton.mp hw))
  have hYuniq : ∀ w ∈ W, (VertexComplete G w ({x 0, x 1} : Set V) ↔ w = y) := by
    intro u hu
    refine ⟨fun hc => ?_, fun he => he ▸ hYx01 y hyY⟩
    rcases hWmem u hu with he | ⟨m, hm, him, hmj, rfl⟩ | he
    · exact absurd (he ▸ hc (x 0) (by simp)) hx20
    · exact absurd ⟨hc (x 0) (by simp), hc (x 1) (by simp)⟩ (hnopair m hm (by omega) (by omega))
    · exact he
  have hWdl : W.dropLast = Q := by simp only [hWdef, List.dropLast_concat]
  have hlast1 : W.dropLast.getLast? = some (P[j]'(by omega)) := by rw [hWdl]; exact hQp.2.2
  have hlast2 : W.dropLast.dropLast.getLast? = some (P[j - 1]'(by omega)) := by
    rw [hWdl, List.dropLast_eq_take, getLast?_take (by omega) (by omega),
      List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [getElem_idx_congr (l := Q) (by omega : Q.length - 1 - 1 = (j - i - 1) + 1)
        (by omega) (by omega),
      hQP (j - i - 1) (by omega) (m := j - 1) (by omega) (by omega)]
  have hzX01 : VertexComplete G z ({x 0, x 1} : Set V) := by
    rintro v (rfl | rfl)
    · exact hzx0
    · exact hzx1
  have h182 := odd_completeEdges_or_short_antipath G hG (Y \ {y}) ({x 0, x 1} : Set V)
    hdisj2 hY0a hX01 (fun w hw => hYx01 w hw.1) W (x 2) _ _ y hWp.1
    (by rw [pathLength.eq_1, hWlen]; obtain ⟨r, hr⟩ := hjieven; exact ⟨r + 1, by omega⟩)
    (by rw [pathLength.eq_1, hWlen]; omega) hWp.2.1 hWp.2.2 hlast1 hlast2
    hx2c hyY0 hYuniq
    ⟨z, hzX01, hzint _ (getElem_mem_interior hP.1 (by omega) (by omega) (by omega)),
      hzint _ (getElem_mem_interior hP.1 (by omega) (by omega) (by omega))⟩
  have hoddW : Odd {e : Sym2 V | ∃ u ∈ W, ∃ v ∈ W,
      e = s(u, v) ∧ EdgeComplete G (Y \ {y}) u v}.ncard := by
    rcases h182 with h | ⟨h3, -⟩
    · exact h
    · rw [hWlen] at h3; omega
  rw [← hidx, ← ncard_pathEdges (Y := Y \ {y}) hWp.1]
  exact hoddW

omit [DecidableEq V] [Fintype V] in
/-- Builds the wheel `(z :: x 2 :: P.drop i, Y \ {y})` from the odd count of `(Y \ {y})`-complete
edges along `x 2 :: (P.drop i).take (j - i + 1)`. -/
private theorem isWheel_shorter_hole_of_odd_Q [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    (hY0e : (Y \ {y}).Nonempty) (hY0a : AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hzP : z ∉ P)
    (hzY : VertexComplete G z Y)
    {i j : ℕ} (hj : j + 1 < P.length) (hij : i < j) (hji2 : i + 2 ≤ j)
    (hC₁ : IsHoleList G (z :: x 2 :: P.drop i))
    (hoddQ : Odd {t : ℕ | ∃ h : t + 1 < (x 2 :: (P.drop i).take (j - i + 1)).length,
      EdgeComplete G (Y \ {y}) ((x 2 :: (P.drop i).take (j - i + 1))[t]'(by omega))
        ((x 2 :: (P.drop i).take (j - i + 1))[t + 1]'h)}.ncard) :
    IsWheel G (z :: x 2 :: P.drop i) (Y \ {y}) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hPlast (by omega)
  have hzx1 : G.Adj z (x 1) := hws.adj 1 (by omega)
  set sl : List V := (P.drop i).take (j - i + 1)
  set Q : List V := x 2 :: sl with hQdef
  set C₁ : List V := z :: x 2 :: P.drop i with hC₁def
  have hslen : sl.length = j - i + 1 := length_slice P (le_of_lt hij) (by omega)
  have hQlen : Q.length = j - i + 2 := by simp only [hQdef, List.length_cons, hslen]
  have hC₁len : C₁.length = P.length - i + 2 := by
    simp only [hC₁def, List.length_cons, List.length_drop]
  have hL6 : 6 ≤ C₁.length := by omega
  have hmemP : ∀ m (hm : m < P.length), i ≤ m → (P[m]'hm) ∈ C₁ := by
    intro m hm him
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    rw [List.mem_iff_getElem]
    exact ⟨m - i, by rw [List.length_drop]; omega, by
      rw [List.getElem_drop]; exact hPnd.getElem_inj_iff.mpr (by omega)⟩
  have hCY : ∀ w ∈ C₁, w ∉ Y := by
    intro w hw hwY
    have ⟨hwz, _, _, hw2⟩ := hYsub w hwY
    rcases List.mem_cons.mp hw with hw | hw
    · exact hwz hw
    rcases List.mem_cons.mp hw with hw | hw
    · exact hw2 hw
    · exact hYout w (List.mem_of_mem_drop hw) hwY
  have hQmem : ∀ s (hs : s < Q.length), (Q[s]'hs) ∈ C₁ ∧ (Q[s]'hs) ≠ x 1 ∧ (Q[s]'hs) ≠ z := by
    intro s hs
    rcases s with _ | s
    · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        fun hc => by have := hws.inj 2 le_rfl 1 (by omega) hc; omega,
        (hws.notMem_and_ne 2 le_rfl).2⟩
    · have he : (Q[s + 1]'hs) = (P[i + s]'(by omega)) := getElem_slice' P _ (by omega) rfl
      refine ⟨he ▸ hmemP _ _ (by omega), ?_, fun hc => hzP ((he ▸ hc) ▸ List.getElem_mem _)⟩
      rw [he, ← hlastP]; exact fun hc => by have := hPnd.getElem_inj_iff.mp hc; omega
  have hzY0 : VertexComplete G z (Y \ {y}) := fun w hw => hzY w hw.1
  have hEx1z : EdgeComplete G (Y \ {y}) (x 1) z := ⟨hzx1.symm, fun w hw => hYx1 w hw.1, hzY0⟩
  have hx1C : x 1 ∈ C₁ := hlastP ▸ hmemP (P.length - 1) (by omega) (by omega)
  obtain ⟨t, ht, hEt⟩ : ∃ t, ∃ h : t + 1 < Q.length,
      EdgeComplete G (Y \ {y}) (Q[t]'(by omega)) (Q[t + 1]'h) := by
    have hne : {t : ℕ | ∃ h : t + 1 < Q.length,
        EdgeComplete G (Y \ {y}) (Q[t]'(by omega)) (Q[t + 1]'h)}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.ncard_empty] at hoddQ
      exact Nat.not_odd_zero hoddQ
    obtain ⟨t, hmem⟩ := hne
    exact ⟨t, hmem.1, hmem.2⟩
  exact ⟨hC₁, by simpa only [holeLength] using hL6, hY0e, hY0a,
    fun v hv hvY => hCY v hv hvY.1,
    x 1, z, _, _, hx1C, List.mem_cons_self, (hQmem t (by omega)).1, (hQmem (t + 1) ht).1,
    hEx1z, hEt, fun hc => (hQmem t (by omega)).2.1 hc.symm,
    fun hc => (hQmem (t + 1) ht).2.1 hc.symm,
    fun hc => (hQmem t (by omega)).2.2 hc.symm, fun hc => (hQmem (t + 1) ht).2.2 hc.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction from the wheel `(C₁, Y \ {y})` and the odd count of `(Y \ {y})`-complete
edges along `Q = x 2 :: sl` by comparing the wheel parities of `P[j]` and `P[P.length - 2]`. -/
private theorem false_of_wheel_parities_separated [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    (hY0e : (Y \ {y}).Nonempty) (hY0a : AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hzP : z ∉ P)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hzY : VertexComplete G z Y)
    {i j : ℕ} (hj : j + 1 < P.length) (hij : i < j) (hji2 : i + 2 ≤ j)
    (hC₁ : IsHoleList G (z :: x 2 :: P.drop i))
    (hpjY0 : ¬ VertexComplete G (P[j]'(by omega)) (Y \ {y}))
    (hpnY0 : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}))
    (hoddQ : Odd {t : ℕ | ∃ h : t + 1 < (x 2 :: (P.drop i).take (j - i + 1)).length,
      EdgeComplete G (Y \ {y}) ((x 2 :: (P.drop i).take (j - i + 1))[t]'(by omega))
        ((x 2 :: (P.drop i).take (j - i + 1))[t + 1]'h)}.ncard) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  have ⟨_, _, hPlast⟩ := hP
  have ⟨_, hC₁nd, _⟩ := hC₁
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 := getElem_last_of_getLast? hPlast (by omega)
  have hzx1 : G.Adj z (x 1) := hws.adj 1 (by omega)
  have hzx2 : G.Adj z (x 2) := hws.adj 2 le_rfl
  set sl : List V := (P.drop i).take (j - i + 1)
  set Q : List V := x 2 :: sl with hQdef
  set C₁ : List V := z :: x 2 :: P.drop i with hC₁def
  have hslen : sl.length = j - i + 1 := length_slice P (le_of_lt hij) (by omega)
  have hQlen : Q.length = j - i + 2 := by
    simp only [hQdef, List.length_cons, hslen]
  have hC₁len : C₁.length = P.length - i + 2 := by
    simp only [hC₁def, List.length_cons, List.length_drop]
  have hn : 0 < C₁.length := by omega
  have hC1P : ∀ m (hm : m < P.length) (him : i ≤ m) (ht : m - i + 2 < C₁.length),
      (C₁[m - i + 2]'ht) = (P[m]'hm) := fun m hm him ht =>
    getElem_shorter_hole hm him (by rw [← hC₁def]; exact ht)
  have hC1last : ∀ (h : C₁.length - 1 < C₁.length), (C₁[C₁.length - 1]'h) = x 1 := fun h => by
    rw [getElem_idx_congr (l := C₁) (by omega : C₁.length - 1 = (P.length - 1) - i + 2) h
        (by omega), hC1P (P.length - 1) (by omega) (by omega) (by omega)]
    exact hlastP
  have hC1pen : ∀ (h : C₁.length - 2 < C₁.length),
      (C₁[C₁.length - 2]'h) = (P[P.length - 2]'(by omega)) := fun h => by
    rw [getElem_idx_congr (l := C₁) (by omega : C₁.length - 2 = (P.length - 2) - i + 2) h
        (by omega)]
    exact hC1P (P.length - 2) (by omega) (by omega) (by omega)
  have hzY0 : VertexComplete G z (Y \ {y}) := fun w hw => hzY w hw.1
  have hEx1z : EdgeComplete G (Y \ {y}) (x 1) z := ⟨hzx1.symm, fun w hw => hYx1 w hw.1, hzY0⟩
  have hWheel : IsWheel G C₁ (Y \ {y}) :=
    isWheel_shorter_hole_of_odd_Q hws hHyp hY0e hY0a hP hPI hzP hzY hj hij hji2 hC₁ hoddQ
  have hce0 : CycEdge G (Y \ {y}) C₁ 0 :=
    ⟨z, x 2, by rw [Nat.zero_mod, List.getElem?_eq_getElem hn]; rfl,
      by rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C₁.length),
        List.getElem?_eq_getElem (by omega : 0 + 1 < C₁.length)]; rfl, ⟨hzx2, hzY0, hx2c⟩⟩
  have hcelast : CycEdge G (Y \ {y}) C₁ (C₁.length - 1) :=
    ⟨x 1, z, by
      rw [Nat.mod_eq_of_lt (by omega : C₁.length - 1 < C₁.length),
        List.getElem?_eq_getElem (by omega : C₁.length - 1 < C₁.length), hC1last],
      by rw [show C₁.length - 1 + 1 = C₁.length by omega, Nat.mod_self,
        List.getElem?_eq_getElem hn]; rfl, hEx1z⟩
  have hcen2 : ¬ CycEdge G (Y \ {y}) C₁ (C₁.length - 2) := by
    rintro ⟨u, v, hu, -, hE⟩
    rw [Nat.mod_eq_of_lt (by omega : C₁.length - 2 < C₁.length),
      List.getElem?_eq_getElem (by omega : C₁.length - 2 < C₁.length), hC1pen] at hu
    exact hpnY0 ((Option.some.inj hu) ▸ hE.2.1)
  have hcnt1 : cycCount G (Y \ {y}) C₁ 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cycCount_succ, cycCount_zero, ite_eq_left hce0]
  have hpre : Q <+: C₁.rotate 1 := by
    rw [show C₁.rotate 1 = (x 2 :: P.drop i) ++ [z] by
      simp only [hC₁def, List.rotate_cons_succ, List.rotate_zero]]
    obtain ⟨u, hu⟩ : sl <+: (P.drop i ++ [z]) :=
      (List.take_prefix _ _).trans (List.prefix_append _ _)
    exact ⟨u, by rw [hQdef]; simp only [List.cons_append, hu]⟩
  have harc := arc_count (G := G) (Y := Y \ {y}) hC₁ hpre rfl (by omega)
  rw [hcnt1, show 1 + (Q.length - 1) = j - i + 2 by omega] at harc
  have hevenTot : cycCount G (Y \ {y}) C₁ C₁.length % 2 = 0 :=
    Nat.even_iff.mp (even_cycCount_of_wheel hBerge hWheel)
  have e1 : cycCount G (Y \ {y}) C₁ (C₁.length - 1) = cycCount G (Y \ {y}) C₁ (C₁.length - 2) := by
    have h := cycCount_succ (G := G) (Y := Y \ {y}) (C := C₁) (C₁.length - 2)
    rw [ite_eq_right hcen2, show C₁.length - 2 + 1 = C₁.length - 1 by omega] at h; omega
  have e2 : cycCount G (Y \ {y}) C₁ C₁.length = cycCount G (Y \ {y}) C₁ (C₁.length - 1) + 1 := by
    have h := cycCount_succ (G := G) (Y := Y \ {y}) (C := C₁) (C₁.length - 1)
    rw [ite_eq_left hcelast, show C₁.length - 1 + 1 = C₁.length by omega] at h; omega
  have hJeven : cycCount G (Y \ {y}) C₁ (j - i + 2) % 2 = 0 := by
    have hoddQ' : Odd {t : ℕ | ∃ h : t + 1 < Q.length,
        EdgeComplete G (Y \ {y}) (Q[t]'(by omega)) (Q[t + 1]'h)}.ncard := hoddQ
    have hq := Nat.odd_iff.mp hoddQ'; omega
  rcases eq_or_lt_of_le (by omega : j - i + 2 ≤ C₁.length - 2) with heq | hlt
  · rw [heq] at hJeven; omega
  · have hne : (C₁[j - i + 2]'(by omega)) ≠ (C₁[C₁.length - 2]'(by omega)) := fun he => by
      have := hC₁nd.getElem_inj_iff.mp he; omega
    have hns : ¬ SameWheelParity G C₁ (Y \ {y})
        (C₁[j - i + 2]'(by omega)) (C₁[C₁.length - 2]'(by omega)) := by
      rw [sameWheelParity_iff hC₁ (even_cycCount_of_wheel hBerge hWheel)
        (by omega) (by omega) (by omega)]; omega
    refine false_of_oppositeWheelParity hG hWheel ?_ ?_
      ⟨hne, List.getElem_mem _, List.getElem_mem _, hns⟩
    · rw [hC1P j (by omega) (by omega) (by omega)]; exact hpjY0
    · rw [hC1pen]; exact hpnY0

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `y` is adjacent to `z`, `x₂` is
`Y₀`-complete and adjacent to none of `y`, `x₀` and `x₁`, and if `z` is `Y`-complete then `P` has no
`Y`-complete edge. Let `pᵢ` be the last neighbour of `x₂` on `P`. Then there is no `j > i` such that
`pⱼ` is the first neighbour of `y` at or after `pᵢ`. -/
theorem false_of_separated_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hyz : G.Adj y z) (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx2y : ¬ G.Adj (x 2) y)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hno : VertexComplete G z Y → ∀ k (hk : k + 1 < P.length),
      ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hyI : ∃ w ∈ interior P, G.Adj y w)
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i))
    {j : ℕ} (hj : j + 1 < P.length) (hij : i < j)
    (hyj : G.Adj y (P[j]'(by omega)))
    (hmin : ∀ k (hk : k < P.length), i ≤ k → k < j → ¬ G.Adj y (P[k]'hk)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨hyz_ne, _, _, hynex2⟩ := hYsub y hyY
  have ⟨hPl, _, _⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨hzP, hx2P, _, -⟩ := rim_path_facts hBerge hws Set.Subset.rfl hP hPI (by omega)
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z w (hPI w hw)
  have hzx0 : G.Adj z (x 0) := hws.adj 0 (by omega)
  have hzx1 : G.Adj z (x 1) := hws.adj 1 (by omega)
  have hzx2 : G.Adj z (x 2) := hws.adj 2 le_rfl
  set sl : List V := (P.drop i).take (j - i + 1)
  have hslmem : ∀ w ∈ sl, ∃ m, ∃ hm : m < P.length, i ≤ m ∧ m ≤ j ∧ (P[m]'hm) = w :=
    fun w hw => (mem_slice_iff P (le_of_lt hij) (by omega : j < P.length)).mp hw
  have hslint : ∀ w ∈ sl, w ∈ interior P := fun w hw => by
    obtain ⟨m, hm, him, hmj, rfl⟩ := hslmem w hw
    exact getElem_mem_interior hPl hm (by omega) (by omega)
  have hslP : ∀ w ∈ sl, w ∈ P := fun w hw => interior_subset (hslint w hw)
  set Q : List V := x 2 :: sl
  have hQp : IsPathFrom G Q (x 2) (P[j]'(by omega)) := by
    refine isPathFrom_cons_of_only_adj_start
      (isPathFrom_slice hPl hij (by omega)) hxI (fun hmem => hx2P (hslP _ hmem)) ?_
    intro w hw hwne hadj
    obtain ⟨m, hm, him, _, rfl⟩ := hslmem w hw
    exact hwne (hPnd.getElem_inj_iff.mpr ((hlast m hm him).mp hadj))
  set W : List V := Q ++ [y]
  have hslen : sl.length = j - i + 1 := length_slice P (le_of_lt hij) (by omega)
  have hWlen : W.length = j - i + 3 := by
    simp only [W, Q, List.length_append, List.length_cons, List.length_nil, hslen]
  have hWp : IsPathFrom G W (x 2) y := by
    refine isPathFrom_snoc hQp hyj ?_ ?_
    · intro hmem
      rcases List.mem_cons.mp hmem with he | he
      · exact hynex2 he
      · exact hYout y (hslP _ he) hyY
    · intro w hw hwne
      rcases List.mem_cons.mp hw with he | he
      · rw [he]; exact fun hadj => hx2y hadj.symm
      · obtain ⟨m, hm, him, hmj, rfl⟩ := hslmem w he
        intro hadj
        rcases Nat.lt_or_ge m j with hlt | hge
        · exact hmin m hm him hlt hadj
        · exact hwne (hPnd.getElem_inj_iff.mpr (by omega))
  have hH : IsHoleList G (z :: W) := by
    refine isHoleList_of_path_add_vertex hWp (by rw [pathLength.eq_1, hWlen]; omega)
      hzx2 hyz.symm ?_ ?_
    · intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · rcases List.mem_cons.mp hmem with he | he
        · exact (hws.notMem_and_ne 2 le_rfl).2 he.symm
        · exact hzP (hslP _ he)
      · exact hyz_ne (List.mem_singleton.mp hmem).symm
    · intro w hw
      simp only [W, Q, interior, List.cons_append, List.tail_cons, List.dropLast_concat] at hw
      exact hzint w (hslint w hw)
  have hjieven : Even (j - i) := by
    have h := hBerge.even_of_isHoleList hH
    simp only [holeLength, List.length_cons, hWlen] at h
    obtain ⟨r, hr⟩ := h; exact ⟨r - 2, by omega⟩
  have hC₁ : IsHoleList G (z :: x 2 :: P.drop i) :=
    isHoleList_cons_cons_drop hP hPI (fun w hw => wheelSystemA_no_z w hw) hzx1 hzx2
      hzP hx2P hi (by omega) hlast
  have hnieven : Even (P.length - i) := by
    have h := hBerge.even_of_isHoleList hC₁
    simp only [holeLength, List.length_cons, List.length_drop] at h
    obtain ⟨r, hr⟩ := h; exact ⟨r - 1, by omega⟩
  have hji2 : i + 2 ≤ j := by obtain ⟨r, hr⟩ := hjieven; omega
  have hzY := vertexComplete_z_of_separated hF5 hws hHyp hyY hyz hY0 hP hPI hx2c hx20
    hi hj hij hjieven hWp
  obtain ⟨hY0e, hY0a, hyY0, hpjY0, hpnY0⟩ := not_vertexComplete_j_and_penultimate hG hws hHyp
    hyY hyz hY0 hP hPI hP5 hx2y hx21 hzY (hno hzY) hyI hi hin hxI hj hij hyj hjieven hnieven
  have hoddQ := odd_completeEdges_Q_of_separated hG hws hHyp hyY hY0a hyY0 hP hPI hx2c hx20
    hi hj hij hjieven hQp hWp
  exact false_of_wheel_parities_separated hG hws hHyp hY0e hY0a hP hPI hzP hx2c hzY
    hj hij hji2 hC₁ hpjY0 hpnY0 hoddQ

end PaperLib.PerfectGraph
