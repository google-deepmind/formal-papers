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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.IsolatedCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.UniqueNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The final contradiction

This file ends the case where `x₂` misses `y` but sees `x₀`. Once `A` is a path `f₁-⋯-f_k` with
unique neighbours at its ends and `z` is `Y`-complete, the result on holes with two adjacent
complete vertices and the result on odd paths with complete ends give a contradiction.

## Main results

* `false_of_goodSet_path`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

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
/-- The unique neighbour `fk` of `x 1` in `A` cannot be `Y`-complete when `z` is `Y`-complete. -/
private theorem not_vertexComplete_last_of_goodSet_path [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' →
        HeightTwoConclusion G z A₀ x Y') ∧ HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {f₁ fk : V} (hf₁A : f₁ ∈ A) (hfkA : fk ∈ A) (h0f₁ : G.Adj (x 0) f₁) (h1fk : G.Adj (x 1) fk)
    (hu1 : ∀ a ∈ A, G.Adj (x 1) a → a = fk) (hzY : VertexComplete G z Y) :
    ¬ VertexComplete G fk Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  have ⟨_, hAconn, _, _, _, _, _⟩ := hA
  have hx0ne1 : x 0 ≠ x 1 := fun he => by have := hws.inj 0 (by omega) 1 (by omega) he; omega
  obtain ⟨P, hP, hPint⟩ := exists_path_interior_in hAconn ⟨f₁, hf₁A, h0f₁⟩ ⟨fk, hfkA, h1fk⟩
  have hPlen : 3 ≤ P.length := three_le_length_of_not_adj hP hx0ne1 (x0_not_adj_x1 hws)
  have hPL : P[P.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hP.2.2 (by omega)
  have hpnint : (P[P.length - 2]'(by omega)) ∈ interior P :=
    getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
  have hpnadj : G.Adj (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) := by
    have h := path_adj_succ hP.1 (i := P.length - 2) (by omega)
    have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rwa [hidx] at h
  have hpnfk : (P[P.length - 2]'(by omega)) = fk := hu1 _ (hPint _ hpnint) (hPL ▸ hpnadj.symm)
  obtain ⟨_, hnoEdge, _, _⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y
    hyY hyz hY0 A hA hcex P hP hPint hPlen
  intro hc
  refine hnoEdge hzY (P.length - 2) (by omega) ⟨path_adj_succ hP.1 (by omega), hpnfk ▸ hc, ?_⟩
  have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
    getElem_congr_idx _ _ _ (by omega)
  rw [hidx, hPL]
  exact hYx1

omit [DecidableEq V] [Fintype V] in
/-- Builds the hole `x 1 :: z :: x 2 :: R`, proves `R.length` is odd, shows `fk` is not
`Y`-complete, and classifies `x 1` and `z` as the only `Y`-complete vertices on the hole. -/
private theorem isHoleList_goodSet_rim [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' →
        HeightTwoConclusion G z A₀ x Y') ∧ HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (hx20 : G.Adj (x 2) (x 0)) {R : List V} {f₁ fk : V} (hR : IsPathFrom G R f₁ fk)
    (hRA : {w : V | w ∈ R} = A) (h0f₁ : G.Adj (x 0) f₁) (h2f₁ : G.Adj (x 2) f₁)
    (h1fk : G.Adj (x 1) fk) (hfne : f₁ ≠ fk)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁) (hu1 : ∀ a ∈ A, G.Adj (x 1) a → a = fk)
    (hzY : VertexComplete G z Y) :
    IsPathFrom G (x 2 :: R) (x 2) fk ∧
      IsHoleList G (x 1 :: z :: (x 2 :: R)) ∧
      Odd R.length ∧
      3 ≤ R.length ∧
      (∀ w ∈ (x 1 :: z :: (x 2 :: R)), w ∉ Y) ∧
      (∀ w ∈ (x 1 :: z :: (x 2 :: R)), VertexComplete G w Y → w = x 1 ∨ w = z) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, hF7⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, hYanti, hYx0, hYx1, hYx2, _⟩ := hHyp
  have ⟨hAsub, _, _, _, _, _, _⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hf₁A : f₁ ∈ A := hRA ▸ List.mem_of_mem_head? hR.2.1
  have hfkA : fk ∈ A := hRA ▸ List.mem_of_mem_getLast? hR.2.2
  have hRmemA : ∀ w ∈ R, w ∈ A := fun w hw => hRA ▸ hw
  have hYA : ∀ w ∈ Y, w ∉ A := fun w hwY hwA => hnoc w hwA ⟨hYx0 w hwY, hYx1 w hwY⟩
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
  have hzS : z ∉ (x 2 :: R) := fun hc => (hSmem z hc).elim (fun h => hxz 2 (by omega) h.symm) hzAmem
  have hx1S : x 1 ∉ (x 2 :: R) := fun hc =>
    (hSmem (x 1) hc).elim (hxne 1 2 (by omega) (by omega) (by omega)) (hxA 1 (by omega))
  have hD : IsHoleList G (x 1 :: z :: (x 2 :: R)) := by
    refine isHoleList_of_path_add_two_vertices hS ?_ (hzx 2 (by omega)) h1fk
      (hzx 1 (by omega)) hzS hx1S (hzA fk hfkA) (fun hc => hx21 hc.symm)
      (fun w hw => hzA w (hintSA w hw).1)
      (fun w hw hadj => (hintSA w hw).2 (hu1 w (hintSA w hw).1 hadj))
    rw [pathLength.eq_1]; simp only [List.length_cons]; omega
  have hDlen : (x 1 :: z :: (x 2 :: R)).length = R.length + 3 := by simp only [List.length_cons]
  have hRodd : Odd R.length := by
    have heven := hBerge.even_of_isHoleList hD
    simp only [holeLength, hDlen] at heven; obtain ⟨m, hm⟩ := heven; exact ⟨m - 2, by omega⟩
  have hRlen3 : 3 ≤ R.length := by obtain ⟨m, hm⟩ := hRodd; omega
  have hD6 : 6 ≤ (x 1 :: z :: (x 2 :: R)).length := by rw [hDlen]; omega
  have hfkNotY : ¬ VertexComplete G fk Y :=
    not_vertexComplete_last_of_goodSet_path hG hws hHyp ih hyY hyz hY0 hA hcex
      hf₁A hfkA h0f₁ h1fk hu1 hzY
  have hDmem : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), w = x 1 ∨ w = z ∨ w = x 2 ∨ w ∈ A := fun w hw => by
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inl h
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hSmem w hw))
  have hDY : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), w ∉ Y := fun w hw hwY => by
    have ⟨hwz, _, hw1, hw2⟩ := hYsub w hwY
    rcases hDmem w hw with h | h | h | h
    · exact hw1 h
    · exact hwz h
    · exact hw2 h
    · exact hYA w hwY h
  have hseg : IsSegment G (x 1 :: z :: (x 2 :: R)) Y [x 1, z] :=
    isSegment_of_isolated_complete_edge hD hD6 hS hYx1 hzY hYx2 hfkNotY
  have honly : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), VertexComplete G w Y → w = x 1 ∨ w = z := by
    refine only_complete_of_isolated_edge hBerge hD hD6 ⟨y, hyY⟩ hYanti hDY
      (fun hw => hF7.1 ⟨_, _, hw⟩) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ⟨(hzx 1 (by omega)).symm, hYx1, hzY⟩ hseg ?_ ?_
    · intro w hw hadj hwc
      rcases hDmem w hw with h | h | h | h
      · exact absurd (h ▸ hadj) G.irrefl
      · exact h
      · exact absurd (h ▸ hadj) (fun hc => hx21 hc.symm)
      · exact absurd (hu1 w h hadj ▸ hwc) hfkNotY
    · intro w hw hadj hwc
      rcases hDmem w hw with h | h | h | h
      · exact h
      · exact absurd (h ▸ hadj) G.irrefl
      · exact absurd (h ▸ hwc) hYx2
      · exact absurd hadj (hzA w h)
  exact ⟨hS, hD, hRodd, hRlen3, hDY, honly⟩

omit [DecidableEq V] [Fintype V] in
/-- Rules out a leap `(a, b)` for the hole `x 1 :: z :: x 2 :: R` by building the odd path
`a :: ((x 2 :: R) ++ [b])` with `{x 0, x 1}`-complete ends. -/
private theorem false_of_leap_endpoints_goodSet [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {R : List V} {fk : V} (hS : IsPathFrom G (x 2 :: R) (x 2) fk) (hRA : {w : V | w ∈ R} = A)
    (hRodd : Odd R.length) (hRlen3 : 3 ≤ R.length) (hx20 : G.Adj (x 2) (x 0))
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (ha2 : G.Adj a (x 2)) (hbk : G.Adj b fk)
    (hAonly : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), G.Adj a w → w = x 1 ∨ w = z ∨ w = x 2)
    (hBonly : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), G.Adj b w → w = x 1 ∨ w = z ∨ w = fk) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨_, ha0, ha1, ha2ne⟩ := hYsub a haY
  have ⟨_, hb0, hb1, hb2ne⟩ := hYsub b hbY
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hws.adj j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hYA : ∀ w ∈ Y, w ∉ A := fun w hwY hwA => hnoc w hwA ⟨hYx0 w hwY, hYx1 w hwY⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hSmem : ∀ w ∈ (x 2 :: R), w = x 2 ∨ w ∈ A := fun w hw =>
    (List.mem_cons.mp hw).imp_right (fun h => hRA ▸ h)
  have hzS : z ∉ (x 2 :: R) := fun hc =>
    (hSmem z hc).elim (fun h => (hws.notMem_and_ne 2 (by omega)).2 h.symm) hzAmem
  have hx1S : x 1 ∉ (x 2 :: R) := fun hc =>
    (hSmem (x 1) hc).elim (hxne 1 2 (by omega) (by omega) (by omega)) (hxA 1 (by omega))
  have haS : a ∉ (x 2 :: R) := fun hc => (hSmem a hc).elim ha2ne (hYA a haY)
  have hbS : b ∉ (x 2 :: R) := fun hc => (hSmem b hc).elim hb2ne (hYA b hbY)
  have hQ : IsPathFrom G (a :: ((x 2 :: R) ++ [b])) a b := by
    refine isPathFrom_cons_concat hS ha2 hbk hnab hab haS hbS ?_ ?_
    · intro w hw hwne hadj
      rcases hAonly w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) hadj with h | h | h
      · exact hx1S (h ▸ hw)
      · exact hzS (h ▸ hw)
      · exact hwne h
    · intro w hw hwne hadj
      rcases hBonly w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) hadj with h | h | h
      · exact hx1S (h ▸ hw)
      · exact hzS (h ▸ hw)
      · exact hwne h
  have hQlen : pathLength (a :: ((x 2 :: R) ++ [b])) = R.length + 2 := by
    rw [pathLength_cons_append_singleton]; simp only [List.length_cons]
  have hQodd : Odd (pathLength (a :: ((x 2 :: R) ++ [b]))) := by
    rw [hQlen]; obtain ⟨m, hm⟩ := hRodd; exact ⟨m + 1, by omega⟩
  have hQmem : ∀ w ∈ (a :: ((x 2 :: R) ++ [b])), w = a ∨ w = b ∨ w = x 2 ∨ w ∈ A := fun w hw => by
    rcases mem_cons_append_singleton.mp hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (hSmem w h))
    · exact Or.inr (Or.inl h)
  have hXP : ({x 0, x 1} : Set V) ⊆ {v : V | v ∈ (a :: ((x 2 :: R) ++ [b]))}ᶜ := by
    intro v hv hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hQmem v hmem with h | h | h | h <;> rcases hv with rfl | rfl
    · exact ha0 h.symm
    · exact ha1 h.symm
    · exact hb0 h.symm
    · exact hb1 h.symm
    · exact hxne 0 2 (by omega) (by omega) (by omega) h
    · exact hxne 1 2 (by omega) (by omega) (by omega) h
    · exact hxA 0 (by omega) h
    · exact hxA 1 (by omega) h
  have hXanti : AnticonnectedSet G ({x 0, x 1} : Set V) :=
    anticonnectedSet_pair_of_not_adj (hxne 0 1 (by omega) (by omega) (by omega)) (x0_not_adj_x1 hws)
  have hcomplete : ∀ w ∈ Y, VertexComplete G w ({x 0, x 1} : Set V) := by
    rintro w hwY v (rfl | rfl); exacts [(hYx0 w hwY).symm, (hYx1 w hwY).symm]
  have hnotcomplete : ∀ w ∈ (a :: ((x 2 :: R) ++ [b])),
      VertexComplete G w ({x 0, x 1} : Set V) → w = a ∨ w = b := fun w hw hwc => by
    rcases hQmem w hw with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hwc (x 1) (by simp)) (h ▸ hx21)
    · exact (hnoc w h ⟨(hwc (x 0) (by simp)).symm, (hwc (x 1) (by simp)).symm⟩).elim
  rcases complete_edge_or_short_of_odd_path G hF5 _ a b hQ hQodd
      ({x 0, x 1} : Set V) hXP hXanti (hcomplete a haY) (hcomplete b hbY) with
    ⟨u, hu, v, hv, hedge'⟩ | ⟨h3, -⟩
  · rcases hnotcomplete u hu hedge'.2.1 with rfl | rfl <;>
      rcases hnotcomplete v hv hedge'.2.2 with rfl | rfl <;>
      first | exact G.irrefl hedge'.1 | exact hnab hedge'.1 | exact hnab hedge'.1.symm
  · rw [hQlen] at h3; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set. Suppose the conclusion of the theorem fails for `Y`.
Suppose `x₂` is adjacent to `x₀` but not to `y`, and `A` is the vertex set of a path `f₁-⋯-f_k` with
`f₁` adjacent to `x₀` and `x₂`, and `f_k` adjacent to `x₁` and `y`. Suppose `f₁` is the only
neighbour of `x₂` in `A`, `f_k` is the only neighbour of `x₁` in `A`, and `z` is `Y`-complete. Then
we get a contradiction. -/
theorem false_of_goodSet_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (hx20 : G.Adj (x 2) (x 0))
    (R : List V) (f₁ fk : V) (hR : IsPathFrom G R f₁ fk) (hRA : {w : V | w ∈ R} = A)
    (h0f₁ : G.Adj (x 0) f₁) (h2f₁ : G.Adj (x 2) f₁) (h1fk : G.Adj (x 1) fk)
    (hfne : f₁ ≠ fk)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁) (hu1 : ∀ a ∈ A, G.Adj (x 1) a → a = fk)
    (hzY : VertexComplete G z Y) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨_, hYanti, _, hYx1, _, _⟩ := hHyp
  have ⟨hAsub, _, _, _, _, hAynbr, _⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hAmemR : ∀ w ∈ A, w ∈ R := fun w hw => by rw [← hRA] at hw; exact hw
  obtain ⟨hS, hD, hRodd, hRlen3, hDY, honly⟩ := isHoleList_goodSet_rim hG hws hHyp ih
    hyY hyz hY0 hA hcex hx20 hR hRA h0f₁ h2f₁ h1fk hfne hu2 hu1 hzY
  have hDmem : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), w = x 1 ∨ w = z ∨ w = x 2 ∨ w ∈ A := by
    intro w hw
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inl h
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inr (Or.inl h)
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (hRA ▸ hw)))
  have hDlen4 : 4 < holeLength (x 1 :: z :: (x 2 :: R)) := by
    simp only [holeLength, List.length_cons]; omega
  rcases hat_or_leap_of_complete_edge G hBerge Y hYanti
      (x 1 :: z :: (x 2 :: R)) hD hDY hDlen4 (x 1) z List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ((hzx 1 (by omega)).symm)
      hYx1 hzY honly with ⟨h, hhY, hhat⟩ | ⟨a, haY, b, hbY, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hhatNo⟩ := hhat
    by_cases hc2 : G.Adj h (x 2)
    · exact hhatNo (x 2) (by simp) (hxne 2 1 (by omega) (by omega) (by omega))
        (hxz 2 (by omega)) hc2
    · obtain ⟨g, hgA, hg⟩ := hAynbr h hhY hc2
      exact hhatNo g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hAmemR g hgA)))) (fun he => hxA 1 (by omega) (he ▸ hgA))
        (fun he => hzAmem (he ▸ hgA)) hg
  · have haD : a ∉ (x 1 :: z :: (x 2 :: R)) := fun hc => hDY a hc haY
    have hbD : b ∉ (x 1 :: z :: (x 2 :: R)) := fun hc => hDY b hc hbY
    have hzNbr : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), G.Adj z w → w ≠ x 1 → w = x 2 := by
      intro w hw hadj hne
      rcases hDmem w hw with h | h | h | h
      · exact absurd h hne
      · exact absurd (h ▸ hadj) G.irrefl
      · exact h
      · exact absurd hadj (hzA w h)
    have hx1Nbr : ∀ w ∈ (x 1 :: z :: (x 2 :: R)), G.Adj (x 1) w → w ≠ z → w = fk := by
      intro w hw hadj hne
      rcases hDmem w hw with h | h | h | h
      · exact absurd (h ▸ hadj) G.irrefl
      · exact absurd h hne
      · exact absurd (h ▸ hadj) (fun hc => hx21 hc.symm)
      · exact hu1 w h hadj
    rcases hleap with hl | hl
    · obtain ⟨s, t, hsD, hzs, hsu, _, has, htD, h1t, _, htv, hbt, -, -, -, -,
        hAn, hBn, hab, hnab⟩ := exists_leap_neighbours hl haD hbD
      have hs2 : s = x 2 := hzNbr s hsD hzs hsu
      have htk : t = fk := hx1Nbr t htD h1t htv
      refine false_of_leap_endpoints_goodSet hF5 hws hHyp hAsub hS hRA hRodd hRlen3 hx20
        haY hbY hab hnab (hs2 ▸ has) (htk ▸ hbt) ?_ ?_
      · intro w hw hadj
        rcases hAn w hw hadj with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hs2 ▸ h))
      · intro w hw hadj
        rcases hBn w hw hadj with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (htk ▸ h))
    · obtain ⟨s, t, hsD, h1s, hsu, _, has, htD, hzt, _, htv, hbt, -, -, -, -,
        hAn, hBn, hab, hnab⟩ := exists_leap_neighbours hl haD hbD
      have hsk : s = fk := hx1Nbr s hsD h1s hsu
      have ht2 : t = x 2 := hzNbr t htD hzt htv
      refine false_of_leap_endpoints_goodSet hF5 hws hHyp hAsub hS hRA hRodd hRlen3 hx20
        hbY haY hab.symm (fun hc => hnab hc.symm) (ht2 ▸ hbt) (hsk ▸ has) ?_ ?_
      · intro w hw hadj
        rcases hBn w hw hadj with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (ht2 ▸ h))
      · intro w hw hadj
        rcases hAn w hw hadj with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (hsk ▸ h))

end PaperLib.PerfectGraph
