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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoWheel.IsolatedCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.BothCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The leap case for the third term

This is the part of the step on the third term after the first use of the result on catching a
triangle. A wheel, a path and a leap together give a contradiction.

## Main results

* `false_of_third_term_adj_first_and_y`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Extracts the two hole neighbours `s` (adjacent to `v`) and `t` (adjacent to `u`) of a leap
`(a, b)` for a hole `C` across the edge `uv`. -/
private theorem leap_pair {G : SimpleGraph V} {C : List V} {u v a b : V}
    (hleap : IsLeapForHole G C u v a b) (ha : a ∉ C) (hb : b ∉ C) :
    ∃ s t : V,
      s ∈ C ∧ G.Adj v s ∧ s ≠ u ∧ s ≠ v ∧
      t ∈ C ∧ G.Adj u t ∧ t ≠ u ∧ t ≠ v ∧
      (∀ w ∈ C, G.Adj a w → w = u ∨ w = v ∨ w = s) ∧
      (∀ w ∈ C, G.Adj b w → w = u ∨ w = v ∨ w = t) ∧
      a ≠ b ∧ ¬ G.Adj a b := by
  obtain ⟨hC, i, hhd, hlst, hlp⟩ := hleap
  obtain ⟨hpath, hlen2, hab, hnadj, hA, hB⟩ := hlp
  have hrlen : (C.rotate i).length = C.length := List.length_rotate ..
  have hn4 : 4 ≤ (C.rotate i).length := by rw [hrlen]; exact hC.1
  have hpos : 0 < (C.rotate i).length := by omega
  have hr0 : (C.rotate i)[0]'(by omega) = v :=
    getElem_zero_of_head? hhd hpos
  have hrn : (C.rotate i)[(C.rotate i).length - 1]'(by omega) = u :=
    getElem_last_of_getLast? hlst hpos
  have hmemr : ∀ w : V, w ∈ C.rotate i ↔ w ∈ C := fun w => List.mem_rotate
  have huC : u ∈ C := (hmemr u).mp (by rw [← hrn]; exact List.getElem_mem _)
  have hvC : v ∈ C := (hmemr v).mp (by rw [← hr0]; exact List.getElem_mem _)
  have hau : a ≠ u := fun h => ha (h ▸ huC)
  have hav : a ≠ v := fun h => ha (h ▸ hvC)
  have hbu : b ≠ u := fun h => hb (h ▸ huC)
  have hbv : b ≠ v := fun h => hb (h ▸ hvC)
  have hdelA : ∀ w : V, ((G.deleteEdges {s(u, v)}).Adj a w ↔ G.Adj a w) := by
    intro w
    rw [SimpleGraph.deleteEdges_adj]
    constructor
    · exact fun h => h.1
    · refine fun h => ⟨h, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hau h1
      · exact hav h1
  have hdelB : ∀ w : V, ((G.deleteEdges {s(u, v)}).Adj b w ↔ G.Adj b w) := by
    intro w
    rw [SimpleGraph.deleteEdges_adj]
    constructor
    · exact fun h => h.1
    · refine fun h => ⟨h, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hbu h1
      · exact hbv h1
  refine ⟨(C.rotate i)[1]'(by omega), (C.rotate i)[(C.rotate i).length - 2]'(by omega),
    (hmemr _).mp (List.getElem_mem _), ?_, ?_, ?_,
    (hmemr _).mp (List.getElem_mem _), ?_, ?_, ?_, ?_, ?_, hab, ?_⟩
  · have h := path_adj_succ hpath (i := 0) (by omega)
    have h' := (SimpleGraph.deleteEdges_adj.mp h).1
    rw [← hr0]
    exact h'
  · intro hcon
    rw [← hrn] at hcon
    exact path_ne_of_ne_index hpath (by omega) (by omega) (by omega) hcon
  · intro hcon
    rw [← hr0] at hcon
    exact path_ne_of_ne_index hpath (by omega) (by omega) (by omega) hcon
  · have h := path_adj_succ hpath (i := (C.rotate i).length - 2) (by omega)
    have h' := (SimpleGraph.deleteEdges_adj.mp h).1
    have hidx : (C.rotate i)[(C.rotate i).length - 2 + 1]'(by omega)
        = (C.rotate i)[(C.rotate i).length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rw [hidx, hrn] at h'
    exact h'.symm
  · intro hcon
    rw [← hrn] at hcon
    exact path_ne_of_ne_index hpath (by omega) (by omega) (by omega) hcon
  · intro hcon
    rw [← hr0] at hcon
    exact path_ne_of_ne_index hpath (by omega) (by omega) (by omega) hcon
  · intro w hw hadj
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem ((hmemr w).mpr hw)
    have hiff := hA j hj
    rw [hjw] at hiff
    have := hiff.mp ((hdelA w).mpr hadj)
    rcases this with h | h | h
    · subst h
      refine Or.inr (Or.inl ?_)
      rw [← hjw, ← hr0]
    · subst h
      refine Or.inr (Or.inr ?_)
      rw [← hjw]
    · subst h
      refine Or.inl ?_
      rw [← hjw, ← hrn]
  · intro w hw hadj
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem ((hmemr w).mpr hw)
    have hiff := hB j hj
    rw [hjw] at hiff
    have := hiff.mp ((hdelB w).mpr hadj)
    rcases this with h | h | h
    · subst h
      refine Or.inr (Or.inl ?_)
      rw [← hjw, ← hr0]
    · subst h
      refine Or.inr (Or.inr ?_)
      rw [← hjw]
    · subst h
      refine Or.inl ?_
      rw [← hjw, ← hrn]
  · intro hcon
    exact hnadj ((hdelA b).mpr hcon)

omit [DecidableEq V] [Fintype V] in
/-- Builds a path `Q` from `x 2` to `x 1` whose interior equals `A`, with `Q[1] = f` and whose
penultimate vertex `qk` is the unique neighbour of `x 1` in `A` and is not `Y`-complete. -/
private theorem exists_spanning_path_noncomplete_last [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' →
        HeightTwoConclusion G z A₀ x Y') ∧ HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    {f : V} (hfA : f ∈ A) (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (hx21 : ¬ G.Adj (x 2) (x 1)) (h0f : G.Adj (x 0) f) (hzY : VertexComplete G z Y) :
    ∃ (Q : List V) (hQ : IsPathFrom G Q (x 2) (x 1)) (hQlen : 3 ≤ Q.length),
      {w : V | w ∈ interior Q} = A ∧
      Q[1]'(by omega) = f ∧
      (∀ a ∈ A, G.Adj (x 1) a → a = Q[Q.length - 2]'(by omega)) ∧
      ¬ VertexComplete G (Q[Q.length - 2]'(by omega)) Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  have ⟨_, hAconn, _, hA1, _, _, _⟩ := hA
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  obtain ⟨Q, hQ, hQint⟩ := exists_path_interior_in hAconn ⟨f, hfA, hfadj⟩ hA1
  have hQlen : 3 ≤ Q.length := three_le_length_of_not_adj hQ hx2nex1 hx21
  have hQ0 : Q[0]'(by omega) = x 2 := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQL : Q[Q.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hQ.2.2 (by omega)
  have hq1int : (Q[1]'(by omega)) ∈ interior Q :=
    getElem_mem_interior hQ.1 (by omega) (by omega) (by omega)
  have hq1f : (Q[1]'(by omega)) = f := by
    refine hfuniq _ (hQint _ hq1int) ?_
    have h := path_adj_succ hQ.1 (i := 0) (by omega)
    rwa [hQ0] at h
  have hqkint : (Q[Q.length - 2]'(by omega)) ∈ interior Q :=
    getElem_mem_interior hQ.1 (by omega) (by omega) (by omega)
  have hqkadj : G.Adj (x 1) (Q[Q.length - 2]'(by omega)) := by
    have h := path_adj_succ hQ.1 (i := Q.length - 2) (by omega)
    have hidx : Q[Q.length - 2 + 1]'(by omega) = Q[Q.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rw [hidx, hQL] at h
    exact h.symm
  have hAeq : {w : V | w ∈ interior Q} = A :=
    eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A
      hA hAmin hcex {w : V | w ∈ interior Q} (fun w hw => hQint w hw) (connectedSet_interior hQ)
      ⟨f, by rw [Set.mem_ofPred_eq, ← hq1f]; exact hq1int, h0f⟩
      ⟨_, hqkint, hqkadj⟩
      ⟨f, by rw [Set.mem_ofPred_eq, ← hq1f]; exact hq1int, hfadj⟩
  have hqkuniq : ∀ a ∈ A, G.Adj (x 1) a → a = Q[Q.length - 2]'(by omega) := by
    intro a haA h1a
    have haI : a ∈ interior Q := by rw [← hAeq] at haA; exact haA
    obtain ⟨j, hj, hj1, hj2, rfl⟩ := exists_getElem_of_mem_interior hQ.1 haI
    have hadj : G.Adj (Q[Q.length - 1]'(by omega)) (Q[j]'hj) := by rw [hQL]; exact h1a
    have := (path_adj_iff hQ.1 (by omega : Q.length - 1 < Q.length) hj).mp hadj
    exact getElem_congr_idx _ _ _ (by omega)
  have hPL : P[P.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hP.2.2 (by omega)
  have hpnint : (P[P.length - 2]'(by omega)) ∈ interior P :=
    getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
  have hpnadj : G.Adj (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) := by
    have h := path_adj_succ hP.1 (i := P.length - 2) (by omega)
    have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rwa [hidx] at h
  have hpnqk : (P[P.length - 2]'(by omega)) = Q[Q.length - 2]'(by omega) :=
    hqkuniq _ (hPint _ hpnint) (hPL ▸ hpnadj.symm)
  obtain ⟨_, hnoEdge, _, _⟩ := rim_path_complete_vertices G hG z A₀ x hws Y hHyp ih y hyY
    hyz hY0 A hA hcex P hP hPint hPlen
  have hqkNotY : ¬ VertexComplete G (Q[Q.length - 2]'(by omega)) Y := by
    intro hc
    refine hnoEdge hzY (P.length - 2) (by omega) ⟨path_adj_succ hP.1 (by omega), hpnqk ▸ hc, ?_⟩
    have hidx : P[P.length - 2 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rw [hidx, hPL]
    exact hYx1
  exact ⟨Q, hQ, hQlen, hAeq, hq1f, hqkuniq, hqkNotY⟩

omit [DecidableEq V] [Fintype V] in
/-- The wheel center `z` does not belong to any subset of `A₁`. -/
private theorem z_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) :
    z ∉ A := fun hz => not_vertexComplete_of_mem_wheelSystemA _ (hAsub hz) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- No vertex of the hub `Y` belongs to any subset of `A₁`. -/
private theorem hub_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {w : V} (hw : w ∈ Y) :
    w ∉ A := fun hmem => not_vertexComplete_of_mem_wheelSystemA _ (hAsub hmem) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro v (rfl | rfl)
  · exact (hHyp.complete_x0 w hw).symm
  · exact (hHyp.complete_x1 w hw).symm

omit [DecidableEq V] [Fintype V] in
/-- Basic path, length, and membership properties of the prefix `S` of `Q` ending at
`Q[Q.length - 2]`. -/
private theorem prefix_of_spanning_path [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {Q : List V} (hQ : IsPathFrom G Q (x 2) (x 1)) (hQlen : 3 ≤ Q.length)
    (hAeq : {w : V | w ∈ interior Q} = A) :
    let S := (Q.drop 0).take (Q.length - 2 - 0 + 1)
    IsPathFrom G S (x 2) (Q[Q.length - 2]'(by omega)) ∧
      S.length = Q.length - 1 ∧
      x 2 ∈ S ∧
      (∀ a ∈ A, a ∈ S) ∧
      (∀ w ∈ S, w = x 2 ∨ w ∈ A) ∧
      (∀ w ∈ interior S, w ∈ A) ∧
      z ∉ S ∧ x 1 ∉ S := by
  have := Fintype.ofFinite V
  classical
  have hQint : ∀ w ∈ interior Q, w ∈ A := fun w hw => hAeq ▸ hw
  have hQ0 : Q[0]'(by omega) = x 2 := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQL : Q[Q.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hQ.2.2 (by omega)
  have hzQ : z ∉ Q := fun hz => by
    by_cases h2 : z = x 2
    · exact (hws.notMem_and_ne 2 (by omega)).2 h2.symm
    by_cases h1 : z = x 1
    · exact (hws.notMem_and_ne 1 (by omega)).2 h1.symm
    exact z_notMem_of_subset_A1 hws hAsub
      (hQint z ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hz, h2, h1⟩))
  set S : List V := (Q.drop 0).take (Q.length - 2 - 0 + 1) with hSdef
  have hSpath : IsPathFrom G S (x 2) (Q[Q.length - 2]'(by omega)) := by
    have h := isPathFrom_slice hQ.1 (i := 0) (j := Q.length - 2) (by omega) (by omega)
    rwa [hQ0] at h
  have hSlen : S.length = Q.length - 1 := by
    rw [hSdef, length_slice Q (by omega) (by omega : Q.length - 2 < Q.length)]; omega
  have hmemS : ∀ w : V, w ∈ S ↔ ∃ (k : ℕ) (hk : k < Q.length), k ≤ Q.length - 2 ∧ Q[k]'hk = w := by
    intro w; rw [hSdef, mem_slice_iff Q (by omega) (by omega : Q.length - 2 < Q.length)]
    exact ⟨fun ⟨k, hk, _, h2, h3⟩ => ⟨k, hk, h2, h3⟩,
      fun ⟨k, hk, h2, h3⟩ => ⟨k, hk, Nat.zero_le _, h2, h3⟩⟩
  have hintS : ∀ w : V, w ∈ interior S ↔ ∃ (k : ℕ) (hk : k < Q.length), 0 < k ∧
      k < Q.length - 2 ∧ Q[k]'hk = w := fun w => by
    rw [hSdef, mem_interior_slice_iff hQ.1 (by omega) (by omega : Q.length - 2 < Q.length)]
  refine ⟨hSpath, hSlen, (hmemS _).mpr ⟨0, by omega, by omega, hQ0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a haA
    have haI : a ∈ interior Q := by rw [← hAeq] at haA; exact haA
    obtain ⟨k, hk, _, _, rfl⟩ := exists_getElem_of_mem_interior hQ.1 haI
    exact (hmemS _).mpr ⟨k, hk, by omega, rfl⟩
  · intro w hw
    obtain ⟨k, hk, _, rfl⟩ := (hmemS w).mp hw
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl hQ0
    · exact Or.inr (hQint _ (getElem_mem_interior hQ.1 hk (by omega) (by omega)))
  · intro w hw
    obtain ⟨k, hk, _, _, rfl⟩ := (hintS w).mp hw
    exact hQint _ (getElem_mem_interior hQ.1 hk (by omega) (by omega))
  · intro h; obtain ⟨k, hk, -, rfl⟩ := (hmemS z).mp h; exact hzQ (List.getElem_mem hk)
  · intro h; obtain ⟨k, hk, _, hkeq⟩ := (hmemS _).mp h
    exact path_ne_of_ne_index hQ.1 hk (by omega : Q.length - 1 < Q.length) (by omega)
      (hkeq.trans hQL.symm)

omit [DecidableEq V] [Fintype V] in
/-- Builds the hole `x 1 :: z :: S` of length at least six from the prefix `S` of `Q` ending at
`qk`, showing `S` contains `x 2` and all of `A`, and `x 1 :: z :: S` avoids `Y`. -/
private theorem isHoleList_third_term_rim [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {Q : List V} (hQ : IsPathFrom G Q (x 2) (x 1)) (hQlen : 3 ≤ Q.length)
    (hAeq : {w : V | w ∈ interior Q} = A) {f c : V} (hcA : c ∈ A) (hfc : f ≠ c)
    (hq1f : Q[1]'(by omega) = f) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hqkuniq : ∀ a ∈ A, G.Adj (x 1) a → a = Q[Q.length - 2]'(by omega)) :
    let S := (Q.drop 0).take (Q.length - 2 - 0 + 1)
    IsPathFrom G S (x 2) (Q[Q.length - 2]'(by omega)) ∧
      IsHoleList G (x 1 :: z :: S) ∧
      6 ≤ (x 1 :: z :: S).length ∧
      x 2 ∈ S ∧
      (∀ a ∈ A, a ∈ S) ∧
      (∀ w ∈ (x 1 :: z :: S), w = x 1 ∨ w = z ∨ w = x 2 ∨ w ∈ A) ∧
      (∀ w ∈ (x 1 :: z :: S), w ∉ Y) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hAsub hw)
  have hQint : ∀ w ∈ interior Q, w ∈ A := fun w hw => hAeq ▸ hw
  have hQL : Q[Q.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hQ.2.2 (by omega)
  have hqkA : (Q[Q.length - 2]'(by omega)) ∈ A :=
    hQint _ (getElem_mem_interior hQ.1 (by omega) (by omega) (by omega))
  have hqkadj : G.Adj (x 1) (Q[Q.length - 2]'(by omega)) := by
    have h := path_adj_succ hQ.1 (i := Q.length - 2) (by omega)
    have hidx : Q[Q.length - 2 + 1]'(by omega) = Q[Q.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rw [hidx, hQL] at h; exact h.symm
  let S : List V := (Q.drop 0).take (Q.length - 2 - 0 + 1)
  obtain ⟨hSpath, hSlen, hx2S, hAsubS, hSmem, hintSA, hzS, hx1S⟩ :=
    prefix_of_spanning_path hws hAsub hQ hQlen hAeq
  have hintSx1 : ∀ w ∈ interior S, ¬ G.Adj (x 1) w := by
    intro w hw hadj
    obtain ⟨k, hk, _, _, hkeq⟩ :=
      (mem_interior_slice_iff hQ.1 (by omega) (by omega : Q.length - 2 < Q.length)).mp hw
    exact path_ne_of_ne_index hQ.1 hk (by omega : Q.length - 2 < Q.length) (by omega)
      (hkeq.trans (hqkuniq w (hintSA w hw) hadj))
  have hD : IsHoleList G (x 1 :: z :: S) :=
    isHoleList_of_path_add_two_vertices hSpath (by rw [pathLength.eq_1, hSlen]; omega)
      (hzx 2 (by omega)) hqkadj (hzx 1 (by omega)) hzS hx1S
      (hzAdjA _ hqkA) (fun hc => hx21 hc.symm) (fun w hw => hzAdjA w (hintSA w hw)) hintSx1
  have hQne3 : Q.length ≠ 3 := by
    intro h3
    have hcI' : c ∈ interior Q := by rw [← hAeq] at hcA; exact hcA
    obtain ⟨k, hk, _, _, hkeq⟩ := exists_getElem_of_mem_interior hQ.1 hcI'
    have hk1' : k = 1 := by omega
    subst hk1'; exact hfc (hq1f ▸ hkeq)
  have hD6 : 6 ≤ (x 1 :: z :: S).length := by
    have heven := hBerge.even_of_isHoleList hD
    simp only [holeLength, List.length_cons] at heven
    have h4 := hD.1; simp only [List.length_cons] at h4 ⊢
    rw [hSlen] at heven h4 ⊢; obtain ⟨m, hm⟩ := heven; omega
  have hDmem : ∀ w ∈ (x 1 :: z :: S), w = x 1 ∨ w = z ∨ w = x 2 ∨ w ∈ A := by
    intro w hw
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inl h
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inr (Or.inl h)
    · rcases hSmem w hw with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hDY : ∀ w ∈ (x 1 :: z :: S), w ∉ Y := by
    intro w hw hwY
    have ⟨hwz, _, hw1, hw2⟩ := hYsub w hwY
    rcases hDmem w hw with h | h | h | h
    · exact hw1 h
    · exact hwz h
    · exact hw2 h
    · exact hub_notMem_of_subset_A1 hHyp hAsub hwY h
  exact ⟨hSpath, hD, hD6, hx2S, hAsubS, hDmem, hDY⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected.
Suppose `x₂` is adjacent to `x₀` and `y` but not to `x₁`, `x₀` is adjacent to `f`, and `x₂` is not
`Y₀`-complete. Then we get a contradiction. -/
theorem false_of_third_term_adj_first_and_y [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (A₀ : Set V)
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
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (hx21 : ¬ G.Adj (x 2) (x 1))
    (h0f : G.Adj (x 0) f)
    (h2y : G.Adj (x 2) y) (h2Y0 : ¬ VertexComplete G (x 2) (Y \ {y})) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, hF7⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨_, hYanti, _, hYx1, hYx2, _⟩ := hHyp
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hAsub hw)
  have hxjA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzAdjA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_notMem_of_subset_A1 hws hAsub
  have hx2nex1 : x 2 ≠ x 1 := fun h => by have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hx2nez : x 2 ≠ z := (hws.notMem_and_ne 2 (by omega)).2
  have hzY : VertexComplete G z Y :=
    (third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA).elim
      (fun hl => absurd h2y hl.2) (fun hr => hr.1)
  obtain ⟨-, c, hcI, d, hdI, hcd, hcY0, hdY0⟩ := hchoice.resolve_left h2Y0
  have hcA : c ∈ A := hPint c hcI
  have hdA : d ∈ A := hPint d hdI
  have hfc : f ≠ c := fun h => hfC (h ▸ interior_subset hcI)
  obtain ⟨Q, hQ, hQlen, hAeq, hq1f, hqkuniq, hqkNotY⟩ :=
    exists_spanning_path_noncomplete_last hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex
      hP hPint hPlen hfA hfadj hfuniq hx21 h0f hzY
  let S : List V := (Q.drop 0).take (Q.length - 2 - 0 + 1)
  obtain ⟨hSpath, hD, hD6, hx2S, hAsubS, hDmem, hDY⟩ :=
    isHoleList_third_term_rim hBerge hws hHyp hAsub hQ hQlen hAeq hcA hfc hq1f hx21 hqkuniq
  have hx1D : x 1 ∈ (x 1 :: z :: S) := List.mem_cons_self
  have hzD : z ∈ (x 1 :: z :: S) := List.mem_cons_of_mem _ List.mem_cons_self
  have hx2D : x 2 ∈ (x 1 :: z :: S) := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2S)
  have hAD : ∀ a ∈ A, a ∈ (x 1 :: z :: S) := fun a ha =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hAsubS a ha))
  have key : ∀ v' ∈ Y, ∀ e : V,
      (∀ w ∈ (x 1 :: z :: S), G.Adj v' w → w = x 1 ∨ w = z ∨ w = e) → v' = y := by
    intro v' hv'Y e hnbr; by_contra hne
    have hce : c = e := (hnbr c (hAD c hcA) (hcY0 v' ⟨hv'Y, hne⟩).symm).elim
      (fun h => absurd h fun he => hxjA 1 (by omega) (he ▸ hcA))
      (fun h => h.elim (fun h => absurd h fun he => hzAmem (he ▸ hcA)) id)
    have hde : d = e := (hnbr d (hAD d hdA) (hdY0 v' ⟨hv'Y, hne⟩).symm).elim
      (fun h => absurd h fun he => hxjA 1 (by omega) (he ▸ hdA))
      (fun h => h.elim (fun h => absurd h fun he => hzAmem (he ▸ hdA)) id)
    exact hcd (hce.trans hde.symm)
  have hseg : IsSegment G (x 1 :: z :: S) Y [x 1, z] :=
    isSegment_of_isolated_complete_edge hD hD6 hSpath hYx1 hzY hYx2 hqkNotY
  have honly : ∀ w ∈ (x 1 :: z :: S), VertexComplete G w Y → w = x 1 ∨ w = z := by
    refine only_complete_of_isolated_edge hBerge hD hD6 ⟨y, hyY⟩ hYanti hDY
      (fun hw => hF7.1 ⟨_, _, hw⟩) hx1D hzD ⟨(hzx 1 (by omega)).symm, hYx1, hzY⟩ hseg ?_ ?_
    · intro w hw hadj hwc
      rcases hDmem w hw with h | h | h | h
      · exact absurd (h ▸ hadj) G.irrefl
      · exact h
      · exact absurd (h ▸ hadj) (fun hc => hx21 hc.symm)
      · exact absurd (hqkuniq w h hadj ▸ hwc) hqkNotY
    · intro w hw hadj hwc
      rcases hDmem w hw with h | h | h | h
      · exact h
      · exact absurd (h ▸ hadj) G.irrefl
      · exact absurd (h ▸ hwc) hYx2
      · exact absurd hadj (hzAdjA w h)
  have hDlen : 4 < holeLength (x 1 :: z :: S) := by
    rw [holeLength]; exact lt_of_lt_of_le (by decide) hD6
  rcases hat_or_leap_of_complete_edge G hBerge Y hYanti (x 1 :: z :: S) hD hDY hDlen (x 1) z
      hx1D hzD (hzx 1 (by omega)).symm hYx1 hzY honly with ⟨h, hhY, hhat⟩ | ⟨a, haY, b, hbY, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hhatNo⟩ := hhat
    have hhy : h = y := key h hhY (x 1) fun w hw hadj => by
      by_cases h1 : w = x 1
      · exact Or.inl h1
      by_cases h2 : w = z
      · exact Or.inr (Or.inl h2)
      · exact absurd hadj (hhatNo w hw h1 h2)
    exact hhatNo (x 2) hx2D hx2nex1 hx2nez (hhy ▸ h2y.symm)
  · have haD : a ∉ (x 1 :: z :: S) := fun hc => hDY a hc haY
    have hbD : b ∉ (x 1 :: z :: S) := fun hc => hDY b hc hbY
    rcases hleap with hl | hl
    · obtain ⟨s₀, t₀, -, -, -, -, -, -, -, -, hAn, hBn, hab, -⟩ := leap_pair hl haD hbD
      exact hab ((key a haY s₀ hAn).trans (key b hbY t₀ hBn).symm)
    · obtain ⟨s₀, t₀, -, -, -, -, -, -, -, -, hAn, hBn, hab, -⟩ := leap_pair hl haD hbD
      exact hab ((key a haY s₀ fun w hw h => by
          rcases hAn w hw h with rfl | rfl | rfl <;> tauto).trans
        (key b hbY t₀ fun w hw h => by
          rcases hBn w hw h with rfl | rfl | rfl <;> tauto).symm)

end PaperLib.PerfectGraph
