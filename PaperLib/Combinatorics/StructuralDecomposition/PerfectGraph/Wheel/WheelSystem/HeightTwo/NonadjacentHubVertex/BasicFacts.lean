/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Small facts for the nonadjacent case

This file collects small facts used when `x₂` misses `y`. An anticonnected set gives nonneighbours,
a leap is unpacked into its adjacencies, and `A` misses `z` and has no vertex adjacent to both `x₀`
and `x₁`. It also shows that a path through all of `A` has the wheel property chosen before the step
on shared path neighbours.

## Main results

* `exists_leap_neighbours`: unpacking a leap
* `vertexComplete_third_term_or_isWheel`: the choice of path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- In an anticonnected set, a vertex with another vertex in the set has a nonneighbour in the set.
-/
theorem exists_nonadj_of_anticonnected {G : SimpleGraph V} {S : Set V}
    (hS : AnticonnectedSet G S) {u w : V} (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w) :
    ∃ v ∈ S, v ≠ u ∧ ¬ G.Adj u v := by
  obtain ⟨p⟩ := hS ⟨u, hu⟩ ⟨w, hw⟩
  have hlen : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact absurd (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h)) hne
    · exact h
  have hadj := p.adj_getVert_succ (i := 0) hlen
  rw [SimpleGraph.Walk.getVert_zero] at hadj
  have hadj' : Gᶜ.Adj u ((p.getVert 1 : ↥S) : V) := hadj
  refine ⟨((p.getVert 1 : ↥S) : V), (p.getVert 1).2, ?_, ?_⟩
  · exact fun he => ((SimpleGraph.compl_adj G u _).mp hadj').1 he.symm
  · exact ((SimpleGraph.compl_adj G u _).mp hadj').2

omit [Fintype V] [DecidableEq V] in
/-- Let `a, b` be a leap for the hole `C` at the edge `uv`, with `a` and `b` off `C`. Then `a` and
`b` are nonadjacent and both adjacent to `u` and `v`. Also `a` has exactly one more neighbour `s` on
`C`, adjacent to `v`, and `b` has exactly one more neighbour `t` on `C`, adjacent to `u`. -/
theorem exists_leap_neighbours {G : SimpleGraph V} {C : List V} {u v a b : V}
    (hleap : IsLeapForHole G C u v a b) (ha : a ∉ C) (hb : b ∉ C) :
    ∃ s t : V,
      s ∈ C ∧ G.Adj v s ∧ s ≠ u ∧ s ≠ v ∧ G.Adj a s ∧
      t ∈ C ∧ G.Adj u t ∧ t ≠ u ∧ t ≠ v ∧ G.Adj b t ∧
      G.Adj a u ∧ G.Adj a v ∧ G.Adj b u ∧ G.Adj b v ∧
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
  have hdel : ∀ {c : V}, c ≠ u → c ≠ v → ∀ w : V,
      ((G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w) := by
    intro c hcu hcv w
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hcu h1
    · exact hcv h1
  have hdelA := hdel hau hav
  have hdelB := hdel hbu hbv
  refine ⟨(C.rotate i)[1]'(by omega), (C.rotate i)[(C.rotate i).length - 2]'(by omega),
    (hmemr _).mp (List.getElem_mem _), ?_, ?_, ?_, ?_,
    (hmemr _).mp (List.getElem_mem _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hab, ?_⟩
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
  · exact (hdelA _).mp ((hA 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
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
  · exact (hdelB _).mp ((hB _ (by omega)).mpr (Or.inr (Or.inl rfl)))
  · rw [← hrn]
    exact (hdelA _).mp ((hA _ (by omega)).mpr (Or.inr (Or.inr rfl)))
  · rw [← hr0]
    exact (hdelA _).mp ((hA 0 (by omega)).mpr (Or.inl rfl))
  · rw [← hrn]
    exact (hdelB _).mp ((hB _ (by omega)).mpr (Or.inr (Or.inr rfl)))
  · rw [← hr0]
    exact (hdelB _).mp ((hB 0 (by omega)).mpr (Or.inl rfl))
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

/-! ### The rim `z-x₀-P-x₁-z` for a given path -/

omit [DecidableEq V] [Fintype V] in
/-- If `A ⊆ A₁`, then `z ∉ A`, because `z` is adjacent to both `x₀` and `x₁`. -/
theorem z_not_mem_of_subset_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ
    → V} {A : Set V}
    (hws : IsWheelSystem G z A₀ x 2) (hAsub : A ⊆ wheelSystemA G z A₀ x 1) : z ∉ A := by
  classical
  have := Fintype.ofFinite V
  intro hz
  refine not_vertexComplete_of_mem_wheelSystemA _ (hAsub hz) ?_
  rw [wheelSystemX_one_eq_pair]
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- If `A ⊆ A₁`, then no vertex of `A` is adjacent to both `x₀` and `x₁`. -/
theorem not_adj_both_of_mem_subset_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) :
    ∀ a ∈ A, ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1)) := by
  classical
  have := Fintype.ofFinite V
  intro a ha hc
  refine not_vertexComplete_of_mem_wheelSystemA _ (hAsub ha) ?_
  rw [wheelSystemX_one_eq_pair]
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact hc.1
  · exact hc.2

omit [DecidableEq V] [Fintype V] in
/-- `z ∉ P` for any `x₀`--`x₁` path with interior in `A`. -/
private theorem z_notMem_path [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {A : Set V}
    {P : List V} (hws : IsWheelSystem G z A₀ x 2) (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    (hP : IsPathFrom G P (x 0) (x 1)) (hPint : ∀ w ∈ interior P, w ∈ A) : z ∉ P := by
  classical
  have := Fintype.ofFinite V
  intro hzP
  by_cases h0 : z = x 0
  · exact (hws.notMem_and_ne 0 (by omega)).2 h0.symm
  by_cases h1 : z = x 1
  · exact (hws.notMem_and_ne 1 (by omega)).2 h1.symm
  · exact z_not_mem_of_subset_wheelSystemA hws hAsub
      (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hzP, h0, h1⟩))

omit [DecidableEq V] [Fintype V] in
/-- Adding `z` to an `x₀`–`x₁` path through `A ⊆ A₁` produces a hole. -/
private theorem hole_zP [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {A : Set V}
    {P : List V} (hws : IsWheelSystem G z A₀ x 2) (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    (hP : IsPathFrom G P (x 0) (x 1)) (hPint : ∀ w ∈ interior P, w ∈ A)
    (hPlen : 3 ≤ P.length) : IsHoleList G (z :: P) := by
  classical
  have := Fintype.ofFinite V
  refine isHoleList_of_path_add_vertex hP (by rw [pathLength.eq_1]; omega)
    (hws.adj 0 (by omega)) (hws.adj 1 (by omega))
    (z_notMem_path hws hAsub hP hPint) ?_
  intro w hw
  exact wheelSystemA_no_z _ (hAsub (hPint w hw))

omit [DecidableEq V] [Fintype V] in
/-- The rim has at least six vertices, so `P` has at least five. -/
private theorem P_length_ge_five [Finite V] {G : SimpleGraph V} (hB : IsBerge G) {z : V}
    {A₀ : Set V}
    {x : ℕ → V} {A : Set V} {P : List V} (hws : IsWheelSystem G z A₀ x 2)
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length) : 5 ≤ P.length := by
  classical
  have := Fintype.ofFinite V
  have hhole := hole_zP hws hAsub hP hPint hPlen
  have heven := hB.even_of_isHoleList hhole
  simp only [holeLength, List.length_cons] at heven
  have hne3 : P.length ≠ 3 := by
    intro h3
    have hpos : 0 < P.length := by omega
    have h0 : P[0]'hpos = x 0 := getElem_zero_of_head? hP.2.1 hpos
    have hl : P[P.length - 1]'(by omega) = x 1 :=
      getElem_last_of_getLast? hP.2.2 hpos
    have h01 := path_adj_succ hP.1 (i := 0) (by omega)
    have h12 := path_adj_succ hP.1 (i := 1) (by omega)
    rw [h0] at h01
    have hidx : P[1 + 1]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_congr_idx _ _ _ (by omega)
    rw [hidx, hl] at h12
    exact not_adj_both_of_mem_subset_wheelSystemA hAsub _
      (hPint _ (getElem_mem_interior hP.1 (by omega) (by omega) (by omega)))
      ⟨h01.symm, h12⟩
  rcases heven with ⟨m, hm⟩
  omega

omit [DecidableEq V] [Fintype V] in
/-- Every vertex on the rim `z :: P` lies outside the hub `Y`. -/
private theorem rim_notMem_hub [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) :
    ∀ v ∈ z :: P, v ∉ Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have hYA1 : ∀ w ∈ Y, w ∉ wheelSystemA G z A₀ x 1 := by
    intro w hw hmem
    refine not_vertexComplete_of_mem_wheelSystemA _ hmem ?_
    rw [wheelSystemX_one_eq_pair]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact (hYx0 w hw).symm
    · exact (hYx1 w hw).symm
  intro v hv hvY
  obtain ⟨hvz, hv0, hv1, _⟩ := hYsub v hvY
  rcases List.mem_cons.mp hv with heq | hvP
  · exact hvz heq
  by_cases h0 : v = x 0
  · exact hv0 h0
  by_cases h1 : v = x 1
  · exact hv1 h1
  · exact hYA1 v hvY (hAsub (hPint v ((mem_interior_iff_of_pathFrom hP).mpr ⟨hvP, h0, h1⟩)))

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in
`A` and at least three vertices. If every vertex of `A` lies on `P`, then `x₂` is `Y₀`-complete, or
`z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete interior vertices. -/
theorem vertexComplete_third_term_or_isWheel [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hAP : ∀ a ∈ A, a ∈ P) :
    VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})) := by
  have := Fintype.ofFinite V
  classical
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := fun j hj => hws.adj j hj
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm =>
    wheelSystemA_no_z _ (hAsub hm) (hzx j hj)
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  have hne01 : x 0 ≠ x 1 := by
    intro h; have := hws.inj 0 (by omega) 1 (by omega) h; omega
  -- `A` lands inside the interior of `P`
  have hAint : ∀ a ∈ A, a ∈ interior P := by
    intro a ha
    refine (mem_interior_iff_of_pathFrom hP).mpr ⟨hAP a ha, ?_, ?_⟩
    · exact fun he => hxA 0 (by omega) (he ▸ ha)
    · exact fun he => hxA 1 (by omega) (he ▸ ha)
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with
    hL | ⟨hzY, P', hP', hP'int, hedges⟩
  · exact Or.inl hL.1
  by_cases hY0e : Y \ {y} = ∅
  · refine Or.inl ?_
    rw [hY0e]
    intro v hv
    exact absurd hv (Set.notMem_empty v)
  have hY0anti : AnticonnectedSet G (Y \ {y}) := hY0.resolve_left hY0e
  have hY0ne : (Y \ {y}).Nonempty := Set.nonempty_iff_ne_empty.mpr hY0e
  obtain ⟨c, hcI', d, hdI', hcd, hcY, hdY⟩ :=
    exists_two_complete_interior hws hAsub hP' hP'int hedges
  refine Or.inr ⟨?_, c, hAint c (hP'int c hcI'), d, hAint d (hP'int d hdI'), hcd, hcY, hdY⟩
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have hhole : IsHoleList G (z :: P) := hole_zP hws hAsub hP hPint hPlen
  have hlen5 : 5 ≤ P.length := P_length_ge_five hBerge hws hAsub hP hPint hPlen
  have hzP : z ∉ P := z_notMem_path hws hAsub hP hPint
  have hdisj : ∀ v ∈ z :: P, v ∉ Y \ {y} := fun v hv hvY0 =>
    rim_notMem_hub hHyp hAsub hP hPint v hv hvY0.1
  -- one `Y₀`-complete edge with both ends on `P`
  have hSne : {e : Sym2 V | ∃ u ∈ P', ∃ v ∈ P', e = s(u, v) ∧
      EdgeComplete G (Y \ {y}) u v}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, u, huP', v, hvP', -, hedge⟩ := hSne
  have hmemP : ∀ w ∈ P', w ∈ P := by
    intro w hw
    by_cases h0 : w = x 0
    · rw [h0]; exact (isPathFrom_ends_mem hP).1
    by_cases h1 : w = x 1
    · rw [h1]; exact (isPathFrom_ends_mem hP).2
    · exact hAP w (hP'int w
        ((mem_interior_iff_of_pathFrom hP').mpr ⟨hw, h0, h1⟩))
  have huP : u ∈ P := hmemP u huP'
  have hvP : v ∈ P := hmemP v hvP'
  have hzu : z ≠ u := fun h => hzP (h ▸ huP)
  have hzv : z ≠ v := fun h => hzP (h ▸ hvP)
  have hx0P : x 0 ∈ P := (isPathFrom_ends_mem hP).1
  have hx1P : x 1 ∈ P := (isPathFrom_ends_mem hP).2
  have hedgeZ : ∀ w : V, (w = x 0 ∨ w = x 1) → EdgeComplete G (Y \ {y}) z w := by
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨hzx 0 (by omega), fun q hq => hzY q hq.1, fun q hq => hYx0 q hq.1⟩
    · exact ⟨hzx 1 (by omega), fun q hq => hzY q hq.1, fun q hq => hYx1 q hq.1⟩
  have hlen6 : 6 ≤ holeLength (z :: P) := by
    simp only [holeLength, List.length_cons]; omega
  by_cases hc0 : x 0 = u ∨ x 0 = v
  · have h1u : x 1 ≠ u := by
      rintro rfl
      rcases hc0 with h | h
      · exact hne01 (h.trans rfl)
      · exact hx01 (by rw [h]; exact hedge.1.symm)
    have h1v : x 1 ≠ v := by
      rintro rfl
      rcases hc0 with h | h
      · exact hx01 (by rw [h]; exact hedge.1)
      · exact hne01 (h.trans rfl)
    exact ⟨hhole, hlen6, hY0ne, hY0anti, hdisj,
      z, x 1, u, v, List.mem_cons_self, List.mem_cons_of_mem _ hx1P,
      List.mem_cons_of_mem _ huP, List.mem_cons_of_mem _ hvP,
      hedgeZ (x 1) (Or.inr rfl), hedge, hzu, hzv, h1u, h1v⟩
  · push Not at hc0
    exact ⟨hhole, hlen6, hY0ne, hY0anti, hdisj,
      z, x 0, u, v, List.mem_cons_self, List.mem_cons_of_mem _ hx0P,
      List.mem_cons_of_mem _ huP, List.mem_cons_of_mem _ hvP,
      hedgeZ (x 0) (Or.inl rfl), hedge, hzu, hzv, hc0.1, hc0.2⟩

end PaperLib.PerfectGraph
