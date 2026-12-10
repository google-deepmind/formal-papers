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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.HoleThroughThirdTerm
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.HubVertexMissesPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermNonadjacent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.BothCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The last contradiction

This file proves the closing step of the height-two theorem. Here `A ∪ {x₂}` catches the triangle
`{y, z, x₁}`, and the result on catching a triangle gives a contradiction. So no hub `Y` can fail
the theorem.

## Main results

* `false_of_hole_through_third_term`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The wheel center `z` does not belong to any subset of `A₁`. -/
private theorem z_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) :
    z ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hws.adj 0 (by omega)
  · exact hws.adj 1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- No vertex of the hub `Y` belongs to any subset of `A₁`. -/
private theorem hub_notMem_of_subset_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {w : V} (hw : w ∈ Y) :
    w ∉ A := fun h => not_vertexComplete_of_mem_wheelSystemA _ (hAsub h) <| by
  rw [wheelSystemX_one_eq_pair]
  rintro v (rfl | rfl)
  · exact (hHyp.complete_x0 w hw).symm
  · exact (hHyp.complete_x1 w hw).symm

omit [DecidableEq V] [Fintype V] in
/-- The set `A ∪ {x 2}` catches the triangle `{y, z, x 1}`. -/
private theorem catches_y_z_x1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z) {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    {f : V} (hfA : f ∈ A) (hfadj : G.Adj (x 2) f)
    {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁) :
    IsTriangle G ({y, z, x 1} : Set V) ∧ Catches G (A ∪ {x 2}) ({y, z, x 1} : Set V) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have ⟨hAsub, hAconn, _, _, _, _, ⟨ay, hayA, hyay⟩⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have ⟨_, _, hyx1, hyx2⟩ := hYsub y hyY
  have hy1 : G.Adj y (x 1) := (hYx1 y hyY).symm
  have htri : IsTriangle G ({y, z, x 1} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨y, z, x 1, hyz.ne, hyx1, (hzx 1 (by omega)).ne, rfl⟩,
      fun u hu v hv huv => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | exact hyz | exact hyz.symm | exact hy1 | exact hy1.symm
            | exact hzx 1 (by omega) | exact (hzx 1 (by omega)).symm
  have hFdisj : Disjoint (A ∪ {x 2}) ({y, z, x 1} : Set V) :=
    Set.disjoint_left.mpr fun w hwF hwT => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
    rcases hwF with hwA | hw2 <;> rcases hwT with h | h | h
    · exact hub_notMem_of_subset_A1 hHyp hAsub hyY (h ▸ hwA)
    · exact z_notMem_of_subset_A1 hws hAsub (h ▸ hwA)
    · exact wheelSystemA_no_z _ (hAsub (h ▸ hwA)) (hzx 1 (by omega))
    · exact hyx2 (h.symm.trans (Set.mem_singleton_iff.mp hw2))
    · exact (hzx 2 (by omega)).ne (h.symm.trans (Set.mem_singleton_iff.mp hw2))
    · have := hws.inj 2 (by omega) 1 (by omega) ((Set.mem_singleton_iff.mp hw2).symm.trans h)
      omega
  refine ⟨htri, htri, connectedSet_union_singleton hAconn ⟨f, hfA, hfadj⟩, hFdisj, fun w hw => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨ay, Or.inl hayA, hyay⟩
  · exact ⟨x 2, Or.inr rfl, hzx 2 (by omega)⟩
  · exact ⟨f₁, Or.inl hf₁A, hf₁adj⟩

omit [DecidableEq V] [Fintype V] in
/-- Catching the triangle `{y, z, x 1}` with `A ∪ {x 2}` forces `y` to be adjacent to `f₁`. -/
private theorem adj_y_f1_of_triangle_catch [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    {f : V} (hfA : f ∈ A) (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁) (hff₁ : f ≠ f₁)
    (hx2x1 : ¬ G.Adj (x 2) (x 1)) (hx2ny : ¬ G.Adj (x 2) y) : G.Adj y f₁ := by
  have := Fintype.ofFinite V
  classical
  have hzAdjA : ∀ w ∈ A, ¬ G.Adj z w := fun w hw => wheelSystemA_no_z _ (hA.1 hw)
  have hx2A : x 2 ∉ A := fun h => wheelSystemA_no_z _ (hA.1 h) (hws.adj 2 (by omega))
  by_contra hyf₁
  let T : Set V := {y, z, x 1}
  obtain ⟨htri, hcatch⟩ := catches_y_z_x1 hws hHyp hyY hyz hA hfA hfadj hf₁A hf₁adj
  rcases reflection_or_two_neighbours_of_catches G hG T htri (A ∪ {x 2}) hcatch with
    href | ⟨w, hwF, htwo⟩
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hTeq, hRsub, _, ⟨_, hRclique⟩, _, hmatch_iff⟩ := href
    let R : Set V := {b₁, b₂, b₃}
    have hmatch : ∀ t ∈ T, ∃ r ∈ R, G.Adj t r := fun t ht => by
      have ht' : t ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hTeq]; exact ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl | rfl
      · exact ⟨b₁, Set.mem_insert _ _,
          (hmatch_iff _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨b₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          (hmatch_iff _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) _
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨b₃, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl),
          (hmatch_iff _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))).mpr
            (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have hx2R : x 2 ∈ R := by
      obtain ⟨r, hrR, hzr⟩ := hmatch z (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hre : r = x 2 :=
        (hRsub hrR).elim (fun h => (hzAdjA r h hzr).elim) Set.mem_singleton_iff.mp
      rwa [← hre]
    have hf₁R : f₁ ∈ R := by
      obtain ⟨r, hrR, h1r⟩ := hmatch (x 1) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have hre : r = f₁ := (hRsub hrR).elim (fun h => hf₁uniq r h h1r)
        (fun h => (hx2x1 (Set.mem_singleton_iff.mp h ▸ h1r.symm)).elim)
      rwa [← hre]
    have hx2f₁ : G.Adj (x 2) f₁ := hRclique (x 2) hx2R f₁ hf₁R (fun h => hx2A (h.symm ▸ hf₁A))
    exact hff₁ (hfuniq f₁ hf₁A hx2f₁).symm
  · have hle : (G.neighborSet w ∩ T).ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite _)).2
      rintro u ⟨hwu, huT⟩ v ⟨hwv, hvT⟩
      simp only [SimpleGraph.mem_neighborSet] at hwu hwv
      rcases hwF with hwA | rfl <;> rcases huT with rfl | rfl | rfl <;>
        rcases hvT with rfl | rfl | rfl <;> try rfl
      · exact (hzAdjA w hwA hwv.symm).elim
      · exact (hyf₁ (hf₁uniq w hwA hwv.symm ▸ hwu.symm)).elim
      · exact (hzAdjA w hwA hwu.symm).elim
      · exact (hzAdjA w hwA hwu.symm).elim
      · exact (hyf₁ (hf₁uniq w hwA hwu.symm ▸ hwv.symm)).elim
      · exact (hzAdjA w hwA hwv.symm).elim
      · exact (hx2ny hwu).elim
      · exact (hx2ny hwu).elim
      · exact (hx2ny hwv).elim
      · exact (hx2x1 hwv).elim
      · exact (hx2ny hwv).elim
      · exact (hx2x1 hwu).elim
    omega

omit [DecidableEq V] [Fintype V] in
/-- When every interior vertex of `P` lies on `Q`, the only `{y}`-complete edge of `P` is
`s(x 1, f₁)`. -/
private theorem completeEdges_eq_singleton_of_interior_in_Q [Finite V] {G : SimpleGraph V} {z : V}
    {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1)) (hPint : ∀ w ∈ interior P, w ∈ A)
    (hPlen : 3 ≤ P.length) {f f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁) (hyf₁ : G.Adj y f₁)
    {Q : List V} (hQ : IsPathFrom G Q f f₁)
    (h12 : ∀ (i : ℕ) (hi : i + 1 < Q.length), ¬ G.Adj y (Q[i]'(by omega)))
    (hIntQ : ∀ w ∈ interior P, w ∈ Q) :
    {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G ({y} : Set V) u v} =
      {s(x 1, f₁)} := by
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQlast : Q[Q.length - 1]'(by omega) = f₁ := getElem_last_of_getLast? hQ.2.2 hQpos
  have hyPonly : ∀ w ∈ P, G.Adj y w → w = x 0 ∨ w = x 1 ∨ w = f₁ := fun w hw hadj => by
    by_cases hw0 : w = x 0
    · exact Or.inl hw0
    by_cases hw1 : w = x 1
    · exact Or.inr (Or.inl hw1)
    refine Or.inr (Or.inr ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
      (hIntQ w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hw0, hw1⟩))
    by_cases hilast : i + 1 < Q.length
    · exact (h12 i hilast hadj).elim
    · rw [← hQlast]; congr 1; omega
  have hx0nf₁ : ¬ G.Adj (x 0) f₁ := fun h =>
      not_vertexComplete_of_mem_wheelSystemA _ (hAsub hf₁A) <| by
    rw [wheelSystemX_one_eq_pair]
    rintro w (rfl | rfl)
    · exact h.symm
    · exact hf₁adj.symm
  ext e
  constructor
  · rintro ⟨u, huP, v, hvP, rfl, huv, huY, hvY⟩
    rcases hyPonly u huP (huY y rfl).symm with rfl | rfl | rfl <;>
      rcases hyPonly v hvP (hvY y rfl).symm with rfl | rfl | rfl
    · exact (G.irrefl huv).elim
    · exact (x0_not_adj_x1 hws huv).elim
    · exact (hx0nf₁ huv).elim
    · exact (x0_not_adj_x1 hws huv.symm).elim
    · exact (G.irrefl huv).elim
    · exact rfl
    · exact (hx0nf₁ huv.symm).elim
    · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
    · exact (G.irrefl huv).elim
  · intro he
    rw [Set.mem_singleton_iff.mp he]
    have hf₁P : f₁ ∈ P := by
      let p := P[P.length - 2]'(by omega)
      have hpI : p ∈ interior P := getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
      have hpAdj : G.Adj (x 1) p := by
        have hadj := path_adj_succ hP.1 (show P.length - 2 + 1 < P.length by omega)
        have hlast : P[P.length - 1]'(by omega) = x 1 :=
          getElem_last_of_getLast? hP.2.2 (by omega)
        rw [getElem_congr_idx P (a := P.length - 2 + 1) (b := P.length - 1)
          (by omega) (by omega) (by omega), hlast] at hadj
        exact hadj.symm
      rw [← hf₁uniq p (hPint p hpI) hpAdj]
      exact interior_subset hpI
    exact ⟨x 1, mem_of_getLast?_eq_some hP.2.2, f₁, hf₁P, rfl, hf₁adj,
      fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hHyp.complete_x1 y hyY,
      fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hyf₁.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- The vertex `x 0` has no neighbour on `Q`; otherwise `Q` spans `A`, making `s(x 1, f₁)` the
unique `{y}`-complete edge of `P` and contradicting complete-edge parity on `z :: P`. -/
private theorem not_adj_x0_hole_path [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    {f : V} (hfadj : G.Adj (x 2) f)
    {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁) (hyf₁ : G.Adj y f₁)
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (h12 : ∀ (i : ℕ) (hi : i + 1 < Q.length), ¬ G.Adj y (Q[i]'(by omega))) :
    ∀ w ∈ Q, ¬ G.Adj (x 0) w := by
  have := Fintype.ofFinite V
  classical
  have hBerge := hG.isBerge
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz', hyx0, hyx1, _⟩ := hYsub y hyY
  intro q hqQ hx0q
  have hFQeq : {w : V | w ∈ Q} = A :=
    eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY
      hyz hY0 A hA hAmin hcex {w : V | w ∈ Q} (fun w hw => hQA w hw)
      (connectedSet_setOf_mem_of_isPathList hQ.1)
      ⟨q, hqQ, hx0q⟩ ⟨f₁, mem_of_getLast?_eq_some hQ.2.2, hf₁adj⟩
      ⟨f, mem_of_head?_eq_some hQ.2.1, hfadj⟩
  have hIntQ : ∀ w ∈ interior P, w ∈ Q := fun w hw => by
    have : w ∈ {w : V | w ∈ Q} := by rw [hFQeq]; exact hPint w hw
    exact this
  have hE := completeEdges_eq_singleton_of_interior_in_Q hws hHyp hyY hA.1 hP hPint hPlen
    hf₁A hf₁adj hf₁uniq hyf₁ hQ h12 hIntQ
  have hzP : z ∉ P := fun hzP => by
    by_cases hz0 : z = x 0
    · exact (hws.adj 0 (by omega)).ne hz0
    by_cases hz1 : z = x 1
    · exact (hws.adj 1 (by omega)).ne hz1
    exact z_notMem_of_subset_A1 hws hA.1
      (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hzP, hz0, hz1⟩))
  have hC : IsHoleList G (z :: P) := isHoleList_of_path_add_vertex hP
    (by have := pathLength.eq_1 P; omega) (hws.adj 0 (by omega)) (hws.adj 1 (by omega)) hzP
    (fun w hw => wheelSystemA_no_z _ (hA.1 (hPint w hw)))
  have hCY : ∀ w ∈ z :: P, w ∉ ({y} : Set V) := fun w hw hwy => by
    rw [Set.mem_singleton_iff.mp hwy] at hw
    rcases List.mem_cons.mp hw with h | h
    · exact hyz' h
    · exact hub_notMem_of_subset_A1 hHyp hA.1 hyY
        (hPint y ((mem_interior_iff_of_pathFrom hP).mpr ⟨h, hyx0, hyx1⟩))
  have hsingleAnti : AnticonnectedSet G ({y} : Set V) := fun a b =>
    Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a
  have hpre : P <+: (z :: P).rotate 1 := by
    rw [show (z :: P).rotate 1 = P ++ [z] by simp only [List.rotate_cons_succ, List.rotate_zero]]
    exact ⟨[z], rfl⟩
  have hevenP : Even (pathLength P) := by
    obtain ⟨m, hm⟩ := hBerge.even_of_isHoleList hC
    refine ⟨m - 1, ?_⟩
    rw [pathLength.eq_1]; simp only [holeLength, List.length_cons] at hm; omega
  rcases (completeEdge_parity G hBerge ({y} : Set V) hsingleAnti (z :: P) hCY).1 P (x 0) (x 1)
      (Or.inr ⟨hC, 1, hpre⟩) hP
      (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hYx0 y hyY)
      (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hYx1 y hyY) with hpar | honly
  · rw [hE, Set.ncard_singleton] at hpar; obtain ⟨m, hm⟩ := hevenP; omega
  · have hzComplete : VertexComplete G z ({y} : Set V) := fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]; exact hyz.symm
    rcases honly z List.mem_cons_self hzComplete with h | h
    · exact (hws.adj 0 (by omega)).ne h
    · exact (hws.adj 1 (by omega)).ne h

omit [DecidableEq V] [Fintype V] in
/-- The set `(Y \ {y}) ∪ {z}` is anticonnected, and `y` has a non-neighbour in `Y \ {y}`. -/
private theorem anticonnected_Y0_insert_z_and_nonadj {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {y : V} (hyY : y ∈ Y) (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (hznotY0 : ¬ VertexComplete G z (Y \ {y})) :
    AnticonnectedSet G ((Y \ {y}) ∪ {z}) ∧ ∃ w ∈ Y \ {y}, ¬ G.Adj y w := by
  have hY0ne : (Y \ {y}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hznotY0 fun w hw => absurd (h ▸ hw) (Set.notMem_empty w)
  have hY0anti : AnticonnectedSet G (Y \ {y}) :=
    hY0.resolve_left (Set.nonempty_iff_ne_empty.mp hY0ne)
  have hzNon : ∃ w ∈ Y \ {y}, ¬ G.Adj z w := by
    by_contra h; exact hznotY0 fun w hw => by by_contra hadj; exact h ⟨w, hw, hadj⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hwY0, hwz⟩ := hzNon
    refine connectedSet_union_singleton hY0anti ⟨w, hwY0, ?_⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => (hHyp.1 w hwY0.1).1 h.symm, hwz⟩
  · obtain ⟨w, hw⟩ := hY0ne
    obtain ⟨walk⟩ := hHyp.2.1 ⟨y, hyY⟩ ⟨w, hw.1⟩
    have first : ∀ (a b : ↑Y), (Gᶜ.induce Y).Walk a b → (a : V) = y → (b : V) ≠ y →
        ∃ v ∈ Y \ {y}, ¬ G.Adj y v := by
      intro a b walk
      induction walk with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a c b hac _ _ =>
          intro ha _
          have he : Gᶜ.Adj y (c : V) := by rw [← ha]; exact hac
          simp only [SimpleGraph.compl_adj] at he
          exact ⟨c, ⟨c.2, fun h => he.1 h.symm⟩, he.2⟩
    exact first _ _ walk rfl hw.2

omit [DecidableEq V] [Fintype V] in
/-- Extending `Q` by `x 2` in front and `y, x 0` at the back yields an induced odd path of length
at least `5` from `x 2` to `x 0`. -/
private theorem isPathFrom_x2_Q_y_x0 [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hff₁ : f ≠ f₁) (hyf₁ : G.Adj y f₁)
    (hx2x0 : ¬ G.Adj (x 2) (x 0)) (hx2ny : ¬ G.Adj (x 2) y)
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    (h12 : ∀ (i : ℕ) (hi : i + 1 < Q.length), ¬ G.Adj y (Q[i]'(by omega)))
    (hx0Q : ∀ w ∈ Q, ¬ G.Adj (x 0) w) :
    IsPathFrom G ((x 2 :: (Q ++ [y])) ++ [x 0]) (x 2) (x 0) ∧
    3 ≤ Q.length ∧ Odd (pathLength ((x 2 :: (Q ++ [y])) ++ [x 0])) := by
  have ⟨_, hyx0, _, hyx2⟩ := hHyp.1 y hyY
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hQlast : Q[Q.length - 1]'(by omega) = f₁ := getElem_last_of_getLast? hQ.2.2 hQpos
  have heven := hBerge.even_of_isHoleList hC₁
  have hQlen : 3 ≤ Q.length := by
    have hlen2 : 2 ≤ Q.length := by
      by_contra h
      refine hff₁ ?_
      have hQ0 : Q[0]'hQpos = f := getElem_zero_of_head? hQ.2.1 hQpos
      rw [← hQ0, ← hQlast]
      exact getElem_congr_idx Q hQpos (by omega) (by omega)
    obtain ⟨m, hm⟩ := heven
    simp only [holeLength, List.length_cons, List.length_append, List.length_nil] at hm
    omega
  have hyQother : ∀ w ∈ Q, w ≠ f₁ → ¬ G.Adj y w := fun w hwQ hwne hadj => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwQ
    have hilast : i + 1 < Q.length := by
      by_contra h; apply hwne; rw [← hQlast]; congr 1; omega
    exact h12 i hilast hadj
  have hQy : IsPathFrom G (Q ++ [y]) f y :=
    isPathFrom_concat hQ hyf₁ (fun h => hub_notMem_of_subset_A1 hHyp hAsub hyY (hQA y h)) hyQother
  have hx2Qy : x 2 ∉ Q ++ [y] := fun h => (List.mem_append.mp h).elim
    (fun h1 => wheelSystemA_no_z _ (hAsub (hQA _ h1)) (hws.adj 2 (by omega)))
    (fun h2 => hyx2 (List.mem_singleton.mp h2).symm)
  have hx2other : ∀ w ∈ Q ++ [y], w ≠ f → ¬ G.Adj (x 2) w := fun w hw hwf hadj =>
    (List.mem_append.mp hw).elim (fun h1 => hwf (hfuniq w (hQA w h1) hadj))
      (fun h2 => hx2ny (List.mem_singleton.mp h2 ▸ hadj))
  have hT0 : IsPathFrom G (x 2 :: (Q ++ [y])) (x 2) y :=
    isPathFrom_cons hQy hfadj hx2Qy hx2other
  have hx0T0 : x 0 ∉ x 2 :: (Q ++ [y]) := fun h => by
    rcases List.mem_cons.mp h with h | h
    · have := hws.inj 2 (by omega) 0 (by omega) h.symm; omega
    rcases List.mem_append.mp h with h | h
    · exact wheelSystemA_no_z _ (hAsub (hQA _ h)) (hws.adj 0 (by omega))
    · exact hyx0 (List.mem_singleton.mp h).symm
  have hx0other : ∀ w ∈ x 2 :: (Q ++ [y]), w ≠ y → ¬ G.Adj (x 0) w := fun w hw hwy hadj => by
    rcases List.mem_cons.mp hw with hw | hw
    · exact hx2x0 (hw ▸ hadj.symm)
    rcases List.mem_append.mp hw with hw | hw
    · exact hx0Q w hw hadj
    · exact hwy (List.mem_singleton.mp hw)
  have hT := isPathFrom_concat hT0 (hHyp.complete_x0 y hyY) hx0T0 hx0other
  refine ⟨hT, hQlen, ?_⟩
  obtain ⟨m, hm⟩ := heven
  simp only [holeLength, pathLength, List.length_cons, List.length_append, List.length_nil] at hm ⊢
  exact ⟨m - 1, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- The odd path `(x 2 :: (Q ++ [y])) ++ [x 0]` of length at least `5` with ends complete to
`(Y \ {y}) ∪ {z}` contradicts `InF5 G`. -/
private theorem false_of_odd_path_to_x0 [Finite V] {G : SimpleGraph V} (hInF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    {y : V} (hyY : y ∈ Y) (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {f : V} (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hff₁ : f ≠ f₁) (hyf₁ : G.Adj y f₁)
    (hx2x0 : ¬ G.Adj (x 2) (x 0)) (hznotY0 : ¬ VertexComplete G z (Y \ {y}))
    (hx2Y0 : VertexComplete G (x 2) (Y \ {y})) (hx2ny : ¬ G.Adj (x 2) y)
    {Q : List V} (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])))
    (h12 : ∀ (i : ℕ) (hi : i + 1 < Q.length), ¬ G.Adj y (Q[i]'(by omega)))
    (hx0Q : ∀ w ∈ Q, ¬ G.Adj (x 0) w) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hXanti, hyNon⟩ := anticonnected_Y0_insert_z_and_nonadj hHyp hyY hY0 hznotY0
  obtain ⟨hT, hQlen, hTodd⟩ := isPathFrom_x2_Q_y_x0 hInF5.isBerge hws hHyp hyY hAsub hfadj hfuniq
    hff₁ hyf₁ hx2x0 hx2ny hQ hQA hC₁ h12 hx0Q
  have hTlen : pathLength ((x 2 :: (Q ++ [y])) ++ [x 0]) = Q.length + 2 := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]; omega
  have hTmem : ∀ w ∈ (x 2 :: (Q ++ [y])) ++ [x 0], w = x 2 ∨ w ∈ Q ∨ w = y ∨ w = x 0 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with h | h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h)))
    · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hw)))
  have hXP : ((Y \ {y}) ∪ {z}) ⊆ {w : V | w ∈ (x 2 :: (Q ++ [y])) ++ [x 0]}ᶜ := by
    intro w hwX hwT
    rcases hTmem w hwT with rfl | h | rfl | rfl <;> rcases hwX with hw | hw
    · exact (hHyp.1 (x 2) hw.1).2.2.2 rfl
    · exact (hws.adj 2 (by omega)).ne (Set.mem_singleton_iff.mp hw).symm
    · exact hub_notMem_of_subset_A1 hHyp hAsub hw.1 (hQA w h)
    · rw [Set.mem_singleton_iff.mp hw] at h; exact z_notMem_of_subset_A1 hws hAsub (hQA z h)
    · exact hw.2 rfl
    · exact (hHyp.1 w hyY).1 (Set.mem_singleton_iff.mp hw)
    · exact (hHyp.1 (x 0) hw.1).2.1 rfl
    · exact (hws.adj 0 (by omega)).ne (Set.mem_singleton_iff.mp hw).symm
  have hx2X : VertexComplete G (x 2) ((Y \ {y}) ∪ {z}) := fun w hw =>
    hw.elim (hx2Y0 w)
      (fun h => by rw [Set.mem_singleton_iff.mp h]; exact (hws.adj 2 (by omega)).symm)
  have hx0X : VertexComplete G (x 0) ((Y \ {y}) ∪ {z}) := fun w hw =>
    hw.elim (fun h => hHyp.complete_x0 w h.1)
      (fun h => by rw [Set.mem_singleton_iff.mp h]; exact (hws.adj 0 (by omega)).symm)
  have honly : ∀ w ∈ (x 2 :: (Q ++ [y])) ++ [x 0],
      VertexComplete G w ((Y \ {y}) ∪ {z}) → w = x 2 ∨ w = x 0 := by
    intro w hw hwc
    rcases hTmem w hw with h | h | h | h
    · exact Or.inl h
    · exact (wheelSystemA_no_z _ (hAsub (hQA w h)) (hwc z (Or.inr rfl)).symm).elim
    · obtain ⟨v, hvY0, hyv⟩ := hyNon; exact absurd (h ▸ hwc v (Or.inl hvY0)) hyv
    · exact Or.inr h
  rcases complete_edge_or_short_of_odd_path G hInF5 ((x 2 :: (Q ++ [y])) ++ [x 0]) (x 2) (x 0)
      hT hTodd ((Y \ {y}) ∪ {z}) hXP hXanti hx2X hx0X with
    ⟨u, hu, v, hv, hedge⟩ | ⟨hlen3, -⟩
  · rcases honly u hu hedge.2.1 with rfl | rfl <;> rcases honly v hv hedge.2.2 with rfl | rfl
    · exact G.irrefl hedge.1
    · exact hx2x0 hedge.1
    · exact hx2x0 hedge.1.symm
    · exact G.irrefl hedge.1
  · rw [hTlen] at hlen3; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected. Let
`f₁ ≠ f` be the only neighbour of `x₁` in `A`, let `Q` be a path from `f` to `f₁` inside `A`, and
suppose `z-x₂-Q-x₁-z` is a hole. Suppose also `x₂` has no neighbour in the interior of `P`. Then we
get a contradiction. -/
theorem false_of_hole_through_third_term [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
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
    (f₁ : V) (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁)
    (hff₁ : f ≠ f₁)
    (Q : List V) (hQ : IsPathFrom G Q f f₁) (hQA : ∀ w ∈ Q, w ∈ A)
    (hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1]))) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hInF5, _⟩, _⟩ := hG
  obtain ⟨hx2x0, hx2x1⟩ :=
    not_adj_third_term_first_two G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
      hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
  obtain ⟨hznotY0, hx2Y0, hx2ny⟩ :=
    third_term_complete_of_hole G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
      hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq
      f₁ hf₁A hf₁adj hf₁uniq hff₁ Q hQ hQA hC₁
  have h12 := not_adj_hub_vertex_hole_path G hG z A₀ hframe x hws Y hHyp ih
    y hyY hyz hY0 A hA hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj
    hfuniq f₁ hf₁A hf₁adj hf₁uniq hff₁ Q hQ hQA hC₁
  have hyf₁ : G.Adj y f₁ := adj_y_f1_of_triangle_catch hG hws hHyp hyY hyz hA
    hfA hfadj hfuniq hf₁A hf₁adj hf₁uniq hff₁ hx2x1 hx2ny
  have hx0Q : ∀ w ∈ Q, ¬ G.Adj (x 0) w := not_adj_x0_hole_path hG hframe hws hHyp ih hyY hyz hY0
    hA hAmin hcex hP hPint hPlen hfadj hf₁A hf₁adj hf₁uniq hyf₁ hQ hQA h12
  exact false_of_odd_path_to_x0 hInF5 hws hHyp hyY hY0 hA.1 hfadj hfuniq hff₁ hyf₁
    hx2x0 hznotY0 hx2Y0 hx2ny hQ hQA hC₁ h12 hx0Q

end PaperLib.PerfectGraph
