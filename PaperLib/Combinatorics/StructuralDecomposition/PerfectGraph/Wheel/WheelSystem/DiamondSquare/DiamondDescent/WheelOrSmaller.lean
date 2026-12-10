/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.BothNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.CommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.NoNeighbourCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Descent for diamonds

This file shows that a `Y`-diamond of height `t ≥ 4` gives a wheel with hub `Y`, unless some
anticonnected hub containing `Y` has a diamond or square of height `t − 1` or a polished diamond of
height `t`. The proof finds a vertex `q ∈ A_{t−2}` adjacent to `x_t` and `x_{t−1}` and a path from
`q` to `A_{t−3}`, and studies which of `x_t` and `x_{t−1}` reach that set.

## Main results

* `exists_wheel_of_yDiamond_of_no_smaller`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.3)
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- An odd path `h :: P` from `h ∈ X_{t - 2}` to `x (t - 1)` of length at least five forces `z`
to be `Y`-complete. -/
private theorem vertexComplete_z_of_hat_odd_path [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {P : List V} {h : V} (hhX : h ∈ wheelSystemX x (t - 2)) (hhz : G.Adj h z)
    (hhx1 : ¬ G.Adj h (x (t - 1))) (hzP : z ∉ P)
    (hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F)
    (hHp : IsPathFrom G (h :: P) h (x (t - 1)))
    (hHodd : Odd (pathLength (h :: P))) (hHlen5 : 5 ≤ pathLength (h :: P)) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, _, _, _⟩ := hd
  obtain ⟨jh, hjh, hhje⟩ := hhX
  have hhnez : h ≠ z := by rw [hhje]; exact (hws.notMem_and_ne jh (by omega)).2
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hYF : ∀ y ∈ Y, y ∉ F := fun y hy hm =>
    not_mem_wheelSystemA_of_mem_hub hVC (by omega) hy (hFsub hm)
  by_contra hznc
  have hXanti : AnticonnectedSet G (Y ∪ {z}) :=
    anticonnectedSet_union_singleton_of_not_complete hYanti hzY hznc
  have hXP : (Y ∪ {z}) ⊆ {v : V | v ∈ (h :: P)}ᶜ := by
    rintro v (hv | hv) hm
    · rcases List.mem_cons.mp hm with hq | hq
      · exact hxY jh (by omega) (by rw [← hhje, ← hq]; exact hv)
      · rcases hPmem v hq with hq' | hq' | hq'
        · exact hxY t le_rfl (by rw [← hq']; exact hv)
        · exact hxY (t - 1) (by omega) (by rw [← hq']; exact hv)
        · exact hYF v hv hq'
    · rw [Set.mem_singleton_iff] at hv
      rcases List.mem_cons.mp hm with hq | hq
      · exact hhnez (by rw [← hq]; exact hv)
      · exact hzP (by rw [← hv]; exact hq)
  have hhC : VertexComplete G h (Y ∪ {z}) := by
    rintro w (hw | hw)
    · rw [hhje]; exact hVC jh (by omega) w hw
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hhz
  have hx1C : VertexComplete G (x (t - 1)) (Y ∪ {z}) := by
    rintro w (hw | hw)
    · exact hVC (t - 1) (by omega) w hw
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact (hws.adj (t - 1) (by omega)).symm
  rcases complete_edge_or_short_of_odd_path G hF5 (h :: P) h (x (t - 1))
      hHp hHodd (Y ∪ {z}) hXP hXanti hhC hx1C with ⟨u, hu, v, hv, huv, huc, hvc⟩ | hlen3
  · have hcompl : ∀ w ∈ (h :: P), VertexComplete G w (Y ∪ {z}) → w = h ∨ w = x (t - 1) := by
      intro w hw hwc
      have hwz : G.Adj w z := hwc z (Or.inr rfl)
      rcases List.mem_cons.mp hw with hq | hq
      · exact Or.inl hq
      · rcases hPmem w hq with hq' | hq' | hq'
        · exact absurd (fun y hy => hwc y (Or.inl hy)) (by rw [hq']; exact hnVC)
        · exact Or.inr hq'
        · exact absurd hwz (fun hcon => hzFnadj w hq' hcon.symm)
    rcases hcompl u hu huc with rfl | rfl <;> rcases hcompl v hv hvc with rfl | rfl <;>
      first | exact G.irrefl huv | exact hhx1 huv | exact hhx1 huv.symm
  · exact absurd hlen3.1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- Handles the hat outcome on `z :: P`, showing `z` is `Y`-complete and deriving a wheel. -/
private theorem step2_hat_case [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V}
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (P : List V) (hP : IsPathFrom G P (x t) (x (t - 1)))
    (hPint : ∀ v ∈ interior P, v ∈ F) (hPeven : Even (pathLength P))
    (hPlen : 4 ≤ pathLength P)
    (h : V) (hhX : h ∈ wheelSystemX x (t - 2))
    (hhat : IsHatForHole G (z :: P) z (x t) h)
    (hwheel : VertexComplete G z Y → ∃ C : List V, IsWheel G C Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  obtain ⟨hws, _, _, _, _, _, _, _, _⟩ := id hd
  have hinj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k := hws.inj
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hxjF : ∀ j ≤ t, x j ∉ F := fun j hj hm => x_notMem_wheelSystemA hws hj (hFsub hm)
  have hzF : z ∉ F := fun hm => z_notMem_wheelSystemA_of_le hws (by omega) (hFsub hm)
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h1, h2⟩)))
  have hzP : z ∉ P := fun hm => by
    rcases hPmem z hm with hq | hq | hq
    · exact (hws.notMem_and_ne t le_rfl).2 hq.symm
    · exact (hws.notMem_and_ne (t - 1) (by omega)).2 hq.symm
    · exact hzF hq
  obtain ⟨-, -, -, -, hhz, hhxt, hhother⟩ := hhat
  obtain ⟨jh, hjh, hhje⟩ := id hhX
  have hhnext : h ≠ x t := fun hq => G.irrefl (hq ▸ hhxt)
  have hhP : h ∉ P := fun hm => by
    rcases hPmem h hm with hq | hq | hq
    · exact hhnext hq
    · have := hinj jh (by omega) (t - 1) (by omega) (hhje.symm.trans hq); omega
    · exact hxjF jh (by omega) (by rw [← hhje]; exact hq)
  have hhother' : ∀ v ∈ P, v ≠ x t → ¬ G.Adj h v := fun v hv hvne =>
    hhother v (List.mem_cons_of_mem _ hv) (fun hq => hzP (by rw [← hq]; exact hv)) hvne
  have hHp : IsPathFrom G (h :: P) h (x (t - 1)) := isPathFrom_cons hP hhxt hhP hhother'
  have hHlen : (h :: P).length = P.length + 1 := List.length_cons
  have hHodd : Odd (pathLength (h :: P)) := by
    have h1 := pathLength.eq_1 (h :: P); obtain ⟨k, hk⟩ := hPeven; exact ⟨k, by omega⟩
  have hHlen5 : 5 ≤ pathLength (h :: P) := by have h1 := pathLength.eq_1 (h :: P); omega
  have hhx1 : ¬ G.Adj h (x (t - 1)) := hhother' (x (t - 1)) (isPathFrom_ends_mem hP).2
    (fun hq => by have := hinj t le_rfl (t - 1) (by omega) hq.symm; omega)
  have hzYC : VertexComplete G z Y :=
    vertexComplete_z_of_hat_odd_path hF5 hd ht hFsub hhX hhz hhx1 hzP hPmem hHp hHodd hHlen5
  exact ⟨hzYC, hwheel hzYC⟩

omit [DecidableEq V] [Fintype V] in
/-- Extracts an even path `P` of length at least four from `x t` to `x (t - 1)` through `F` such
that `z :: P` is a hole, when `x t` and `x (t - 1)` share no neighbour in `F`. -/
private theorem exists_even_hole_path_of_no_common_nbr [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFconn : ConnectedSet G F) (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (hxtF : ∃ f ∈ F, G.Adj (x t) f) (hx1F : ∃ f ∈ F, G.Adj (x (t - 1)) f)
    (hnocommon : ¬ ∃ f ∈ F, G.Adj (x t) f ∧ G.Adj (x (t - 1)) f) :
    ∃ P : List V, IsPathFrom G P (x t) (x (t - 1)) ∧ (∀ v ∈ interior P, v ∈ F) ∧
      IsHoleList G (z :: P) ∧ Even (pathLength P) ∧ 4 ≤ pathLength P := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.isWheelSystem
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  have hzF : z ∉ F := fun hmem => z_notMem_wheelSystemA_of_le hws (by omega) (hFsub hmem)
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hnetx1 : x t ≠ x (t - 1) := fun h => by
    have := hws.inj t le_rfl (t - 1) (by omega) h; omega
  obtain ⟨P, hP, hPint⟩ := exists_path_interior_in hFconn hxtF hx1F
  have hP3 : 3 ≤ P.length := three_le_length_of_not_adj hP hnetx1 hnonadj
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hPne2 : pathLength P ≠ 2 := by
    intro h2
    have h0 : P[0]'(by omega) = x t := getElem_zero_of_head? hP.2.1 (by omega)
    have hl2 : P[2]'(by omega) = x (t - 1) := by
      rw [getElem_of_index_eq P (by omega : (2 : ℕ) = P.length - 1) (by omega) (by omega)]
      exact getElem_last_of_getLast? hP.2.2 (by omega)
    refine hnocommon ⟨P[1]'(by omega), hPint _ (getElem_mem_interior hP.1 (by omega)
      (by omega) (by omega)), ?_, ?_⟩
    · have hadj : G.Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
        path_adj_succ hP.1 (i := 0) (by omega)
      rwa [h0] at hadj
    · have hadj : G.Adj (P[1]'(by omega)) (P[2]'(by omega)) :=
        path_adj_succ hP.1 (i := 1) (by omega)
      rw [hl2] at hadj; exact hadj.symm
  have hzP : z ∉ P := fun hmem =>
    hzF (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hmem,
      Ne.symm (hws.notMem_and_ne t le_rfl).2,
      Ne.symm (hws.notMem_and_ne (t - 1) (by omega)).2⟩))
  have hCh : IsHoleList G (z :: P) :=
    isHoleList_of_path_add_vertex hP (by omega) (hws.adj t le_rfl)
      (hws.adj (t - 1) (by omega)) hzP (fun v hv => hzFnadj v (hPint v hv))
  have hClen : holeLength (z :: P) = pathLength P + 2 := by
    simp only [holeLength, List.length_cons]; omega
  have hPeven : Even (pathLength P) := by
    have h := hBerge.even_of_isHoleList hCh; rw [hClen] at h
    obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩
  have hPlen : 4 ≤ pathLength P := by obtain ⟨k, hk⟩ := hPeven; omega
  exact ⟨P, hP, hPint, hCh, hPeven, hPlen⟩

omit [DecidableEq V] [Fintype V] in
/-- Builds a hole `z :: P` through `F` when `x t` and `x (t - 1)` share no neighbour in `F`, and
splits into the hat or leap outcome. -/
private theorem step2_no_common_nbr [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFconn : ConnectedSet G F)
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (hxtF : ∃ f ∈ F, G.Adj (x t) f) (hx1F : ∃ f ∈ F, G.Adj (x (t - 1)) f)
    (hnocommon : ¬ ∃ f ∈ F, G.Adj (x t) f ∧ G.Adj (x (t - 1)) f)
    (hleapcase : ∀ (P : List V), IsPathFrom G P (x t) (x (t - 1)) →
      (∀ v ∈ interior P, v ∈ F) → Even (pathLength P) → 4 ≤ pathLength P →
      IsHoleList G (z :: P) → ∀ a ∈ wheelSystemX x (t - 2), ∀ b ∈ wheelSystemX x (t - 2),
      (IsLeapForHole G (z :: P) z (x t) a b ∨ IsLeapForHole G (z :: P) (x t) z a b) →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y)
    (hhatcase : ∀ (P : List V), IsPathFrom G P (x t) (x (t - 1)) →
      (∀ v ∈ interior P, v ∈ F) → Even (pathLength P) → 4 ≤ pathLength P →
      IsHoleList G (z :: P) →
      (¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g) →
      ∀ h ∈ wheelSystemX x (t - 2), IsHatForHole G (z :: P) z (x t) h →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hws, _, _, _, _, _, _, hXc, _⟩ := hd
  have hinj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k := hws.inj
  have hzadj : ∀ j ≤ t, G.Adj z (x j) := hws.adj
  have hxF : ∀ j ≤ t, x j ∉ F := fun j hj hmem => x_notMem_wheelSystemA hws hj (hFsub hmem)
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hws.not_vertexComplete (t - 1) (by omega) (by omega)
    have he : t - 1 - 1 = t - 2 := by omega
    rwa [he] at h
  obtain ⟨P, hP, hPint, hCh, hPeven, hPlen⟩ :=
    exists_even_hole_path_of_no_common_nbr hBerge hd ht hFconn hFsub hxtF hx1F hnocommon
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hXanti : AnticonnectedSet G (wheelSystemX x (t - 2)) :=
    anticonnected_wheelSystemX hws (t - 2) (by omega)
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h1, h2⟩)))
  have hcX : ∀ w ∈ (z :: P), w ∉ wheelSystemX x (t - 2) := by
    intro w hw ⟨j, hj, hje⟩
    rcases List.mem_cons.mp hw with h | h
    · exact (hws.notMem_and_ne j (by omega)).2 (by rw [← hje, h])
    · rcases hPmem w h with h' | h' | h'
      · have := hinj t le_rfl j (by omega) (by rw [← h', hje]); omega
      · have := hinj (t - 1) (by omega) j (by omega) (by rw [← h', hje]); omega
      · exact hxF j (by omega) (by rw [← hje]; exact h')
  have honly : ∀ w ∈ (z :: P), VertexComplete G w (wheelSystemX x (t - 2)) →
      w = z ∨ w = x t := by
    intro w hw hwc
    rcases List.mem_cons.mp hw with h | h
    · exact Or.inl h
    · rcases hPmem w h with h' | h' | h'
      · exact Or.inr h'
      · exact absurd (by rw [← h']; exact hwc) hx1nc
      · exact absurd hwc (wheelSystemA_no_complete (hFsub h'))
  have hzc : VertexComplete G z (wheelSystemX x (t - 2)) := by
    rintro v ⟨j, hj, rfl⟩; exact hzadj j (by omega)
  have hClen4 : 4 < holeLength (z :: P) := by
    simp only [holeLength, List.length_cons]; omega
  rcases hat_or_leap_of_complete_edge G hBerge (wheelSystemX x (t - 2))
      hXanti (z :: P) hCh hcX hClen4 z (x t) (by simp)
      (by simp [(isPathFrom_ends_mem hP).1]) (hzadj t le_rfl)
      hzc hXc honly with ⟨h, hhX, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
  · exact hhatcase P hP hPint hPeven hPlen hCh hnocommon h hhX hhat
  · exact hleapcase P hP hPint hPeven hPlen hCh a haX b hbX hleap

omit [DecidableEq V] [Fintype V] in
/-- Finds a common neighbour of `x t` and `x (t - 1)` in `A_{t-2}` with a path to `A_{t-3}`,
assuming no wheel with hub `Y` exists. -/
private theorem step2 [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hstep1 : ¬ ((∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a) ∧
      (∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)))
    (hcontra : ¬ (VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y)) :
    ∃ (q : V) (R : List V) (rn : V), IsCommonNeighbourPath G z A₀ x t q R rn := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.isWheelSystem
  have hA2conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 2)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  have hxtA2 : ∃ f ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) f := hd.exists_adj
  have hx1A2 : ∃ f ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x (t - 1)) f :=
    exists_nbr_wheelSystemA hframe hws (i := t - 1) (k := t - 2)
      (by omega) (by omega) (by omega)
  have hex : ∃ n : ℕ, ∃ F : Set V,
      (ConnectedSet G F ∧ F ⊆ wheelSystemA G z A₀ x (t - 2) ∧
        wheelSystemA G z A₀ x (t - 3) ⊆ F ∧
        (∃ f ∈ F, G.Adj (x t) f) ∧ (∃ f ∈ F, G.Adj (x (t - 1)) f)) ∧ F.ncard = n :=
    ⟨_, wheelSystemA G z A₀ x (t - 2), ⟨hA2conn, subset_rfl, hA3A2, hxtA2, hx1A2⟩, rfl⟩
  obtain ⟨F, ⟨hFconn, hFsub, hA3F, hxtF, hx1F⟩, hFcard⟩ := Nat.find_spec hex
  have hFmin : ∀ F' : Set V, ConnectedSet G F' → F' ⊆ F →
      wheelSystemA G z A₀ x (t - 3) ⊆ F' →
      (∃ f ∈ F', G.Adj (x t) f) → (∃ f ∈ F', G.Adj (x (t - 1)) f) → F ⊆ F' := by
    intro F' hc hsub h3 h1 h2
    have hle : Nat.find hex ≤ F'.ncard :=
      Nat.find_min' hex ⟨F', ⟨hc, hsub.trans hFsub, h3, h1, h2⟩, rfl⟩
    rw [← hFcard] at hle
    have hEq : F' = F := Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    intro v hv
    rw [hEq]
    exact hv
  by_cases hcom : ∃ f ∈ F, G.Adj (x t) f ∧ G.Adj (x (t - 1)) f
  · obtain ⟨q, hqF, hqt, hqt1⟩ := hcom
    have hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2) := hFsub hqF
    by_cases hqA3 : q ∈ wheelSystemA G z A₀ x (t - 3)
    · -- `q` already lies in `A_{t−3}`: take `R = [q]`, so `A_{t−3} ∪ V(R \ q) = A_{t−3}`
      refine ⟨q, [q], q, hqA2, hqt.symm, hqt1.symm,
        ⟨isPathList_singleton G q, rfl, rfl⟩, ?_, hqA3, ?_⟩
      · intro v hv; rw [List.mem_singleton] at hv; rw [hv]; exact hqA2
      · have hsub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) [q] ⊆
            wheelSystemA G z A₀ x (t - 3) := by
          rintro v (hv | hv)
          · exact hv
          · simp only [List.tail_cons, Set.mem_ofPred_eq, List.not_mem_nil] at hv
        rintro ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
        exact hstep1 ⟨⟨s, hsub hs, hsa⟩, ⟨s', hsub hs', hs'a⟩⟩
    · -- otherwise take for `R` the initial segment of a path of `F` reaching `A_{t−3}`
      obtain ⟨a0, ha0⟩ := hframe.nonempty
      have ha0A3 : a0 ∈ wheelSystemA G z A₀ x (t - 3) :=
        subset_wheelSystemA_of_one_le hframe hws (by omega) ha0
      have ha0F : a0 ∈ F := hA3F ha0A3
      have hqnea0 : q ≠ a0 := fun h => hqA3 (by rw [h]; exact ha0A3)
      obtain ⟨P0, hP0, hP0mem⟩ :=
        exists_isPathFrom_of_connected hFconn hqF ha0F
      obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hP0 hqnea0
      have hvA : ∃ a ∈ F, G.Adj q a := ⟨s0, hP0mem s0 (List.mem_of_mem_tail hs0), hs0adj⟩
      obtain ⟨p, hpFA3, R, hR, hRpos, hRF, hRA3⟩ :=
        exists_path_to_first_target G F
          (wheelSystemA G z A₀ x (t - 3)) q hFconn hvA ⟨a0, ha0F, ha0A3⟩ hqA3
      have hqnep : q ≠ p := fun h => hqA3 (by rw [h]; exact hpFA3.2)
      have htailF : ∀ v ∈ R.tail, v ∈ F := by
        intro v hv
        refine hRF v (List.mem_of_mem_tail hv) ?_
        intro hvq
        exact head_notMem_tail hR (by rw [← hvq]; exact hv)
      refine ⟨q, R, p, hqA2, hqt.symm, hqt1.symm, hR, ?_, hpFA3.2, ?_⟩
      · intro v hv
        by_cases h : v = q
        · rw [h]; exact hqA2
        · exact hFsub (hRF v hv h)
      · rintro ⟨hxtn, hx1n⟩
        have hF'conn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) R) :=
          connectedSet_unionPathTail hA3conn hR hpFA3.2 hqnep
        have hF'sub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) R ⊆ F := by
          rintro v (hv | hv)
          · exact hA3F hv
          · exact htailF v hv
        rcases hFmin _ hF'conn hF'sub Set.subset_union_left hxtn hx1n hqF with hv | hv
        · exact hqA3 hv
        · exact head_notMem_tail hR hv
  · refine absurd (step2_no_common_nbr hG hd ht hFconn hFsub hxtF hx1F hcom
      (fun P hP hPint hPeven hPlen hCh a haX b hbX hleap =>
        exists_wheel_of_leap hG hd ht hFsub P hP hPint hPeven hPlen hCh a haX b hbX
          hleap)
      (fun P hP hPint hPeven hPlen hCh hnc h hhX hhat =>
        step2_hat_case hG hd ht hFsub P hP hPint hPeven hPlen h hhX
          hhat (fun hzYC => exists_wheel_of_hat hG hframe hd ht hFconn hFsub hA3F P hP hPint
            hPlen hCh h hhX hhat hnc hzYC))) hcontra

omit [DecidableEq V] [Fintype V] in
/-- Shows that `x (t - 1)` has no neighbour in `A_{t-3} ∪ {c2, ...}` using the odd antipath
`x t :: Q`. -/
private theorem not_adj_unionPathTail_of_even_antipath [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {c0 c1 c2 : V} {rest : List V} (hnd : (c0 :: c1 :: c2 :: rest).Nodup)
    (hqA2 : c0 ∈ wheelSystemA G z A₀ x (t - 2)) (hqA3 : c0 ∉ wheelSystemA G z A₀ x (t - 3))
    (hqt : G.Adj c0 (x t))
    (hS'conn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)))
    (hS'A2 : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2))
    (hxtS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj (x t) a)
    (hqS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), ¬ G.Adj c0 a)
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) c0)
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2)) (hQeven : Even (pathLength Q)) :
    ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj (x (t - 1)) a := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.isWheelSystem
  have hXc : VertexComplete G (x t) (wheelSystemX x (t - 2)) := hd.vertexComplete_last
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzS' : z ∉ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) :=
    fun h => z_notMem_wheelSystemA_of_le hws (by omega) (hS'A2 h)
  have hzS'nadj : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj z a := fun a ha => wheelSystemA_no_nbr (hS'A2 ha)
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = c0 ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = c0
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hy, h1, h2⟩)))
  have hxtQ : IsAntipathFrom G (x t :: Q) (x t) c0 := by
    refine isPathFrom_cons (G := Gᶜ) hQ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]
      refine ⟨fun h => ?_, hnonadj⟩
      have := hws.inj t le_rfl (t - 1) (by omega) h; omega
    · intro hmem
      rcases hQmem _ hmem with h | h | h
      · have := hws.inj t le_rfl (t - 1) (by omega) h; omega
      · exact hxA2 t le_rfl (by rw [h]; exact hqA2)
      · obtain ⟨j, hj, hje⟩ := h
        have := hws.inj t le_rfl j (by omega) hje; omega
    · intro y hy hy1
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hQmem y hy with h | h | h
      · exact hy1 h
      · exact hn (by rw [h]; exact hqt.symm)
      · exact hn (hXc y h)
  have hxtQodd : Odd (pathLength (x t :: Q)) := by
    have h1 : pathLength (x t :: Q) = Q.length := pathLength_cons _ _
    have h2 : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQ.1
    obtain ⟨k, hk⟩ := hQeven
    exact ⟨k, by omega⟩
  intro a ha hadj
  have hQTS' : ∀ w ∈ (x t :: Q),
      w ∉ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) := by
    intro w hw hwS'
    rcases List.mem_cons.mp hw with h | h
    · exact hxA2 t le_rfl (by rw [← h]; exact hS'A2 hwS')
    · rcases hQmem w h with h' | h' | h'
      · exact hxA2 (t - 1) (by omega) (by rw [← h']; exact hS'A2 hwS')
      · rcases hwS' with hv | hv
        · exact hqA3 (by rw [← h']; exact hv)
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp hnd).1 (by rw [← h']; exact List.mem_cons_of_mem _ hv)
      · obtain ⟨j, hj, hje⟩ := h'
        exact hxA2 j (by omega) (by rw [← hje]; exact hS'A2 hwS')
  have hintS' : ∀ w ∈ interior (x t :: Q),
      ∃ b ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), G.Adj w b := by
    intro w hw
    obtain ⟨hwmem, hwxt, hwq⟩ := (mem_interior_iff_of_pathFrom hxtQ).mp hw
    rcases List.mem_cons.mp hwmem with h | h
    · exact absurd h hwxt
    · rcases hQmem w h with h' | h' | h'
      · exact ⟨a, ha, by rw [h']; exact hadj⟩
      · exact absurd h' hwq
      · obtain ⟨j, hj, hje⟩ := h'
        obtain ⟨b, hb, hbadj⟩ := exists_nbr_wheelSystemA hframe hws
          (i := j) (k := t - 3) (by omega) (by omega) (by omega)
        exact ⟨b, Or.inl hb, by rw [hje]; exact hbadj⟩
  have hintz : ∀ w ∈ interior (x t :: Q), G.Adj z w := by
    intro w hw
    obtain ⟨hwmem, hwxt, hwq⟩ := (mem_interior_iff_of_pathFrom hxtQ).mp hw
    rcases List.mem_cons.mp hwmem with h | h
    · exact absurd h hwxt
    · rcases hQmem w h with h' | h' | h'
      · rw [h']; exact hws.adj (t - 1) (by omega)
      · exact absurd h' hwq
      · obtain ⟨j, hj, hje⟩ := h'
        rw [hje]; exact hws.adj j (by omega)
  rcases exists_adj_end_of_odd_antipath hBerge hS'conn hzS' hzS'nadj
      hxtQ hxtQodd hqt.symm hQTS' hintS' hintz with ⟨b, hb, hbadj⟩ | ⟨b, hb, hbadj⟩
  · exact hxtS' b hb hbadj
  · exact hqS' b hb hbadj

omit [DecidableEq V] [Fintype V] in
/-- Extracts a common nonneighbour `x jx` of `x (t - 1)` and `c1` in `X_{t-2}` by appending `z` to
an even antipath from `x (t - 1)` to `c1`. -/
private theorem exists_common_nonnbr_in_wheelSystemX [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {c0 c1 c2 : V} {rest : List V} (hnd : (c0 :: c1 :: c2 :: rest).Nodup)
    (hc1A2 : c1 ∈ wheelSystemA G z A₀ x (t - 2)) (hc1A3 : c1 ∉ wheelSystemA G z A₀ x (t - 3))
    (hr2r3 : G.Adj c1 c2)
    (hS'conn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)))
    (hS'A2 : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2))
    (hx1noS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj (x (t - 1)) a)
    {Q' : List V} (hQ' : IsAntipathFrom G Q' (x (t - 1)) c1)
    (hQ'int : ∀ y ∈ interior Q', y ∈ wheelSystemX x (t - 2)) (hQ'even : Even (pathLength Q')) :
    ∃ jx ≤ t - 2, ¬ G.Adj (x (t - 1)) (x jx) ∧ ¬ G.Adj (x jx) c1 := by
  have := Fintype.ofFinite V
  classical
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) := z_notMem_wheelSystemA_of_le hws (by omega)
  have hzS' : z ∉ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) :=
    fun h => hzA2 (hS'A2 h)
  have hzS'nadj : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj z a := fun a ha => wheelSystemA_no_nbr (hS'A2 ha)
  have hQ'mem : ∀ y ∈ Q', y = x (t - 1) ∨ y = c1 ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = c1
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQ'int y ((mem_interior_iff_of_pathFrom hQ').mpr ⟨hy, h1, h2⟩)))
  have hzc1 : ¬ G.Adj z c1 := wheelSystemA_no_nbr hc1A2
  have hznec1 : z ≠ c1 := fun h => hzA2 (h ▸ hc1A2)
  have hQ'z : IsAntipathFrom G (Q' ++ [z]) (x (t - 1)) z := by
    refine isPathFrom_concat (G := Gᶜ) hQ' ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hznec1, hzc1⟩
    · intro hmem
      rcases hQ'mem _ hmem with h | h | h
      · exact (hws.notMem_and_ne (t - 1) (by omega)).2 h.symm
      · exact hznec1 h
      · obtain ⟨j, hj, hje⟩ := h
        exact (hws.notMem_and_ne j (by omega)).2 hje.symm
    · intro y hy hyc1
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hQ'mem y hy with h | h | h
      · exact hn (by rw [h]; exact hws.adj (t - 1) (by omega))
      · exact absurd h hyc1
      · obtain ⟨j, hj, hje⟩ := h
        exact hn (by rw [hje]; exact hws.adj j (by omega))
  have hQ'pos : 0 < Q'.length := path_length_pos hQ'.1
  have hQ'zlen : (Q' ++ [z]).length = Q'.length + 1 := by simp
  have hQ'zodd : Odd (pathLength (Q' ++ [z])) := by
    have h1 := pathLength.eq_1 (Q' ++ [z])
    have h2 := pathLength.eq_1 Q'
    obtain ⟨k, hk⟩ := hQ'even
    exact ⟨k, by omega⟩
  have hQ'zS' : ∀ w ∈ (Q' ++ [z]),
      w ∉ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) := by
    intro w hw hwS'
    rcases List.mem_append.mp hw with h | h
    · rcases hQ'mem w h with h' | h' | h'
      · exact hxA2 (t - 1) (by omega) (by rw [← h']; exact hS'A2 hwS')
      · rcases hwS' with hv | hv
        · exact hc1A3 (by rw [← h']; exact hv)
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by rw [← h']; exact hv)
      · obtain ⟨j, hj, hje⟩ := h'
        exact hxA2 j (by omega) (by rw [← hje]; exact hS'A2 hwS')
    · rw [List.mem_singleton] at h
      exact hzS' (h ▸ hwS')
  have hQ'zint : ∀ w ∈ interior (Q' ++ [z]),
      ∃ b ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), G.Adj w b := by
    intro w hw
    obtain ⟨hwmem, hwx1, hwz⟩ := (mem_interior_iff_of_pathFrom hQ'z).mp hw
    rcases List.mem_append.mp hwmem with h | h
    · rcases hQ'mem w h with h' | h' | h'
      · exact absurd h' hwx1
      · exact ⟨c2, Or.inr (by simp), by rw [h']; exact hr2r3⟩
      · obtain ⟨j, hj, hje⟩ := h'
        obtain ⟨b, hb, hbadj⟩ := exists_nbr_wheelSystemA hframe hws
          (i := j) (k := t - 3) (by omega) (by omega) (by omega)
        exact ⟨b, Or.inl hb, by rw [hje]; exact hbadj⟩
    · rw [List.mem_singleton] at h
      exact absurd h hwz
  have hlen3 : pathLength (Q' ++ [z]) = 3 :=
    antipath_length_three_of_odd hF5 hS'conn hQ'z hQ'zodd
      (hws.adj (t - 1) (by omega)).symm hQ'zS' hx1noS' hzS'nadj hQ'zint
  have hQ'l3 : Q'.length = 3 := by
    have h1 := pathLength.eq_1 (Q' ++ [z])
    omega
  obtain ⟨xi, hxieq⟩ : ∃ v : V, Q'[1]'(by omega) = v := ⟨_, rfl⟩
  have hxiint : xi ∈ interior Q' := by
    rw [← hxieq]
    exact getElem_mem_interior hQ'.1 (by omega) (by omega) (by omega)
  obtain ⟨jx, hjx, hxije⟩ := hQ'int xi hxiint
  have hQ'0 : Q'[0]'(by omega) = x (t - 1) := getElem_zero_of_head? hQ'.2.1 (by omega)
  have hQ'2 : Q'[2]'(by omega) = c1 := by
    have hl := getElem_last_of_getLast? hQ'.2.2 (by omega)
    simp only [hQ'l3] at hl
    exact hl
  have hx1xi : ¬ G.Adj (x (t - 1)) xi := by
    have hadj01 : Gᶜ.Adj (Q'[0]'(by omega)) (Q'[1]'(by omega)) := path_adj_succ hQ'.1 (by omega)
    rw [hQ'0, hxieq, SimpleGraph.compl_adj] at hadj01
    exact hadj01.2
  have hxic1 : ¬ G.Adj xi c1 := by
    have hadj12 : Gᶜ.Adj (Q'[1]'(by omega)) (Q'[2]'(by omega)) := path_adj_succ hQ'.1 (by omega)
    rw [hxieq, hQ'2, SimpleGraph.compl_adj] at hadj12
    exact hadj12.2
  exact ⟨jx, hjx, hxije ▸ hx1xi, hxije ▸ hxic1⟩

omit [DecidableEq V] [Fintype V] in
/-- The connected set `((S' ∪ {x jx}) ∪ {z}) ∪ {x t}` catches the triangle `{c0, c1, x (t - 1)}`. -/
private theorem catches_triangle_c0_c1 [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {c0 c1 c2 : V} {rest : List V} (hnd : (c0 :: c1 :: c2 :: rest).Nodup)
    (hqA2 : c0 ∈ wheelSystemA G z A₀ x (t - 2)) (hqA3 : c0 ∉ wheelSystemA G z A₀ x (t - 3))
    (hc1A2 : c1 ∈ wheelSystemA G z A₀ x (t - 2)) (hc1A3 : c1 ∉ wheelSystemA G z A₀ x (t - 3))
    (hqt : G.Adj c0 (x t)) (hqt1 : G.Adj c0 (x (t - 1))) (hqr2 : G.Adj c0 c1)
    (hr2r3 : G.Adj c1 c2) (hx1r2 : G.Adj (x (t - 1)) c1)
    (hS'conn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)))
    (hS'A2 : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2))
    {jx : ℕ} (hjx : jx ≤ t - 2) :
    let S' : Set V := unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)
    IsTriangle G ({c0, c1, x (t - 1)} : Set V) ∧
      Catches G (((S' ∪ {x jx}) ∪ {z}) ∪ {x t}) ({c0, c1, x (t - 1)} : Set V) := by
  have := Fintype.ofFinite V
  classical
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) := z_notMem_wheelSystemA_of_le hws (by omega)
  let S' : Set V := unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)
  let F : Set V := ((S' ∪ {x jx}) ∪ {z}) ∪ {x t}
  have hne01 : c0 ≠ c1 := fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; simp)
  have hne0x : c0 ≠ x (t - 1) := fun h => hxA2 (t - 1) (by omega) (h ▸ hqA2)
  have hne1x : c1 ≠ x (t - 1) := fun h => hxA2 (t - 1) (by omega) (h ▸ hc1A2)
  have htri : IsTriangle G ({c0, c1, x (t - 1)} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨c0, c1, x (t - 1), hne01, hne0x, hne1x, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hqr2 | exact hqt1 | exact hqr2.symm |
        exact hqt1.symm | exact hx1r2.symm | exact hx1r2
  have hxinbrS' : ∃ p ∈ S', G.Adj (x jx) p := by
    obtain ⟨b, hb, hbadj⟩ := exists_nbr_wheelSystemA hframe hws
      (i := jx) (k := t - 3) (by omega) (by omega) (by omega)
    exact ⟨b, Or.inl hb, hbadj⟩
  have hFconn : ConnectedSet G F :=
    connectedSet_union_singleton
      (connectedSet_union_singleton
        (connectedSet_union_singleton hS'conn hxinbrS')
        ⟨x jx, Or.inr rfl, hws.adj jx (by omega)⟩)
      ⟨z, Or.inr rfl, (hws.adj t le_rfl).symm⟩
  have hFnotA : ∀ f ∈ F, f ≠ c0 ∧ f ≠ c1 ∧ f ≠ x (t - 1) := by
    rintro f (((hf | hf) | hf) | hf)
    · refine ⟨fun h => ?_, fun h => ?_, fun h => hxA2 (t - 1) (by omega) (hS'A2 (h ▸ hf))⟩
      · rcases h ▸ hf with hv | hv
        · exact hqA3 hv
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hv)
      · rcases h ▸ hf with hv | hv
        · exact hc1A3 hv
        · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hv
    · rw [Set.mem_singleton_iff] at hf; subst hf
      exact ⟨fun h => hxA2 jx (by omega) (h ▸ hqA2), fun h => hxA2 jx (by omega) (h ▸ hc1A2),
        fun h => by have := hws.inj jx (by omega) (t - 1) (by omega) h; omega⟩
    · rw [Set.mem_singleton_iff] at hf; subst hf
      exact ⟨fun h => hzA2 (h ▸ hqA2), fun h => hzA2 (h ▸ hc1A2),
        fun h => (hws.notMem_and_ne (t - 1) (by omega)).2 h.symm⟩
    · rw [Set.mem_singleton_iff] at hf; subst hf
      exact ⟨fun h => hxA2 t le_rfl (h ▸ hqA2), fun h => hxA2 t le_rfl (h ▸ hc1A2),
        fun h => by have := hws.inj t le_rfl (t - 1) (by omega) h; omega⟩
  refine ⟨htri, htri, hFconn, Set.disjoint_left.mpr fun f hf hfA => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hFnotA f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfA
    rcases hfA with h | h | h; exacts [h1 h, h2 h, h3 h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨x t, Or.inr rfl, hqt⟩
    · exact ⟨c2, Or.inl (Or.inl (Or.inl (Or.inr (by simp)))), hr2r3⟩
    · exact ⟨z, Or.inl (Or.inr rfl), (hws.adj (t - 1) (by omega)).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction from a connected catching set built over `{c0, c1, x (t - 1)}` using
a common nonneighbour `x jx` of `x (t - 1)` and `c1` in `X_{t-2}`. -/
private theorem false_of_catches_triangle_c0_c1 [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {c0 c1 c2 : V} {rest : List V} (hnd : (c0 :: c1 :: c2 :: rest).Nodup)
    (hqA2 : c0 ∈ wheelSystemA G z A₀ x (t - 2)) (hqA3 : c0 ∉ wheelSystemA G z A₀ x (t - 3))
    (hc1A2 : c1 ∈ wheelSystemA G z A₀ x (t - 2)) (hc1A3 : c1 ∉ wheelSystemA G z A₀ x (t - 3))
    (hqt : G.Adj c0 (x t)) (hqt1 : G.Adj c0 (x (t - 1))) (hqr2 : G.Adj c0 c1)
    (hr2r3 : G.Adj c1 c2) (hx1r2 : G.Adj (x (t - 1)) c1) (hxtc1 : ¬ G.Adj (x t) c1)
    (hS'conn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)))
    (hS'A2 : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2))
    (hqS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest), ¬ G.Adj c0 a)
    (hx1noS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj (x (t - 1)) a)
    {jx : ℕ} (hjx : jx ≤ t - 2) (hx1xi : ¬ G.Adj (x (t - 1)) (x jx))
    (hxic1 : ¬ G.Adj (x jx) c1) : False := by
  have := Fintype.ofFinite V
  classical
  have hws : IsWheelSystem G z A₀ x t := hd.isWheelSystem
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  have hzc1 : ¬ G.Adj z c1 := wheelSystemA_no_nbr hc1A2
  let S' : Set V := unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)
  let F : Set V := ((S' ∪ {x jx}) ∪ {z}) ∪ {x t}
  have hzS'nadj : ∀ a ∈ S', ¬ G.Adj z a := fun a ha => wheelSystemA_no_nbr (hS'A2 ha)
  have hne1x : c1 ≠ x (t - 1) := fun h => x_notMem_wheelSystemA hws (by omega) (h ▸ hc1A2)
  obtain ⟨htri, hcatch⟩ := catches_triangle_c0_c1 hframe hws ht hnd hqA2 hqA3 hc1A2 hc1A3
    hqt hqt1 hqr2 hr2r3 hx1r2 hS'conn hS'A2 hjx
  rcases reflection_or_two_neighbours_of_catches G hG
      ({c0, c1, x (t - 1)} : Set V) htri F hcatch with hrefl | ⟨f, hfF, hfcard⟩
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hAeq, hBF, hRfl⟩ := hrefl
    obtain ⟨bu, hbu, bv, hbv, hadju, hadjv, hadjuv⟩ :=
      reflection_pair hRfl (by rw [← hAeq]; simp) (by rw [← hAeq]; simp) (Ne.symm hne1x)
    have hbuz : bu = z := by
      rcases hBF hbu with ((hf | hf) | hf) | hf
      · exact absurd hadju (hx1noS' bu hf)
      · rw [Set.mem_singleton_iff] at hf; exact absurd (hf ▸ hadju) hx1xi
      · exact Set.mem_singleton_iff.mp hf
      · rw [Set.mem_singleton_iff] at hf; exact absurd (hf ▸ hadju).symm hnonadj
    have hbvS' : bv ∈ S' := by
      rcases hBF hbv with ((hf | hf) | hf) | hf
      · exact hf
      · rw [Set.mem_singleton_iff] at hf; exact absurd (hf ▸ hadjv).symm hxic1
      · rw [Set.mem_singleton_iff] at hf; exact absurd (hf ▸ hadjv).symm hzc1
      · rw [Set.mem_singleton_iff] at hf; exact absurd (hf ▸ hadjv).symm hxtc1
    exact hzS'nadj bv hbvS' (hbuz ▸ hadjuv)
  · have hsub : ∃ v0 : V, (G.neighborSet f ∩ ({c0, c1, x (t - 1)} : Set V)) ⊆ {v0} := by
      rcases hfF with ((hf | hf) | hf) | hf
      · refine ⟨c1, fun u ⟨hu1, hu2⟩ => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with rfl | rfl | rfl
        · exact absurd hu1.symm (hqS' f hf)
        · rfl
        · exact absurd hu1.symm (hx1noS' f hf)
      · rw [Set.mem_singleton_iff] at hf; subst hf
        refine ⟨c0, fun u ⟨hu1, hu2⟩ => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with rfl | rfl | rfl
        · rfl
        · exact absurd hu1 hxic1
        · exact absurd hu1.symm hx1xi
      · rw [Set.mem_singleton_iff] at hf; subst hf
        refine ⟨x (t - 1), fun u ⟨hu1, hu2⟩ => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with rfl | rfl | rfl
        · exact absurd hu1 (wheelSystemA_no_nbr hqA2)
        · exact absurd hu1 hzc1
        · rfl
      · rw [Set.mem_singleton_iff] at hf; subst hf
        refine ⟨c0, fun u ⟨hu1, hu2⟩ => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with rfl | rfl | rfl
        · rfl
        · exact absurd hu1 hxtc1
        · exact absurd hu1 hnonadj
    obtain ⟨v0, hsub⟩ := hsub
    have hle := ncard_le_one_of_subset_singleton hsub
    omega

omit [DecidableEq V] [Fintype V] in
/-- Derives a contradiction when `x (t - 1)` has no neighbour in `A_{t-3}` but has a neighbour in
`A_{t-3} ∪ R.tail`, where `R` is minimal so any neighbour of `q` in `A_{t-3}` forces `R.length ≤ 2`.
-/
private theorem caseA [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1)))
    {R : List V} {rn : V} (hR : IsPathFrom G R q rn)
    (hRsub : ∀ v ∈ R, v ∈ wheelSystemA G z A₀ x (t - 2))
    (hrnA3 : rn ∈ wheelSystemA G z A₀ x (t - 3))
    (hqmin : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a → R.length ≤ 2)
    (hno1 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    (hx1SR : ∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x (t - 1)) s)
    (hxtSR : ∀ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, ¬ G.Adj (x t) s)
    (hnone_sq : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y')
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) q)
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2))
    (hQeven : Even (pathLength Q)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hws : IsWheelSystem G z A₀ x t := hd.isWheelSystem
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hno1 q h hqt1.symm
  rcases R with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · exact absurd rfl hR.1.1
  · obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact hno1 s hs hsadj
    · simp only [List.tail_cons, Set.mem_ofPred_eq, List.not_mem_nil] at hs
  · have hc1 : c1 = rn := by simpa using hR.2.2
    obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact hno1 s hs hsadj
    · simp only [List.tail_cons, Set.mem_ofPred_eq, List.mem_singleton] at hs
      exact hno1 s (by rw [hs, hc1]; exact hrnA3) hsadj
  -- The main case: `R = c0 :: c1 :: c2 :: rest` has at least three vertices.
  have hc0 : c0 = q := by simpa using hR.2.1
  subst hc0
  have hnd : (c0 :: c1 :: c2 :: rest).Nodup := path_nodup hR.1
  have hR1 : IsPathFrom G (c1 :: c2 :: rest) c1 rn := by
    refine ⟨?_, rfl, by simpa using hR.2.2⟩
    have := isPathList_drop hR.1 (k := 1) (by simp)
    simpa using this
  have hrnmem : rn ∈ c2 :: rest := mem_of_getLast?_eq_some (by simpa using hR.2.2)
  have hc1nern : c1 ≠ rn := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ hrnmem)
  have hS'conn : ConnectedSet G
      (unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest)) :=
    connectedSet_unionPathTail hA3conn hR1 hrnA3 hc1nern
  have hS'sub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c0 :: c1 :: c2 :: rest) := by
    rintro v (hv | hv)
    · exact Or.inl hv
    · refine Or.inr ?_
      simp only [List.tail_cons, Set.mem_ofPred_eq] at hv ⊢
      exact List.mem_cons_of_mem _ hv
  have hS'A2 : unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest) ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro v (hv | hv)
    · exact hA3A2 hv
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at hv
      exact hRsub v (by simp [hv])
  have hqnadj : ∀ v ∈ c2 :: rest, ¬ G.Adj c0 v := by
    intro v hv hadj
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
    have hi' : i + 2 < (c0 :: c1 :: c2 :: rest).length := by
      simp only [List.length_cons] at hi ⊢; omega
    have hv' : (c0 :: c1 :: c2 :: rest)[i + 2] = v := by simpa using hiv
    exact path_not_adj_of_gap hR.1 (i := 0) (j := i + 2) (by simp) hi'
      (by omega) (by omega) (by rw [hv']; exact hadj)
  have hqr2 : G.Adj c0 c1 := by simpa using path_adj_succ hR.1 (i := 0) (by simp)
  have hr2r3 : G.Adj c1 c2 := by
    have := path_adj_succ hR.1 (i := 1) (by simp)
    simpa using this
  have hqnoA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj c0 a := by
    intro a ha hadj
    have := hqmin a ha hadj
    simp only [List.length_cons] at this
    omega
  have hc1A3 : c1 ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hqnoA3 c1 h hqr2
  have hqS' : ∀ a ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) (c1 :: c2 :: rest),
      ¬ G.Adj c0 a := by
    rintro a (ha | ha)
    · exact hqnoA3 a ha
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at ha
      exact hqnadj a ha
  have hx1noS' := not_adj_unionPathTail_of_even_antipath hBerge hframe hd ht hnd hqA2 hqA3 hqt
    hS'conn hS'A2 (fun a ha => hxtSR a (hS'sub ha)) hqS' hQ hQint hQeven
  have hx1r2 : G.Adj (x (t - 1)) c1 := by
    obtain ⟨s, hs, hsadj⟩ := hx1SR
    rcases hs with hs | hs
    · exact absurd hsadj (hno1 s hs)
    · simp only [List.tail_cons, Set.mem_ofPred_eq] at hs
      rcases List.mem_cons.mp hs with h | h
      · rw [← h]; exact hsadj
      · exact absurd hsadj (hx1noS' s (Or.inr h))
  have hc1A2 : c1 ∈ wheelSystemA G z A₀ x (t - 2) := hRsub c1 (by simp)
  obtain ⟨Q', hQ', hQ'int, hQ'even⟩ :=
    exists_even_antipath_to_wheelSystemA hG hframe hd ht hno1 hc1A2 hx1r2 hnone_sq
  obtain ⟨jx, hjx, hx1xi, hxic1⟩ := exists_common_nonnbr_in_wheelSystemX hF5 hframe hws ht hnd
    hc1A2 hc1A3 hr2r3 hS'conn hS'A2 hx1noS' hQ' hQ'int hQ'even
  exact false_of_catches_triangle_c0_c1 hG hframe hd ht hnd hqA2 hqA3 hc1A2 hc1A3
    hqt hqt1 hqr2 hr2r3 hx1r2 (hxtSR c1 (Or.inr (by simp))) hS'conn hS'A2 hqS' hx1noS'
    hjx hx1xi hxic1

omit [DecidableEq V] [Fintype V] in
/-- Forces `x (t - 1)` to have a neighbour in `A_{t-3}` for a minimal common-neighbour path `R`,
assuming no wheel with hub `Y` and no smaller `Y'`-square exist. -/
private theorem exists_adj_prev_A3_of_minimal [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} {R : List V} {rn : V} (hc : IsCommonNeighbourPath G z A₀ x t q R rn)
    (hqmin : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a → R.length ≤ 2)
    (hnone_sq : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y')
    (hcontra : ¬ (VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y)) :
    ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := by
  have := Fintype.ofFinite V
  classical
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  obtain ⟨hqA2, hqt, hqt1, hR, hRsub, hrnA3, hnotboth⟩ := hc
  have hSRsub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) R ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro v (hv | hv); exacts [hA3A2 hv, hRsub v (List.mem_of_mem_tail hv)]
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a := hcon
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hcon' q h hqt1.symm
  have hqrn : q ≠ rn := fun h => hqA3 (h ▸ hrnA3)
  have hSRconn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) R) :=
    connectedSet_unionPathTail hA3conn hR hrnA3 hqrn
  obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hR hqrn
  have hqSR : ∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj q s :=
    ⟨s0, Or.inr hs0, hs0adj⟩
  obtain ⟨Q, hQ, hQint, hQeven⟩ :=
    exists_even_antipath_to_wheelSystemA hG hframe hd ht hcon' hqA2 hqt1.symm hnone_sq
  by_cases hx1 : ∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x (t - 1)) s
  · exact caseA hG hframe hd ht hqA2 hqt hqt1 hR hRsub hrnA3 hqmin hcon' hx1
      (fun s hs hadj => hnotboth ⟨⟨s, hs, hadj⟩, hx1⟩) hnone_sq hQ hQint hQeven
  · push Not at hx1
    exact hcontra (exists_wheel_of_no_adj_set hG hframe hd ht hqA2 hqt hqt1
      hSRconn hSRsub Set.subset_union_left hqSR hx1 hQ hQint hQeven)

omit [DecidableEq V] [Fintype V] in
/-- Combines the common-neighbour path selection with the case split on whether `x (t - 1)` sees
`A_{t-3}` to obtain a wheel with hub `Y`. -/
private theorem assembly [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hnone : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y'))) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3A2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  have hnone_sq : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y' := by
    rintro ⟨Y', h1, h2, h3⟩; exact hnone ⟨Y', h1, h2, Or.inr (Or.inl h3)⟩
  have step1 : ¬ ((∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a) ∧
      (∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨Y', hY'a, hY'sub, x', hx'⟩ := exists_yDiamond_of_both_adj hframe hd ht h1 h2
    exact hnone ⟨Y', hY'a, hY'sub, Or.inl ⟨x', hx'⟩⟩
  by_contra hcontra
  have hex : ∃ n : ℕ, ∃ (q : V) (R : List V) (rn : V),
      IsCommonNeighbourPath G z A₀ x t q R rn ∧ R.length = n := by
    obtain ⟨q, R, rn, hc⟩ := step2 hG hframe hd ht step1 hcontra
    exact ⟨R.length, q, R, rn, hc, rfl⟩
  obtain ⟨q, R, rn, hc, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (q' : V) (R' : List V) (rn' : V),
      IsCommonNeighbourPath G z A₀ x t q' R' rn' → R.length ≤ R'.length := by
    intro q' R' rn' h'; rw [hlen]; exact Nat.find_min' hex ⟨q', R', rn', h', rfl⟩
  obtain ⟨hqA2, hqt, hqt1, hR, hRsub, hrnA3, hnotboth⟩ := id hc
  have hSRsub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) R ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro v (hv | hv); exacts [hA3A2 hv, hRsub v (List.mem_of_mem_tail hv)]
  have hqmin : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a → R.length ≤ 2 := by
    intro a ha hadj
    have hc2 : IsCommonNeighbourPath G z A₀ x t q [q, a] a := by
      refine ⟨hqA2, hqt, hqt1, ⟨isPathList_pair hadj, rfl, by simp⟩, ?_, ha, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · exact h ▸ hqA2
        · rw [List.mem_singleton] at h; exact h ▸ hA3A2 ha
      · have hsub : unionPathTail (wheelSystemA G z A₀ x (t - 3)) [q, a] ⊆
            wheelSystemA G z A₀ x (t - 3) := by
          rintro v (hv | hv)
          · exact hv
          · simp only [List.tail_cons, Set.mem_ofPred_eq, List.mem_singleton] at hv
            exact hv ▸ ha
        rintro ⟨⟨s, hs, hsa⟩, ⟨s', hs', hs'a⟩⟩
        exact step1 ⟨⟨s, hsub hs, hsa⟩, ⟨s', hsub hs', hs'a⟩⟩
    simpa using hmin q [q, a] a hc2
  obtain ⟨a1, ha1A3, ha1adj⟩ :=
    exists_adj_prev_A3_of_minimal hG hframe hd ht hc hqmin hnone_sq hcontra
  have hnbr1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := ⟨a1, ha1A3, ha1adj⟩
  have hxtSR : ∀ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, ¬ G.Adj (x t) s :=
    fun s hs hadj => hnotboth ⟨⟨s, hs, hadj⟩, ⟨a1, Or.inl ha1A3, ha1adj⟩⟩
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hxtSR q (Or.inl h) hqt.symm
  have hqrn : q ≠ rn := fun h => hqA3 (h ▸ hrnA3)
  have hSRconn : ConnectedSet G (unionPathTail (wheelSystemA G z A₀ x (t - 3)) R) :=
    connectedSet_unionPathTail hA3conn hR hrnA3 hqrn
  obtain ⟨s0, hs0, hs0adj⟩ := exists_adj_tail hR hqrn
  have hqSR : ∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj q s :=
    ⟨s0, Or.inr hs0, hs0adj⟩
  have hqnbr : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b :=
    exists_adj_mem_wheelSystemA_of_common_neighbour hG hframe hd ht hqA2 hqt hqt1
      hSRconn hSRsub Set.subset_union_left hqSR hxtSR hnbr1
  obtain ⟨Y', hY'a, hY'sub, hdisj⟩ :=
    exists_yDiamond_or_polished hd ht (fun a ha => hxtSR a (Or.inl ha)) hnbr1
      ⟨q, hqA2, hqt, hqt1, hqnbr⟩
  rcases hdisj with h | h
  · exact hnone ⟨Y', hY'a, hY'sub, Or.inl h⟩
  · exact hnone ⟨Y', hY'a, hY'sub, Or.inr (Or.inr h)⟩

end PaperLib.PerfectGraph

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, let `Y` be a nonempty anticonnected set avoiding
`A₀ ∪ {z}`, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`. Suppose no anticonnected `Y' ⊇ Y`
has a `Y'`-diamond or `Y'`-square of height `t − 1` or a polished `Y'`-diamond of height `t`. Then
`z` is `Y`-complete and there is a wheel with hub `Y`. This is statement 20.3 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_yDiamond_of_no_smaller [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V)
    (x : ℕ → V) (t : ℕ) (hdiam : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hnone : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y'))) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  exact assembly hG hframe hdiam ht hnone

end PaperLib.PerfectGraph
