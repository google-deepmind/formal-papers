/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbourTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The hub sees the attaching path

Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. This file shows that every member of `Y` has a neighbour in `A_{t−1} ∪
{x_{t+1}, p₁, …, p_m}`. Then it extends the attaching path until every term has a neighbour on it,
and chooses the indices `i` and `s`.

## Main definitions

* `HasWheelPath`: the input of the result on paths with complete ends

## Main results

* `hubHasNeighbours_of_isAttachingPath`: the hub sees the path
* `exists_isExtendedPath`: the extended path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- For a hat `x_{j0} ∈ X_t` adjacent to `y`, the set `F ∪ {x (t + 1)}` catches the triangle
`{x j0, y, z}`. -/
private theorem catches_triangle_of_hat_on_hub_hole [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {y f : V} (hy : y ∈ Y) (hyf : G.Adj y f) {F : Set V} (hFcon : ConnectedSet G F)
    (hFAt : F ⊆ wheelSystemA G z A₀ x t) (hA1F : wheelSystemA G z A₀ x (t - 1) ⊆ F)
    (hyF : y ∉ F) (hfF : f ∈ F) (hxt1nbr : ∃ w ∈ F, G.Adj (x (t + 1)) w)
    {j0 : ℕ} (hj0 : j0 ≤ t) (hxj0y : G.Adj (x j0) y) :
    Catches G (F ∪ {x (t + 1)}) ({x j0, y, z} : Set V) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, _, _, _⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hzy : G.Adj z y := hhub.vertexComplete_center y hy
  have hzxt1 : G.Adj z (x (t + 1)) := hws.adj (t + 1) le_rfl
  have hxj0z : G.Adj z (x j0) := hws.adj j0 (by omega)
  have hTtri : IsTriangle G ({x j0, y, z} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨x j0, y, z, hxj0y.ne, hxj0z.ne', hzy.ne', rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hxj0y
    · exact hxj0z.symm
    · exact hxj0y.symm
    · exact (huv rfl).elim
    · exact hzy.symm
    · exact hxj0z
    · exact hzy
    · exact (huv rfl).elim
  have hFxT : ∀ v ∈ (F ∪ {x (t + 1)}), v ∉ ({x j0, y, z} : Set V) := by
    rintro v (hv | hv) hvT <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
    · rcases hvT with rfl | rfl | rfl
      · exact x_notMem_wheelSystemA hws (i := t) (by omega) (hFAt hv)
      · exact hyF hv
      · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hFAt hv)
    · rw [Set.mem_singleton_iff] at hv; subst hv
      rcases hvT with he | he | he
      · have := hws.inj j0 (by omega) (t + 1) le_rfl he.symm; omega
      · exact hub_last_notMem hhub (he ▸ hy)
      · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he
  refine ⟨hTtri, connectedSet_union_singleton hFcon hxt1nbr, Set.disjoint_left.mpr hFxT, ?_⟩
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · obtain ⟨c, hc, hxc⟩ := exists_nbr_wheelSystemA hframe hws
      (i := j0) (k := t - 1) (by omega) (by omega) (by omega)
    exact ⟨c, Or.inl (hA1F hc), hxc⟩
  · exact ⟨f, Or.inl hfF, hyf⟩
  · exact ⟨x (t + 1), Or.inr rfl, hzxt1⟩

omit [DecidableEq V] [Fintype V] in
/-- A hat `x_{j0} ∈ X_t` on the hole `z :: R` gives a connected set `F ∪ {x_{t+1}}` catching the
triangle `{x_{j0}, y, z}` with `x_{t+1}` as unique neighbour of `z`, a contradiction. -/
private theorem false_of_hat_on_hub_hole [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {y f : V} (hy : y ∈ Y) (hynadjx : ¬ G.Adj y (x (t + 1))) (hyf : G.Adj y f)
    {F : Set V} (hFcon : ConnectedSet G F) (hFAt : F ⊆ wheelSystemA G z A₀ x t)
    (hA1F : wheelSystemA G z A₀ x (t - 1) ⊆ F)
    (hyF : y ∉ F) (hfF : f ∈ F) (hFuniq : ∀ w ∈ F, G.Adj y w → w = f)
    (hxt1nbr : ∃ w ∈ F, G.Adj (x (t + 1)) w)
    {R : List V} (hR : IsPathFrom G R y (x (t + 1)))
    (hRint : ∀ w ∈ interior R, w ∈ F) (hR5 : 5 ≤ R.length) (hzR : z ∉ R)
    {j0 : ℕ} (hj0 : j0 ≤ t) (hhat : IsHatForHole G (z :: R) z y (x j0)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, _, _, _, hhub, _, _, _⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨_, _, _, _, _, hxj0y, hnoC⟩ := hhat
  have hRnd : R.Nodup := path_nodup hR.1
  have h1lt : 1 < R.length := by omega
  have hR0 : R[0]'(by omega) = y := getElem_zero_of_head? hR.2.1 (by omega)
  have hRlast : R[R.length - 1]'(by omega) = x (t + 1) :=
    getElem_last_of_getLast? hR.2.2 (by omega)
  have hyR1 : G.Adj y (R[1]'h1lt) := by
    have hh := path_adj_succ hR.1 (i := 0) (by omega); simpa only [hR0] using hh
  have hR1F : (R[1]'h1lt) ∈ F := hRint _ <| (mem_interior_iff_of_pathFrom hR).mpr
    ⟨List.getElem_mem h1lt,
      by rw [← hR0]; exact fun he => by have := hRnd.getElem_inj_iff.mp he; omega,
      by rw [← hRlast]; exact fun he => by have := hRnd.getElem_inj_iff.mp he; omega⟩
  have hR1x : ¬ G.Adj (x (t + 1)) (R[1]'h1lt) := fun hadj =>
    path_not_adj_of_gap hR.1 (i := 1) (j := R.length - 1) h1lt (by omega) (by omega) (by omega)
      (by rw [hRlast]; exact hadj.symm)
  have hR1mem : (R[1]'h1lt) ∈ (z :: R) := List.mem_cons_of_mem _ (List.getElem_mem h1lt)
  have hR1nez : (R[1]'h1lt) ≠ z := fun he => hzR (he ▸ List.getElem_mem h1lt)
  have hR1ney : (R[1]'h1lt) ≠ y := by
    rw [← hR0]; exact fun he => by have := hRnd.getElem_inj_iff.mp he; omega
  have hxt1mem : x (t + 1) ∈ (z :: R) :=
    List.mem_cons_of_mem _ (mem_of_getLast?_eq_some hR.2.2)
  have hxt1nez : x (t + 1) ≠ z := (hws.notMem_and_ne (t + 1) le_rfl).2
  have hxt1ney : x (t + 1) ≠ y := fun he => hub_last_notMem hhub (he ▸ hy)
  have hcatch := catches_triangle_of_hat_on_hub_hole h hy hyf hFcon hFAt hA1F hyF hfF hxt1nbr
    hj0 hxj0y
  refine false_of_catches_unique_neighbour hG hcatch
    (u := z) (v := y) (z := x (t + 1))
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
    (by simp only [Set.mem_insert_iff, true_or, or_true])
    (hhub.vertexComplete_center y hy).ne ?_ ?_ ?_
  · rintro w (hw | hw) hadj
    · exact absurd hadj (wheelSystemA_no_nbr (hFAt hw))
    · exact Set.mem_singleton_iff.mp hw
  · rintro w (hw | hw) hadj hyw
    · have he2 : w = R[1]'h1lt := by rw [hFuniq w hw hyw, hFuniq _ hR1F hyR1]
      exact hR1x (he2 ▸ hadj)
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact G.irrefl hadj
  · intro w hw
    refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
    rintro u ⟨hwu, huT⟩ v ⟨hwv, hvT⟩
    simp only [SimpleGraph.mem_neighborSet] at hwu hwv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
    rcases hw with hw | hw
    · have hnz : ¬ G.Adj w z := fun hc => wheelSystemA_no_nbr (hFAt hw) hc.symm
      have hkey : ¬ (G.Adj w y ∧ G.Adj w (x j0)) := by
        rintro ⟨h1, h2⟩
        have he : w = R[1]'h1lt := by rw [hFuniq w hw h1.symm, hFuniq _ hR1F hyR1]
        exact hnoC _ hR1mem hR1nez hR1ney (he ▸ h2).symm
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact absurd ⟨hwv, hwu⟩ hkey
      · exact (hnz hwv).elim
      · exact absurd ⟨hwu, hwv⟩ hkey
      · rfl
      · exact (hnz hwv).elim
      · exact (hnz hwu).elim
      · exact (hnz hwu).elim
      · rfl
    · rw [Set.mem_singleton_iff] at hw; subst hw
      have hny : ¬ G.Adj (x (t + 1)) y := fun hc => hynadjx hc.symm
      have hnh : ¬ G.Adj (x (t + 1)) (x j0) :=
        fun hc => hnoC _ hxt1mem hxt1nez hxt1ney hc.symm
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact (hnh hwu).elim
      · exact (hnh hwu).elim
      · exact (hnh hwv).elim
      · rfl
      · exact (hny hwu).elim
      · exact (hnh hwv).elim
      · exact (hny hwv).elim
      · rfl

omit [DecidableEq V] [Fintype V] in
/-- A leap `{a, b}` across `z-y` on the hole `z :: y :: M` produces an induced path `a :: M ++ [b]`
from `a` to `b`. -/
private theorem isPathFrom_of_leap_on_hub_hole {G : SimpleGraph V} {z y a b : V} {M : List V}
    (hMpath : IsPathList G M) (hMlen4 : 4 ≤ M.length) (hnd : (z :: y :: M).Nodup)
    (haH : a ∉ z :: y :: M) (hbH : b ∉ z :: y :: M)
    (hleap : IsLeapForHole G (z :: y :: M) z y a b) :
    IsPathFrom G (a :: (M ++ [b])) a b := by
  obtain ⟨-, i, hhd, _, _, _, hab, hnab, hAdjA, hAdjB⟩ := hleap
  have haz : a ≠ z := fun he => haH (he ▸ List.mem_cons_self)
  have hay : a ≠ y := fun he => haH (List.mem_cons_of_mem _ (he ▸ List.mem_cons_self))
  have hbz : b ≠ z := fun he => hbH (he ▸ List.mem_cons_self)
  have hby : b ≠ y := fun he => hbH (List.mem_cons_of_mem _ (he ▸ List.mem_cons_self))
  have haM : a ∉ M := fun hm => haH (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hbM : b ∉ M := fun hm => hbH (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 1 :=
    rotate_eq_rotate_of_head hnd (j := 1) (by simp only [List.length_cons]; omega) hhd rfl
  have hProt : (z :: y :: M).rotate 1 = y :: (M ++ [z]) := by
    rw [List.rotate_cons_succ, List.rotate_zero, List.cons_append]
  rw [hrot, hProt] at hAdjA hAdjB
  have hPlen : (y :: (M ++ [z])).length = M.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hbridge : ∀ (c w : V), c ≠ z → c ≠ y →
      ((G.deleteEdges {s(z, y)}).Adj c w ↔ G.Adj c w) := by
    intro c w hcz hcy
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hcz h1
    · exact hcy h1
  have hPmid : ∀ (m : ℕ) (hm : m < M.length) (h2 : m + 1 < (y :: (M ++ [z])).length),
      (y :: (M ++ [z]))[m + 1]'h2 = M[m]'hm := fun _ hm _ => by
    simp only [List.getElem_cons_succ]; exact List.getElem_append_left hm
  have hM0lt : (0 : ℕ) < M.length := by omega
  have hMklt : M.length - 1 < M.length := by omega
  have hAM : G.Adj a (M[0]'hM0lt) := by
    have hi1 : (0 : ℕ) + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
    have hq := (hAdjA (0 + 1) hi1).mpr (Or.inr (Or.inl rfl))
    rw [hPmid 0 hM0lt hi1] at hq
    exact (hbridge a _ haz hay).mp hq
  have hAother : ∀ w ∈ M, w ≠ (M[0]'hM0lt) → ¬ G.Adj a w := by
    intro w hw hw0 hcontra
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hi1 : m + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
    have hq := (hAdjA (m + 1) hi1).mp
      (by rw [hPmid m hm hi1]; exact (hbridge a _ haz hay).mpr hcontra)
    have hm0 : m = 0 := by rw [hPlen] at hq; omega
    exact hw0 (by subst hm0; rfl)
  have hBM : G.Adj b (M[M.length - 1]'hMklt) := by
    have hi1 : (M.length - 1) + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
    have hq := (hAdjB ((M.length - 1) + 1) hi1).mpr (Or.inr (Or.inl (by rw [hPlen]; omega)))
    rw [hPmid (M.length - 1) hMklt hi1] at hq
    exact (hbridge b _ hbz hby).mp hq
  have hBother : ∀ w ∈ M, w ≠ (M[M.length - 1]'hMklt) → ¬ G.Adj b w := by
    intro w hw hwk hcontra
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hi1 : m + 1 < (y :: (M ++ [z])).length := by rw [hPlen]; omega
    have hq := (hAdjB (m + 1) hi1).mp
      (by rw [hPmid m hm hi1]; exact (hbridge b _ hbz hby).mpr hcontra)
    have hmk : m = M.length - 1 := by rw [hPlen] at hq; omega
    exact hwk (by subst hmk; rfl)
  have hMfrom : IsPathFrom G M (M[0]'hM0lt) (M[M.length - 1]'hMklt) :=
    ⟨hMpath, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hM0lt],
      by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hMklt]⟩
  exact isPathFrom_cons_concat hMfrom hAM hBM (fun hq => hnab ((hbridge a b haz hay).mpr hq))
    hab haM hbM hAother hBother

omit [DecidableEq V] [Fintype V] in
/-- A leap in `X_t` across the edge `z-y` of the hole `z :: R` produces an odd leap path,
contradicting `NoOddLeapPath`. -/
private theorem false_of_leap_on_hub_hole [Finite V] {G : SimpleGraph V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hc1 : NoOddLeapPath G z A₀ x t)
    {y : V} {F : Set V} (hFAt : F ⊆ wheelSystemA G z A₀ x t)
    {R : List V} (hR : IsPathFrom G R y (x (t + 1)))
    (hRint : ∀ w ∈ interior R, w ∈ F) (hR5 : 5 ≤ R.length) (hReven : Even (pathLength R))
    (hC : IsHoleList G (z :: R)) (hcX : ∀ w ∈ (z :: R), w ∉ wheelSystemX x t)
    {a b : V} (haX : a ∈ wheelSystemX x t) (hbX : b ∈ wheelSystemX x t)
    (hleap : IsLeapForHole G (z :: R) z y a b ∨ IsLeapForHole G (z :: R) y z a b) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨M, hReq⟩ : ∃ M : List V, R = y :: M := by
    cases hRc : R with
    | nil => rw [hRc] at hR5; simp only [List.length_nil] at hR5; omega
    | cons c M =>
        have hh := hR.2.1; rw [hRc] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact ⟨M, by rw [hh]⟩
  have hMlen : M.length = R.length - 1 := by
    rw [hReq]; simp only [List.length_cons, Nat.add_sub_cancel]
  have hMne : M ≠ [] := fun he => by rw [he] at hMlen; simp only [List.length_nil] at hMlen; omega
  have hMpath : IsPathList G M := by
    have hh := isPathList_drop hR.1 (k := 1) (by omega)
    rw [hReq] at hh; simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hMlast : M.getLast? = some (x (t + 1)) := by
    have hh := hR.2.2; rwa [hReq, List.getLast?_cons_of_ne_nil hMne] at hh
  have hnd : (z :: y :: M).Nodup := by rw [← hReq]; exact hC.2.1
  have hCeq : (z :: R) = z :: y :: M := by rw [hReq]
  rcases hleap with hleap | hleap
  · rw [hCeq] at hleap
    have hL : IsPathFrom G (a :: (M ++ [b])) a b :=
      isPathFrom_of_leap_on_hub_hole hMpath (by omega) hnd
        (fun hm => hcX a (by rwa [hCeq]) haX) (fun hm => hcX b (by rwa [hCeq]) hbX) hleap
    have hLrev : IsPathFrom G (a :: (M ++ [b])).reverse b a := isPathFrom_reverse hL
    have hrevshape : (a :: (M ++ [b])).reverse = b :: (M.reverse ++ [a]) := by
      simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
        List.cons_append]
    have hMrev : M.reverse = x (t + 1) :: M.reverse.tail :=
      (List.cons_head?_tail (by rw [List.head?_reverse]; exact hMlast)).symm
    obtain ⟨P0, hP0eq⟩ : ∃ P0 : List V, (a :: (M ++ [b])).reverse = b :: x (t + 1) :: P0 :=
      ⟨M.reverse.tail ++ [a], by rw [hrevshape, hMrev]; rfl⟩
    obtain ⟨ja, hja, rfl⟩ := haX
    obtain ⟨jb, hjb, rfl⟩ := hbX
    rw [hP0eq] at hLrev
    have hlen0 : pathLength (x jb :: x (t + 1) :: P0) = M.length + 1 := by
      rw [← hP0eq, pathLength_reverse, pathLength_cons_append_singleton]
    have hMeven : Even M.length := by
      have : M.length = pathLength R := by rw [pathLength.eq_1]; omega
      rw [this]; exact hReven
    have hndrev : (x jb :: x (t + 1) :: P0).Nodup := by
      rw [← hP0eq]; exact List.nodup_reverse.mpr (path_nodup hL.1)
    refine hc1 ⟨jb, ja, P0, hjb, hja, hLrev,
      by rw [hlen0]; obtain ⟨d, hd⟩ := hMeven; exact ⟨d, by omega⟩, by rw [hlen0]; omega, ?_⟩
    intro v hv hvne
    have hvL' : v ∈ (x ja :: (M ++ [x jb])) :=
      List.mem_reverse.mp (by rw [hP0eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
    have hvb : v ≠ x jb := fun he =>
      (List.nodup_cons.mp hndrev).1 (he ▸ List.mem_cons_of_mem _ hv)
    have hvx : v ≠ x (t + 1) := fun he =>
      (List.nodup_cons.mp (List.nodup_cons.mp hndrev).2).1 (he ▸ hv)
    have hvM : v ∈ M := by
      rcases List.mem_cons.mp hvL' with he | hq
      · exact absurd he hvne
      · exact (List.mem_append.mp hq).resolve_right (fun hm => hvb (List.mem_singleton.mp hm))
    have hvR : v ∈ R := by rw [hReq]; exact List.mem_cons_of_mem _ hvM
    have hvy : v ≠ y := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (he ▸ hvM)
    exact hFAt (hRint v ((mem_interior_iff_of_pathFrom hR).mpr ⟨hvR, hvy, hvx⟩))
  · obtain ⟨-, i, hhd, hlst, -⟩ := hleap
    rw [hCeq] at hhd hlst
    have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 0 :=
      rotate_eq_rotate_of_head hnd (j := 0) (by simp only [List.length_cons]; omega) hhd rfl
    rw [hrot, List.rotate_zero] at hlst
    have hlenH : (z :: y :: M).length = M.length + 2 := by simp only [List.length_cons]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlst
    have hy1 : (z :: y :: M)[1]'(by omega) = y := rfl
    have hidx := hnd.getElem_inj_iff.mp ((Option.some.inj hlst).trans hy1.symm)
    omega

omit [DecidableEq V] [Fintype V] in
/-- Given a hub vertex `y` nonadjacent to `A_{t-1} ∪ {x_{t+1}} ∪ p`, extend `A_{t-1} ∪ p` inside
`A_t` to a connected set `F` containing `A_{t-1}` that has a unique neighbour `f` of `y` and meets
`x_{t+1}`. -/
private theorem exists_connected_set_unique_hub_nbr [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) {y : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) → ¬ G.Adj y a) :
    ∃ (F : Set V) (f : V), ConnectedSet G F ∧ F ⊆ wheelSystemA G z A₀ x t ∧
      wheelSystemA G z A₀ x (t - 1) ⊆ F ∧ y ∉ F ∧ f ∈ F ∧ G.Adj y f ∧
      (∀ w ∈ F, G.Adj y w → w = f) ∧ (∃ w ∈ F, G.Adj (x (t + 1)) w) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, _, _, hyA⟩ := id h
  have ⟨hppath, hpne, hpA, _⟩ := hp
  have hScon : ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) := by
    simpa only [List.drop_zero] using connectedSet_union_drop_of_isAttachingPath h hp 0
  have hSAt : (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact wheelSystemA_mono (by omega) hv
    · exact (hpA v hv).1
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega) hy
  have hynbrAt : ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a :=
    hyA y hy (fun a ha => ha.elim (fun h1 => hyno a (Or.inl h1))
      (fun h2 => hyno a (Or.inr (Or.inl h2))))
  have hp0 : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hAtS : (wheelSystemA G z A₀ x t ∩
      (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p})).Nonempty :=
    ⟨p[0], (hpA _ (List.getElem_mem hp0)).1, Or.inr (List.getElem_mem hp0)⟩
  obtain ⟨pt, _, P, hP, hPpos, hPAt, hPS⟩ :=
    exists_path_to_first_target G (wheelSystemA G z A₀ x t)
      (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) y
      (connectedSet_wheelSystemA hframe.nonempty) hynbrAt hAtS (fun hm => hyAt (hSAt hm))
  have hPlen2 : 2 ≤ P.length := by have := pathLength.eq_1 P; omega
  have hPnd : P.Nodup := path_nodup hP.1
  have hP0 : P[0]'(by omega) = y := getElem_zero_of_head? hP.2.1 (by omega)
  have hPlast : P[P.length - 1]'(by omega) = pt := getElem_last_of_getLast? hP.2.2 (by omega)
  have hDidx : ∀ w ∈ P.drop 1, ∃ (j : ℕ) (hj : j + 1 < P.length), P[j + 1]'hj = w := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hj
    exact ⟨j, by omega, by simp only [List.getElem_drop]; ring_nf⟩
  have hDne : ∀ w ∈ P.drop 1, w ≠ y := fun w hw he => by
    obtain ⟨j, hj, rfl⟩ := hDidx w hw
    have := hPnd.getElem_inj_iff.mp (he.trans hP0.symm); omega
  have hptD : pt ∈ P.drop 1 := by
    have hidx : P.length - 2 < (P.drop 1).length := by simp only [List.length_drop]; omega
    have he : (P.drop 1)[P.length - 2]'hidx = pt := by
      simp only [List.getElem_drop]; rw [← hPlast]; exact hPnd.getElem_inj_iff.mpr (by omega)
    exact he ▸ List.getElem_mem hidx
  have hfD : P[1]'(by omega) ∈ P.drop 1 := by
    have hidx : 0 < (P.drop 1).length := by simp only [List.length_drop]; omega
    have he : (P.drop 1)[0]'hidx = P[1]'(by omega) := by simp only [List.getElem_drop]
    exact he ▸ List.getElem_mem hidx
  have hyf : G.Adj y (P[1]'(by omega)) := by
    have := path_adj_succ hP.1 (i := 0) (by omega); simpa only [hP0] using this
  have hDuniq : ∀ w ∈ P.drop 1, G.Adj y w → w = P[1]'(by omega) := by
    intro w hw hadj
    obtain ⟨j, hj, rfl⟩ := hDidx w hw
    rw [← hP0] at hadj
    have := (path_adj_iff hP.1 (by omega) hj).mp hadj
    exact hPnd.getElem_inj_iff.mpr (by omega)
  set F : Set V := (wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p}) ∪ {w : V | w ∈ P.drop 1}
  have hFAt : F ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact hSAt hv
    · exact hPAt v (List.mem_of_mem_drop hv) (hDne v hv)
  have hxt1p0 : G.Adj (x (t + 1)) (p[0]'hp0) := by
    have := path_adj_succ hppath (i := 0) (by simp only [List.length_cons]; omega)
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using this
  refine ⟨F, P[1]'(by omega),
    connectedSet_union hScon
      (connectedSet_setOf_mem_of_isPathList (isPathList_drop hP.1 (by omega)))
      (Or.inl ⟨pt, (hPS pt (List.mem_of_mem_drop hptD)).mpr rfl, hptD⟩),
    hFAt, fun v hv => Or.inl (Or.inl hv), fun hm => hyAt (hFAt hm), Or.inr hfD, hyf, ?_,
    ⟨p[0], Or.inl (Or.inr (List.getElem_mem hp0)), hxt1p0⟩⟩
  rintro w ((hw | hw) | hw) hadj
  · exact absurd hadj (hyno w (Or.inl hw))
  · exact absurd hadj (hyno w (Or.inr (Or.inr hw)))
  · exact hDuniq w hw hadj

omit [DecidableEq V] [Fintype V] in
/-- If `y ∈ Y` has no neighbour in `A_{t-1} ∪ {x_{t+1}} ∪ p`, then `y` and `x_{t+1}` share a
common neighbour in `A_t`. -/
private theorem exists_common_neighbour_of_nonadj_hub [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hc1 : NoOddLeapPath G z A₀ x t) {y : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a) :
    ∃ f ∈ wheelSystemA G z A₀ x t, G.Adj y f ∧ G.Adj (x (t + 1)) f := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, _, _, ht, hhub, _, _, _⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨F, f, hFcon, hFAt, hA1F, hyF, hfF, hyf, hFuniq, hxt1nbr⟩ :=
    exists_connected_set_unique_hub_nbr h hp hy hyno
  obtain ⟨R, hR, hRint⟩ := exists_path_interior_in hFcon ⟨f, hfF, hyf⟩ hxt1nbr
  have hzy : G.Adj z y := hhub.vertexComplete_center y hy
  have hyXt : VertexComplete G y (wheelSystemX x t) := fun _ ⟨j, hj, he⟩ =>
    he ▸ (hhub.vertexComplete_lt j (by omega) y hy).symm
  have hxt1notXt : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x t) := by
    have hh := hws.not_vertexComplete (t + 1) (by omega) le_rfl
    simpa only [Nat.add_sub_cancel] using hh
  have hynadjx : ¬ G.Adj y (x (t + 1)) := hyno _ (Or.inr (Or.inl rfl))
  have hR3 : 3 ≤ R.length :=
    three_le_length_of_not_adj hR (fun he => hxt1notXt (he ▸ hyXt)) hynadjx
  have hzR : z ∉ R := fun hz => by
    by_cases hzy' : z = y
    · exact (hhub.notMem_and_ne y hy).2 hzy'.symm
    by_cases hzx' : z = x (t + 1)
    · exact (hws.notMem_and_ne (t + 1) le_rfl).2 hzx'.symm
    exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
      (hFAt (hRint z ((mem_interior_iff_of_pathFrom hR).mpr ⟨hz, hzy', hzx'⟩)))
  have hC : IsHoleList G (z :: R) := isHoleList_of_path_add_vertex hR
    (by have := pathLength.eq_1 R; omega) hzy (hws.adj (t + 1) le_rfl) hzR
    (fun w hw => wheelSystemA_no_nbr (hFAt (hRint w hw)))
  have hCeven : Even (pathLength R + 2) := by
    have hh := hG.isBerge.even_of_isHoleList hC
    rwa [holeLength_cons z (path_ne_nil hR.1)] at hh
  have hReven : Even (pathLength R) := by obtain ⟨d, hd⟩ := hCeven; exact ⟨d - 1, by omega⟩
  have hRcase : pathLength R = 2 ∨ 4 ≤ pathLength R := by
    have := pathLength.eq_1 R; obtain ⟨d, hd⟩ := hReven; omega
  rcases hRcase with hR2 | hR4
  · have hRlen3 : R.length = 3 := by have := pathLength.eq_1 R; omega
    have hRnd : R.Nodup := path_nodup hR.1
    have hR0 : R[0]'(by omega) = y := getElem_zero_of_head? hR.2.1 (by omega)
    have hRlast : R[R.length - 1]'(by omega) = x (t + 1) :=
      getElem_last_of_getLast? hR.2.2 (by omega)
    have hR1int : R[1]'(by omega) ∈ interior R := (mem_interior_iff_of_pathFrom hR).mpr
      ⟨List.getElem_mem (by omega),
        by rw [← hR0]; exact fun he => by have := hRnd.getElem_inj_iff.mp he; omega,
        by rw [← hRlast]; exact fun he => by have := hRnd.getElem_inj_iff.mp he; omega⟩
    have hyR1 : G.Adj y (R[1]'(by omega)) := by
      have hh := path_adj_succ hR.1 (i := 0) (by omega); simpa only [hR0] using hh
    have hR1x : G.Adj (R[1]'(by omega)) (x (t + 1)) := by
      have hh := path_adj_succ hR.1 (i := 1) (by omega)
      have he : R[1 + 1]'(by omega) = x (t + 1) := by
        rw [← hRlast]; exact hRnd.getElem_inj_iff.mpr (by omega)
      simpa only [he] using hh
    exact ⟨R[1]'(by omega), hFAt (hRint _ hR1int), hyR1, hR1x.symm⟩
  · exfalso
    have hR5 : 5 ≤ R.length := by have := pathLength.eq_1 R; omega
    have hcX : ∀ w ∈ (z :: R), w ∉ wheelSystemX x t := by
      rintro w hw ⟨j, hj, rfl⟩
      rcases List.mem_cons.mp hw with he | hw
      · exact (hws.notMem_and_ne j (by omega)).2 he
      · by_cases hjy : x j = y
        · exact G.irrefl (hjy ▸ hyXt (x j) ⟨j, hj, rfl⟩)
        by_cases hjx : x j = x (t + 1)
        · have := hws.inj j (by omega) (t + 1) le_rfl hjx; omega
        · exact x_notMem_wheelSystemA hws (i := t) (by omega)
            (hFAt (hRint _ ((mem_interior_iff_of_pathFrom hR).mpr ⟨hw, hjy, hjx⟩)))
    have honly : ∀ w ∈ (z :: R), VertexComplete G w (wheelSystemX x t) → w = z ∨ w = y := by
      intro w hw hwc
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · by_cases hwy : w = y
        · exact Or.inr hwy
        by_cases hwx : w = x (t + 1)
        · exact absurd (hwx ▸ hwc) hxt1notXt
        · exact absurd hwc (wheelSystemA_no_complete
            (hFAt (hRint _ ((mem_interior_iff_of_pathFrom hR).mpr ⟨hw, hwy, hwx⟩))))
    have h210 := hat_or_leap_of_complete_edge G hG.isBerge
      (wheelSystemX x t) (anticonnected_wheelSystemX hws t (by omega)) (z :: R) hC hcX
      (by rw [holeLength_cons z (path_ne_nil hR.1)]; omega) z y List.mem_cons_self
      (List.mem_cons_of_mem _ (mem_of_head?_eq_some hR.2.1)) hzy
      (fun _ ⟨j, hj, he⟩ => he ▸ hws.adj j (by omega)) hyXt honly
    rcases h210 with ⟨_, ⟨j0, hj0, rfl⟩, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
    · exact false_of_hat_on_hub_hole h hy hynadjx hyf hFcon hFAt hA1F hyF hfF hFuniq hxt1nbr
        hR hRint hR5 hzR hj0 hhat
    · exact false_of_leap_on_hub_hole hc1 hFAt hR hRint hR5 hReven hC hcX haX hbX hleap

omit [DecidableEq V] [Fintype V] in
/-- A common neighbour `f ∈ A_t` of `y` and `x_{t+1}` has no neighbour in `A_{t-1}` when `p` is
chosen to meet the hub whenever possible. -/
private theorem vertexAnticomplete_prev_of_common_neighbour [Finite V] {G : SimpleGraph V}
    {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hopt : (∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q) →
      HubHasNeighbours G z A₀ x t Y p)
    {y f : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a)
    (hf : f ∈ wheelSystemA G z A₀ x t) (hyf : G.Adj y f)
    (huf : G.Adj (x (t + 1)) f) :
    VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, _, _, _, _, huA, _, _⟩ := id h
  intro a ha hfa
  have hfnot : f ∉ wheelSystemA G z A₀ x (t - 1) := fun hfA => huA f hfA huf
  have hg : IsAttachingPath G z A₀ x t [f] := by
    refine ⟨isPathList_pair huf, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro w hw
      have he : w = f := List.mem_singleton.mp hw
      exact he ▸ ⟨hf, hfnot⟩
    · intro k hk
      simp only [List.length_singleton] at hk
      have he : k = 0 := by omega
      subst k
      simp only [List.getElem_cons_zero, List.length_singleton, Nat.zero_add, iff_true]
      exact ⟨a, ha, hfa⟩
  have hs : HubHasNeighbours G z A₀ x t Y [f] :=
    hubHasNeighbours_of_exceptional h hy (fun w hw => hyno w (hw.imp_right Or.inl))
      ⟨f, List.mem_singleton_self f, hyf⟩
  obtain ⟨b, hb, hyb⟩ := hopt ⟨[f], hg, hs⟩ y hy
  exact hyno b hb hyb

omit [Fintype V] [DecidableEq V] in
/-- A replacement `x_{t+1}-f-p_j-⋯-p_m`, with `j ≥ 2`, remains a good path
when `p_j` is the last neighbour of `f` on the old path. -/
private theorem goodPath_prepend_suffix {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) {f : V}
    (hf : f ∈ wheelSystemA G z A₀ x t) (hfp : f ∉ p)
    (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p.length) (hfk : G.Adj f p[k])
    (hafter : ∀ j (hj : j < p.length), k < j → ¬ G.Adj f p[j]) :
    IsAttachingPath G z A₀ x t (f :: p.drop k) := by
  obtain ⟨_, _, _, _, _, huA, _, _⟩ := id h
  have ⟨hppath, _, hpA, hpatt⟩ := hp
  have hP : IsPathList G (p.drop k) := by
    have hh := isPathList_drop hppath (k := k + 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons] using hh
  have hPfrom : IsPathFrom G (p.drop k) p[k] p[p.length - 1] := by
    refine ⟨hP, ?_, ?_⟩
    · simp only [List.head?_drop, List.getElem?_eq_getElem hk]
    · rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
  have hffrom : IsPathFrom G (f :: p.drop k) f p[p.length - 1] := by
    apply isPathFrom_cons hPfrom hfk (fun hm => hfp (List.mem_of_mem_drop hm))
    intro w hw hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hkj : k + j < p.length := by simp only [List.length_drop] at hj; omega
    simp only [List.getElem_drop] at *
    apply hafter (k + j) hkj
    by_contra hn
    have he : j = 0 := by omega
    subst j
    exact hne rfl
  have huP : ∀ w ∈ p.drop k, ¬ G.Adj (x (t + 1)) w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hkj : k + j < p.length := by simp only [List.length_drop] at hj; omega
    have hn := path_not_adj_of_gap hppath (i := 0) (j := k + j + 1)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (by omega) (by omega)
    simpa only [List.getElem_drop, List.getElem_cons_zero, List.getElem_cons_succ] using hn
  have hufrom : IsPathFrom G (x (t + 1) :: f :: p.drop k) (x (t + 1)) p[p.length - 1] := by
    apply isPathFrom_cons hffrom huf
    · intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact huf.ne he
      · exact (List.nodup_cons.mp (path_nodup hppath)).1 (List.mem_of_mem_drop hm)
    · intro w hw hne
      rcases List.mem_cons.mp hw with he | hw
      · exact (hne he).elim
      · exact huP w hw
  refine ⟨hufrom.1, List.cons_ne_nil _ _, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with he | hw
    · subst w
      exact ⟨hf, fun hfprev => huA f hfprev huf⟩
    · exact hpA w (List.mem_of_mem_drop hw)
  · intro j hj
    cases j with
    | zero =>
        simp only [List.getElem_cons_zero, List.length_cons, List.length_drop]
        constructor
        · rintro ⟨a, ha, hadj⟩
          exact (hfA a ha hadj).elim
        · omega
    | succ j =>
        have hkj : k + j < p.length := by
          simp only [List.length_cons, List.length_drop] at hj
          omega
        simp only [List.getElem_cons_succ, List.getElem_drop,
          hpatt (k + j) hkj, List.length_cons, List.length_drop]
        omega

omit [DecidableEq V] [Fintype V] in
/-- A common neighbour `f` of `y` and `x_{t+1}` with no neighbour in `A_{t-1}` also avoids
`p.tail`. -/
private theorem not_adj_tail_of_common_neighbour [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hopt : (∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q) →
      HubHasNeighbours G z A₀ x t Y p)
    {y f : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a)
    (hf : f ∈ wheelSystemA G z A₀ x t) (hyf : G.Adj y f)
    (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1))) :
    ∀ w ∈ p.tail, ¬ G.Adj f w := by
  have := Fintype.ofFinite V
  classical
  intro w hw hfw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hjp : j + 1 < p.length := by simp only [List.length_tail] at hj; omega
  have hcontact : G.Adj f p[j + 1] := by simpa only [List.getElem_tail] using hfw
  let R : ℕ → Prop := fun k => ∃ hk : k < p.length, G.Adj f p[k]
  let k := Nat.findGreatest R (p.length - 1)
  have hRj : R (j + 1) := ⟨hjp, hcontact⟩
  have hjk : j + 1 ≤ k := Nat.le_findGreatest (by omega) hRj
  obtain ⟨hk, hfk⟩ : R k := Nat.findGreatest_spec (by omega : j + 1 ≤ p.length - 1) hRj
  have hafter : ∀ l (hl : l < p.length), k < l → ¬ G.Adj f p[l] := by
    intro l hl hkl hfl
    exact Nat.findGreatest_is_greatest (P := R) (n := p.length - 1) hkl (by omega) ⟨hl, hfl⟩
  have hg := goodPath_prepend_suffix h hp hf
    (fun hfp => hyno f (Or.inr (Or.inr hfp)) hyf) huf hfA (by omega) hk hfk hafter
  have hs : HubHasNeighbours G z A₀ x t Y (f :: p.drop k) :=
    hubHasNeighbours_of_exceptional h hy (fun w hw => hyno w (hw.imp_right Or.inl))
      ⟨f, List.mem_cons_self, hyf⟩
  obtain ⟨b, hb, hyb⟩ := hopt ⟨f :: p.drop k, hg, hs⟩ y hy
  exact hyno b hb hyb

omit [DecidableEq V] [Fintype V] in
/-- A common neighbour `f ∈ A_t` of `y` and `x_{t+1}` avoiding `A_{t-1}` and `p.tail` must be
adjacent to the first vertex `p₁` of `p`. -/
private theorem adj_first_of_common_neighbour [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p r : List V} {p₁ : V} (hp : IsAttachingPath G z A₀ x t p) (hpform : p = p₁ :: r)
    {y f : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a)
    (hfAt : f ∈ wheelSystemA G z A₀ x t) (hyf : G.Adj y f) (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)))
    (hfTail : ∀ w ∈ p.tail, ¬ G.Adj f w) : G.Adj f p₁ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, _, hframe, ht, hhub, huA, _, _⟩ := id h
  have ⟨hppath, _, hpA, _⟩ := hp
  have hws := hhub.isWheelSystem
  have hp₁mem : p₁ ∈ p := by rw [hpform]; exact List.mem_cons_self
  have hu₁ : G.Adj (x (t + 1)) p₁ := by
    have hh := path_adj_succ hppath (i := 0) (by rw [hpform]; simp only [List.length_cons]; omega)
    simpa only [hpform, List.getElem_cons_zero, List.getElem_cons_succ] using hh
  have hfNotP : f ∉ p := fun hm => hyno f (Or.inr (Or.inr hm)) hyf
  have hBAt : (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) ⊆ wheelSystemA G z A₀ x t := by
    rintro w (hw | hw)
    · exact wheelSystemA_mono (by omega) hw
    · exact (hpA w hw).1
  have hzB : z ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => z_notMem_wheelSystemA_of_le hws (by omega) (hBAt hm)
  have hzAnti : VertexAnticomplete G z (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun w hw => wheelSystemA_no_nbr (hBAt hw)
  have hzU := hws.adj (t + 1) le_rfl
  have hzY := hhub.vertexComplete_center y hy
  have hzX : VertexComplete G z (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩; exact hws.adj j (by omega)
  have hyX : VertexComplete G y (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩; exact (hhub.vertexComplete_lt j (by omega) y hy).symm
  have huNotB : x (t + 1) ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => hzAnti _ hm hzU
  have hyNotB : y ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) :=
    fun hm => hzAnti _ hm hzY
  have hfNotA : f ∉ wheelSystemA G z A₀ x (t - 1) := fun hm => huA f hm huf
  have hfNotB : f ∉ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) := by
    rintro (hm | hm)
    · exact hfNotA hm
    · exact hfNotP hm
  have huNotX : x (t + 1) ∉ wheelSystemX x t := fun ⟨j, hj, he⟩ => hub_last_ne hhub hj he
  have hfNotX : f ∉ wheelSystemX x t := fun hm => wheelSystemA_no_nbr hfAt (hzX f hm)
  have hXNbr : ∀ w ∈ wheelSystemX x t, ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj w a := by
    rintro w ⟨j, hj, rfl⟩
    exact exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hBNbr : ∃ b ∈ (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}), G.Adj f b :=
    exists_adj_of_two_antipaths hG.isBerge (connectedSet_wheelSystemA hframe.nonempty)
      (by simpa only [List.drop_zero] using connectedSet_union_drop_of_isAttachingPath h hp 0)
      Set.subset_union_left (anticonnected_wheelSystemX hws t (by omega))
      hzB hzAnti hzX hyX hzU huNotB hfNotB huNotX hfNotX
      (hws.not_vertexComplete (t + 1) (by omega) le_rfl) (wheelSystemA_no_complete hfAt)
      huf hyf (hyno _ (Or.inr (Or.inl rfl))) hyNotB
      (fun w hw => hyno w (hw.imp_right Or.inr)) huA hfA ⟨p₁, Or.inr hp₁mem, hu₁⟩ hXNbr
  obtain ⟨b, hb, hfb⟩ := hBNbr
  rcases hb with hb | hb
  · exact (hfA b hb hfb).elim
  · rw [hpform] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hfb
    · exact (hfTail b (by rw [hpform]; exact hb) hfb).elim

omit [DecidableEq V] [Fintype V] in
/-- The set `(((A_{t-1} ∪ p.tail) ∪ {x s}) ∪ {z}) ∪ {y}` catches the triangle `{x_{t+1}, f, p₁}`,
and `x_{t+1}` and `f` are both anticomplete to `A_{t-1} ∪ p.tail`. -/
private theorem catches_triangle_of_nonadj_hub [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t s : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p r : List V} {p₁ y f : V} (hp : IsAttachingPath G z A₀ x t p) (hpform : p = p₁ :: r)
    (hst : s ≤ t) (hy : y ∈ Y) (hfAt : f ∈ wheelSystemA G z A₀ x t) (hfNotP : f ∉ p)
    (hyf : G.Adj y f) (huf : G.Adj (x (t + 1)) f)
    (hfA : VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1)))
    (hfTail : ∀ w ∈ p.tail, ¬ G.Adj f w) (hf₁ : G.Adj f p₁) :
    Catches G ((((wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}) ∪ {x s}) ∪ {z}) ∪ {y})
      {x (t + 1), f, p₁} ∧
    VertexAnticomplete G (x (t + 1)) (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}) ∧
    VertexAnticomplete G f (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, huA, _, _⟩ := id h
  have ⟨hppath, _, hpA, hpatt⟩ := hp
  have hws := hhub.isWheelSystem
  have hp₁mem : p₁ ∈ p := by rw [hpform]; exact List.mem_cons_self
  have hp₁At := (hpA p₁ hp₁mem).1
  have hp₁NotTail : p₁ ∉ p.tail := by
    have hnd := (List.nodup_cons.mp (path_nodup hppath)).2
    rw [hpform] at hnd ⊢; exact (List.nodup_cons.mp hnd).1
  have hu₁ : G.Adj (x (t + 1)) p₁ := by
    have hh := path_adj_succ hppath (i := 0) (by rw [hpform]; simp only [List.length_cons]; omega)
    simpa only [hpform, List.getElem_cons_zero, List.getElem_cons_succ] using hh
  have hBAt : (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) ⊆ wheelSystemA G z A₀ x t := by
    rintro w (hw | hw)
    · exact wheelSystemA_mono (by omega) hw
    · exact (hpA w hw).1
  have hzU := hws.adj (t + 1) le_rfl
  have hzY := hhub.vertexComplete_center y hy
  let B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}
  let F : Set V := ((B ∪ {x s}) ∪ {z}) ∪ {y}
  let T : Set V := {x (t + 1), f, p₁}
  have hBsub : B ⊆ wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p} := fun _ h =>
    h.imp_right List.mem_of_mem_tail
  have hBcon : ConnectedSet G B := by
    simpa only [B, List.drop_one] using connectedSet_union_drop_of_isAttachingPath h hp 1
  have hFcon : ConnectedSet G F :=
    connectedSet_union_singleton (connectedSet_union_singleton (connectedSet_union_singleton hBcon
      (let ⟨a, ha, hsa⟩ := exists_nbr_wheelSystemA hframe hws (i := s) (k := t - 1)
        (by omega) (by omega) (by omega)
       ⟨a, Or.inl ha, hsa⟩)) ⟨x s, Or.inr rfl, hws.adj s (by omega)⟩)
      ⟨z, Or.inr rfl, hzY.symm⟩
  have hT : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨_, _, _, huf.ne, hu₁.ne, hf₁.ne, rfl⟩,
      fun a ha b hb hab => ?_⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact huf | exact hu₁ | exact hf₁
            | exact huf.symm | exact hu₁.symm | exact hf₁.symm
  have huB : VertexAnticomplete G (x (t + 1)) B := by
    rintro w (hw | hw)
    · exact huA w hw
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hjp : j + 1 < p.length := by simp only [List.length_tail] at hj; omega
      have hh := path_not_adj_of_gap hppath (i := 0) (j := j + 2)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (by omega) (by omega)
      simpa only [List.getElem_tail, List.getElem_cons_zero, List.getElem_cons_succ] using hh
  have hfB : VertexAnticomplete G f B := fun w hw => hw.elim (hfA w) (hfTail w)
  have hdis : Disjoint F T := Set.disjoint_left.mpr fun v hv hvT => by
    rcases hv with ((hv | rfl) | rfl) | rfl <;> rcases hvT with he | he | he
    · exact wheelSystemA_no_nbr (hBAt (he ▸ hBsub hv)) hzU
    · exact (hBsub hv).elim (fun hm => huA f (he ▸ hm) huf) (fun hm => hfNotP (he ▸ hm))
    · exact hv.elim (fun h1 => (hpA p₁ hp₁mem).2 (he ▸ h1)) (fun h1 => hp₁NotTail (he ▸ h1))
    · exact hub_last_ne hhub hst he.symm
    · exact wheelSystemA_no_nbr hfAt (he ▸ hws.adj s (by omega))
    · exact wheelSystemA_no_nbr hp₁At (he ▸ hws.adj s (by omega))
    · exact hzU.ne he
    · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he.symm ▸ hfAt)
    · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he.symm ▸ hp₁At)
    · exact hub_last_notMem hhub (he ▸ hy)
    · exact hyf.ne he
    · exact wheelSystemA_no_nbr hp₁At (by rwa [← he])
  have hp₁B : ∃ b ∈ B, G.Adj p₁ b := by
    cases r with
    | nil =>
        obtain ⟨b, hb, hadj⟩ :=
          (hpatt 0 (by rw [hpform]; simp only [List.length_singleton]; omega)).mpr
            (by rw [hpform]; rfl)
        exact ⟨b, Or.inl hb, by simpa only [hpform, List.getElem_cons_zero] using hadj⟩
    | cons b r =>
        have hh := path_adj_succ hppath (i := 1)
          (by rw [hpform]; simp only [List.length_cons]; omega)
        exact ⟨b, Or.inr (by rw [hpform]; exact List.mem_cons_self),
          by simpa only [hpform, List.getElem_cons_succ, List.getElem_cons_zero] using hh⟩
  refine ⟨⟨hT, hFcon, hdis, fun v hv => ?_⟩, huB, hfB⟩
  rcases hv with rfl | rfl | rfl
  · exact ⟨z, Or.inl (Or.inr rfl), hzU.symm⟩
  · exact ⟨y, Or.inr rfl, hyf.symm⟩
  · obtain ⟨b, hb, h₁b⟩ := hp₁B; exact ⟨b, Or.inl (Or.inl (Or.inl hb)), h₁b⟩

omit [DecidableEq V] [Fintype V] in
/-- The single counterexample `y` cannot exist. This lemma builds the triangle `{x_{t+1}, f, p₁}`
and catches it with a connected set in which `z` is the unique neighbour of `x_{t+1}`. -/
private theorem false_of_nonadj_hub_vertex [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hopt : (∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q) →
      HubHasNeighbours G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc2 : HasCommonNonneighbour G x t p)
    {y : V} (hy : y ∈ Y)
    (hyno : ∀ a : V,
      (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) →
        ¬ G.Adj y a) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, _, _, ht, _, _, _, _⟩ := id h
  have ⟨hppath, _, hpA, _⟩ := hp
  obtain ⟨s, hst, hsu, p₁, hp₁, hs₁⟩ := hc2
  obtain ⟨r, hpform⟩ : ∃ r, p = p₁ :: r := by
    cases p with
    | nil => simp only [List.head?_nil, reduceCtorEq] at hp₁
    | cons a r => simp only [List.head?_cons, Option.some.injEq] at hp₁; exact ⟨r, by rw [hp₁]⟩
  have hp₁mem : p₁ ∈ p := by rw [hpform]; exact List.mem_cons_self
  have hp₁At := (hpA p₁ hp₁mem).1
  have hu₁ : G.Adj (x (t + 1)) p₁ := by
    have hh := path_adj_succ hppath (i := 0) (by rw [hpform]; simp only [List.length_cons]; omega)
    simpa only [hpform, List.getElem_cons_zero, List.getElem_cons_succ] using hh
  obtain ⟨f, hfAt, hyf, huf⟩ := exists_common_neighbour_of_nonadj_hub h hp hc1 hy hyno
  have hfA := vertexAnticomplete_prev_of_common_neighbour h hopt hy hyno hfAt hyf huf
  have hfTail := not_adj_tail_of_common_neighbour h hp hopt hy hyno hfAt hyf huf hfA
  have hf₁ := adj_first_of_common_neighbour h hp hpform hy hyno hfAt hyf huf hfA hfTail
  have hfNotP : f ∉ p := fun hm => hyno f (Or.inr (Or.inr hm)) hyf
  have hzAnti : VertexAnticomplete G z (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p}) := by
    rintro w (hw | hw)
    · exact wheelSystemA_no_nbr hw
    · exact wheelSystemA_no_nbr (hpA w hw).1
  let B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.tail}
  let F : Set V := ((B ∪ {x s}) ∪ {z}) ∪ {y}
  let T : Set V := {x (t + 1), f, p₁}
  have hBsub : B ⊆ wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p} := fun _ h =>
    h.imp_right List.mem_of_mem_tail
  obtain ⟨hcatch, huB, hfB⟩ :=
    catches_triangle_of_nonadj_hub h hp hpform hst hy hfAt hfNotP hyf huf hfA hfTail hf₁
  have hunique : ∀ w ∈ F, G.Adj (x (t + 1)) w → w = z := by
    rintro w (((hw | rfl) | rfl) | rfl) huw
    · exact (huB w hw huw).elim
    · exact (hsu huw.symm).elim
    · rfl
    · exact (hyno _ (Or.inr (Or.inl rfl)) huw.symm).elim
  have hcommon : ∀ w ∈ F, G.Adj z w → ¬ G.Adj p₁ w := by
    rintro w (((hw | rfl) | rfl) | rfl) hzw h₁w
    · exact hzAnti w (hBsub hw) hzw
    · exact hs₁ h₁w.symm
    · exact G.irrefl hzw
    · exact hyno p₁ (Or.inr (Or.inr hp₁mem)) h₁w.symm
  have hpair : ∀ w ∈ F, ¬ (G.Adj w f ∧ G.Adj w p₁) := by
    rintro w (((hw | rfl) | rfl) | rfl) ⟨hwf, hw₁⟩
    · exact hfB w hw hwf.symm
    · exact hs₁ hw₁
    · exact wheelSystemA_no_nbr hfAt hwf
    · exact hyno p₁ (Or.inr (Or.inr hp₁mem)) hw₁
  apply false_of_catches_unique_neighbour hG hcatch
    (Or.inl rfl : x (t + 1) ∈ T) (Or.inr (Or.inr rfl) : p₁ ∈ T) hu₁.ne hunique hcommon
  intro w hw
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  rintro a ⟨hwa, ha⟩ b ⟨hwb, hb⟩
  have hwa' : G.Adj w a := hwa
  have hwb' : G.Adj w b := hwb
  have hwu : G.Adj w (x (t + 1)) → w = z := fun hh => hunique w hw hh.symm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact (wheelSystemA_no_nbr hfAt (hwu hwa' ▸ hwb')).elim
  · exact (wheelSystemA_no_nbr hp₁At (hwu hwa' ▸ hwb')).elim
  · exact (wheelSystemA_no_nbr hfAt (hwu hwb' ▸ hwa')).elim
  · rfl
  · exact (hpair w hw ⟨hwa', hwb'⟩).elim
  · exact (wheelSystemA_no_nbr hp₁At (hwu hwb' ▸ hwa')).elim
  · exact (hpair w hw ⟨hwb', hwa'⟩).elim
  · rfl

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Suppose it was chosen to meet
the hub when possible, there is no odd leap path, and some `x_s` misses both `x_{t+1}` and `p₁`.
Then every member of `Y` has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}`. -/
theorem hubHasNeighbours_of_isAttachingPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀
    : Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hopt : (∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q) →
      HubHasNeighbours G z A₀ x t Y p)
    (hc1 : NoOddLeapPath G z A₀ x t) (hc2 : HasCommonNonneighbour G x t p) :
    HubHasNeighbours G z A₀ x t Y p := by
  classical
  have := Fintype.ofFinite V
  intro y hy
  by_contra hn
  apply false_of_nonadj_hub_vertex h hp hopt hc1 hc2 hy
  intro a ha hadj
  exact hn ⟨a, ha, hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- Glue the interior of a path `R` from `p[p.length - 1]` to `x t` through `A_{t-1}` onto
`x (t + 1) :: p` to obtain an induced path extension whose vertices cover `X_t`. -/
private theorem extend_path_by_interior [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) (hplen : 0 < p.length)
    (hpmcomplete : VertexComplete G (p[p.length - 1]'(by omega)) (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) (p[p.length - 1]'(by omega)))
    (hxtA1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (x t) a) :
    ∃ q : List V,
      p <+: q ∧
      IsPathList G (x (t + 1) :: q) ∧
      (∀ v ∈ q, v ∈ wheelSystemA G z A₀ x t) ∧
      (∀ j ≤ t, ∃ w ∈ x (t + 1) :: q, G.Adj (x j) w) ∧
      2 ≤ q.length ∧
      (∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hframe, ht, hhub, hxt1, -, -⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨hppath, hpne, hpAt, hpattach⟩ := hp
  let pm : V := p[p.length - 1]'(by omega)
  have hpmmem : pm ∈ p := List.getElem_mem (by omega)
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := (hpAt pm hpmmem).1
  have hpmlast : p.getLast? = some pm := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hpmlastnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj pm a :=
    (hpattach (p.length - 1) (by omega)).mpr (by omega)
  have hA1con : ConnectedSet G (wheelSystemA G z A₀ x (t - 1)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have h1 : ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {pm}) :=
    connectedSet_union_singleton hA1con hpmlastnbr
  have h2 : ConnectedSet G ((wheelSystemA G z A₀ x (t - 1) ∪ {pm}) ∪ {x t}) :=
    connectedSet_union_singleton h1 (let ⟨a, ha, hxa⟩ := hxtA1; ⟨a, Or.inl ha, hxa⟩)
  obtain ⟨R, hR, hRmem⟩ := exists_isPathFrom_of_connected h2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
  have hRint : ∀ w ∈ interior R, w ∈ wheelSystemA G z A₀ x (t - 1) := by
    intro w hw
    obtain ⟨hwR, hwpm, hwxt⟩ := (mem_interior_iff_of_pathFrom hR).mp hw
    rcases hRmem w hwR with (hwA | hweq) | hweq
    · exact hwA
    · exact (hwpm hweq).elim
    · exact (hwxt hweq).elim
  have hR3 : 3 ≤ R.length := three_le_length_of_not_adj hR
    (fun he => wheelSystemA_no_nbr hpmAt (he ▸ hws.adj t (by omega))) (fun hadj => hxtpm hadj.symm)
  have hR0 : R[0]'(by omega) = pm := getElem_zero_of_head? hR.2.1 (by omega)
  have hRlast : R[R.length - 1]'(by omega) = x t := getElem_last_of_getLast? hR.2.2 (by omega)
  have hIfrom : IsPathFrom G (interior R) (R[1]'(by omega)) (R[R.length - 2]'(by omega)) := by
    have htI := isPathList_take (isPathList_drop hR.1 (k := 1) (by omega)) (k := R.length - 2)
      (by omega)
    have hkey : R.length - 2 - 1 + 1 = R.length - 2 := by omega
    have hh := head?_slice R (i := 1) (j := R.length - 2) (by omega) (by omega)
    have hl := getLast?_slice R (i := 1) (j := R.length - 2) (by omega) (by omega)
    rw [hkey] at hh hl
    exact ⟨by rw [interior_eq_drop_take]; exact htI,
      by rw [interior_eq_drop_take]; exact hh, by rw [interior_eq_drop_take]; exact hl⟩
  have hPfrom : IsPathFrom G (x (t + 1) :: p) (x (t + 1)) pm :=
    ⟨hppath, rfl, by rw [List.getLast?_cons_of_ne_nil hpne]; exact hpmlast⟩
  have hpmI : ∀ w ∈ interior R, (G.Adj pm w ↔ w = R[1]'(by omega)) := by
    intro w hw
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hR.1 hw
    refine ⟨fun hadj => ?_, fun heq => ?_⟩
    · have hadj0k : G.Adj (R[0]'(by omega)) (R[k]'hk) := by simpa only [hR0] using hadj
      rcases (path_adj_iff hR.1 (by omega) hk).mp hadj0k with hki | hki
      · have hke : k = 1 := by omega
        subst k; rfl
      · omega
    · have hke : k = 1 := (path_nodup hR.1).getElem_inj_iff.mp heq
      subst k; simpa only [hR0] using path_adj_succ hR.1 (i := 0) (by omega)
  have hdisj : ∀ v ∈ x (t + 1) :: p, v ∉ interior R := fun v hv hvI => by
    rcases List.mem_cons.mp hv with rfl | hvp
    · exact wheelSystemA_no_nbr (hRint _ hvI) (hws.adj (t + 1) le_rfl)
    · exact (hpAt v hvp).2 (hRint v hvI)
  have hcross : ∀ v ∈ x (t + 1) :: p, ∀ w ∈ interior R,
      (G.Adj v w ↔ (v = pm ∧ w = R[1]'(by omega))) := by
    intro v hv w hw
    rcases List.mem_cons.mp hv with rfl | hvp
    · exact iff_of_false (hxt1 w (hRint w hw))
        (fun hs => wheelSystemA_no_nbr hpmAt (hs.1 ▸ hws.adj (t + 1) le_rfl))
    · refine ⟨fun hadj => ?_, fun ⟨hvpm, hwr⟩ => hvpm ▸ (hpmI w hw).mpr hwr⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvp
      have hlastidx : k + 1 = p.length := (hpattach k hk).mp ⟨w, hRint w hw, hadj⟩
      have hke : k = p.length - 1 := by omega
      subst k
      exact ⟨rfl, (hpmI w hw).mp hadj⟩
  have hglued := glue_path hPfrom hIfrom hdisj hcross
  refine ⟨p ++ interior R, ⟨interior R, rfl⟩,
    by simpa only [List.cons_append] using hglued.1,
    fun v hv => (List.mem_append.mp hv).elim (fun h => (hpAt v h).1)
      (fun h => wheelSystemA_mono (by omega) (hRint v h)),
    fun j hj => ?_, by rw [List.length_append, length_interior]; omega,
    fun v hv => (List.mem_append.mp hv).imp_right (hRint v)⟩
  by_cases hje : j = t
  · subst j
    have hrmem : R[R.length - 2]'(by omega) ∈ interior R :=
      getElem_mem_interior hR.1 (by omega) (by omega) (by omega)
    have hadj := path_adj_succ hR.1 (i := R.length - 2) (by omega)
    have hidx : R.length - 2 + 1 = R.length - 1 := by omega
    have hadj' : G.Adj (R[R.length - 2]'(by omega)) (R[R.length - 1]'(by omega)) := by
      simpa only [hidx] using hadj
    rw [hRlast] at hadj'
    exact ⟨R[R.length - 2]'(by omega),
      List.mem_cons_of_mem _ (List.mem_append_right p hrmem), hadj'.symm⟩
  · exact ⟨pm, List.mem_cons_of_mem _ (List.mem_append_left _ hpmmem),
      (hpmcomplete (x j) ⟨j, by omega, rfl⟩).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Extend an attaching path `p` by vertices of `A_{t-1}` so that every `x_j` with `j ≤ t` has a
neighbour on `x_{t+1} :: q` and `2 ≤ q.length`. -/
private theorem exists_covering_path_extension [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) :
    ∃ q : List V,
      p <+: q ∧
      IsPathList G (x (t + 1) :: q) ∧
      (∀ v ∈ q, v ∈ wheelSystemA G z A₀ x t) ∧
      (∀ j ≤ t, ∃ w ∈ x (t + 1) :: q, G.Adj (x j) w) ∧
      2 ≤ q.length ∧
      (∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hframe, ht, hhub, -, -, -⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨hppath, hpne, hpAt, hpattach⟩ := id hp
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  let pm : V := p[p.length - 1]'(by omega)
  have hpmmem : pm ∈ p := List.getElem_mem (by omega)
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := (hpAt pm hpmmem).1
  have hpmlastnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj pm a :=
    (hpattach (p.length - 1) (by omega)).mpr (by omega)
  obtain ⟨B, hB0, hBcon, hBxt, hBz, hBX⟩ := hws.exists_connectedSet t ht (by omega)
  have hA0A1 : A₀ ⊆ wheelSystemA G z A₀ x (t - 1) := fun v hv =>
    mem_wheelSystemA_of_witness hB0 hBcon hBz hBX (hB0 hv)
  have hpmcomplete : VertexComplete G pm (wheelSystemX x (t - 1)) := by
    by_contra hnc
    have hUcon : ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {pm}) :=
      connectedSet_union_singleton (connectedSet_wheelSystemA hframe.nonempty) hpmlastnbr
    exact (hpAt pm hpmmem).2 <|
      mem_wheelSystemA_of_witness (B := wheelSystemA G z A₀ x (t - 1) ∪ {pm}) (i := t - 1)
        (fun v hv => Or.inl (hA0A1 hv)) hUcon
        (fun v hv => hv.elim wheelSystemA_no_nbr (fun he => he ▸ wheelSystemA_no_nbr hpmAt))
        (fun v hv => hv.elim wheelSystemA_no_complete (fun he => he ▸ hnc)) (Or.inr rfl)
  have hxtpm : ¬ G.Adj (x t) pm := fun htp =>
    wheelSystemA_no_complete hpmAt fun _ ⟨j, hj, he⟩ => by
      subst he; by_cases hje : j = t
      · subst j; exact htp.symm
      · exact hpmcomplete (x j) ⟨j, by omega, rfl⟩
  by_cases htp : ∃ v ∈ p, G.Adj (x t) v
  · refine ⟨p, ⟨[], List.append_nil p⟩, hppath, fun v hv => (hpAt v hv).1, ?_, ?_,
      fun v hv => Or.inl hv⟩
    · intro j hj
      by_cases hje : j = t
      · subst j; obtain ⟨v, hv, hadj⟩ := htp; exact ⟨v, List.mem_cons_of_mem _ hv, hadj⟩
      · exact ⟨pm, List.mem_cons_of_mem _ hpmmem, (hpmcomplete (x j) ⟨j, by omega, rfl⟩).symm⟩
    · by_contra hlen
      have hpone : p.length = 1 := by omega
      obtain ⟨v, hv, hadj⟩ := htp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hk0 : k = 0 := by omega
      subst k
      exact hxtpm (by simpa only [pm, hpone, Nat.sub_self] using hadj)
  · exact extend_path_by_interior h hp hplen hpmcomplete hxtpm
      (exists_adj_wheelSystemA_of_witness (i := t - 1) hB0 hBcon hBz hBX hBxt)

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Suppose some `x_s` misses
both `x_{t+1}` and `p₁`. Then there is an extended path whose new vertices lie in `A_{t−1}`. -/
theorem exists_isExtendedPath_subset [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V}
    {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hc2 : HasCommonNonneighbour G x t p) :
    ∃ (q : List V) (i s : ℕ), IsExtendedPath G z A₀ x t p q i s ∧
      ∀ v ∈ q, v ∈ p ∨ v ∈ wheelSystemA G z A₀ x (t - 1) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨q, hpref, hqpath, hqAt, hqall, hqlen, hqextra⟩ := exists_covering_path_extension h hp
  obtain ⟨s₀, hs₀t, hs₀x, p₁, hp₁head, hs₀p₁⟩ := hc2
  have htake2 : (x (t + 1) :: q).take 2 = [x (t + 1), p₁] := by
    obtain ⟨p', hpform⟩ : ∃ p', p = p₁ :: p' := by
      rcases p with _ | ⟨a, r⟩
      · simp only [List.head?_nil, reduceCtorEq] at hp₁head
      · simp only [List.head?_cons, Option.some.injEq] at hp₁head
        exact ⟨r, by rw [hp₁head]⟩
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, hpform]
    rfl
  let P : ℕ → Prop := fun k =>
    2 ≤ k ∧ ∃ j ≤ t, ∀ w ∈ (x (t + 1) :: q).take k, ¬ G.Adj (x j) w
  have hP2 : P 2 := by
    refine ⟨le_rfl, s₀, hs₀t, ?_⟩
    intro w hw
    rw [htake2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hs₀x
    · exact hs₀p₁
  let i := Nat.findGreatest P q.length
  have hPi : P i := Nat.findGreatest_spec hqlen hP2
  have hiq : i ≤ q.length := Nat.findGreatest_le q.length
  obtain ⟨hi2, s, hst, hsnon⟩ := hPi
  have hmax : ∀ j ≤ t, ∃ w ∈ (x (t + 1) :: q).take (i + 1), G.Adj (x j) w := by
    intro j hj
    by_cases hieq : i = q.length
    · obtain ⟨w, hw, hadj⟩ := hqall j hj
      refine ⟨w, ?_, hadj⟩
      rw [hieq, List.take_succ_cons, List.take_length]
      exact hw
    · have hilt : i < q.length := lt_of_le_of_ne hiq hieq
      have hnotP : ¬ P (i + 1) :=
        Nat.findGreatest_is_greatest (P := P) (n := q.length) (by dsimp [i]; omega) (by omega)
      by_contra hex
      push Not at hex
      exact hnotP ⟨by omega, j, hj, hex⟩
  exact ⟨q, i, s, ⟨hpref, hqpath, hqAt, hqall, hi2, hiq, hst, hsnon, hmax⟩, hqextra⟩

omit [DecidableEq V] [Fintype V] in
/-- In the same setting, there is an extended path. -/
theorem exists_isExtendedPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    (hc2 : HasCommonNonneighbour G x t p) :
    ∃ (q : List V) (i s : ℕ), IsExtendedPath G z A₀ x t p q i s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨q, i, s, hext, _⟩ := exists_isExtendedPath_subset h hp hc2
  exact ⟨q, i, s, hext⟩

/-- There is a path `P` that satisfies all hypotheses of the result on paths with complete ends for
`X` and `Y`. So `X` and `Y` are disjoint, nonempty, anticonnected and complete to each other, `P` is
a path off `X ∪ Y` of length at least four whose only `X`-complete vertices are its ends, and `P`
shows one of the three patterns of `Y`-complete vertices. -/
@[expose] def HasWheelPath (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ (P : List V) (p₁ pₙ : V),
    Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
    AnticonnectedSet G X ∧ AnticonnectedSet G Y ∧ G.IsCompleteBetween X Y ∧
    IsPathList G P ∧ (∀ v ∈ P, v ∉ X ∧ v ∉ Y) ∧
    4 ≤ pathLength P ∧ P.head? = some p₁ ∧ P.getLast? = some pₙ ∧
    (∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ)) ∧
    ((∀ v ∈ P.take 3, VertexComplete G v Y) ∨
      (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
        VertexComplete G P[j - 1] Y ∧ VertexComplete G P[j] Y ∧
          VertexComplete G P[j + 1] Y ∧ VertexComplete G P[j + 2] Y) ∨
      (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
        VertexComplete G P[j] Y ∧ VertexComplete G P[j + 1] Y ∧
          ¬ VertexComplete G P[j - 1] Y ∧ ¬ VertexComplete G P[j + 2] Y))

end PaperLib.PerfectGraph
end
