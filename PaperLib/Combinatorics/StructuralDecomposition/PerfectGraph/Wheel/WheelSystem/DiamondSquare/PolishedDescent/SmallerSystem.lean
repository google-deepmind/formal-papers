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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.PolishedDescent.Reindexing
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Descent for polished diamonds

This file shows that a polished `Y`-diamond of height `t + 1 ≥ 5` can be replaced by a diamond or
square of height `t − 1`, or by a polished diamond of height `t`. The new hub `Y'` either contains
`Y` or is a set to which `z` is not complete.

## Main results

* `exists_smaller_of_polishedYDiamond`: the smaller system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.5)
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Extending an odd antipath `Q` from `x (t - 1)` to `r ∈ A_{t - 2}` by `q` and `x (t + 1)`
produces an odd antipath of length at least five. -/
private theorem isAntipathFrom_q_Q_xt1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x (t + 1)) (ht4 : 4 ≤ t)
    (hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hxt1noA : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a)
    {q r : V} (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2))
    (hqxt1 : G.Adj q (x (t + 1))) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1))) (hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2))
    (hqr : G.Adj q r) (hrx1 : G.Adj r (x (t - 1)))
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) r) (hQodd : Odd (pathLength Q))
    (hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = r ∨ y ∈ wheelSystemX x (t - 2)) :
    IsAntipathFrom G (q :: (Q ++ [x (t + 1)])) q (x (t + 1)) ∧
      Odd (pathLength (q :: (Q ++ [x (t + 1)]))) ∧
      5 ≤ pathLength (q :: (Q ++ [x (t + 1)])) := by
  have := Fintype.ofFinite V
  classical
  have hqnex1 : q ≠ x (t - 1) := by
    intro h
    have hx1nc := hws.not_vertexComplete (t - 1) (by omega) (by omega)
    rw [show t - 1 - 1 = t - 2 from by omega] at hx1nc
    exact hx1nc (h ▸ hqX2)
  have hqnotQ : q ∉ Q := by
    intro hy
    rcases hQmem q hy with h | h | h
    · exact hqnex1 h
    · exact hqnotA2 (h ▸ hrA2)
    · exact G.irrefl (hqX2 q h)
  have hxt1notQ : x (t + 1) ∉ Q := by
    intro hy
    rcases hQmem _ hy with h | h | ⟨j, hj, he⟩
    · have := hws.inj (t + 1) le_rfl (t - 1) (by omega) h; omega
    · exact x_notMem_wheelSystemA hws le_rfl (h ▸ hrA2)
    · have := hws.inj (t + 1) le_rfl j (by omega) he; omega
  have hP : IsAntipathFrom G (q :: (Q ++ [x (t + 1)])) q (x (t + 1)) := by
    refine isPathFrom_cons_concat (G := Gᶜ) hQ ?_ ?_ ?_ ?_ hqnotQ hxt1notQ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnex1, hqx1⟩
    · rw [SimpleGraph.compl_adj]
      exact ⟨fun h => x_notMem_wheelSystemA hws le_rfl (h ▸ hrA2), fun h => hxt1noA r hrA2 h⟩
    · intro h; exact not_adj_of_adj_compl h hqxt1
    · intro h; exact x_notMem_wheelSystemA hws le_rfl (h.symm ▸ hqA1)
    · intro y hy hyne hc
      refine not_adj_of_adj_compl hc ?_
      rcases hQmem y hy with h | h | h
      · exact absurd h hyne
      · rw [h]; exact hqr
      · exact hqX2 y h
    · intro y hy hyne hc
      refine not_adj_of_adj_compl hc ?_
      rcases hQmem y hy with h | h | ⟨j, hj, rfl⟩
      · rw [h]; exact hxt1X1 (x (t - 1)) (self_mem_wheelSystemX x le_rfl)
      · exact absurd h hyne
      · exact hxt1X1 (x j) ⟨j, by omega, rfl⟩
  have hPlen : pathLength (q :: (Q ++ [x (t + 1)])) = pathLength Q + 2 := by
    rw [pathLength_cons_append_singleton]
    have hpos : 0 < Q.length := path_length_pos hQ.1
    simp only [pathLength]; omega
  have hPodd : Odd (pathLength (q :: (Q ++ [x (t + 1)]))) := by
    rw [hPlen]; obtain ⟨k, hk⟩ := hQodd; exact ⟨k + 1, by omega⟩
  have hQlen3 : 3 ≤ pathLength Q := by
    obtain ⟨k, hk⟩ := hQodd
    by_contra hlt
    exact not_adj_of_adj_compl (isPathFrom_ends_adj_of_length_one (G := Gᶜ) hQ (by omega))
      hrx1.symm
  exact ⟨hP, hPodd, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- If `q` has no neighbour in `A_{t-3}`, then attaching an odd antipath between `x_{t-1}` and
`r` to `q` and `x_{t+1}` yields an odd antipath of length at least five, contradicting `F₅`. -/
private theorem exists_adj_wheelSystemA_sub_three [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht4 : 4 ≤ t)
    (hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hxt1noA : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a)
    {q : V} (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1)) (hzq : ¬ G.Adj z q)
    (hqxt1 : G.Adj q (x (t + 1))) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA2 : ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj q b)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hws_t : IsWheelSystem G z A₀ x t := wheelSystem_truncate hws (by omega) (by omega)
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hxt1noA q h hqxt1.symm
  have hA2conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 2)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA3subA2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  obtain ⟨a0, ha0⟩ := hframe.nonempty
  have ha3 : a0 ∈ wheelSystemA G z A₀ x (t - 3) :=
    subset_wheelSystemA_of_one_le hframe hws (by omega) ha0
  obtain ⟨v, L, w, hLlast, hLA2, hLchain, hqv, hwA3, hLnoq⟩ :=
    exists_attach_chain hA2conn hqnotA2 hA3subA2 ha3 hqA2
  have hwmem : w ∈ v :: L := List.mem_of_mem_getLast? hLlast
  have hWconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ v :: L}) :=
    connectedSet_union hA3conn (connectedSet_setOf_mem_of_isChain hLchain) (Or.inl ⟨w, hwA3, hwmem⟩)
  have hWsub : wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ v :: L} ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro y (hy | hy)
    · exact hA3subA2 hy
    · exact hLA2 y hy
  obtain ⟨r, hrW, hqr, hrx1⟩ := exists_middle_vertex hG hws ht4 hxt1X1 hxt1noA hzq
    hqxt1 hqX2 hqx1 hWconn hWsub ⟨v, Or.inr (by simp), hqv⟩
    (by obtain ⟨a, ha, hadj⟩ := hx1A3; exact ⟨a, Or.inl ha, hadj⟩)
  have hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2) := hWsub hrW
  by_contra hnoq'
  push Not at hnoq'
  have hrnotA3 : r ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hnoq' r h hqr
  have hrv : r = v := by
    have hrL : r ∈ v :: L := hrW.resolve_left hrnotA3
    rcases List.mem_cons.mp hrL with h | h
    · exact h
    · exact absurd hqr (hLnoq r h)
  have hwL : w ∈ L := (List.mem_cons.mp hwmem).resolve_left (fun h => hrnotA3 (hrv ▸ h ▸ hwA3))
  obtain ⟨v2, L2, hL⟩ : ∃ v2 L2, L = v2 :: L2 := by
    cases L with
    | nil => simp at hwL
    | cons b c => exact ⟨b, c, rfl⟩
  have hvv2 : G.Adj v v2 := by have h := hLchain; rw [hL] at h; exact h.rel
  have hv2L : v2 ∈ L := by rw [hL]; simp
  have hTconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L}) :=
    connectedSet_union hA3conn (connectedSet_setOf_mem_of_isChain hLchain.of_cons)
      (Or.inl ⟨w, hwA3, hwL⟩)
  have hTsub : wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L} ⊆
      wheelSystemA G z A₀ x (t - 2) := by
    rintro y (hy | hy)
    · exact hA3subA2 hy
    · exact hLA2 y (List.mem_cons_of_mem _ hy)
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_to_wheelSystemA hws_t ht4 hrA2
  obtain ⟨hQodd, hQmem⟩ :=
    odd_antipath_to_middle_vertex hBerge hws ht4 hzq hqX2 hqx1 hrA2 hqr hQ hQint
  obtain ⟨hP, hPodd, hP5⟩ := isAntipathFrom_q_Q_xt1 hws ht4 hxt1X1 hxt1noA hqA1 hqnotA2 hqxt1
    hqX2 hqx1 hrA2 hqr hrx1 hQ hQodd hQmem
  have hPT : ∀ y ∈ q :: (Q ++ [x (t + 1)]),
      y ∉ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L} := by
    intro y hy
    rcases mem_cons_append_singleton.mp hy with rfl | h | rfl
    · exact fun hc => hqnotA2 (hTsub hc)
    · rcases hQmem y h with rfl | rfl | ⟨j, hj, rfl⟩
      · exact fun hc => x_notMem_wheelSystemA hws (by omega) (hTsub hc)
      · rintro (hc | hc)
        · exact hrnotA3 hc
        · exact hLnoq v (hrv ▸ hc) hqv
      · exact fun hc => x_notMem_wheelSystemA hws (show j ≤ t + 1 by omega) (hTsub hc)
    · exact fun hc => x_notMem_wheelSystemA hws le_rfl (hTsub hc)
  have hintT : ∀ y ∈ interior (q :: (Q ++ [x (t + 1)])),
      ∃ a ∈ wheelSystemA G z A₀ x (t - 3) ∪ {y : V | y ∈ L}, G.Adj y a := by
    intro y hy
    obtain ⟨hyP, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hP).mp hy
    rcases mem_cons_append_singleton.mp hyP with h | h | h
    · exact absurd h hy1
    · rcases hQmem y h with rfl | rfl | ⟨j, hj, rfl⟩
      · obtain ⟨a, ha, hadj⟩ := hx1A3; exact ⟨a, Or.inl ha, hadj⟩
      · exact ⟨v2, Or.inr hv2L, by rw [hrv]; exact hvv2⟩
      · obtain ⟨a, ha, hadj⟩ := exists_nbr_wheelSystemA hframe hws (show j ≤ t + 1 by omega)
          (show 1 ≤ t - 3 by omega) (show j ≤ t - 3 + 1 by omega)
        exact ⟨a, Or.inl ha, hadj⟩
    · exact absurd h hy2
  have hlen3 := antipath_length_three_of_odd hF5 hTconn hP hPodd hqxt1 hPT
    (by rintro a (ha | ha); exacts [hnoq' a ha, hLnoq a ha])
    (fun a ha => hxt1noA a (hTsub ha)) hintT
  omega

omit [DecidableEq V] [Fintype V] in
/-- Avoiding a 5-hole through `z, x_t, q, r, x_{t-1}` forces `x_t` and `x_{t-1}` to be adjacent. -/
private theorem adj_top_prev_of_middle_vertex [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht4 : 4 ≤ t)
    {q r : V} (hzq : ¬ G.Adj z q) (hqne_z : q ≠ z) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqxt : G.Adj q (x t)) (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hrA3 : r ∈ wheelSystemA G z A₀ x (t - 3)) (hqr : G.Adj q r)
    (hrx1 : G.Adj r (x (t - 1))) (hxtr : ¬ G.Adj (x t) r) :
    G.Adj (x t) (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  by_contra hnadj
  have hxtner : x t ≠ r := fun h => x_notMem_wheelSystemA hws (by omega) (h ▸ hrA3)
  have hpath : IsPathFrom G [x t, q, r] (x t) r :=
    isPathFrom_triple hqxt.symm hqr hxtr hxtner
  have hznotp : z ∉ [x t, q, r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    exact ⟨fun h => (hws.notMem_and_ne t (by omega)).2 h.symm, hqne_z.symm,
      fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h.symm ▸ hrA3)⟩
  have hx1notp : x (t - 1) ∉ [x t, q, r] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hws.inj (t - 1) (by omega) t (by omega) h; omega
    · exact x_notMem_wheelSystemA hws (by omega) (h ▸ hqA1)
    · exact x_notMem_wheelSystemA hws (by omega) (h ▸ hrA3)
  have hhole5 : IsHoleList G (x (t - 1) :: z :: [x t, q, r]) := by
    refine isHoleList_of_path_add_two_vertices hpath (by norm_num [pathLength])
      (hws.adj t (by omega)) hrx1.symm (hws.adj (t - 1) (by omega))
      hznotp hx1notp (fun h => wheelSystemA_no_nbr hrA3 h) (fun h => hnadj h.symm) ?_ ?_
    · intro y hy
      have hyq : y = q := by simpa [interior] using hy
      rw [hyq]; exact hzq
    · intro y hy
      have hyq : y = q := by simpa [interior] using hy
      rw [hyq]; exact fun h => hqx1 h.symm
  have hev := hBerge.even_of_isHoleList hhole5
  rw [holeLength_cons_cons z (x (t - 1)) (by simp)] at hev
  rw [show pathLength [x t, q, r] = 2 from rfl] at hev
  obtain ⟨k, hk⟩ := hev; omega

omit [DecidableEq V] [Fintype V] in
/-- Adding `x (t + 1)` to the hub `Y` of a polished `Y`-diamond gives an anticonnected hub for the
truncated wheel system of height `t`. -/
private theorem extended_hub_of_polishedYDiamond [Finite V] {G : SimpleGraph V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z) (hYne : Y.Nonempty)
    (hpol : IsPolishedYDiamond G z A₀ x (t + 1) Y) :
    let Y₂ := Y ∪ {x (t + 1)}
    Y₂.Nonempty ∧ AnticonnectedSet G Y₂ ∧ (∀ y ∈ Y₂, y ∉ A₀ ∧ y ≠ z) ∧
      z ∉ Y₂ ∧ (∀ i ≤ t, x i ∉ Y₂) ∧ (∀ i < t, VertexComplete G (x i) Y₂) ∧
      ¬ VertexComplete G (x t) Y₂ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, hYanti', ⟨hzY, hxY⟩, hVC, hnVC, -, hxt1X1, -⟩ := id hpol.isYDiamond
  have hnadj1t : ¬ G.Adj (x (t + 1)) (x t) := ydiamond_top_nonadj hpol.isYDiamond
  refine ⟨hYne.mono Set.subset_union_left,
    anticonnectedSet_union_singleton_of_not_complete hYanti' (hxY (t + 1) le_rfl) hnVC,
    ?_, ?_, ?_, ?_, fun h => hnadj1t (h (x (t + 1)) (Or.inr rfl)).symm⟩
  · rintro y (hy | hy)
    · exact hYsub y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hws.notMem_and_ne (t + 1) le_rfl
  · rintro (h | h)
    · exact hzY h
    · rw [Set.mem_singleton_iff] at h; exact (hws.notMem_and_ne (t + 1) le_rfl).2 h.symm
  · rintro i hi (h | h)
    · exact hxY i (by omega) h
    · rw [Set.mem_singleton_iff] at h
      have := hws.inj i (by omega) (t + 1) le_rfl h; omega
  · rintro i hi y (hy | hy)
    · exact hVC i (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact (hxt1X1 (x i) ⟨i, by omega, rfl⟩).symm

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, let `Y` be a nonempty anticonnected set avoiding
`A₀ ∪ {z}`, and let `x₀, …, x_{t+1}` be a polished `Y`-diamond with `t + 1 ≥ 5`. Then there is a
nonempty anticonnected set `Y'` avoiding `A₀ ∪ {z}`, with `Y ⊆ Y'` or `z` not `Y'`-complete, such
that there is a `Y'`-diamond or `Y'`-square of height `t − 1` or a polished `Y'`-diamond of height
`t`. This is statement 20.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_smaller_of_polishedYDiamond [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) (hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (x : ℕ → V) (t : ℕ) (hpol : IsPolishedYDiamond G z A₀ x (t + 1) Y)
    (ht : 5 ≤ t + 1) :
    ∃ Y' : Set V, Y'.Nonempty ∧ AnticonnectedSet G Y' ∧
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) ∧
      (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  have key : ∀ Y' : Set V, Y'.Nonempty → AnticonnectedSet G Y' →
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) → (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') →
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) → False :=
    fun Y' h1 h2 h3 h4 h5 => hcon ⟨Y', h1, h2, h3, h4, h5⟩
  have ht4 : 4 ≤ t := by omega
  obtain ⟨hws, _, _, ⟨hzY, hxY⟩, hVC, hnVC, -, hxt1X1, -⟩ := id hpol.isYDiamond
  have hxtXn : ¬ VertexComplete G (x t) (wheelSystemX x (t - 2)) := hpol.not_vertexComplete
  have hxt1noA : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a := hpol.not_adj
  have hxtA2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) a := hpol.exists_adj
  obtain ⟨q, hqA1, hqxt1, hqxt, bq, hbqA2, hqbq⟩ := hpol.exists_common_adj
  have hnadj1t : ¬ G.Adj (x (t + 1)) (x t) := ydiamond_top_nonadj hpol.isYDiamond
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hws_t : IsWheelSystem G z A₀ x t := wheelSystem_truncate hws (by omega) (by omega)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA1
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hxt1noA q h hqxt1.symm
  have hqX2 : VertexComplete G q (wheelSystemX x (t - 2)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega) hzq hqnotA2 ⟨bq, hbqA2, hqbq⟩
  have hqx1 : ¬ G.Adj q (x (t - 1)) := by
    intro hadj
    refine wheelSystemA_no_complete hqA1 ?_
    rintro w ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j (t - 1) with h | h
    · exact hqX2 (x j) ⟨j, by omega, rfl⟩
    · rw [show j = t - 1 from by omega]; exact hadj
  have hqne_z : q ≠ z := fun h =>
    z_notMem_wheelSystemA_of_le hws (show t - 1 ≤ t + 1 by omega) (h ▸ hqA1)
  have hqA₀ : q ∉ A₀ := by
    intro h
    have ⟨_, _, hA₀nc⟩ := hws.start
    refine hA₀nc q h ?_
    rintro w (rfl | hw)
    · exact hqX2 (x 0) ⟨0, by omega, rfl⟩
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact hqX2 (x 1) ⟨1, by omega, rfl⟩
  have hQanti : AnticonnectedSet G ({q} : Set V) := connectedSet_singleton Gᶜ q
  have hQsub : ∀ y ∈ ({q} : Set V), y ∉ A₀ ∧ y ≠ z := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hqA₀, hqne_z⟩
  have hQzn : ¬ VertexComplete G z ({q} : Set V) := fun h => hzq (h q rfl)
  have hQne : ({q} : Set V).Nonempty := ⟨q, rfl⟩
  have hA3subA2 : wheelSystemA G z A₀ x (t - 3) ⊆ wheelSystemA G z A₀ x (t - 2) :=
    wheelSystemA_mono (by omega)
  have hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := by
    by_contra hno3'
    push Not at hno3'
    have hx1A2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x (t - 1)) a :=
      exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
    obtain ⟨r, hrA2, hqr, hrx1⟩ := exists_middle_vertex hG hws ht4 hxt1X1 hxt1noA hzq
      hqxt1 hqX2 hqx1 (connectedSet_wheelSystemA hframe.nonempty) subset_rfl ⟨bq, hbqA2, hqbq⟩ hx1A2
    exact key {q} hQne hQanti hQsub (Or.inr hQzn) (Or.inr (Or.inl
      ⟨x, isYSquare_singleton_of_middle_vertex hG hframe hws ht4 hzq hqA1 hqX2 hqx1 hno3'
        hrA2 hqr hrx1⟩))
  have hqA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a :=
    exists_adj_wheelSystemA_sub_three hG hframe hws ht4 hxt1X1 hxt1noA hqA1 hzq hqxt1 hqX2 hqx1
      ⟨bq, hbqA2, hqbq⟩ hx1A3
  obtain ⟨r₂, hr₂A3, hqr₂, hr₂x1⟩ := exists_middle_vertex hG hws ht4 hxt1X1 hxt1noA hzq
    hqxt1 hqX2 hqx1 (connectedSet_wheelSystemA hframe.nonempty) hA3subA2 hqA3 hx1A3
  have hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)) := by
    intro hcomp
    refine key {q} hQne hQanti hQsub (Or.inr hQzn) (Or.inl ⟨x, ?_⟩)
    refine ⟨wheelSystem_truncate hws (by omega) (by omega),
      hQne, hQanti, ⟨fun h => hqne_z (Set.mem_singleton_iff.mp h).symm, ?_⟩, ?_,
      fun hcc => hqx1 (hcc q rfl).symm, by omega, ?_, ?_⟩
    · intro i hi h
      exact x_notMem_wheelSystemA hws (show i ≤ t + 1 by omega)
        ((Set.mem_singleton_iff.mp h) ▸ hqA1)
    · intro i hi y hy; rw [Set.mem_singleton_iff.mp hy]
      exact (hqX2 (x i) ⟨i, by omega, rfl⟩).symm
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact hcomp
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact hx1A3
  obtain ⟨hY2ne, hY2anti, hY2sub, hzY2, hxY2, hVC2, hnVC2⟩ :=
    extended_hub_of_polishedYDiamond hYsub hYne hpol
  have hxtnoA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a := by
    intro a ha hadj
    by_cases hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))
    · obtain ⟨x', hx'⟩ := exists_yDiamond_drop hframe hws_t ht4 hY2ne hY2anti hzY2 hxY2
        (fun i hi => hVC2 i (by omega)) hnVC2 hxtXn hxtA2 hxtX3 ⟨a, ha, hadj⟩
      exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
        (Or.inl ⟨x', hx'⟩)
    · obtain ⟨x', hx'⟩ := exists_polishedYDiamond_shift hframe hws ht4 hYne hYanti hzY hxY hVC
        hnVC hxt1X1 hnadj1t (fun a' ha' => hxt1noA a' (hA3subA2 ha')) hx1A3 hx1X3
        ⟨a, ha, hadj⟩ hxtX3 hzq hqxt1 hqxt hqx1 hqA3
      exact key Y hYne hYanti hYsub (Or.inl subset_rfl) (Or.inr (Or.inr ⟨x', hx'⟩))
  have hxtx1 : G.Adj (x t) (x (t - 1)) :=
    adj_top_prev_of_middle_vertex hBerge hws ht4 hzq hqne_z hqA1 hqxt hqx1 hr₂A3 hqr₂ hr₂x1
      (hxtnoA3 r₂ hr₂A3)
  by_cases hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))
  · obtain ⟨x', hx'⟩ := exists_polishedYDiamond_reindex hframe hws_t ht4 hY2ne hY2anti hzY2
      hxY2 hVC2 hnVC2 hxtx1 hxtnoA3 hzq hqxt hqA1 hqX2 hqx1 hqA3 hx1A3 hx1X3 hxtX3
    exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
      (Or.inr (Or.inr ⟨x', hx'⟩))
  · obtain ⟨x', hx'⟩ := exists_ySquare_reindex hframe hws_t ht4 hY2ne hY2anti hzY2 hxY2 hVC2
      hnVC2 hxtx1 hxtnoA3 hzq hqxt hqx1 hqA3 hx1A3 hx1X3 hxtX3
    exact key (Y ∪ {x (t + 1)}) hY2ne hY2anti hY2sub (Or.inl Set.subset_union_left)
      (Or.inr (Or.inl ⟨x', hx'⟩))

end PaperLib.PerfectGraph
