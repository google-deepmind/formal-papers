/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Position.Hull

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# The Erdős–Szekeres Cups-Caps Theorem and Planar Join Construction

This module proves in Lean with standard axioms the Erdős–Szekeres (1935) cups-caps theorem and
the planar geometric join construction producing sharp cap-cup-free configurations and
Erdős–Tuza–Valtr (1996) lower-bound sets:

1. **The Erdős–Szekeres cups-caps theorem**:
   `EuclideanSpace.erdos_szekeres_cups_caps` shows that for all `a, b ≥ 2`, every planar
   `x`-distinct general-position set `P` with `Nat.choose (a + b - 4) (a - 2) < P.card` contains
   either a planar `a`-cap or a planar `b`-cup.
2. **Planar geometric join and cap-cup classification**:
   `EuclideanSpace.exists_planarJoin`, `EuclideanSpace.IsPlanarCap.planarJoin_cases`,
   `EuclideanSpace.IsPlanarCup.planarJoin_cases`, and
   `EuclideanSpace.planarJoin_avoids_nGon_cap_cup` construct the scaled-and-shifted geometric join
   and prove preservation of `(n, a, b)`-freeness.
3. **Sharp cap-cup-free and Erdős–Tuza–Valtr lower-bound configurations**:
   `EuclideanSpace.exists_planar_no_cap_no_cup` constructs `E_{a, b}` of cardinality
   `Nat.choose (a + b - 4) (a - 2)` avoiding `a`-caps and `b`-cups, and
   `EuclideanSpace.exists_planar_no_nGon_cap_cup` constructs `S_{n, a, b}` of cardinality
   `∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i` avoiding convex `n`-gons, `a`-caps,
   and `b`-cups (yielding `2^(n - 2)` on `a = b = n ≥ 3` via
   `EuclideanSpace.exists_planar_no_nGon`).

## Main declarations

* `EuclideanSpace.erdos_szekeres_cups_caps`
* `EuclideanSpace.exists_planarJoin`
* `EuclideanSpace.IsPlanarCap.planarJoin_cases`, `EuclideanSpace.IsPlanarCup.planarJoin_cases`
* `EuclideanSpace.planarJoin_avoids_nGon_cap_cup`
* `EuclideanSpace.exists_planar_no_cap_no_cup`
* `EuclideanSpace.exists_planar_no_nGon_cap_cup`
* `EuclideanSpace.exists_planar_no_nGon`

## References

* Jineon Baek, *On the Erd\H{o}s-Tuza-Valtr Conjecture*, arXiv:2206.04260 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open Finset PaperLib.EuclideanSpace

section ErdosSzekeresCupsCaps

private lemma hasPlanarCap_two_of_isPlanarGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsPlanarGeneralPosition P)
    (hcard : 2 ≤ P.card) :
    HasPlanarCap 2 P := by
  classical
  obtain ⟨A, hAP, hAcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨A, hAP, isPlanarCap_of_card_le_two hAcard (by omega)
    (hP.2.mono (Finset.coe_subset.mpr hAP))⟩

private lemma hasPlanarCup_two_of_isPlanarGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsPlanarGeneralPosition P)
    (hcard : 2 ≤ P.card) :
    HasPlanarCup 2 P := by
  classical
  obtain ⟨B, hBP, hBcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨B, hBP, isPlanarCup_of_card_le_two hBcard (by omega)
    (hP.2.mono (Finset.coe_subset.mpr hBP))⟩

private lemma isPlanarCap_insert_right_of_slope_lt
    {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p_last q_next : EuclideanSpace ℝ (Fin 2)}
    (hA : IsPlanarCap a A)
    (hlast : p_last ∈ A)
    (hmaxA : ∀ p ∈ A, p 0 ≤ p_last 0)
    (hq_gt : p_last 0 < q_next 0)
    (hsecond : ∃ p_prev ∈ A, p_prev 0 < p_last 0 ∧
      (∀ w ∈ A, ¬ (p_prev 0 < w 0 ∧ w 0 < p_last 0)) ∧
      planarSlope p_last q_next < planarSlope p_prev p_last) :
    IsPlanarCap (a + 1) (insert q_next A) := by
  classical
  have hinjA := hA.injOn_coord_zero
  have hq_notA : q_next ∉ A := fun hqA ↦ (hmaxA q_next hqA).not_gt hq_gt
  have hcard' : (insert q_next A).card = a + 1 := by
    rw [Finset.card_insert_of_notMem hq_notA, hA.1]
  have hinj' : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      ((insert q_next A : Finset _) : Set _) := by
    intro u hu v hv huv0
    dsimp only at huv0
    simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    · rfl
    · exfalso; linarith [hmaxA v hvA, hq_gt]
    · exfalso; linarith [hmaxA u huA, hq_gt]
    · exact hinjA huA hvA huv0
  rw [isPlanarCap_iff_consecutive_planarSlope]
  refine ⟨hcard', hinj', fun p hp q hq r hr hpq hqr hadj1 hadj2 ↦ ?_⟩
  simp only [Finset.mem_insert] at hp hq hr
  rcases hr with rfl | hrA
  · have hqA : q ∈ A := by
      rcases hq with rfl | hqA
      · exfalso; exact hqr.ne rfl
      · exact hqA
    have hpA : p ∈ A := by
      rcases hp with rfl | hpA
      · exfalso; linarith [hpq.trans hqr]
      · exact hpA
    have hq_eq_last : q = p_last := by
      by_contra hne
      have hlt : q 0 < p_last 0 := lt_of_le_of_ne (hmaxA q hqA) fun heq ↦
        hne (hinjA hqA hlast heq)
      exact hadj2 p_last (Finset.mem_insert_of_mem hlast) ⟨hlt, hq_gt⟩
    rw [hq_eq_last] at hpq hqr hadj1 ⊢
    rcases hsecond with ⟨p_prev, hp_prevA, hp_prev_lt, hp_prev_adj, hslope⟩
    have hp_eq_prev : p = p_prev := by
      by_contra hne
      have hne0 : p 0 ≠ p_prev 0 := fun heq ↦ hne (hinjA hpA hp_prevA heq)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hadj1 p_prev (Finset.mem_insert_of_mem hp_prevA) ⟨hlt, hp_prev_lt⟩
      · exact hp_prev_adj p hpA ⟨hgt, hpq⟩
    rw [hp_eq_prev]
    exact hslope
  · have hqA : q ∈ A := by
      rcases hq with rfl | hqA
      · exfalso; linarith [hmaxA r hrA, hqr]
      · exact hqA
    have hpA : p ∈ A := by
      rcases hp with rfl | hpA
      · exfalso; linarith [hmaxA q hqA, hpq]
      · exact hpA
    exact (isPlanarCap_iff_planarSlope.mp hA).2.2 hpA hqA hrA hpq hqr

private lemma isPlanarCup_insert_left_of_slope_lt
    {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q_first p_prev : EuclideanSpace ℝ (Fin 2)}
    (hB : IsPlanarCup b B)
    (hfirst : q_first ∈ B)
    (hminB : ∀ q ∈ B, q_first 0 ≤ q 0)
    (hp_lt : p_prev 0 < q_first 0)
    (hsecond : ∃ q_next ∈ B, q_first 0 < q_next 0 ∧
      (∀ w ∈ B, ¬ (q_first 0 < w 0 ∧ w 0 < q_next 0)) ∧
      planarSlope p_prev q_first < planarSlope q_first q_next) :
    IsPlanarCup (b + 1) (insert p_prev B) := by
  classical
  have hinjB := hB.injOn_coord_zero
  have hp_notB : p_prev ∉ B := fun hpB ↦ (hminB p_prev hpB).not_gt hp_lt
  have hcard' : (insert p_prev B).card = b + 1 := by
    rw [Finset.card_insert_of_notMem hp_notB, hB.1]
  have hinj' : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      ((insert p_prev B : Finset _) : Set _) := by
    intro u hu v hv huv0
    dsimp only at huv0
    simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | huB <;> rcases hv with rfl | hvB
    · rfl
    · exfalso; linarith [hminB v hvB, hp_lt]
    · exfalso; linarith [hminB u huB, hp_lt]
    · exact hinjB huB hvB huv0
  rw [isPlanarCup_iff_consecutive_planarSlope]
  refine ⟨hcard', hinj', fun p hp q hq r hr hpq hqr hadj1 hadj2 ↦ ?_⟩
  simp only [Finset.mem_insert] at hp hq hr
  rcases hp with rfl | hpB
  · have hqB : q ∈ B := by
      rcases hq with rfl | hqB
      · exfalso; exact hpq.ne rfl
      · exact hqB
    have hrB : r ∈ B := by
      rcases hr with rfl | hrB
      · exfalso; linarith [hpq.trans hqr]
      · exact hrB
    have hq_eq_first : q = q_first := by
      by_contra hne
      have hgt : q_first 0 < q 0 := lt_of_le_of_ne (hminB q hqB) fun heq ↦
        hne (hinjB hqB hfirst heq.symm)
      exact hadj1 q_first (Finset.mem_insert_of_mem hfirst) ⟨hp_lt, hgt⟩
    rw [hq_eq_first] at hpq hqr hadj2 ⊢
    rcases hsecond with ⟨q_next, hq_nextB, hq_next_gt, hq_next_adj, hslope⟩
    have hr_eq_next : r = q_next := by
      by_contra hne
      have hne0 : q_next 0 ≠ r 0 := fun heq ↦ hne (hinjB hrB hq_nextB heq.symm)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hadj2 q_next (Finset.mem_insert_of_mem hq_nextB) ⟨hq_next_gt, hlt⟩
      · exact hq_next_adj r hrB ⟨hqr, hgt⟩
    rw [hr_eq_next]
    exact hslope
  · have hqB : q ∈ B := by
      rcases hq with rfl | hqB
      · exfalso; linarith [hminB p hpB, hpq]
      · exact hqB
    have hrB : r ∈ B := by
      rcases hr with rfl | hrB
      · exfalso; linarith [hminB q hqB, hqr]
      · exact hrB
    exact (isPlanarCup_iff_planarSlope.mp hB).2.2 hpB hqB hrB hpq hqr

private lemma exists_second_last_in_cap {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPlanarCap a A) (ha2 : 2 ≤ a) {p_last : EuclideanSpace ℝ (Fin 2)}
    (hlast : p_last ∈ A) (hmaxA : ∀ p ∈ A, p 0 ≤ p_last 0) :
    ∃ p_prev ∈ A, p_prev 0 < p_last 0 ∧
      ∀ w ∈ A, ¬ (p_prev 0 < w 0 ∧ w 0 < p_last 0) := by
  classical
  let A' := A.erase p_last
  have hA'ne : A'.Nonempty := by
    have hcard' : 1 ≤ A'.card := by
      rw [Finset.card_erase_of_mem hlast, hA.1]
      omega
    exact Finset.card_pos.mp hcard'
  let X' := A'.image (fun p ↦ p 0)
  have hX'ne : X'.Nonempty := hA'ne.image _
  obtain ⟨p_prev, hp_prevA', hp_prev_eq⟩ := Finset.mem_image.mp (Finset.max'_mem X' hX'ne)
  have hp_prevA : p_prev ∈ A := Finset.mem_of_mem_erase hp_prevA'
  have hp_prev_ne : p_prev ≠ p_last := (Finset.mem_erase.mp hp_prevA').1
  have hp_prev_lt : p_prev 0 < p_last 0 :=
    lt_of_le_of_ne (hmaxA p_prev hp_prevA) fun heq ↦
      hp_prev_ne (hA.injOn_coord_zero hp_prevA hlast heq)
  refine ⟨p_prev, hp_prevA, hp_prev_lt, fun w hw ⟨hw1, hw2⟩ ↦ ?_⟩
  have hw_ne : w ≠ p_last := fun h ↦ hw2.ne (congr_arg (fun z ↦ z 0) h)
  have hwA' : w ∈ A' := Finset.mem_erase.mpr ⟨hw_ne, hw⟩
  have hle : w 0 ≤ p_prev 0 := by
    rw [hp_prev_eq]
    exact Finset.le_max' X' (w 0) (Finset.mem_image.mpr ⟨w, hwA', rfl⟩)
  linarith

private lemma exists_second_first_in_cup {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : IsPlanarCup b B) (hb2 : 2 ≤ b) {q_first : EuclideanSpace ℝ (Fin 2)}
    (hfirst : q_first ∈ B) (hminB : ∀ q ∈ B, q_first 0 ≤ q 0) :
    ∃ q_next ∈ B, q_first 0 < q_next 0 ∧
      ∀ w ∈ B, ¬ (q_first 0 < w 0 ∧ w 0 < q_next 0) := by
  classical
  let B' := B.erase q_first
  have hB'ne : B'.Nonempty := by
    have hcard' : 1 ≤ B'.card := by
      rw [Finset.card_erase_of_mem hfirst, hB.1]
      omega
    exact Finset.card_pos.mp hcard'
  let X' := B'.image (fun q ↦ q 0)
  have hX'ne : X'.Nonempty := hB'ne.image _
  obtain ⟨q_next, hq_nextB', hq_next_eq⟩ := Finset.mem_image.mp (Finset.min'_mem X' hX'ne)
  have hq_nextB : q_next ∈ B := Finset.mem_of_mem_erase hq_nextB'
  have hq_next_ne : q_next ≠ q_first := (Finset.mem_erase.mp hq_nextB').1
  have hq_next_gt : q_first 0 < q_next 0 :=
    lt_of_le_of_ne (hminB q_next hq_nextB) fun heq ↦
      hq_next_ne (hB.injOn_coord_zero hq_nextB hfirst heq.symm)
  refine ⟨q_next, hq_nextB, hq_next_gt, fun w hw ⟨hw1, hw2⟩ ↦ ?_⟩
  have hw_ne : w ≠ q_first := fun h ↦ hw1.ne' (congr_arg (fun z ↦ z 0) h)
  have hwB' : w ∈ B' := Finset.mem_erase.mpr ⟨hw_ne, hw⟩
  have hge : q_next 0 ≤ w 0 := by
    rw [hq_next_eq]
    exact Finset.min'_le X' (w 0) (Finset.mem_image.mpr ⟨w, hwB', rfl⟩)
  linarith

private lemma erdos_szekeres_cups_caps_aux :
    ∀ s : ℕ, ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = s →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition P →
        Nat.choose (a + b - 4) (a - 2) < P.card →
        HasPlanarCap a P ∨ HasPlanarCup b P := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha2 hb2 hab P hP hcard
    by_cases ha_eq2 : a = 2
    · subst ha_eq2
      have hch : Nat.choose (2 + b - 4) (2 - 2) = 1 := by simp
      rw [hch] at hcard
      exact Or.inl (hasPlanarCap_two_of_isPlanarGeneralPosition hP hcard)
    by_cases hb_eq2 : b = 2
    · subst hb_eq2
      have hch : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
        have hsub : a + 2 - 4 = a - 2 := by omega
        rw [hsub, Nat.choose_self]
      rw [hch] at hcard
      exact Or.inr (hasPlanarCup_two_of_isPlanarGeneralPosition hP hcard)
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    by_cases hcap : HasPlanarCap a P
    · exact Or.inl hcap
    right
    let R : Finset (EuclideanSpace ℝ (Fin 2)) := P.filter fun q ↦
      ∃ A ⊆ P, IsPlanarCap (a - 1) A ∧ q ∈ A ∧ ∀ p ∈ A, p 0 ≤ q 0
    have hRP : R ⊆ P := Finset.filter_subset _ P
    have hRgp : IsPlanarGeneralPosition R := hP.subset hRP
    have hPdiff_gp : IsPlanarGeneralPosition (P \ R) :=
      hP.subset Finset.sdiff_subset
    have hPdiff_no_cap : ¬ HasPlanarCap (a - 1) (P \ R) := by
      rintro ⟨A, hAPdiff, hAcap⟩
      have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hAcap.1]; omega)
      let X := A.image (fun p ↦ p 0)
      have hXne : X.Nonempty := hAne.image _
      obtain ⟨q, hqA, hq_eq⟩ := Finset.mem_image.mp (Finset.max'_mem X hXne)
      have hqPdiff : q ∈ P \ R := hAPdiff hqA
      have hqP : q ∈ P := (Finset.mem_sdiff.mp hqPdiff).1
      have hqR : q ∈ R := Finset.mem_filter.mpr
        ⟨hqP, A, hAPdiff.trans Finset.sdiff_subset, hAcap, hqA, fun p hp ↦ by
          rw [hq_eq]
          exact Finset.le_max' X (p 0) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
      exact (Finset.mem_sdiff.mp hqPdiff).2 hqR
    have hpascal : Nat.choose (a + b - 4) (a - 2) =
        Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) +
          Nat.choose (a + (b - 1) - 4) (a - 2) := by
      have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
      have h2 : a - 2 = (a - 3) + 1 := by omega
      have h3 : (a - 1) + b - 4 = a + b - 5 := by omega
      have h4 : (a - 1) - 2 = a - 3 := by omega
      have h5 : a + (b - 1) - 4 = a + b - 5 := by omega
      rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ]
    by_cases hPdiff_gt : Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) < (P \ R).card
    · have ih1 := ih (a - 1 + b) (by omega) (a - 1) b (by omega) hb2 rfl
        (P \ R) hPdiff_gp hPdiff_gt
      rcases ih1 with hcap' | ⟨B, hBPdiff, hBcup⟩
      · exact False.elim (hPdiff_no_cap hcap')
      · exact ⟨B, hBPdiff.trans Finset.sdiff_subset, hBcup⟩
    · have hPdiff_le : (P \ R).card ≤ Nat.choose ((a - 1) + b - 4) ((a - 1) - 2) :=
        Nat.le_of_not_lt hPdiff_gt
      have hcard_split : (P \ R).card + R.card = P.card := by
        rw [Finset.card_sdiff_add_card_eq_card hRP]
      have hR_gt : Nat.choose (a + (b - 1) - 4) (a - 2) < R.card := by omega
      have hR_no_cap : ¬ HasPlanarCap a R := by
        rintro ⟨A, hAR, hAcap⟩
        exact hcap ⟨A, hAR.trans hRP, hAcap⟩
      have ih2 := ih (a + (b - 1)) (by omega) a (b - 1) ha2 (by omega) rfl R hRgp hR_gt
      rcases ih2 with hcap' | ⟨B, hBR, hBcup⟩
      · exact False.elim (hR_no_cap hcap')
      · have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hBcup.1]; omega)
        let XB := B.image (fun q ↦ q 0)
        have hXBne : XB.Nonempty := hBne.image _
        obtain ⟨q₁, hq₁B, hq₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem XB hXBne)
        have hminB : ∀ q ∈ B, q₁ 0 ≤ q 0 := fun q hq ↦ by
          rw [hq₁_eq]
          exact Finset.min'_le XB (q 0) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
        obtain ⟨q₂, hq₂B, hq₁₂, hq₂_adj⟩ :=
          exists_second_first_in_cup hBcup (by omega) hq₁B hminB
        have hq₁R : q₁ ∈ R := hBR hq₁B
        rcases (Finset.mem_filter.mp hq₁R).2 with ⟨A, hAP, hAcap, hq₁A, hmaxA⟩
        obtain ⟨p_prev, hp_prevA, hp_prev_lt, hp_prev_adj⟩ :=
          exists_second_last_in_cap hAcap (by omega) hq₁A hmaxA
        have hp_prevP : p_prev ∈ P := hAP hp_prevA
        have hq₁P : q₁ ∈ P := hRP hq₁R
        have hq₂P : q₂ ∈ P := hRP (hBR hq₂B)
        have hsl_ne : planarSlope p_prev q₁ ≠ planarSlope q₁ q₂ := by
          have hsP : ({p_prev, q₁, q₂} : Finset _) ⊆ P := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have haf := isInGeneralPositionSet_iff.mp hP.1 ({p_prev, q₁, q₂} : Finset _) hsP
            Finset.card_le_three
          let emb : Fin 3 ↪ ({p_prev, q₁, q₂} : Finset _) :=
            ⟨![⟨p_prev, by simp⟩, ⟨q₁, by simp⟩, ⟨q₂, by simp⟩], by
              intro i j hij
              fin_cases i <;> fin_cases j
              · rfl
              · exfalso; exact hp_prev_lt.ne (congr_arg (fun z : ({p_prev, q₁, q₂} : Finset _) ↦
                  (z.val : EuclideanSpace ℝ (Fin 2)) 0) hij)
              · exfalso; exact (hp_prev_lt.trans hq₁₂).ne (congr_arg
                  (fun z : ({p_prev, q₁, q₂} : Finset _) ↦ (z.val : EuclideanSpace ℝ
                      (Fin 2)) 0) hij)
              · exfalso; exact hp_prev_lt.ne' (congr_arg (fun z : ({p_prev, q₁, q₂} : Finset _) ↦
                  (z.val : EuclideanSpace ℝ (Fin 2)) 0) hij)
              · rfl
              · exfalso; exact hq₁₂.ne (congr_arg (fun z : ({p_prev, q₁, q₂} : Finset _) ↦
                  (z.val : EuclideanSpace ℝ (Fin 2)) 0) hij)
              · exfalso; exact (hp_prev_lt.trans hq₁₂).ne' (congr_arg
                  (fun z : ({p_prev, q₁, q₂} : Finset _) ↦ (z.val : EuclideanSpace ℝ
                      (Fin 2)) 0) hij)
              · exfalso; exact hq₁₂.ne' (congr_arg (fun z : ({p_prev, q₁, q₂} : Finset _) ↦
                  (z.val : EuclideanSpace ℝ (Fin 2)) 0) hij)
              · rfl⟩
          have haf3 : AffineIndependent ℝ ![p_prev, q₁, q₂] := by
            have hcomp : ((↑) : ({p_prev, q₁, q₂} : Finset _) → EuclideanSpace ℝ (Fin 2)) ∘ emb =
                ![p_prev, q₁, q₂] := by
              ext i k; fin_cases i <;> rfl
            simpa [hcomp] using haf.comp_embedding emb
          exact (affineIndependent_three_iff_planarSlope_ne hp_prev_lt hq₁₂).mp haf3
        rcases lt_or_gt_of_ne hsl_ne with hlt_sl | hgt_sl
        · refine ⟨insert p_prev B, Finset.insert_subset hp_prevP (hBR.trans hRP), ?_⟩
          have hb_eq : (b - 1) + 1 = b := by omega
          rw [← hb_eq]
          exact isPlanarCup_insert_left_of_slope_lt hBcup hq₁B hminB hp_prev_lt
            ⟨q₂, hq₂B, hq₁₂, hq₂_adj, hlt_sl⟩
        · exfalso
          refine hcap ⟨insert q₂ A, Finset.insert_subset hq₂P hAP, ?_⟩
          have ha_eq : (a - 1) + 1 = a := by omega
          rw [← ha_eq]
          exact isPlanarCap_insert_right_of_slope_lt hAcap hq₁A hmaxA hq₁₂
            ⟨p_prev, hp_prevA, hp_prev_lt, hp_prev_adj, hgt_sl⟩

/-- **Erdős–Szekeres Cups-Caps Theorem**:
for all `a, b ≥ 2`, every planar `x`-distinct general-position set `P` satisfying
`Nat.choose (a + b - 4) (a - 2) < P.card` contains either a planar `a`-cap or a planar `b`-cup. -/
theorem erdos_szekeres_cups_caps {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsPlanarGeneralPosition P)
    (hcard : Nat.choose (a + b - 4) (a - 2) < P.card) :
    HasPlanarCap a P ∨ HasPlanarCup b P :=
  erdos_szekeres_cups_caps_aux (a + b) a b ha hb rfl P hP hcard

end ErdosSzekeresCupsCaps


section PlanarJoinAndLowerBounds

private noncomputable def planarScaleTransEquiv (δ H dx : ℝ) (hδ : δ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![dx + δ * p 0, H + δ * p 1]
  invFun p := WithLp.toLp 2 ![(p 0 - dx) / δ, (p 1 - H) / δ]
  left_inv p := by
    ext i
    fin_cases i <;> dsimp <;> field_simp [hδ] <;> ring
  right_inv p := by
    ext i
    fin_cases i <;> dsimp <;> field_simp [hδ] <;> ring
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 ![δ * v 0, δ * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦ WithLp.toLp 2 ![v 0 / δ, v 1 / δ]
      left_inv := fun v ↦ by ext i; fin_cases i <;> dsimp <;> field_simp [hδ]
      right_inv := fun v ↦ by ext i; fin_cases i <;> dsimp <;> field_simp [hδ] }
  map_vadd' p v := by
    ext i
    fin_cases i <;> dsimp <;> ring

@[simp]
private lemma planarScaleTransEquiv_apply_zero (δ H dx : ℝ) (hδ : δ ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarScaleTransEquiv δ H dx hδ p 0 = dx + δ * p 0 :=
  rfl

@[simp]
private lemma planarScaleTransEquiv_apply_one (δ H dx : ℝ) (hδ : δ ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarScaleTransEquiv δ H dx hδ p 1 = H + δ * p 1 :=
  rfl

private lemma planarSlope_scaleTrans (δ H dx : ℝ) (hδ : δ ≠ 0)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (planarScaleTransEquiv δ H dx hδ p) (planarScaleTransEquiv δ H dx hδ q) =
      planarSlope p q := by
  rw [planarSlope_def, planarSlope_def,
    planarScaleTransEquiv_apply_one, planarScaleTransEquiv_apply_one,
    planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
  have h1 : H + δ * q 1 - (H + δ * p 1) = δ * (q 1 - p 1) := by ring
  have h0 : dx + δ * q 0 - (dx + δ * p 0) = δ * (q 0 - p 0) := by ring
  rw [h1, h0, mul_div_mul_left _ _ hδ]

private lemma isPlanarCap_scaleTrans_iff {k : ℕ} (δ H dx : ℝ) (hδ : 0 < δ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarCap k (A.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding) ↔
      IsPlanarCap k A := by
  let T := planarScaleTransEquiv δ H dx hδ.ne'
  rw [isPlanarCap_iff_planarSlope, isPlanarCap_iff_planarSlope]
  simp only [Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply, AffineEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinj, hsl⟩
    refine ⟨fun p hp q hq hpq0 ↦ T.injective
      (hinj (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
        (by
          have hpq' : p 0 = q 0 := hpq0
          change (T p) 0 = (T q) 0
          dsimp only [T]
          rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero, hpq'])), ?_⟩
    intro p hp q hq r hr hpq hqr
    have h := hsl ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
      (by
        change (T p) 0 < (T q) 0
        dsimp only [T]
        rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
        linarith [mul_lt_mul_of_pos_left hpq hδ])
      (by
        change (T q) 0 < (T r) 0
        dsimp only [T]
        rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
        linarith [mul_lt_mul_of_pos_left hqr hδ])
    simpa [T, planarSlope_scaleTrans] using h
  · rintro ⟨hinj, hsl⟩
    refine ⟨?_, ?_⟩
    · rintro _ hp _ hq hpq0
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpA, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqA, rfl⟩
      dsimp only at hpq0
      change (T p) 0 = (T q) 0 at hpq0
      dsimp only [T] at hpq0
      rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hpq0
      have h0 : p 0 = q 0 := mul_left_cancel₀ hδ.ne' (by linarith)
      congr 1
      exact hinj hpA hqA h0
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr
      change (T p) 0 < (T q) 0 at hpq
      change (T q) 0 < (T r) 0 at hqr
      dsimp only [T] at hpq hqr
      rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hpq hqr
      have hpq' : p 0 < q 0 := lt_of_mul_lt_mul_left (by linarith : δ * p 0 < δ * q 0) hδ.le
      have hqr' : q 0 < r 0 := lt_of_mul_lt_mul_left (by linarith : δ * q 0 < δ * r 0) hδ.le
      simpa [T, planarSlope_scaleTrans] using hsl hp hq hr hpq' hqr'

private lemma isPlanarCup_scaleTrans_iff {k : ℕ} (δ H dx : ℝ) (hδ : 0 < δ)
    (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarCup k (B.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding) ↔
      IsPlanarCup k B := by
  let T := planarScaleTransEquiv δ H dx hδ.ne'
  rw [isPlanarCup_iff_planarSlope, isPlanarCup_iff_planarSlope]
  simp only [Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply, AffineEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinj, hsl⟩
    refine ⟨fun p hp q hq hpq0 ↦ T.injective
      (hinj (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
        (by
          have hpq' : p 0 = q 0 := hpq0
          change (T p) 0 = (T q) 0
          dsimp only [T]
          rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero, hpq'])), ?_⟩
    intro p hp q hq r hr hpq hqr
    have h := hsl ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
      (by
        change (T p) 0 < (T q) 0
        dsimp only [T]
        rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
        linarith [mul_lt_mul_of_pos_left hpq hδ])
      (by
        change (T q) 0 < (T r) 0
        dsimp only [T]
        rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
        linarith [mul_lt_mul_of_pos_left hqr hδ])
    simpa [T, planarSlope_scaleTrans] using h
  · rintro ⟨hinj, hsl⟩
    refine ⟨?_, ?_⟩
    · rintro _ hp _ hq hpq0
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpB, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqB, rfl⟩
      dsimp only at hpq0
      change (T p) 0 = (T q) 0 at hpq0
      dsimp only [T] at hpq0
      rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hpq0
      have h0 : p 0 = q 0 := mul_left_cancel₀ hδ.ne' (by linarith)
      congr 1
      exact hinj hpB hqB h0
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr
      change (T p) 0 < (T q) 0 at hpq
      change (T q) 0 < (T r) 0 at hqr
      dsimp only [T] at hpq hqr
      rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hpq hqr
      have hpq' : p 0 < q 0 := lt_of_mul_lt_mul_left (by linarith : δ * p 0 < δ * q 0) hδ.le
      have hqr' : q 0 < r 0 := lt_of_mul_lt_mul_left (by linarith : δ * q 0 < δ * r 0) hδ.le
      simpa [T, planarSlope_scaleTrans] using hsl hp hq hr hpq' hqr'

private lemma hasPlanarCap_map_iff {k : ℕ} (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] _)
    {δ H dx : ℝ} (hδ : 0 < δ) (hT : T = planarScaleTransEquiv δ H dx hδ.ne')
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarCap k (P.map T.toEquiv.toEmbedding) ↔ HasPlanarCap k P := by
  subst hT
  constructor
  · rintro ⟨A', hA'sub, hA'cap⟩
    let A := A'.map (planarScaleTransEquiv δ H dx hδ.ne').symm.toEquiv.toEmbedding
    have hAP : A ⊆ P := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hA'sub hy) with ⟨x, hxP, rfl⟩
      simpa using hxP
    have hA'_eq : A.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding = A' := by
      ext y
      simp [A]
    refine ⟨A, hAP, (isPlanarCap_scaleTrans_iff δ H dx hδ A).mp (hA'_eq ▸ hA'cap)⟩
  · rintro ⟨A, hAP, hAcap⟩
    exact ⟨A.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding,
      Finset.map_subset_map.mpr hAP, (isPlanarCap_scaleTrans_iff δ H dx hδ A).mpr hAcap⟩

private lemma hasPlanarCup_map_iff {k : ℕ} (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] _)
    {δ H dx : ℝ} (hδ : 0 < δ) (hT : T = planarScaleTransEquiv δ H dx hδ.ne')
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarCup k (P.map T.toEquiv.toEmbedding) ↔ HasPlanarCup k P := by
  subst hT
  constructor
  · rintro ⟨B', hB'sub, hB'cup⟩
    let B := B'.map (planarScaleTransEquiv δ H dx hδ.ne').symm.toEquiv.toEmbedding
    have hBP : B ⊆ P := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hB'sub hy) with ⟨x, hxP, rfl⟩
      simpa using hxP
    have hB'_eq : B.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding = B' := by
      ext y
      simp [B]
    refine ⟨B, hBP, (isPlanarCup_scaleTrans_iff δ H dx hδ B).mp (hB'_eq ▸ hB'cup)⟩
  · rintro ⟨B, hBP, hBcup⟩
    exact ⟨B.map (planarScaleTransEquiv δ H dx hδ.ne').toEquiv.toEmbedding,
      Finset.map_subset_map.mpr hBP, (isPlanarCup_scaleTrans_iff δ H dx hδ B).mpr hBcup⟩

private lemma hasPlanarNGon_map_iff {k : ℕ} (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] _)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasPlanarNGon k (P.map T.toEquiv.toEmbedding) ↔ HasPlanarNGon k P := by
  constructor
  · rintro ⟨Q', hQ'sub, hQ'card, hQ'conv⟩
    let Q := Q'.map T.symm.toEquiv.toEmbedding
    have hQP : Q ⊆ P := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hQ'sub hy) with ⟨x, hxP, rfl⟩
      simpa using hxP
    have hQ'_eq : Q.map T.toEquiv.toEmbedding = Q' := by
      ext y
      simp [Q]
    refine ⟨Q, hQP, by simpa [Q] using hQ'card,
      (isInConvexPositionSet_map_affineEquiv_iff T Q).mp (hQ'_eq ▸ hQ'conv)⟩
  · rintro ⟨Q, hQP, hQcard, hQconv⟩
    exact ⟨Q.map T.toEquiv.toEmbedding, Finset.map_subset_map.mpr hQP,
      by simpa using hQcard, (isInConvexPositionSet_map_affineEquiv_iff T Q).mpr hQconv⟩

/-- **Planar Geometric Join**:
for any two planar `x`-distinct general-position sets `P₁, P₂`, there exist disjoint planar
`x`-distinct general-position sets `P₁', P₂'` with `P₁'.card = P₁.card`, `P₂'.card = P₂.card`,
cap/cup/convex-gon equivalence with `P₁` and `P₂`, strict `x`-separation `u 0 < v 0`, and
steep cross-slopes `planarSlope x y < planarSlope y z` for `x, y ∈ P₁'`, `z ∈ P₂'` and
`planarSlope y z < planarSlope x y` for `x ∈ P₁'`, `y, z ∈ P₂'`, such that `P₁' ∪ P₂'` is in
planar `x`-distinct general position of cardinality `P₁.card + P₂.card`. -/
theorem exists_planarJoin {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP₁ : IsPlanarGeneralPosition P₁) (hP₂ : IsPlanarGeneralPosition P₂) :
    ∃ P₁' P₂' : Finset (EuclideanSpace ℝ (Fin 2)),
      Disjoint P₁' P₂' ∧
      P₁'.card = P₁.card ∧ P₂'.card = P₂.card ∧
      (P₁' ∪ P₂').card = P₁.card + P₂.card ∧
      IsPlanarGeneralPosition (P₁' ∪ P₂') ∧
      (∀ u ∈ P₁', ∀ v ∈ P₂', u 0 < v 0) ∧
      (∀ k : ℕ, (HasPlanarCap k P₁' ↔ HasPlanarCap k P₁) ∧
        (HasPlanarCup k P₁' ↔ HasPlanarCup k P₁) ∧
        (HasPlanarNGon k P₁' ↔ HasPlanarNGon k P₁)) ∧
      (∀ k : ℕ, (HasPlanarCap k P₂' ↔ HasPlanarCap k P₂) ∧
        (HasPlanarCup k P₂' ↔ HasPlanarCup k P₂) ∧
        (HasPlanarNGon k P₂' ↔ HasPlanarNGon k P₂)) ∧
      (∀ x ∈ P₁', ∀ y ∈ P₁', ∀ z ∈ P₂', x 0 < y 0 → planarSlope x y < planarSlope y z) ∧
      (∀ x ∈ P₁', ∀ y ∈ P₂', ∀ z ∈ P₂', y 0 < z 0 → planarSlope y z < planarSlope x y) := by
  classical
  let R : Finset ℝ := {1} ∪
    ((P₁ ∪ P₂).image fun p ↦ 4 * |p 0| + 1) ∪
    ((P₁ ∪ P₂).image fun p ↦ |p 1| + 1)
  have hRne : R.Nonempty := ⟨1, by simp [R]⟩
  let K : ℝ := R.max' hRne
  have hK1 : 1 ≤ K := Finset.le_max' R 1 (by simp [R])
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let δ : ℝ := K⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hK_pos
  have hδ_x : ∀ p ∈ P₁ ∪ P₂, |δ * p 0| < 1 / 4 := by
    intro p hp
    have hle : 4 * |p 0| + 1 ≤ K :=
      Finset.le_max' R _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
    rw [abs_mul, abs_of_pos hδ_pos, inv_mul_lt_iff₀ hK_pos]
    linarith
  have hδ_y : ∀ p ∈ P₁ ∪ P₂, |δ * p 1| < 1 := by
    intro p hp
    have hle : |p 1| + 1 ≤ K :=
      Finset.le_max' R _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    rw [abs_mul, abs_of_pos hδ_pos, inv_mul_lt_iff₀ hK_pos]
    linarith
  let S : Finset ℝ := {0} ∪
    ((P₁ ×ˢ P₁).image fun pq ↦ |planarSlope pq.1 pq.2|) ∪
    ((P₂ ×ˢ P₂).image fun pq ↦ |planarSlope pq.1 pq.2|)
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  let M : ℝ := S.max' hSne
  have hM0 : 0 ≤ M := Finset.le_max' S 0 (by simp [S])
  let H : ℝ := 3 / 2 * (M + 1) + 2
  let T₁ := planarScaleTransEquiv δ 0 0 hδ_pos.ne'
  let T₂ := planarScaleTransEquiv δ H 1 hδ_pos.ne'
  let P₁' := P₁.map T₁.toEquiv.toEmbedding
  let P₂' := P₂.map T₂.toEquiv.toEmbedding
  have hsep : ∀ u ∈ P₁', ∀ v ∈ P₂', u 0 < v 0 ∧ v 0 - u 0 < 3 / 2 := by
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨q, hq, rfl⟩
    have hp' := abs_lt.mp (hδ_x p (Finset.mem_union_left P₂ hp))
    have hq' := abs_lt.mp (hδ_x q (Finset.mem_union_right P₁ hq))
    change (T₁ p) 0 < (T₂ q) 0 ∧ (T₂ q) 0 - (T₁ p) 0 < 3 / 2
    dsimp only [T₁, T₂]
    rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero]
    constructor <;> linarith
  have hdisj : Disjoint P₁' P₂' := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    (hsep u hu₁ u hu₂).1.ne rfl
  have hcross_gt : ∀ u ∈ P₁', ∀ v ∈ P₂', M < planarSlope u v := by
    intro u hu v hv
    obtain ⟨huv0, huv_ub⟩ := hsep u hu v hv
    rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨q, hq, rfl⟩
    have hpy := abs_lt.mp (hδ_y p (Finset.mem_union_left P₂ hp))
    have hqy := abs_lt.mp (hδ_y q (Finset.mem_union_right P₁ hq))
    have hy_lb : 3 / 2 * (M + 1) < (T₂ q) 1 - (T₁ p) 1 := by
      dsimp only [T₁, T₂]
      rw [planarScaleTransEquiv_apply_one, planarScaleTransEquiv_apply_one]
      dsimp only [H]
      linarith
    have hden_pos : 0 < (T₂ q) 0 - (T₁ p) 0 := sub_pos.mpr huv0
    have hden_ub : (T₂ q) 0 - (T₁ p) 0 < 3 / 2 := huv_ub
    have hM1 : 0 < M + 1 := by linarith
    have hmul : (M + 1) * ((T₂ q) 0 - (T₁ p) 0) < (T₂ q) 1 - (T₁ p) 1 := by nlinarith
    have hdiv : M + 1 < planarSlope (T₁ p) (T₂ q) := by
      rw [planarSlope_def, lt_div_iff₀ hden_pos]
      exact hmul
    change M < planarSlope (T₁ p) (T₂ q)
    linarith
  have hsl₁ : ∀ x ∈ P₁', ∀ y ∈ P₁', ∀ z ∈ P₂', x 0 < y 0 → planarSlope x y < planarSlope y z := by
    intro x hx y hy z hz _
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
    have hle : |planarSlope p q| ≤ M :=
      Finset.le_max' S _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, q),
          Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)))
    have h1 : planarSlope (T₁.toEquiv.toEmbedding p) (T₁.toEquiv.toEmbedding q) =
        planarSlope p q := planarSlope_scaleTrans _ _ _ _ p q
    have h2 : planarSlope p q ≤ M := (abs_le.mp hle).2
    have h3 : M < planarSlope (T₁.toEquiv.toEmbedding q) z := hcross_gt (T₁ q) hy z hz
    linarith
  have hsl₂ : ∀ x ∈ P₁', ∀ y ∈ P₂', ∀ z ∈ P₂', y 0 < z 0 → planarSlope y z < planarSlope x y := by
    intro x hx y hy z hz _
    rcases Finset.mem_map.mp hy with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hz with ⟨q, hq, rfl⟩
    have hle : |planarSlope p q| ≤ M :=
      Finset.le_max' S _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩))
    have h1 : planarSlope (T₂.toEquiv.toEmbedding p) (T₂.toEquiv.toEmbedding q) =
        planarSlope p q := planarSlope_scaleTrans _ _ _ _ p q
    have h2 : planarSlope p q ≤ M := (abs_le.mp hle).2
    have h3 : M < planarSlope x (T₂.toEquiv.toEmbedding p) := hcross_gt x hx (T₂ p) hy
    linarith
  have hgp₁ : IsPlanarGeneralPosition P₁' := by
    refine ⟨(isInGeneralPositionSet_map_affineEquiv_iff T₁ P₁).mpr hP₁.1, ?_⟩
    rintro _ hx _ hy hxy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    change (T₁ p) 0 = (T₁ q) 0 at hxy
    dsimp only [T₁] at hxy
    rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hxy
    have h0 : p 0 = q 0 := mul_left_cancel₀ hδ_pos.ne' (by linarith)
    congr 1
    exact hP₁.2 hp hq h0
  have hgp₂ : IsPlanarGeneralPosition P₂' := by
    refine ⟨(isInGeneralPositionSet_map_affineEquiv_iff T₂ P₂).mpr hP₂.1, ?_⟩
    rintro _ hx _ hy hxy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
    change (T₂ p) 0 = (T₂ q) 0 at hxy
    dsimp only [T₂] at hxy
    rw [planarScaleTransEquiv_apply_zero, planarScaleTransEquiv_apply_zero] at hxy
    have h0 : p 0 = q 0 := mul_left_cancel₀ hδ_pos.ne' (by linarith)
    congr 1
    exact hP₂.2 hp hq h0
  have hinj_union : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      ((P₁' ∪ P₂' : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu v hv huv0
    dsimp only at huv0
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu1 | hu2 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv1 | hv2
    · exact hgp₁.2 hu1 hv1 huv0
    · exfalso; exact (hsep u hu1 v hv2).1.ne huv0
    · exfalso; exact (hsep v hv1 u hu2).1.ne huv0.symm
    · exact hgp₂.2 hu2 hv2 huv0
  have hgp_union : IsPlanarGeneralPosition (P₁' ∪ P₂') := by
    refine ⟨?_, hinj_union⟩
    rw [isInGeneralPositionSet_iff]
    intro s hs hscard
    by_cases hsub1 : s ⊆ P₁'
    · exact isInGeneralPositionSet_iff.mp hgp₁.1 s hsub1 hscard
    by_cases hsub2 : s ⊆ P₂'
    · exact isInGeneralPositionSet_iff.mp hgp₂.1 s hsub2 hscard
    by_cases hcard2 : s.card ≤ 2
    · rcases Nat.lt_trichotomy s.card 2 with hlt2 | heq2 | hgt2
      · have hsub1' : s.card ≤ 1 := by omega
        have hsubsing : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
        exact affineIndependent_of_subsingleton _ _
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heq2
        have haf2 : AffineIndependent ℝ ![a, b] := affineIndependent_of_ne ℝ hab
        let e : Fin 2 ≃ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :=
          { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩]
            invFun := fun z ↦ if z.val = a then 0 else 1
            left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
            right_inv := fun z ↦ by
              rcases Finset.mem_insert.mp z.property with hza | hzb
              · ext; simp [hza]
              · have hzb' : z.val = b := Finset.mem_singleton.mp hzb
                ext; simp [hzb', hab.symm] }
        have hcomp : ((↑) : ({a, b} : Finset _) → EuclideanSpace ℝ (Fin 2)) = ![a, b] ∘ e.symm := by
          ext z k
          rcases Finset.mem_insert.mp z.property with hza | hzb
          · simp [e, hza]
          · have hzb' : z.val = b := Finset.mem_singleton.mp hzb
            simp [e, hzb', hab.symm]
        rw [hcomp]
        exact haf2.comp_embedding e.symm.toEmbedding
      · exfalso; omega
    · have hcard3 : s.card = 3 := by omega
      let X := s.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      have hXcard : X.card = 3 := by
        rw [Finset.card_image_of_injOn (hinj_union.mono (Finset.coe_subset.mpr hs)), hcard3]
      let eX : Fin 3 ≃o X := X.orderIsoOfFin hXcard
      have hex : ∀ i : Fin 3, ∃ p ∈ s, p 0 = (eX i).val := fun i ↦
        Finset.mem_image.mp (eX i).property
      choose pt hpt_mem hpt_x using hex
      have h01 : pt 0 0 < pt 1 0 := by rw [hpt_x 0, hpt_x 1]; exact eX.strictMono (by decide)
      have h12 : pt 1 0 < pt 2 0 := by rw [hpt_x 1, hpt_x 2]; exact eX.strictMono (by decide)
      have hsl_ne : planarSlope (pt 0) (pt 1) ≠ planarSlope (pt 1) (pt 2) := by
        have hpt0_mem := hs (hpt_mem 0)
        have hpt1_mem := hs (hpt_mem 1)
        have hpt2_mem := hs (hpt_mem 2)
        have hs_eq : ({pt 0, pt 1, pt 2} : Finset _) = s := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> exact hpt_mem _
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact le_of_eq hcard3
            · intro h; rw [Finset.mem_singleton] at h; linarith [congr_arg (fun z ↦ z 0) h]
            · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h <;> linarith [congr_arg (fun z ↦ z 0) h]
        have hpt0_not2 : pt 0 ∉ P₂' := by
          intro h02
          have h12' : pt 1 ∈ P₂' := by
            rcases Finset.mem_union.mp hpt1_mem with h11 | h12'
            · exact False.elim ((hsep (pt 1) h11 (pt 0) h02).1.not_gt h01)
            · exact h12'
          have h22' : pt 2 ∈ P₂' := by
            rcases Finset.mem_union.mp hpt2_mem with h21 | h22'
            · exact False.elim ((hsep (pt 2) h21 (pt 0) h02).1.not_gt (h01.trans h12))
            · exact h22'
          apply hsub2
          rw [← hs_eq]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hpt2_not1 : pt 2 ∉ P₁' := by
          intro h21
          have h01' : pt 0 ∈ P₁' := by
            rcases Finset.mem_union.mp hpt0_mem with h01' | h02'
            · exact h01'
            · exact False.elim ((hsep (pt 2) h21 (pt 0) h02').1.not_gt (h01.trans h12))
          have h11' : pt 1 ∈ P₁' := by
            rcases Finset.mem_union.mp hpt1_mem with h11' | h12'
            · exact h11'
            · exact False.elim ((hsep (pt 2) h21 (pt 1) h12').1.not_gt h12)
          apply hsub1
          rw [← hs_eq]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hpt0_1 : pt 0 ∈ P₁' := (Finset.mem_union.mp hpt0_mem).resolve_right hpt0_not2
        have hpt2_2 : pt 2 ∈ P₂' := (Finset.mem_union.mp hpt2_mem).resolve_left hpt2_not1
        rcases Finset.mem_union.mp hpt1_mem with hpt1_1 | hpt1_2
        · exact (hsl₁ (pt 0) hpt0_1 (pt 1) hpt1_1 (pt 2) hpt2_2 h01).ne
        · exact (hsl₂ (pt 0) hpt0_1 (pt 1) hpt1_2 (pt 2) hpt2_2 h12).ne'
      have haf3 := (affineIndependent_three_iff_planarSlope_ne h01 h12).mpr hsl_ne
      let e : Fin 3 ≃ s :=
        { toFun := fun i ↦ ⟨pt i, hpt_mem i⟩
          invFun := fun z ↦ eX.symm ⟨z.val 0, Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩⟩
          left_inv := fun i ↦ by
            apply eX.injective
            ext
            change (eX (eX.symm ⟨(pt i) 0, _⟩)).val = (eX i).val
            simp [hpt_x i]
          right_inv := fun z ↦ by
            ext1
            exact hinj_union (hs (hpt_mem _)) (hs z.property) (by
              change (pt (eX.symm ⟨z.val 0, _⟩)) 0 = z.val 0
              rw [hpt_x]
              simp) }
      have hcomp : ((↑) : s → EuclideanSpace ℝ (Fin 2)) = ![pt 0, pt 1, pt 2] ∘ e.symm := by
        ext z k
        have hez : e (e.symm z) = z := e.apply_symm_apply z
        have hval : pt (e.symm z) = z.val := congr_arg Subtype.val hez
        have hmat : ![pt 0, pt 1, pt 2] (e.symm z) = pt (e.symm z) := by
          generalize hi : e.symm z = i
          fin_cases i <;> rfl
        change (z.val : EuclideanSpace ℝ (Fin 2)) k = ((![pt 0, pt 1, pt 2] (e.symm z))) k
        rw [hmat, hval]
      rw [hcomp]
      exact haf3.comp_embedding e.symm.toEmbedding
  refine ⟨P₁', P₂', hdisj, Finset.card_map _, Finset.card_map _, ?_, hgp_union,
    fun u hu v hv ↦ (hsep u hu v hv).1, ?_, ?_, hsl₁, hsl₂⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · intro k
    exact ⟨hasPlanarCap_map_iff T₁ hδ_pos rfl P₁,
      hasPlanarCup_map_iff T₁ hδ_pos rfl P₁,
      hasPlanarNGon_map_iff T₁ P₁⟩
  · intro k
    exact ⟨hasPlanarCap_map_iff T₂ hδ_pos rfl P₂,
      hasPlanarCup_map_iff T₂ hδ_pos rfl P₂,
      hasPlanarNGon_map_iff T₂ P₂⟩

/-- **Cap classification in a planar geometric join**:
any planar `k`-cap `A ⊆ P₁' ∪ P₂'` satisfies `A ⊆ P₁'`, `A ⊆ P₂'`, or `(A ∩ P₁').card = 1` with
`IsPlanarCap (k - 1) (A ∩ P₂')`. -/
theorem IsPlanarCap.planarJoin_cases
    {P₁' P₂' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : ∀ u ∈ P₁', ∀ v ∈ P₂', u 0 < v 0)
    (hsl₁ : ∀ x ∈ P₁', ∀ y ∈ P₁', ∀ z ∈ P₂', x 0 < y 0 → planarSlope x y < planarSlope y z)
    {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAP : A ⊆ P₁' ∪ P₂') (hA : IsPlanarCap k A) :
    A ⊆ P₁' ∨ A ⊆ P₂' ∨
      ((A ∩ P₁').card = 1 ∧ IsPlanarCap (k - 1) (A ∩ P₂')) := by
  classical
  by_cases hsub1 : A ⊆ P₁'
  · exact Or.inl hsub1
  by_cases hsub2 : A ⊆ P₂'
  · exact Or.inr (Or.inl hsub2)
  right; right
  have h1ne : (A ∩ P₁').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsub2
    intro p hp
    rcases Finset.mem_union.mp (hAP hp) with hp1 | hp2
    · exact False.elim (Finset.notMem_empty p (hemp ▸ Finset.mem_inter.mpr ⟨hp, hp1⟩))
    · exact hp2
  have h2ne : (A ∩ P₂').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsub1
    intro p hp
    rcases Finset.mem_union.mp (hAP hp) with hp1 | hp2
    · exact hp1
    · exact False.elim (Finset.notMem_empty p (hemp ▸ Finset.mem_inter.mpr ⟨hp, hp2⟩))
  have h1_le1 : (A ∩ P₁').card ≤ 1 := by
    by_contra hgt1
    have hge2 : 2 ≤ (A ∩ P₁').card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨x, y, hxy_ne, hS_eq⟩ := Finset.card_eq_two.mp hScard
    have hxA : x ∈ A := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).1
    have hx1 : x ∈ P₁' := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).2
    have hyA : y ∈ A := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).1
    have hy1 : y ∈ P₁' := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).2
    rcases h2ne with ⟨z, hz⟩
    have hzA : z ∈ A := (Finset.mem_inter.mp hz).1
    have hz2 : z ∈ P₂' := (Finset.mem_inter.mp hz).2
    have hxy0 : x 0 ≠ y 0 := fun heq ↦ hxy_ne (hA.injOn_coord_zero hxA hyA heq)
    rcases lt_or_gt_of_ne hxy0 with hxy_lt | hyx_lt
    · have hcap_sl := (isPlanarCap_iff_planarSlope.mp hA).2.2 hxA hyA hzA hxy_lt (hsep y hy1 z hz2)
      have hjoin_sl := hsl₁ x hx1 y hy1 z hz2 hxy_lt
      linarith
    · have hcap_sl := (isPlanarCap_iff_planarSlope.mp hA).2.2 hyA hxA hzA hyx_lt (hsep x hx1 z hz2)
      have hjoin_sl := hsl₁ y hy1 x hx1 z hz2 hyx_lt
      linarith
  have h1_eq1 : (A ∩ P₁').card = 1 := le_antisymm h1_le1 (Finset.card_pos.mpr h1ne)
  have hdisjA : Disjoint (A ∩ P₁') (A ∩ P₂') := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (hsep p (Finset.mem_inter.mp hp1).2 p (Finset.mem_inter.mp hp2).2).ne rfl
  have hunionA : (A ∩ P₁') ∪ (A ∩ P₂') = A := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hp ↦ (Finset.mem_union.mp (hAP hp)).imp (fun h1 ↦ ⟨hp, h1⟩) (fun h2 ↦ ⟨hp, h2⟩)⟩
  have h2_card : (A ∩ P₂').card = k - 1 := by
    have hiu := Finset.card_union_of_disjoint hdisjA
    rw [hunionA, hA.1, h1_eq1] at hiu
    omega
  refine ⟨h1_eq1, ?_⟩
  rw [isPlanarCap_iff_planarSlope]
  refine ⟨h2_card, hA.injOn_coord_zero.mono (Finset.coe_subset.mpr Finset.inter_subset_left),
    fun p hp q hq r hr hpq hqr ↦ (isPlanarCap_iff_planarSlope.mp hA).2.2
      (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hr).1 hpq hqr⟩

/-- **Cup classification in a planar geometric join**:
any planar `k`-cup `B ⊆ P₁' ∪ P₂'` satisfies `B ⊆ P₁'`, `B ⊆ P₂'`, or `(B ∩ P₂').card = 1` with
`IsPlanarCup (k - 1) (B ∩ P₁')`. -/
theorem IsPlanarCup.planarJoin_cases
    {P₁' P₂' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : ∀ u ∈ P₁', ∀ v ∈ P₂', u 0 < v 0)
    (hsl₂ : ∀ x ∈ P₁', ∀ y ∈ P₂', ∀ z ∈ P₂', y 0 < z 0 → planarSlope y z < planarSlope x y)
    {k : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hBP : B ⊆ P₁' ∪ P₂') (hB : IsPlanarCup k B) :
    B ⊆ P₁' ∨ B ⊆ P₂' ∨
      ((B ∩ P₂').card = 1 ∧ IsPlanarCup (k - 1) (B ∩ P₁')) := by
  classical
  by_cases hsub1 : B ⊆ P₁'
  · exact Or.inl hsub1
  by_cases hsub2 : B ⊆ P₂'
  · exact Or.inr (Or.inl hsub2)
  right; right
  have h1ne : (B ∩ P₁').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsub2
    intro p hp
    rcases Finset.mem_union.mp (hBP hp) with hp1 | hp2
    · exact False.elim (Finset.notMem_empty p (hemp ▸ Finset.mem_inter.mpr ⟨hp, hp1⟩))
    · exact hp2
  have h2ne : (B ∩ P₂').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsub1
    intro p hp
    rcases Finset.mem_union.mp (hBP hp) with hp1 | hp2
    · exact hp1
    · exact False.elim (Finset.notMem_empty p (hemp ▸ Finset.mem_inter.mpr ⟨hp, hp2⟩))
  have h2_le1 : (B ∩ P₂').card ≤ 1 := by
    by_contra hgt1
    have hge2 : 2 ≤ (B ∩ P₂').card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨y, z, hyz_ne, hS_eq⟩ := Finset.card_eq_two.mp hScard
    have hyB : y ∈ B := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).1
    have hy2 : y ∈ P₂' := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).2
    have hzB : z ∈ B := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).1
    have hz2 : z ∈ P₂' := (Finset.mem_inter.mp (hSsub (hS_eq ▸ by simp))).2
    rcases h1ne with ⟨x, hx⟩
    have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
    have hx1 : x ∈ P₁' := (Finset.mem_inter.mp hx).2
    have hyz0 : y 0 ≠ z 0 := fun heq ↦ hyz_ne (hB.injOn_coord_zero hyB hzB heq)
    rcases lt_or_gt_of_ne hyz0 with hyz_lt | hzy_lt
    · have hcup_sl := (isPlanarCup_iff_planarSlope.mp hB).2.2 hxB hyB hzB (hsep x hx1 y hy2) hyz_lt
      have hjoin_sl := hsl₂ x hx1 y hy2 z hz2 hyz_lt
      linarith
    · have hcup_sl := (isPlanarCup_iff_planarSlope.mp hB).2.2 hxB hzB hyB (hsep x hx1 z hz2) hzy_lt
      have hjoin_sl := hsl₂ x hx1 z hz2 y hy2 hzy_lt
      linarith
  have h2_eq1 : (B ∩ P₂').card = 1 := le_antisymm h2_le1 (Finset.card_pos.mpr h2ne)
  have hdisjB : Disjoint (B ∩ P₁') (B ∩ P₂') := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (hsep p (Finset.mem_inter.mp hp1).2 p (Finset.mem_inter.mp hp2).2).ne rfl
  have hunionB : (B ∩ P₁') ∪ (B ∩ P₂') = B := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hp ↦ (Finset.mem_union.mp (hBP hp)).imp (fun h1 ↦ ⟨hp, h1⟩) (fun h2 ↦ ⟨hp, h2⟩)⟩
  have h1_card : (B ∩ P₁').card = k - 1 := by
    have hiu := Finset.card_union_of_disjoint hdisjB
    rw [hunionB, hB.1, h2_eq1] at hiu
    omega
  refine ⟨h2_eq1, ?_⟩
  rw [isPlanarCup_iff_planarSlope]
  refine ⟨h1_card, hB.injOn_coord_zero.mono (Finset.coe_subset.mpr Finset.inter_subset_left),
    fun p hp q hq r hr hpq hqr ↦ (isPlanarCup_iff_planarSlope.mp hB).2.2
      (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hr).1 hpq hqr⟩

/-- **Join preservation of `(n, a, b)`-freeness**:
under `3 ≤ n`, `2 ≤ a`, `2 ≤ d`, `b + c - 1 = n`, `c + 1 ≤ a`, `b + 1 ≤ d`,
if `P₁'` avoids convex `n`-gons, `a`-caps, and `b`-cups, and `P₂'` avoids convex `n`-gons,
`c`-caps, and `d`-cups, then the planar join `P₁' ∪ P₂'` avoids convex `n`-gons, `a`-caps, and
`d`-cups. -/
theorem planarJoin_avoids_nGon_cap_cup {n a b c d : ℕ}
    (hn : 3 ≤ n) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hbc : b + c - 1 = n) (hac : c + 1 ≤ a) (hdb : b + 1 ≤ d)
    {P₁' P₂' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj_union : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      ((P₁' ∪ P₂' : Finset _) : Set (EuclideanSpace ℝ (Fin 2))))
    (hsep : ∀ u ∈ P₁', ∀ v ∈ P₂', u 0 < v 0)
    (hsl₁ : ∀ x ∈ P₁', ∀ y ∈ P₁', ∀ z ∈ P₂', x 0 < y 0 → planarSlope x y < planarSlope y z)
    (hsl₂ : ∀ x ∈ P₁', ∀ y ∈ P₂', ∀ z ∈ P₂', y 0 < z 0 → planarSlope y z < planarSlope x y)
    (h1_ngon : ¬ HasPlanarNGon n P₁') (h1_cap : ¬ HasPlanarCap a P₁')
    (h1_cup : ¬ HasPlanarCup b P₁')
    (h2_ngon : ¬ HasPlanarNGon n P₂') (h2_cap : ¬ HasPlanarCap c P₂')
    (h2_cup : ¬ HasPlanarCup d P₂') :
    ¬ HasPlanarNGon n (P₁' ∪ P₂') ∧
    ¬ HasPlanarCap a (P₁' ∪ P₂') ∧
    ¬ HasPlanarCup d (P₁' ∪ P₂') := by
  classical
  have hno_cap : ¬ HasPlanarCap a (P₁' ∪ P₂') := by
    rintro ⟨A, hAP, hA⟩
    rcases hA.planarJoin_cases hsep hsl₁ hAP with hsub1 | hsub2 | ⟨-, hA2⟩
    · exact h1_cap ⟨A, hsub1, hA⟩
    · obtain ⟨A₀, hA₀sub, hA₀card⟩ :=
        Finset.exists_subset_card_eq (by rw [hA.1]; omega : c ≤ A.card)
      exact h2_cap ⟨A₀, hA₀sub.trans hsub2, hA₀card ▸ hA.subset hA₀sub⟩
    · have hc_le : c ≤ (A ∩ P₂').card := by rw [hA2.1]; omega
      obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hc_le
      exact h2_cap ⟨A₀, hA₀sub.trans Finset.inter_subset_right, hA₀card ▸ hA2.subset hA₀sub⟩
  have hno_cup : ¬ HasPlanarCup d (P₁' ∪ P₂') := by
    rintro ⟨B, hBP, hB⟩
    rcases hB.planarJoin_cases hsep hsl₂ hBP with hsub1 | hsub2 | ⟨-, hB1⟩
    · obtain ⟨B₀, hB₀sub, hB₀card⟩ :=
        Finset.exists_subset_card_eq (by rw [hB.1]; omega : b ≤ B.card)
      exact h1_cup ⟨B₀, hB₀sub.trans hsub1, hB₀card ▸ hB.subset hB₀sub⟩
    · exact h2_cup ⟨B, hsub2, hB⟩
    · have hb_le : b ≤ (B ∩ P₁').card := by rw [hB1.1]; omega
      obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hb_le
      exact h1_cup ⟨B₀, hB₀sub.trans Finset.inter_subset_right, hB₀card ▸ hB1.subset hB₀sub⟩
  refine ⟨?_, hno_cap, hno_cup⟩
  rintro ⟨Q, hQP, hQcard, hQconv⟩
  have hinjQ : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (Q : Set _) :=
    hinj_union.mono (Finset.coe_subset.mpr hQP)
  obtain ⟨k₁, k₂, C₁, C₂, p_min, p_max, _, _, hsum_k, hC₁, hC₂, hunionC, hinterC,
    hp_minQ, hp_maxQ, _, hboundsQ⟩ :=
    (isInConvexPositionSet_iff_exists_cap_cup hinjQ (by omega : 3 ≤ Q.card)).mp hQconv
  have hQ_meet1 : ¬ Q ⊆ P₂' := fun hsub ↦ h2_ngon ⟨Q, hsub, hQcard, hQconv⟩
  have hQ_meet2 : ¬ Q ⊆ P₁' := fun hsub ↦ h1_ngon ⟨Q, hsub, hQcard, hQconv⟩
  have hmin1 : p_min ∈ P₁' := by
    rcases Finset.mem_union.mp (hQP hp_minQ) with h1 | h2
    · exact h1
    · exfalso
      apply hQ_meet1
      intro p hpQ
      rcases Finset.mem_union.mp (hQP hpQ) with hp1 | hp2
      · exfalso; linarith [hsep p hp1 p_min h2, (hboundsQ p hpQ).1]
      · exact hp2
  have hmax2 : p_max ∈ P₂' := by
    rcases Finset.mem_union.mp (hQP hp_maxQ) with h1 | h2
    · exfalso
      apply hQ_meet2
      intro p hpQ
      rcases Finset.mem_union.mp (hQP hpQ) with hp1 | hp2
      · exact hp1
      · exfalso; linarith [hsep p_max h1 p hp2, (hboundsQ p hpQ).2]
    · exact h2
  have hC₁_sub : C₁ ⊆ P₁' ∪ P₂' := (hunionC ▸ Finset.subset_union_left).trans hQP
  have hC₂_sub : C₂ ⊆ P₁' ∪ P₂' := (hunionC ▸ Finset.subset_union_right).trans hQP
  have hmin_inter : p_min ∈ C₁ ∩ C₂ := by rw [hinterC]; simp
  have hmax_inter : p_max ∈ C₁ ∩ C₂ := by rw [hinterC]; simp
  have hmin_C₁ : p_min ∈ C₁ := (Finset.mem_inter.mp hmin_inter).1
  have hmax_C₁ : p_max ∈ C₁ := (Finset.mem_inter.mp hmax_inter).1
  have hmin_C₂ : p_min ∈ C₂ := (Finset.mem_inter.mp hmin_inter).2
  have hmax_C₂ : p_max ∈ C₂ := (Finset.mem_inter.mp hmax_inter).2
  have hk₁_le : k₁ ≤ c := by
    rcases hC₁.planarJoin_cases hsep hsl₁ hC₁_sub with h1 | h2 | ⟨-, hC₁2⟩
    · exfalso; exact (hsep p_max (h1 hmax_C₁) p_max hmax2).ne rfl
    · exfalso; exact (hsep p_min hmin1 p_min (h2 hmin_C₁)).ne rfl
    · by_contra hgt
      have hcle : c ≤ (C₁ ∩ P₂').card := by rw [hC₁2.1]; omega
      obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hcle
      exact h2_cap ⟨A₀, hA₀sub.trans Finset.inter_subset_right, hA₀card ▸ hC₁2.subset hA₀sub⟩
  have hk₂_le : k₂ ≤ b := by
    rcases hC₂.planarJoin_cases hsep hsl₂ hC₂_sub with h1 | h2 | ⟨-, hC₂1⟩
    · exfalso; exact (hsep p_max (h1 hmax_C₂) p_max hmax2).ne rfl
    · exfalso; exact (hsep p_min hmin1 p_min (h2 hmin_C₂)).ne rfl
    · by_contra hgt
      have hble : b ≤ (C₂ ∩ P₁').card := by rw [hC₂1.1]; omega
      obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hble
      exact h1_cup ⟨B₀, hB₀sub.trans Finset.inter_subset_right, hB₀card ▸ hC₂1.subset hB₀sub⟩
  omega

private lemma exists_planar_no_cap_no_cup_aux :
    ∀ s : ℕ, ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = s →
      ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition E ∧
        E.card = Nat.choose (a + b - 4) (a - 2) ∧
        ¬ HasPlanarCap a E ∧ ¬ HasPlanarCup b E := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha2 hb2 hab
    by_cases ha_eq2 : a = 2
    · subst ha_eq2
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
      refine ⟨{p₀}, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [isInGeneralPositionSet_iff]
        intro t ht _
        have hsub : t.card ≤ 1 := (Finset.card_le_card ht).trans (by simp)
        have hsubsing : Subsingleton t := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
        exact affineIndependent_of_subsingleton _ _
      · intro x hx y hy _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        rw [hx, hy]
      · simp
      · rintro ⟨A, hAsub, hA⟩
        have hle := Finset.card_le_card hAsub
        rw [hA.1, Finset.card_singleton] at hle
        omega
      · rintro ⟨B, hBsub, hB⟩
        have hle := Finset.card_le_card hBsub
        rw [hB.1, Finset.card_singleton] at hle
        omega
    by_cases hb_eq2 : b = 2
    · subst hb_eq2
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
      refine ⟨{p₀}, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [isInGeneralPositionSet_iff]
        intro t ht _
        have hsub : t.card ≤ 1 := (Finset.card_le_card ht).trans (by simp)
        have hsubsing : Subsingleton t := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
        exact affineIndependent_of_subsingleton _ _
      · intro x hx y hy _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        rw [hx, hy]
      · have hsub : a + 2 - 4 = a - 2 := by omega
        simp [hsub]
      · rintro ⟨A, hAsub, hA⟩
        have hle := Finset.card_le_card hAsub
        rw [hA.1, Finset.card_singleton] at hle
        omega
      · rintro ⟨B, hBsub, hB⟩
        have hle := Finset.card_le_card hBsub
        rw [hB.1, Finset.card_singleton] at hle
        omega
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    obtain ⟨E₁, hE₁gp, hE₁card, hE₁cap, hE₁cup⟩ := ih (a + (b - 1)) (by omega) a (b - 1)
      ha2 (by omega) rfl
    obtain ⟨E₂, hE₂gp, hE₂card, hE₂cap, hE₂cup⟩ := ih ((a - 1) + b) (by omega) (a - 1) b
      (by omega) hb2 rfl
    obtain ⟨P₁', P₂', _, _, _, hcard_union, hgp_union, hsep, h1eq, h2eq, hsl₁, hsl₂⟩ :=
      exists_planarJoin hE₁gp hE₂gp
    refine ⟨P₁' ∪ P₂', hgp_union, ?_, ?_, ?_⟩
    · rw [hcard_union, hE₁card, hE₂card]
      have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
      have h2 : a - 2 = (a - 3) + 1 := by omega
      have h3 : a + (b - 1) - 4 = a + b - 5 := by omega
      have h4 : (a - 1) + b - 4 = a + b - 5 := by omega
      have h5 : (a - 1) - 2 = a - 3 := by omega
      rw [h1, h2, h3, h4, h5, Nat.choose_succ_succ, add_comm]
    · rintro ⟨A, hAP, hA⟩
      rcases hA.planarJoin_cases hsep hsl₁ hAP with hsub1 | hsub2 | ⟨-, hA2⟩
      · exact hE₁cap ((h1eq a).1.mp ⟨A, hsub1, hA⟩)
      · obtain ⟨A₀, hA₀sub, hA₀card⟩ :=
          Finset.exists_subset_card_eq (by rw [hA.1]; omega : a - 1 ≤ A.card)
        exact hE₂cap ((h2eq (a - 1)).1.mp ⟨A₀, hA₀sub.trans hsub2, hA₀card ▸ hA.subset hA₀sub⟩)
      · exact hE₂cap ((h2eq (a - 1)).1.mp ⟨A ∩ P₂', Finset.inter_subset_right, hA2⟩)
    · rintro ⟨B, hBP, hB⟩
      rcases hB.planarJoin_cases hsep hsl₂ hBP with hsub1 | hsub2 | ⟨-, hB1⟩
      · obtain ⟨B₀, hB₀sub, hB₀card⟩ :=
          Finset.exists_subset_card_eq (by rw [hB.1]; omega : b - 1 ≤ B.card)
        exact hE₁cup ((h1eq (b - 1)).2.1.mp ⟨B₀, hB₀sub.trans hsub1, hB₀card ▸ hB.subset hB₀sub⟩)
      · exact hE₂cup ((h2eq b).2.1.mp ⟨B, hsub2, hB⟩)
      · exact hE₁cup ((h1eq (b - 1)).2.1.mp ⟨B ∩ P₁', Finset.inter_subset_right, hB1⟩)

/-- **Sharp cap-cup-free configurations `E_{a, b}`**:
for all `a, b ≥ 2`, there exists a planar `x`-distinct general-position set `E` of cardinality
`Nat.choose (a + b - 4) (a - 2)` containing neither a planar `a`-cap nor a planar `b`-cup. -/
theorem exists_planar_no_cap_no_cup {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition E ∧
      E.card = Nat.choose (a + b - 4) (a - 2) ∧
      ¬ HasPlanarCap a E ∧ ¬ HasPlanarCup b E :=
  exists_planar_no_cap_no_cup_aux (a + b) a b ha hb rfl

private lemma exists_planar_G_of_n {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n - 2) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition G ∧
      G.card = Nat.choose (n - 2) i ∧
      ¬ HasPlanarNGon n G ∧
      ¬ HasPlanarCap (i + 2) G ∧
      ¬ HasPlanarCup (n - i) G := by
  classical
  obtain ⟨G, hGgp, hGcard, hGcap, hGcup⟩ :=
    exists_planar_no_cap_no_cup (by omega : 2 ≤ i + 2) (by omega : 2 ≤ n - i)
  refine ⟨G, hGgp, ?_, ?_, hGcap, hGcup⟩
  · have h1 : i + 2 + (n - i) - 4 = n - 2 := by omega
    have h2 : i + 2 - 2 = i := by omega
    rw [h1, h2] at hGcard
    exact hGcard
  · rintro ⟨Q, hQG, hQcard, hQconv⟩
    have hinjQ := hGgp.2.mono (Finset.coe_subset.mpr hQG)
    obtain ⟨k₁, k₂, C₁, C₂, _, _, _, _, hsum_k, hC₁, hC₂, hunionC, -, -, -, -, -⟩ :=
      (isInConvexPositionSet_iff_exists_cap_cup hinjQ (by omega : 3 ≤ Q.card)).mp hQconv
    by_cases hk₁ : i + 2 ≤ k₁
    · have hle1 : i + 2 ≤ C₁.card := by rw [hC₁.1]; exact hk₁
      obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hle1
      have hC₁G : C₁ ⊆ G := (hunionC ▸ Finset.subset_union_left).trans hQG
      exact hGcap ⟨A₀, hA₀sub.trans hC₁G, hA₀card ▸ hC₁.subset hA₀sub⟩
    · have hk₂ : n - i ≤ k₂ := by omega
      have hle2 : n - i ≤ C₂.card := by rw [hC₂.1]; exact hk₂
      obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hle2
      have hC₂G : C₂ ⊆ G := (hunionC ▸ Finset.subset_union_right).trans hQG
      exact hGcup ⟨B₀, hB₀sub.trans hC₂G, hB₀card ▸ hC₂.subset hB₀sub⟩

private lemma exists_planar_no_nGon_cap_cup_aux :
    ∀ k : ℕ, ∀ n a b : ℕ, 3 ≤ n → 2 ≤ a → a ≤ n → 2 ≤ b → b ≤ n → n ≤ a + b - 2 →
      (a - 2) - (n - b) = k →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition S ∧
        S.card = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i ∧
        ¬ HasPlanarNGon n S ∧
        ¬ HasPlanarCap a S ∧
        ¬ HasPlanarCup b S := by
  intro k
  induction k with
  | zero =>
    intro n a b hn ha2 han hb2 hbn hsum hk0
    have heq : n - b = a - 2 := by omega
    obtain ⟨G, hGgp, hGcard, hGngon, hGcap, hGcup⟩ :=
      exists_planar_G_of_n hn (by omega : a - 2 ≤ n - 2)
    have ha_eq : (a - 2) + 2 = a := by omega
    have hb_eq : n - (a - 2) = b := by omega
    rw [ha_eq] at hGcap
    rw [hb_eq] at hGcup
    refine ⟨G, hGgp, ?_, hGngon, hGcap, hGcup⟩
    rw [hGcard, heq, Finset.Icc_self, Finset.sum_singleton]
  | succ k ih =>
    intro n a b hn ha2 han hb2 hbn hsum hks
    have hlt : n - b < a - 2 := by omega
    have hnb1 : n ≤ a + (b - 1) - 2 := by omega
    have hb1 : 2 ≤ b - 1 := by omega
    obtain ⟨S₁, hS₁gp, hS₁card, hS₁ngon, hS₁cap, hS₁cup⟩ :=
      ih n a (b - 1) hn ha2 han hb1 (by omega) hnb1 (by omega)
    obtain ⟨G, hGgp, hGcard, hGngon, hGcap, hGcup⟩ :=
      exists_planar_G_of_n hn (by omega : n - b ≤ n - 2)
    obtain ⟨P₁', P₂', _, _, _, hcard_union, hgp_union, hsep, h1eq, h2eq, hsl₁, hsl₂⟩ :=
      exists_planarJoin hS₁gp hGgp
    have h1_ngon : ¬ HasPlanarNGon n P₁' := fun h ↦ hS₁ngon ((h1eq n).2.2.mp h)
    have h1_cap : ¬ HasPlanarCap a P₁' := fun h ↦ hS₁cap ((h1eq a).1.mp h)
    have h1_cup : ¬ HasPlanarCup (b - 1) P₁' := fun h ↦ hS₁cup ((h1eq (b - 1)).2.1.mp h)
    have h2_ngon : ¬ HasPlanarNGon n P₂' := fun h ↦ hGngon ((h2eq n).2.2.mp h)
    have h2_cap : ¬ HasPlanarCap (n - b + 2) P₂' := fun h ↦ hGcap ((h2eq (n - b + 2)).1.mp h)
    have h2_cup : ¬ HasPlanarCup b P₂' := by
      have hb_eq : n - (n - b) = b := by omega
      intro h
      rw [← hb_eq] at h
      exact hGcup ((h2eq (n - (n - b))).2.1.mp h)
    obtain ⟨hngon, hcap, hcup⟩ := planarJoin_avoids_nGon_cap_cup
      hn ha2 hb2
      (by omega : (b - 1) + (n - b + 2) - 1 = n)
      (by omega : (n - b + 2) + 1 ≤ a)
      (by omega : (b - 1) + 1 ≤ b)
      hgp_union.2 hsep hsl₁ hsl₂ h1_ngon h1_cap h1_cup h2_ngon h2_cap h2_cup
    refine ⟨P₁' ∪ P₂', hgp_union, ?_, hngon, hcap, hcup⟩
    rw [hcard_union, hS₁card, hGcard]
    have hIcc_eq : Finset.Icc (n - b) (a - 2) =
        insert (n - b) (Finset.Icc (n - (b - 1)) (a - 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n - b ∉ Finset.Icc (n - (b - 1)) (a - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_eq, Finset.sum_insert hnotmem, add_comm]

/-- **Erdős–Tuza–Valtr lower-bound configurations `S_{n, a, b}`**:
for all `n, a, b` with `2 ≤ a`, `a ≤ n`, `2 ≤ b`, `b ≤ n`, `n ≤ a + b - 2`, there exists a
planar `x`-distinct general-position set `S` of cardinality
`∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i` avoiding convex `n`-gons, planar
`a`-caps, and planar `b`-cups. -/
theorem exists_planar_no_nGon_cap_cup {n a b : ℕ}
    (ha2 : 2 ≤ a) (han : a ≤ n) (hb2 : 2 ≤ b) (hbn : b ≤ n) (hsum : n ≤ a + b - 2) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition S ∧
      S.card = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i ∧
      ¬ HasPlanarNGon n S ∧
      ¬ HasPlanarCap a S ∧
      ¬ HasPlanarCup b S := by
  by_cases hn2 : n = 2
  · subst hn2
    have ha_eq : a = 2 := by omega
    have hb_eq : b = 2 := by omega
    subst ha_eq hb_eq
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    refine ⟨{p₀}, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [isInGeneralPositionSet_iff]
      intro t ht _
      have hsub : t.card ≤ 1 := (Finset.card_le_card ht).trans (by simp)
      have hsubsing : Subsingleton t := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
      exact affineIndependent_of_subsingleton _ _
    · intro x hx y hy _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
    · simp
    · rintro ⟨Q, hQsub, hQcard, -⟩
      have hle := Finset.card_le_card hQsub
      rw [hQcard, Finset.card_singleton] at hle
      omega
    · rintro ⟨A, hAsub, hA⟩
      have hle := Finset.card_le_card hAsub
      rw [hA.1, Finset.card_singleton] at hle
      omega
    · rintro ⟨B, hBsub, hB⟩
      have hle := Finset.card_le_card hBsub
      rw [hB.1, Finset.card_singleton] at hle
      omega
  · have hn3 : 3 ≤ n := by omega
    exact exists_planar_no_nGon_cap_cup_aux ((a - 2) - (n - b)) n a b
      hn3 ha2 han hb2 hbn hsum rfl

/-- **Erdős–Szekeres exponential lower bound `2^(n - 2)`**:
for every `n ≥ 3`, there exists a planar `x`-distinct general-position set `S` of cardinality
`2 ^ (n - 2)` containing no convex `n`-gon. -/
theorem exists_planar_no_nGon {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition S ∧
      S.card = 2 ^ (n - 2) ∧
      ¬ HasPlanarNGon n S := by
  obtain ⟨S, hSgp, hScard, hSngon, -, -⟩ :=
    exists_planar_no_nGon_cap_cup (by omega : 2 ≤ n) le_rfl (by omega : 2 ≤ n) le_rfl (by omega)
  refine ⟨S, hSgp, ?_, hSngon⟩
  rw [hScard, Nat.sub_self]
  have hIcc : Finset.Icc 0 (n - 2) = Finset.range ((n - 2) + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc, Nat.sum_range_choose]

end PlanarJoinAndLowerBounds

end EuclideanSpace
