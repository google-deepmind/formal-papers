/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.WeightedLah
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# Weighted Lah--Stirling Identities and Ferroni's Closed Formula

This module links the weighted Lah numbers `Nat.weightedLah` to unsigned Stirling numbers of the
first kind `Nat.stirlingFirst`.

## Main declarations

- `Nat.weightedLah_zero_left`, `Nat.weightedLahOn_zero_left`:
  $W(0, n, m) = \genfrac{[}{]}{0pt}{}{n}{m}$ and its finite-linear-order generalization.
- `Nat.weightedLah_one_left_add`:
  $W(1, n + 1, m + 1) + (n + 1)\genfrac{[}{]}{0pt}{}{n}{m}
  = (m + 1)\genfrac{[}{]}{0pt}{}{n + 1}{m + 1}$.
- `Nat.weightedLah_eq_sum_stirlingFirst`: Ferroni's closed formula expressing $W(\ell, n, m)$
  ($m \ge 1$) as an alternating binomial sum of products of unsigned Stirling numbers of the first
  kind.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset Polynomial

namespace Nat

section SubtypeHelpers

private def filterSubtype {α : Type*} (p : α → Prop) [DecidablePred p] :
    List α → List {y : α // p y} :=
  List.filterMap fun y ↦ if h : p y then some ⟨y, h⟩ else none

private lemma map_val_filterSubtype {α : Type*} (p : α → Prop) [DecidablePred p]
    {L : List α} (hL : ∀ y ∈ L, p y) :
    (filterSubtype p L).map Subtype.val = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha : p a := hL a List.mem_cons_self
    have ht : ∀ y ∈ t, p y := fun y hy ↦ hL y (List.mem_cons_of_mem a hy)
    simp only [filterSubtype, List.filterMap_cons, ha, ↓reduceDIte, List.map_cons]
    exact congrArg (a :: ·) (ih ht)

private lemma mem_toFinset_lo {α : Type*} [LinearOrder α] {x : α} {L : List α} :
    x ∈ @List.toFinset α LinearOrder.toDecidableEq L ↔ x ∈ L :=
  @List.mem_toFinset α LinearOrder.toDecidableEq L x

private lemma mem_biUnion_lo {α β : Type*} [LinearOrder β] {s : Finset α} {t : α → Finset β}
    {b : β} :
    b ∈ @Finset.biUnion α β LinearOrder.toDecidableEq s t ↔ ∃ a ∈ s, b ∈ t a := by
  let : DecidableEq β := LinearOrder.toDecidableEq
  exact Finset.mem_biUnion

private lemma map_val_blockWeight {α : Type*} [LinearOrder α] {p : α → Prop}
    (L : List {y : α // p y}) :
    (L.map Subtype.val).blockWeight = L.blockWeight := by
  cases L with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons, List.blockWeight_cons, List.filter_map, List.length_map]
    congr 2

private lemma card_filter_singleton_mem_weightedLahSetOn (α : Type*) [Fintype α] [LinearOrder α]
    (x : α) (m : ℕ) :
    ((weightedLahSetOn α 0 (m + 1)).filter fun P ↦ [x] ∈ P).card =
      weightedLah 0 (Fintype.card α - 1) m := by
  let β := {y : α // y ≠ x}
  have hcard_eq : Fintype.card β = Fintype.card α - 1 := by
    rw [show Fintype.card β = (Finset.univ.filter fun y : α ↦ y ≠ x).card from
      Fintype.card_subtype _]
    rw [show (Finset.univ.filter fun y : α ↦ y ≠ x) = Finset.univ.erase x by
      ext y; simp [Finset.mem_erase, and_comm]]
    exact Finset.card_erase_of_mem (Finset.mem_univ x)
  suffices hbij :
      ((weightedLahSetOn α 0 (m + 1)).filter fun P ↦ [x] ∈ P).card =
        (weightedLahSetOn β 0 m).card by
    rw [hbij, ← weightedLahOn_def, weightedLahOn_eq_weightedLah, hcard_eq]
  symm
  refine Finset.card_bij (fun Q _ ↦ insert [x] (Q.image (List.map Subtype.val))) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hQ
    have hinj : Function.Injective (List.map (Subtype.val : β → α)) :=
      List.map_injective_iff.mpr Subtype.val_injective
    have hnot : [x] ∉ Q.image (List.map (Subtype.val : β → α)) := by
      intro hm
      obtain ⟨L', _, hEq⟩ := Finset.mem_image.mp hm
      have hx_mem : x ∈ L'.map Subtype.val := hEq ▸ List.mem_singleton_self x
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hx_mem
      exact y.property hy
    refine Finset.mem_filter.mpr ⟨mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      Finset.mem_insert_self [x] _⟩
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, hc]
    · intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · exact ⟨by simp, List.nodup_singleton x⟩
      · obtain ⟨L', hL'Q, rfl⟩ := Finset.mem_image.mp hL'
        exact ⟨fun h ↦ (hnd L' hL'Q).1 (List.map_eq_nil_iff.mp h),
          (hnd L' hL'Q).2.map Subtype.val_injective⟩
    · intro L₁ hL₁ L₂ hL₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [mem_toFinset_lo] at ha₁ ha₂
      rcases Finset.mem_insert.mp hL₁ with rfl | h₁ <;>
        rcases Finset.mem_insert.mp hL₂ with rfl | h₂
      · exact hne rfl
      · obtain ⟨L₂', _, rfl⟩ := Finset.mem_image.mp h₂
        simp only [List.mem_singleton] at ha₁
        obtain ⟨y, _, hy⟩ := List.mem_map.mp ha₂
        exact y.property (hy.trans ha₁)
      · obtain ⟨L₁', _, rfl⟩ := Finset.mem_image.mp h₁
        simp only [List.mem_singleton] at ha₂
        obtain ⟨y, _, hy⟩ := List.mem_map.mp ha₁
        exact y.property (hy.trans ha₂)
      · obtain ⟨L₁', hL₁', rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨L₂', hL₂', rfl⟩ := Finset.mem_image.mp h₂
        obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.mp ha₁
        obtain ⟨y₂, hy₂, hyeq⟩ := List.mem_map.mp ha₂
        have hy_eq : y₁ = y₂ := Subtype.val_injective hyeq.symm
        exact Finset.disjoint_left.mp (hdisj hL₁' hL₂' (fun h ↦ hne (congrArg _ h)))
          (mem_toFinset_lo.mpr hy₁) (mem_toFinset_lo.mpr (hy_eq ▸ hy₂))
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, List.mem_toFinset,
        Finset.mem_univ, iff_true]
      by_cases hax : a = x
      · exact ⟨[x], Or.inl rfl, hax ▸ List.mem_singleton_self x⟩
      · have hy_mem : (⟨a, hax⟩ : β) ∈ Finset.univ := Finset.mem_univ _
        rw [← huniv] at hy_mem
        obtain ⟨L', hL'Q, hyL'⟩ := mem_biUnion_lo.mp hy_mem
        exact ⟨L'.map Subtype.val, Or.inr ⟨L', hL'Q, rfl⟩,
          List.mem_map.mpr ⟨⟨a, hax⟩, mem_toFinset_lo.mp hyL', rfl⟩⟩
    · rw [Finset.sum_insert hnot, Finset.sum_image (fun L₁ _ L₂ _ h ↦ hinj h)]
      simp only [List.blockWeight_cons, List.filter_nil, List.length_nil, zero_add]
      exact (Finset.sum_congr rfl fun L' _ ↦ map_val_blockWeight L').trans hwt
  · intro Q₁ _ Q₂ _ hEq
    have hnot₁ : [x] ∉ Q₁.image (List.map (Subtype.val : β → α)) := by
      intro hm; obtain ⟨L', _, hL'⟩ := Finset.mem_image.mp hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp (hL' ▸ List.mem_singleton_self x)
      exact y.property hy
    have hnot₂ : [x] ∉ Q₂.image (List.map (Subtype.val : β → α)) := by
      intro hm; obtain ⟨L', _, hL'⟩ := Finset.mem_image.mp hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp (hL' ▸ List.mem_singleton_self x)
      exact y.property hy
    have hEr := congrArg (fun S : Finset (List α) ↦ S.erase [x]) hEq
    simp only [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at hEr
    ext L'
    have hmem := congrArg (L'.map Subtype.val ∈ ·) hEr
    simp only [Finset.mem_image] at hmem
    have hinj : Function.Injective (List.map (Subtype.val : β → α)) :=
      List.map_injective_iff.mpr Subtype.val_injective
    constructor
    · intro hL'; obtain ⟨L'', hL'', hL''eq⟩ := (eq_iff_iff.mp hmem).mp ⟨L', hL', rfl⟩
      exact (hinj hL''eq) ▸ hL''
    · intro hL'; obtain ⟨L'', hL'', hL''eq⟩ := (eq_iff_iff.mp hmem).mpr ⟨L', hL', rfl⟩
      exact (hinj hL''eq) ▸ hL''
  · intro P hP
    obtain ⟨hPmem, hxP⟩ := Finset.mem_filter.mp hP
    obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hPmem
    have hx_not : ∀ L ∈ P.erase [x], x ∉ L := fun L hL hxL ↦ by
      obtain ⟨hne, hLP⟩ := Finset.mem_erase.mp hL
      exact Finset.disjoint_left.mp (hdisj hLP hxP hne) (mem_toFinset_lo.mpr hxL)
        (mem_toFinset_lo.mpr (List.mem_singleton_self x))
    let f : List α → List β := filterSubtype (· ≠ x)
    have hf_map : ∀ L ∈ P.erase [x], (f L).map Subtype.val = L := fun L hL ↦
      map_val_filterSubtype (· ≠ x) fun y hy heq ↦ hx_not L hL (heq ▸ hy)
    have hf_inj : Set.InjOn f ((P.erase [x] : Set (List α))) := fun L₁ h₁ L₂ h₂ hEq ↦ by
      rw [← hf_map L₁ h₁, ← hf_map L₂ h₂, hEq]
    let Q : Finset (List β) := (P.erase [x]).image f
    refine ⟨Q, mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem hxP, hc]
      omega
    · intro L' hL'
      obtain ⟨L, hLP, rfl⟩ := Finset.mem_image.mp hL'
      have hLP' := (Finset.mem_erase.mp hLP).2
      have hne_L : L ≠ [] := (hnd L hLP').1
      have hnd_L : L.Nodup := (hnd L hLP').2
      refine ⟨fun hemp ↦ hne_L ?_, ?_⟩
      · have h0 := hf_map L hLP
        rw [hemp, List.map_nil] at h0
        exact h0.symm
      · have hnd_map : ((f L).map Subtype.val).Nodup := by rw [hf_map L hLP]; exact hnd_L
        exact hnd_map.of_map
    · intro L₁' hL₁' L₂' hL₂' hne
      obtain ⟨L₁, h₁, rfl⟩ := Finset.mem_image.mp hL₁'
      obtain ⟨L₂, h₂, rfl⟩ := Finset.mem_image.mp hL₂'
      have h12 : L₁ ≠ L₂ := fun h ↦ hne (congrArg f h)
      have hd := hdisj (Finset.mem_erase.mp h₁).2 (Finset.mem_erase.mp h₂).2 h12
      rw [Function.onFun, Finset.disjoint_left] at hd ⊢
      intro y hy₁ hy₂
      have hy₁' : y.val ∈ L₁ := by
        rw [← hf_map L₁ h₁]
        exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₁, rfl⟩
      have hy₂' : y.val ∈ L₂ := by
        rw [← hf_map L₂ h₂]
        exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₂, rfl⟩
      exact hd (mem_toFinset_lo.mpr hy₁') (mem_toFinset_lo.mpr hy₂')
    · ext y
      simp only [Q, Finset.mem_biUnion, Finset.mem_image, mem_toFinset_lo, Finset.mem_univ,
        iff_true]
      have hy_mem : y.val ∈ Finset.univ := Finset.mem_univ _
      rw [← huniv] at hy_mem
      obtain ⟨L, hLP, hyL⟩ := Finset.mem_biUnion.mp hy_mem
      have hneL : L ≠ [x] := fun h ↦ by
        rw [h, mem_toFinset_lo, List.mem_singleton] at hyL
        exact y.property hyL
      have hLer : L ∈ P.erase [x] := Finset.mem_erase.mpr ⟨hneL, hLP⟩
      refine ⟨f L, ⟨L, hLer, rfl⟩, ?_⟩
      have hy_map : y.val ∈ (f L).map Subtype.val := by
        rw [hf_map L hLer]; exact mem_toFinset_lo.mp hyL
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy_map
      rwa [show y = z from Subtype.val_injective hzy.symm]
    · rw [Finset.sum_image hf_inj]
      have hsum_eq : ∑ L ∈ P.erase [x], (f L).blockWeight = ∑ L ∈ P.erase [x], L.blockWeight := by
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        exact (map_val_blockWeight (f L)).symm.trans (congrArg List.blockWeight (hf_map L hL))
      rw [hsum_eq]
      have hadd : ∑ L ∈ P.erase [x], L.blockWeight + [x].blockWeight = ∑ L ∈ P, L.blockWeight :=
        Finset.sum_erase_add P List.blockWeight hxP
      rw [hwt] at hadd
      omega
    · have himg : Q.image (List.map (Subtype.val : β → α)) = P.erase [x] := by
        rw [Finset.image_image]
        ext L
        simp only [Finset.mem_image, Function.comp_def]
        exact ⟨fun ⟨L', hL', hEq⟩ ↦ (hf_map L' hL' ▸ hEq) ▸ hL',
          fun hL ↦ ⟨L, hL, hf_map L hL⟩⟩
      rw [himg, Finset.insert_erase hxP]

end SubtypeHelpers

section ZeroAndOneWeight

private def insertAfter {n : ℕ} (x : Fin n) : List (Fin n) → List (Fin (n + 1))
  | [] => []
  | a :: t =>
    if a = x then a.castSucc :: Fin.last n :: t.map Fin.castSucc
    else a.castSucc :: insertAfter x t

private def removeLast {n : ℕ} : List (Fin (n + 1)) → List (Fin n) :=
  List.filterMap fun y ↦ if h : y = Fin.last n then none else some (y.castPred h)

private lemma removeLast_cons_last {n : ℕ} (t : List (Fin (n + 1))) :
    removeLast (Fin.last n :: t) = removeLast t := by
  simp [removeLast]

private lemma removeLast_cons_ne {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ Fin.last n)
    (t : List (Fin (n + 1))) :
    removeLast (a :: t) = a.castPred ha :: removeLast t := by
  simp [removeLast, ha]

private def predBeforeLast {n : ℕ} : List (Fin (n + 1)) → Option (Fin n)
  | [] => none
  | [_] => none
  | a :: b :: t =>
    if b = Fin.last n then
      if ha : a = Fin.last n then none else some (a.castPred ha)
    else predBeforeLast (b :: t)

private lemma removeLast_map_castSucc {n : ℕ} (L : List (Fin n)) :
    removeLast (L.map Fin.castSucc) = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, removeLast_cons_ne (Fin.castSucc_ne_last a)]
    exact congrArg₂ (· :: ·) (Fin.ext rfl) ih

private lemma map_castSucc_removeLast_of_notMem {n : ℕ} {L : List (Fin (n + 1))}
    (hlast : Fin.last n ∉ L) : (removeLast L).map Fin.castSucc = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ Fin.last n := fun h ↦ hlast (h ▸ List.mem_cons_self)
    have ht : Fin.last n ∉ t := fun h ↦ hlast (List.mem_cons_of_mem a h)
    rw [removeLast_cons_ne ha, List.map_cons]
    exact congrArg₂ (· :: ·) (Fin.ext rfl) (ih ht)

private lemma insertAfter_eq_map_of_notMem {n : ℕ} {x : Fin n} {L : List (Fin n)} (hx : x ∉ L) :
    insertAfter x L = L.map Fin.castSucc := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have hax : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxt : x ∉ t := fun h ↦ hx (List.mem_cons_of_mem a h)
    simp only [insertAfter, hax, ↓reduceIte, List.map_cons, ih hxt]

private lemma removeLast_insertAfter {n : ℕ} (x : Fin n) (L : List (Fin n)) :
    removeLast (insertAfter x L) = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases hax : a = x
    · simp only [insertAfter, hax, ↓reduceIte]
      rw [removeLast_cons_ne (Fin.castSucc_ne_last x),
        removeLast_cons_last, removeLast_map_castSucc]
      exact congrArg (· :: t) (Fin.ext (by simp))
    · simp only [insertAfter, hax, ↓reduceIte]
      rw [removeLast_cons_ne (Fin.castSucc_ne_last a)]
      exact congrArg₂ (· :: ·) (Fin.ext rfl) ih

private lemma mem_insertAfter_iff {n : ℕ} {x : Fin n} {L : List (Fin n)} {z : Fin (n + 1)} :
    z ∈ insertAfter x L ↔ (z = Fin.last n ∧ x ∈ L) ∨ ∃ y ∈ L, y.castSucc = z := by
  induction L with
  | nil => simp [insertAfter]
  | cons a t ih =>
    by_cases hax : a = x
    · simp only [insertAfter, hax, ↓reduceIte, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inl trivial⟩
        · exact Or.inr ⟨y, Or.inr hy, rfl⟩
      · rintro (⟨rfl, _⟩ | ⟨y, (rfl | hy), rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
    · simp only [insertAfter, hax, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨rfl, hxt⟩ | ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inr hxt⟩
        · exact Or.inr ⟨y, Or.inr hy, rfl⟩
      · rintro (⟨rfl, (ha | hxt)⟩ | ⟨y, (rfl | hy), rfl⟩)
        · exact absurd ha (Ne.symm hax)
        · exact Or.inr (Or.inl ⟨rfl, hxt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)

private lemma mem_removeLast_iff {n : ℕ} {L : List (Fin (n + 1))} {y : Fin n} :
    y ∈ removeLast L ↔ y.castSucc ∈ L := by
  simp only [removeLast, List.mem_filterMap]
  constructor
  · rintro ⟨z, hzL, hz⟩
    split_ifs at hz with hzn
    · simp only [Option.some.injEq] at hz
      rw [← hz]
      simpa [show (z.castPred hzn).castSucc = z from Fin.ext rfl] using hzL
  · intro hyL
    refine ⟨y.castSucc, hyL, ?_⟩
    simp [Fin.castSucc_ne_last y]

private lemma insertAfter_ne_nil {n : ℕ} {x : Fin n} {L : List (Fin n)} (hL : L ≠ []) :
    insertAfter x L ≠ [] := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    by_cases hax : a = x <;> simp [insertAfter, hax]

private lemma insertAfter_nodup {n : ℕ} {x : Fin n} {L : List (Fin n)} (hnd : L.Nodup) :
    (insertAfter x L).Nodup := by
  induction L with
  | nil => simp [insertAfter]
  | cons a t ih =>
    obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · simp only [insertAfter, hax, ↓reduceIte, List.nodup_cons, List.mem_cons, List.mem_map,
        not_or, not_exists, not_and]
      refine ⟨⟨Fin.castSucc_ne_last x,
        fun y hy hEq ↦ hat (hax ▸ Fin.castSucc_injective _ hEq ▸ hy)⟩,
        ⟨fun y _ hy ↦ Fin.castSucc_ne_last y hy,
          hndt.map (Fin.castSucc_injective (n := n))⟩⟩
    · simp only [insertAfter, hax, ↓reduceIte, List.nodup_cons, mem_insertAfter_iff, not_or,
        not_and, not_exists]
      exact ⟨⟨fun h _ ↦ Fin.castSucc_ne_last a h,
        fun y hy hEq ↦ hat (Fin.castSucc_injective _ hEq ▸ hy)⟩, ih hndt⟩

private lemma insertAfter_blockWeight_zero {n : ℕ} {x : Fin n} {L : List (Fin n)}
    (hL : L ≠ []) (hbw : L.blockWeight = 0) :
    (insertAfter x L).blockWeight = 0 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    simp only [List.blockWeight_cons, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_lt] at hbw
    by_cases hax : a = x
    · simp only [insertAfter, hax, ↓reduceIte, List.blockWeight_cons, List.length_eq_zero_iff,
        List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact Fin.le_last _
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hzt
        rw [← hax]
        exact Fin.castSucc_le_castSucc_iff.mpr (hbw y hy)
    · simp only [insertAfter, hax, ↓reduceIte, List.blockWeight_cons, List.length_eq_zero_iff,
        List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
      intro z hz
      rcases mem_insertAfter_iff.mp hz with ⟨rfl, _⟩ | ⟨y, hy, rfl⟩
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.mpr (hbw y hy)

private lemma removeLast_blockWeight_zero {n : ℕ} {L : List (Fin (n + 1))} (hL : L ≠ [])
    (hhead : L[0]'(List.length_pos_iff.mpr hL) ≠ Fin.last n) (hbw : L.blockWeight = 0) :
    removeLast L ≠ [] ∧ (removeLast L).blockWeight = 0 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    simp only [List.getElem_cons_zero] at hhead
    simp only [List.blockWeight_cons, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_lt] at hbw
    rw [removeLast_cons_ne hhead]
    refine ⟨by simp, ?_⟩
    simp only [List.blockWeight_cons, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_lt]
    intro y hy
    have hyt : y.castSucc ∈ t := mem_removeLast_iff.mp hy
    have hle := hbw y.castSucc hyt
    rw [Fin.le_def] at hle ⊢
    exact hle

private lemma insertAfter_length_ge_two {n : ℕ} {x : Fin n} {L : List (Fin n)} (hx : x ∈ L) :
    2 ≤ (insertAfter x L).length := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · simp [insertAfter, hax]
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp only [insertAfter, hax, ↓reduceIte, List.length_cons]
      have hlen := ih hxt
      omega

private lemma predBeforeLast_insertAfter {n : ℕ} {x : Fin n} {L : List (Fin n)} (hnd : L.Nodup)
    (hx : x ∈ L) :
    predBeforeLast (insertAfter x L) = some x := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    have hndt := (List.nodup_cons.mp hnd).2
    by_cases hax : a = x
    · simp [insertAfter, hax, predBeforeLast, Fin.castSucc_ne_last x]
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      cases t with
      | nil => simp at hxt
      | cons b t' =>
        by_cases hbx : b = x
        · simp [insertAfter, hax, hbx, predBeforeLast, Fin.castSucc_ne_last x]
        · have hb_head : predBeforeLast (a.castSucc :: insertAfter x (b :: t')) =
              predBeforeLast (insertAfter x (b :: t')) := by
            simp only [insertAfter, hbx, ↓reduceIte, predBeforeLast, Fin.castSucc_ne_last b,
              ↓reduceIte]
          rw [show insertAfter x (a :: b :: t') = a.castSucc :: insertAfter x (b :: t') by
            simp [insertAfter, hax], hb_head]
          exact ih hndt hxt

private lemma predBeforeLast_mem {n : ℕ} {L : List (Fin (n + 1))} {x : Fin n}
    (hpred : predBeforeLast L = some x) : x.castSucc ∈ L := by
  induction L with
  | nil => simp [predBeforeLast] at hpred
  | cons a t ih =>
    cases t with
    | nil => simp [predBeforeLast] at hpred
    | cons b t' =>
      simp only [predBeforeLast] at hpred
      split_ifs at hpred with h1 h2
      · simp only [Option.some.injEq] at hpred
        rw [← hpred, show (a.castPred h2).castSucc = a from Fin.ext rfl]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hpred)

private lemma exists_predBeforeLast_of_mem_last {n : ℕ} :
    ∀ (L : List (Fin (n + 1))), L.Nodup → Fin.last n ∈ L →
      (∀ hpos : 0 < L.length, L[0]'hpos ≠ Fin.last n) →
      ∃ x : Fin n, predBeforeLast L = some x ∧ insertAfter x (removeLast L) = L
  | [], _, hlast, _ => by simp at hlast
  | a :: t, hnd, hlast, hhead => by
    have ha : a ≠ Fin.last n := hhead (Nat.zero_lt_succ _)
    have ht_last : Fin.last n ∈ t := (List.mem_cons.mp hlast).resolve_left ha.symm
    obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    cases t with
    | nil => simp at ht_last
    | cons b t' =>
      by_cases hb : b = Fin.last n
      · have hnot : Fin.last n ∉ t' := fun hm ↦ (List.nodup_cons.mp hndt).1 (hb ▸ hm)
        refine ⟨a.castPred ha, ?_, ?_⟩
        · simp [predBeforeLast, ha, hb]
        · have heq : (a.castPred ha).castSucc = a := Fin.ext rfl
          simp only [removeLast_cons_ne ha, hb, removeLast_cons_last, insertAfter, ↓reduceIte, heq]
          exact congrArg (a :: ·) (congrArg (Fin.last n :: ·)
            (map_castSucc_removeLast_of_notMem hnot))
      · obtain ⟨x, hx_pred, hx_ins⟩ :=
          exists_predBeforeLast_of_mem_last (b :: t') hndt ht_last (fun _ ↦ hb)
        have hax : a.castPred ha ≠ x := by
          intro hEq
          have hxmem : x.castSucc ∈ b :: t' := predBeforeLast_mem hx_pred
          have heqa : (a.castPred ha).castSucc = a := Fin.ext rfl
          exact hat (heqa ▸ hEq ▸ hxmem)
        refine ⟨x, ?_, ?_⟩
        · simp [predBeforeLast, hb, hx_pred]
        · simp only [removeLast_cons_ne ha, insertAfter, hax, ↓reduceIte]
          have heq : (a.castPred ha).castSucc = a := Fin.ext rfl
          rw [heq]
          exact congrArg (a :: ·) hx_ins

private lemma removeLast_nodup {n : ℕ} {L : List (Fin (n + 1))} (hnd : L.Nodup) :
    (removeLast L).Nodup := by
  induction L with
  | nil => simp [removeLast]
  | cons a t ih =>
    obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    by_cases ha : a = Fin.last n
    · rw [ha, removeLast_cons_last]
      exact ih hndt
    · rw [removeLast_cons_ne ha, List.nodup_cons]
      refine ⟨fun hmem ↦ hat ?_, ih hndt⟩
      have hcast := mem_removeLast_iff.mp hmem
      rwa [show (a.castPred ha).castSucc = a from Fin.ext rfl] at hcast

private lemma weightedLah_zero_succ_succ (n m : ℕ) :
    weightedLah 0 (n + 1) (m + 1) = n * weightedLah 0 n (m + 1) + weightedLah 0 n m := by
  classical
  rw [weightedLah_def, weightedLahOn_def,
    ← Finset.card_filter_add_card_filter_not (fun P ↦ [Fin.last n] ∈ P)
      (s := weightedLahSetOn (Fin (n + 1)) 0 (m + 1)), add_comm]
  have h1 : ((weightedLahSetOn (Fin (n + 1)) 0 (m + 1)).filter fun P ↦ [Fin.last n] ∈ P).card =
      weightedLah 0 n m := by
    simpa using card_filter_singleton_mem_weightedLahSetOn (Fin (n + 1)) (Fin.last n) m
  have h2 : ((weightedLahSetOn (Fin (n + 1)) 0 (m + 1)).filter fun P ↦ [Fin.last n] ∉ P).card =
      n * weightedLah 0 n (m + 1) := by
    rw [weightedLah_def, weightedLahOn_def]
    conv_rhs => rw [show n * (weightedLahSetOn (Fin n) 0 (m + 1)).card =
      (Finset.univ : Finset (Fin n)).card * (weightedLahSetOn (Fin n) 0 (m + 1)).card by
      rw [Finset.card_fin], ← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun (p : Fin n × Finset (List (Fin n))) _ ↦ p.2.image (insertAfter p.1)) ?_ ?_ ?_
    · rintro ⟨x, Q⟩ hp
      obtain ⟨_, hQ⟩ := Finset.mem_product.mp hp
      obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hQ
      have hinj : Set.InjOn (insertAfter x) (Q : Set (List (Fin n))) := fun L₁ _ L₂ _ hEq ↦ by
        rw [← removeLast_insertAfter x L₁, ← removeLast_insertAfter x L₂, hEq]
      refine Finset.mem_filter.mpr ⟨mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injOn hinj, hc]
      · intro L' hL'
        obtain ⟨L, hLQ, rfl⟩ := Finset.mem_image.mp hL'
        exact ⟨insertAfter_ne_nil (hnd L hLQ).1, insertAfter_nodup (hnd L hLQ).2⟩
      · intro L₁' hL₁' L₂' hL₂' hne
        obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hL₁'
        obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hL₂'
        have h12 : L₁ ≠ L₂ := fun h ↦ hne (congrArg _ h)
        have hd := hdisj hL₁ hL₂ h12
        rw [Function.onFun, Finset.disjoint_left] at hd ⊢
        intro z hz₁ hz₂
        rw [List.mem_toFinset, mem_insertAfter_iff] at hz₁ hz₂
        rcases hz₁ with ⟨rfl, hx₁⟩ | ⟨y₁, hy₁, rfl⟩ <;>
          rcases hz₂ with ⟨hz_last, hx₂⟩ | ⟨y₂, hy₂, hEq⟩
        · exact hd (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx₂)
        · exact Fin.castSucc_ne_last y₂ hEq
        · exact Fin.castSucc_ne_last y₁ hz_last
        · have hy_eq : y₁ = y₂ := Fin.castSucc_injective _ hEq.symm
          exact hd (List.mem_toFinset.mpr hy₁) (List.mem_toFinset.mpr (hy_eq ▸ hy₂))
      · ext z
        simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
          iff_true]
        by_cases hz : z = Fin.last n
        · subst hz
          have hx_mem : x ∈ Q.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
          obtain ⟨L, hLQ, hxL⟩ := Finset.mem_biUnion.mp hx_mem
          exact ⟨insertAfter x L, ⟨L, hLQ, rfl⟩,
            mem_insertAfter_iff.mpr (Or.inl ⟨rfl, List.mem_toFinset.mp hxL⟩)⟩
        · let y := z.castPred hz
          have hy_mem : y ∈ Q.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
          obtain ⟨L, hLQ, hyL⟩ := Finset.mem_biUnion.mp hy_mem
          exact ⟨insertAfter x L, ⟨L, hLQ, rfl⟩,
            mem_insertAfter_iff.mpr (Or.inr ⟨y, List.mem_toFinset.mp hyL, Fin.ext rfl⟩)⟩
      · rw [Finset.sum_image hinj]
        refine Finset.sum_eq_zero fun L hL ↦ ?_
        have hbw0 : L.blockWeight = 0 := Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL).trans_eq hwt)
        exact insertAfter_blockWeight_zero (hnd L hL).1 hbw0
      · intro hmem
        obtain ⟨L, _, hEq⟩ := Finset.mem_image.mp hmem
        have hlast_mem : Fin.last n ∈ insertAfter x L := hEq ▸ List.mem_singleton_self _
        have hxL : x ∈ L := by
          rcases mem_insertAfter_iff.mp hlast_mem with ⟨_, hx⟩ | ⟨y, _, hy⟩
          · exact hx
          · exact absurd hy (Fin.castSucc_ne_last y)
        have hlen := insertAfter_length_ge_two hxL
        rw [hEq, List.length_singleton] at hlen
        omega
    · rintro ⟨x₁, Q₁⟩ hp₁ ⟨x₂, Q₂⟩ hp₂ hEq
      obtain ⟨_, hQ₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨_, hQ₂⟩ := Finset.mem_product.mp hp₂
      have huniv₁ := (mem_weightedLahSetOn_iff.mp hQ₁).2.2.2.1
      have hnd₁ := (mem_weightedLahSetOn_iff.mp hQ₁).2.1
      have hx_mem : x₁ ∈ Q₁.biUnion List.toFinset := by rw [huniv₁]; exact Finset.mem_univ _
      obtain ⟨L₁, hL₁, hxL₁⟩ := Finset.mem_biUnion.mp hx_mem
      have hxL₁' : x₁ ∈ L₁ := List.mem_toFinset.mp hxL₁
      have himg_mem : insertAfter x₁ L₁ ∈ Q₂.image (insertAfter x₂) := by
        rw [← hEq]; exact Finset.mem_image.mpr ⟨L₁, hL₁, rfl⟩
      obtain ⟨L₂, hL₂, hL₂eq⟩ := Finset.mem_image.mp himg_mem
      have hlast_mem : Fin.last n ∈ insertAfter x₂ L₂ := by
        rw [hL₂eq]; exact mem_insertAfter_iff.mpr (Or.inl ⟨rfl, hxL₁'⟩)
      have hxL₂ : x₂ ∈ L₂ := by
        rcases mem_insertAfter_iff.mp hlast_mem with ⟨_, hx⟩ | ⟨y, _, hy⟩
        · exact hx
        · exact absurd hy (Fin.castSucc_ne_last y)
      have hx_eq : x₁ = x₂ := by
        have h1 := predBeforeLast_insertAfter (hnd₁ L₁ hL₁).2 hxL₁'
        have h2 := predBeforeLast_insertAfter ((mem_weightedLahSetOn_iff.mp hQ₂).2.1 L₂ hL₂).2 hxL₂
        rw [hL₂eq, h1] at h2
        exact Option.some.inj h2
      subst hx_eq
      have hQ_eq : Q₁ = Q₂ := by
        have hmap := congrArg (Finset.image removeLast) hEq
        change (Q₁.image (insertAfter x₁)).image removeLast =
          (Q₂.image (insertAfter x₁)).image removeLast at hmap
        rw [Finset.image_image, Finset.image_image] at hmap
        have hid : ∀ Q : Finset (List (Fin n)),
            Q.image (removeLast ∘ insertAfter x₁) = Q := fun Q ↦ by
          ext L
          simp only [Finset.mem_image, Function.comp_def, removeLast_insertAfter]
          exact ⟨fun ⟨L', hL', h⟩ ↦ h ▸ hL', fun hL ↦ ⟨L, hL, rfl⟩⟩
        rw [hid Q₁, hid Q₂] at hmap
        exact hmap
      exact Prod.ext rfl hQ_eq
    · intro P hP
      obtain ⟨hPmem, hnot⟩ := Finset.mem_filter.mp hP
      obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hPmem
      have hlast_mem : Fin.last n ∈ P.biUnion List.toFinset := by
        rw [huniv]; exact Finset.mem_univ _
      obtain ⟨L₀, hL₀P, hlast_L₀⟩ := Finset.mem_biUnion.mp hlast_mem
      have hlast_L₀' : Fin.last n ∈ L₀ := List.mem_toFinset.mp hlast_L₀
      have hL₀_bw : L₀.blockWeight = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL₀P).trans_eq hwt)
      have hL₀_head : ∀ hpos : 0 < L₀.length, L₀[0]'hpos ≠ Fin.last n := by
        intro hpos h0
        have hle := (List.blockWeight_eq_zero_iff (hnd L₀ hL₀P).1 (hnd L₀ hL₀P).2).mp hL₀_bw
        have hlen1 : L₀.length = 1 := by
          by_contra hne1
          have h1lt : 1 < L₀.length := by omega
          have h1le := hle (L₀[1]'h1lt) (List.getElem_mem h1lt)
          rw [h0] at h1le
          have hlast_eq : L₀[1]'h1lt = Fin.last n := _root_.le_antisymm (Fin.le_last _) h1le
          have hinj : (0 : ℕ) = 1 := ((hnd L₀ hL₀P).2.getElem_inj_iff).mp (h0.trans hlast_eq.symm)
          omega
        cases L₀ with
        | nil => simp at hlen1
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.getElem_cons_zero] at h0
            exact hnot (h0 ▸ hL₀P)
          | cons _ _ => simp at hlen1
      obtain ⟨x, hx_pred, hx_ins⟩ :=
        exists_predBeforeLast_of_mem_last L₀ (hnd L₀ hL₀P).2 hlast_L₀' hL₀_head
      have hx_cast_mem : x.castSucc ∈ L₀ := predBeforeLast_mem hx_pred
      have hins_eq : ∀ L ∈ P, insertAfter x (removeLast L) = L := fun L hL ↦ by
        by_cases hLL₀ : L = L₀
        · exact hLL₀ ▸ hx_ins
        · have hd := hdisj hL hL₀P hLL₀
          have hnot_last : Fin.last n ∉ L := fun hm ↦
            Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hlast_L₀')
          have hnot_x : x ∉ removeLast L := fun hm ↦
            Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (mem_removeLast_iff.mp hm))
              (List.mem_toFinset.mpr hx_cast_mem)
          rw [insertAfter_eq_map_of_notMem hnot_x, map_castSucc_removeLast_of_notMem hnot_last]
      have hhead_all : ∀ L ∈ P, ∀ hpos : 0 < L.length, L[0]'hpos ≠ Fin.last n := fun L hL hpos ↦ by
        by_cases hLL₀ : L = L₀
        · subst hLL₀; exact hL₀_head hpos
        · intro h0
          have hmem : Fin.last n ∈ L := h0 ▸ List.getElem_mem hpos
          exact Finset.disjoint_left.mp (hdisj hL hL₀P hLL₀) (List.mem_toFinset.mpr hmem)
            (List.mem_toFinset.mpr hlast_L₀')
      have hrem_inj : Set.InjOn removeLast (P : Set (List (Fin (n + 1)))) :=
        fun L₁ hL₁ L₂ hL₂ hEq ↦ by
          rw [← hins_eq L₁ hL₁, ← hins_eq L₂ hL₂, hEq]
      let Q : Finset (List (Fin n)) := P.image removeLast
      refine ⟨(x, Q), Finset.mem_product.mpr ⟨Finset.mem_univ x,
        mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
      · rw [Finset.card_image_of_injOn hrem_inj, hc]
      · intro L' hL'
        obtain ⟨L, hLP, rfl⟩ := Finset.mem_image.mp hL'
        exact ⟨(removeLast_blockWeight_zero (hnd L hLP).1
          (hhead_all L hLP (List.length_pos_iff.mpr (hnd L hLP).1))
          (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hLP).trans_eq
            hwt))).1, removeLast_nodup (hnd L hLP).2⟩
      · intro L₁' hL₁' L₂' hL₂' hne
        obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hL₁'
        obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hL₂'
        have h12 : L₁ ≠ L₂ := fun h ↦ hne (congrArg _ h)
        have hd := hdisj hL₁ hL₂ h12
        rw [Function.onFun, Finset.disjoint_left] at hd ⊢
        intro y hy₁ hy₂
        rw [List.mem_toFinset, mem_removeLast_iff] at hy₁ hy₂
        exact hd (List.mem_toFinset.mpr hy₁) (List.mem_toFinset.mpr hy₂)
      · ext y
        simp only [Q, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
          iff_true]
        have hy_mem : y.castSucc ∈ P.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
        obtain ⟨L, hLP, hyL⟩ := Finset.mem_biUnion.mp hy_mem
        exact ⟨removeLast L, ⟨L, hLP, rfl⟩, mem_removeLast_iff.mpr (List.mem_toFinset.mp hyL)⟩
      · rw [Finset.sum_image hrem_inj]
        refine Finset.sum_eq_zero fun L hL ↦ ?_
        exact (removeLast_blockWeight_zero (hnd L hL).1
          (hhead_all L hL (List.length_pos_iff.mpr (hnd L hL).1))
          (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL).trans_eq
            hwt))).2
      · rw [Finset.image_image]
        ext L
        simp only [Finset.mem_image, Function.comp_def]
        exact ⟨fun ⟨L', hL', hEq⟩ ↦ (hins_eq L' hL' ▸ hEq) ▸ hL',
          fun hL ↦ ⟨L, hL, hins_eq L hL⟩⟩
  rw [h1, h2]

/-- Zero-weight weighted Lah numbers equal unsigned Stirling numbers of the first kind:
$W(0, n, m) = \genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem weightedLah_zero_left (n m : ℕ) : weightedLah 0 n m = Nat.stirlingFirst n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => rw [weightedLah_zero_succ, stirlingFirst_zero_succ]
  | succ n ih =>
    cases m with
    | zero => rw [weightedLah_succ_zero, stirlingFirst_succ_zero]
    | succ m =>
      rw [weightedLah_zero_succ_succ, ih (m + 1), ih m, stirlingFirst_succ_succ]

/-- For any finite linearly ordered type `α`, $W_\alpha(0, m) = \genfrac{[}{]}{0pt}{}{|\alpha|}{m}$.
-/
theorem weightedLahOn_zero_left (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ) :
    weightedLahOn α 0 m = Nat.stirlingFirst (Fintype.card α) m := by
  rw [weightedLahOn_eq_weightedLah, weightedLah_zero_left]

private lemma coeff_prod_geomBlock_zero_one {ι : Type*} (P : Finset ι) (len : ι → ℕ)
    (hlen : ∀ L ∈ P, 1 ≤ len L) :
    (∏ L ∈ P, ∑ j ∈ Finset.range (len L), (X : ℕ[X]) ^ j).coeff 0 = 1 ∧
    (∏ L ∈ P, ∑ j ∈ Finset.range (len L), (X : ℕ[X]) ^ j).coeff 1 =
      (P.filter fun L ↦ 2 ≤ len L).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert L P hLP ih =>
    have hL1 : 1 ≤ len L := hlen L (Finset.mem_insert_self L P)
    obtain ⟨ih0, ih1⟩ := ih fun L' hL' ↦ hlen L' (Finset.mem_insert_of_mem hL')
    set f : ℕ[X] := ∑ j ∈ Finset.range (len L), (X : ℕ[X]) ^ j
    set g : ℕ[X] := ∏ L' ∈ P, ∑ j ∈ Finset.range (len L'), (X : ℕ[X]) ^ j
    have hf0 : f.coeff 0 = 1 := by
      simp only [f, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> omega
    have hf1 : f.coeff 1 = if 2 ≤ len L then 1 else 0 := by
      simp only [f, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> omega
    rw [Finset.prod_insert hLP]
    refine ⟨?_, ?_⟩
    · rw [mul_coeff_zero, hf0, ih0, mul_one]
    · rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j) 1,
        Finset.sum_range_succ, Finset.sum_range_one]
      change f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = _
      rw [hf0, one_mul, ih1, hf1, ih0, mul_one, Finset.filter_insert]
      by_cases h2 : 2 ≤ len L
      · have hnot : L ∉ P.filter (fun L' ↦ 2 ≤ len L') := fun h ↦ hLP (Finset.mem_filter.mp h).1
        simp only [h2, ↓reduceIte, Finset.card_insert_of_notMem hnot]
      · simp only [h2, ↓reduceIte, add_zero]

/-- Weight-one weighted Lah identity:
$W(1, n + 1, m + 1) + (n + 1)\genfrac{[}{]}{0pt}{}{n}{m} =
(m + 1)\genfrac{[}{]}{0pt}{}{n + 1}{m + 1}$. -/
theorem weightedLah_one_left_add (n m : ℕ) :
    weightedLah 1 (n + 1) (m + 1) + (n + 1) * Nat.stirlingFirst n m =
      (m + 1) * Nat.stirlingFirst (n + 1) (m + 1) := by
  classical
  have hpoly := congrArg (fun p : ℕ[X] ↦ p.coeff 1) (weightPoly_eq_sum (Fin (n + 1)) (m + 1))
  rw [coeff_weightPoly, ← weightedLah_def, finsetSum_coeff] at hpoly
  have hge2 : ∀ P ∈ weightedLahSet 0 (n + 1) (m + 1),
      (∏ L ∈ P, ∑ j ∈ Finset.range L.length, (X : ℕ[X]) ^ j).coeff 1 =
        (P.filter fun L ↦ 2 ≤ L.length).card := fun P hP ↦ by
    have hnd := (mem_weightedLahSet_iff.mp hP).2.1
    exact (coeff_prod_geomBlock_zero_one P List.length fun L hL ↦
      List.length_pos_iff.mpr (hnd L hL).1).2
  have h1 : weightedLah 1 (n + 1) (m + 1) =
      ∑ P ∈ weightedLahSet 0 (n + 1) (m + 1), (P.filter fun L ↦ 2 ≤ L.length).card :=
    hpoly.trans (Finset.sum_congr rfl hge2)
  have hsing : ∀ P ∈ weightedLahSet 0 (n + 1) (m + 1),
      (P.filter fun L ↦ L.length = 1).card =
        (Finset.univ.filter fun x : Fin (n + 1) ↦ [x] ∈ P).card := fun P _ ↦ by
    symm
    refine Finset.card_bij (fun x _ ↦ [x]) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
    · intro x _ y _ hEq
      exact List.head_eq_of_cons_eq hEq
    · intro L hL
      obtain ⟨hLP, hlen⟩ := Finset.mem_filter.mp hL
      cases L with
      | nil => simp at hlen
      | cons x t =>
        cases t with
        | nil => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hLP⟩, rfl⟩
        | cons _ _ => simp at hlen
  have hsum_sing :
      ∑ P ∈ weightedLahSet 0 (n + 1) (m + 1), (P.filter fun L ↦ L.length = 1).card =
        (n + 1) * Nat.stirlingFirst n m := by
    rw [Finset.sum_congr rfl hsing]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      ∑ x : Fin (n + 1), ∑ P ∈ weightedLahSet 0 (n + 1) (m + 1), (if [x] ∈ P then 1 else 0)
          = ∑ x : Fin (n + 1),
              ((weightedLahSet 0 (n + 1) (m + 1)).filter fun P ↦ [x] ∈ P).card := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _x : Fin (n + 1), weightedLah 0 n m := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simpa [weightedLahSet_def] using
              card_filter_singleton_mem_weightedLahSetOn (Fin (n + 1)) x m
      _ = (n + 1) * Nat.stirlingFirst n m := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, weightedLah_zero_left]
  have hsplit : ∀ P ∈ weightedLahSet 0 (n + 1) (m + 1),
      (P.filter fun L ↦ 2 ≤ L.length).card + (P.filter fun L ↦ L.length = 1).card = m + 1 := by
    intro P hP
    obtain ⟨hc, hnd, _, _, _⟩ := mem_weightedLahSet_iff.mp hP
    have hdisj : Disjoint (P.filter fun L ↦ 2 ≤ L.length) (P.filter fun L ↦ L.length = 1) := by
      rw [Finset.disjoint_left]
      intro L h1L h2L
      have ha := (Finset.mem_filter.mp h1L).2
      have hb := (Finset.mem_filter.mp h2L).2
      omega
    have hunion : P.filter (fun L ↦ 2 ≤ L.length) ∪ P.filter (fun L ↦ L.length = 1) = P := by
      ext L
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hLP, _⟩ | ⟨hLP, _⟩) <;> exact hLP
      · intro hLP
        have hpos : 1 ≤ L.length := List.length_pos_iff.mpr (hnd L hLP).1
        rcases lt_or_ge L.length 2 with hlt | hge
        · exact Or.inr ⟨hLP, by omega⟩
        · exact Or.inl ⟨hLP, hge⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hc]
  calc
    weightedLah 1 (n + 1) (m + 1) + (n + 1) * Nat.stirlingFirst n m
        = ∑ P ∈ weightedLahSet 0 (n + 1) (m + 1),
            ((P.filter fun L ↦ 2 ≤ L.length).card + (P.filter fun L ↦ L.length = 1).card) := by
          rw [h1, ← hsum_sing, ← Finset.sum_add_distrib]
    _ = ∑ _P ∈ weightedLahSet 0 (n + 1) (m + 1), (m + 1) := Finset.sum_congr rfl hsplit
    _ = (m + 1) * Nat.stirlingFirst (n + 1) (m + 1) := by
          rw [Finset.sum_const, smul_eq_mul, weightedLahSet_def, ← weightedLahOn_def,
            ← weightedLah_def, weightedLah_zero_left, mul_comm]

end ZeroAndOneWeight

section ClosedFormula

private lemma prod_one_sub_X_pow {ι : Type*} (P : Finset ι) (len : ι → ℕ) :
    ∏ B ∈ P, (1 - (X : ℤ[X]) ^ len B) =
      ∑ S ∈ P.powerset, C ((-1 : ℤ) ^ S.card) * (X : ℤ[X]) ^ ∑ B ∈ S, len B := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have hdisj : Disjoint P.powerset (P.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hSP hSim
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSim
      exact ha (Finset.mem_powerset.mp hSP (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (P.powerset : Set (Finset ι)) := fun S₁ h₁ S₂ h₂ hEq ↦ by
      have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
      have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
      have hEr := congrArg (Finset.erase · a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using hEr
    rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.powerset_insert,
      Finset.sum_union hdisj, Finset.sum_image hinj, sub_eq_add_neg, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS, pow_succ, C_mul, pow_add]
    simp only [map_neg, map_one]
    ring

private lemma card_fiber_partition_powerset (n m j k : ℕ) (hk : k ≤ m) :
    (((weightedLahSet 0 n m).sigma Finset.powerset).filter
        (fun PS ↦ PS.2.card = k ∧ ∑ B ∈ PS.2, B.length = j)).card =
      n.choose j * Nat.stirlingFirst j k * Nat.stirlingFirst (n - j) (m - k) := by
  let Sig := ((weightedLahSet 0 n m).sigma Finset.powerset).filter
    fun PS ↦ PS.2.card = k ∧ ∑ B ∈ PS.2, B.length = j
  by_cases hjn : j ≤ n
  · have hmem_pow : ∀ PS ∈ Sig, PS.2.biUnion List.toFinset ∈
        (Finset.univ : Finset (Fin n)).powersetCard j := fun PS hPS ↦ by
      obtain ⟨hPS1, _, hsumj⟩ := Finset.mem_filter.mp hPS
      obtain ⟨hP, hSP⟩ := Finset.mem_sigma.mp hPS1
      have hnd := (mem_weightedLahSet_iff.mp hP).2.1
      have hdisj := (mem_weightedLahSet_iff.mp hP).2.2.1
      have hSP' : PS.2 ⊆ PS.1 := Finset.mem_powerset.mp hSP
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      calc (PS.2.biUnion List.toFinset).card
          = ∑ B ∈ PS.2, B.toFinset.card :=
            Finset.card_biUnion (hdisj.subset (Finset.coe_subset.mpr hSP'))
        _ = ∑ B ∈ PS.2, B.length :=
            Finset.sum_congr rfl fun B hB ↦ List.toFinset_card_of_nodup (hnd B (hSP' hB)).2
        _ = j := hsumj
    have hEqSig :
        Sig = ((Finset.univ : Finset (Fin n)).powersetCard j).biUnion fun A ↦
          Sig.filter fun PS ↦ PS.2.biUnion List.toFinset = A := by
      ext PS
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hPS ↦ ⟨_, hmem_pow PS hPS, hPS, rfl⟩, fun ⟨_, _, hPS, _⟩ ↦ hPS⟩
    have hdisj_fib :
        (((Finset.univ : Finset (Fin n)).powersetCard j : Set (Finset (Fin n)))).PairwiseDisjoint
          fun A ↦ Sig.filter fun PS ↦ PS.2.biUnion List.toFinset = A := by
      intro A₁ _ A₂ _ h12
      rw [Function.onFun, Finset.disjoint_left]
      intro PS h1 h2
      exact h12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib : Sig.card = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (Sig.filter fun PS ↦ PS.2.biUnion List.toFinset = A).card := by
      conv_lhs => rw [hEqSig]
      exact Finset.card_biUnion hdisj_fib
    have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (Sig.filter fun PS ↦ PS.2.biUnion List.toFinset = A).card =
          Nat.stirlingFirst j k * Nat.stirlingFirst (n - j) (m - k) := fun A hA ↦ by
      have hAcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
      let α₁ := {x : Fin n // x ∈ A}
      let α₂ := {x : Fin n // x ∉ A}
      have hc1 : Fintype.card α₁ = j := by rw [Fintype.card_coe A, hAcard]
      have hc2 : Fintype.card α₂ = n - j := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe A, hAcard]
      rw [← weightedLah_zero_left j k, ← weightedLah_zero_left (n - j) (m - k),
        ← hc2, ← hc1, ← weightedLahOn_eq_weightedLah α₁ 0 k,
        ← weightedLahOn_eq_weightedLah α₂ 0 (m - k), weightedLahOn_def, weightedLahOn_def,
        ← Finset.card_product]
      symm
      refine Finset.card_bij
        (fun (ST : Finset (List α₁) × Finset (List α₂)) _ ↦
          ⟨ST.1.image (List.map Subtype.val) ∪ ST.2.image (List.map Subtype.val),
           ST.1.image (List.map Subtype.val)⟩) ?_ ?_ ?_
      · rintro ⟨S, T⟩ hST
        obtain ⟨hS, hT⟩ := Finset.mem_product.mp hST
        dsimp only at hS hT
        obtain ⟨hcS, hndS, hdisjS, hunivS, hwtS⟩ := mem_weightedLahSetOn_iff.mp hS
        obtain ⟨hcT, hndT, hdisjT, hunivT, hwtT⟩ := mem_weightedLahSetOn_iff.mp hT
        have hinj₁ : Function.Injective (List.map (Subtype.val : α₁ → Fin n)) :=
          List.map_injective_iff.mpr Subtype.val_injective
        have hinj₂ : Function.Injective (List.map (Subtype.val : α₂ → Fin n)) :=
          List.map_injective_iff.mpr Subtype.val_injective
        have hdisjST : Disjoint (S.image (List.map (Subtype.val : α₁ → Fin n)))
            (T.image (List.map (Subtype.val : α₂ → Fin n))) := by
          rw [Finset.disjoint_left]
          intro L hLS hLT
          obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hLS
          obtain ⟨L₂, hL₂, hEq⟩ := Finset.mem_image.mp hLT
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁ (hndS L₁ hL₁).1
          have hxm : x.val ∈ L₂.map (Subtype.val : α₂ → Fin n) :=
            hEq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨y, _, hy⟩ := List.mem_map.mp hxm
          exact y.property (hy ▸ x.property)
        have hbiU₁ : (S.image (List.map (Subtype.val : α₁ → Fin n))).biUnion List.toFinset = A := by
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
          constructor
          · rintro ⟨_, ⟨L, _, rfl⟩, hz⟩
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
            exact x.property
          · intro hz
            have hzx : (⟨z, hz⟩ : α₁) ∈ Finset.univ := Finset.mem_univ _
            rw [← hunivS] at hzx
            obtain ⟨L, hL, hxL⟩ := mem_biUnion_lo.mp hzx
            exact ⟨L.map Subtype.val, ⟨L, hL, rfl⟩,
              List.mem_map.mpr ⟨⟨z, hz⟩, mem_toFinset_lo.mp hxL, rfl⟩⟩
        have hbiU₂ :
            (T.image (List.map (Subtype.val : α₂ → Fin n))).biUnion List.toFinset = Aᶜ := by
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_compl]
          constructor
          · rintro ⟨_, ⟨L, _, rfl⟩, hz⟩
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
            exact y.property
          · intro hz
            have hzx : (⟨z, hz⟩ : α₂) ∈ Finset.univ := Finset.mem_univ _
            rw [← hunivT] at hzx
            obtain ⟨L, hL, hxL⟩ := mem_biUnion_lo.mp hzx
            exact ⟨L.map Subtype.val, ⟨L, hL, rfl⟩,
              List.mem_map.mpr ⟨⟨z, hz⟩, mem_toFinset_lo.mp hxL, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨mem_weightedLahSet_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, Finset.mem_powerset.mpr
            Finset.subset_union_left⟩, ?_, ?_⟩, hbiU₁⟩
        · rw [Finset.card_union_of_disjoint hdisjST, Finset.card_image_of_injective _ hinj₁,
            Finset.card_image_of_injective _ hinj₂, hcS, hcT]
          omega
        · intro L hL
          rcases Finset.mem_union.mp hL with h1 | h2
          · obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp h1
            exact ⟨fun h ↦ (hndS L₁ hL₁).1 (List.map_eq_nil_iff.mp h),
              (hndS L₁ hL₁).2.map Subtype.val_injective⟩
          · obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨fun h ↦ (hndT L₂ hL₂).1 (List.map_eq_nil_iff.mp h),
              (hndT L₂ hL₂).2.map Subtype.val_injective⟩
        · intro L₁ hL₁ L₂ hL₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro z hz₁ hz₂
          rw [List.mem_toFinset] at hz₁ hz₂
          rcases Finset.mem_union.mp hL₁ with h1 | h1 <;>
            rcases Finset.mem_union.mp hL₂ with h2 | h2
          · obtain ⟨L₁', hL₁', rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨L₂', hL₂', rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hz₁
            obtain ⟨x₂, hx₂, hxEq⟩ := List.mem_map.mp hz₂
            have h12' : L₁' ≠ L₂' := fun h ↦ hne (congrArg _ h)
            exact Finset.disjoint_left.mp (hdisjS hL₁' hL₂' h12')
              (mem_toFinset_lo.mpr hx₁)
              (mem_toFinset_lo.mpr ((Subtype.val_injective hxEq) ▸ hx₂))
          · obtain ⟨L₁', _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨L₂', _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hz₁
            obtain ⟨x₂, _, hxEq⟩ := List.mem_map.mp hz₂
            exact x₂.property (hxEq ▸ x₁.property)
          · obtain ⟨L₁', _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨L₂', _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hz₁
            obtain ⟨x₂, _, hxEq⟩ := List.mem_map.mp hz₂
            exact x₁.property (hxEq.symm ▸ x₂.property)
          · obtain ⟨L₁', hL₁', rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨L₂', hL₂', rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hz₁
            obtain ⟨x₂, hx₂, hxEq⟩ := List.mem_map.mp hz₂
            have h12' : L₁' ≠ L₂' := fun h ↦ hne (congrArg _ h)
            exact Finset.disjoint_left.mp (hdisjT hL₁' hL₂' h12')
              (mem_toFinset_lo.mpr hx₁)
              (mem_toFinset_lo.mpr ((Subtype.val_injective hxEq) ▸ hx₂))
        · dsimp only
          rw [Finset.union_biUnion, hbiU₁, hbiU₂, Finset.union_compl]
        · rw [Finset.sum_union hdisjST, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
            Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h),
            Finset.sum_congr rfl (fun L _ ↦ map_val_blockWeight L),
            Finset.sum_congr rfl (fun L _ ↦ map_val_blockWeight L), hwtS, hwtT]
        · rw [Finset.card_image_of_injective _ hinj₁, hcS]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h)]
          calc ∑ L ∈ S, (L.map (Subtype.val : α₁ → Fin n)).length
              = ∑ L ∈ S, L.length := Finset.sum_congr rfl fun L _ ↦ List.length_map _
            _ = Fintype.card α₁ := weightedLahOn_sum_length hS
            _ = j := hc1
      · rintro ⟨S₁, T₁⟩ hST₁ ⟨S₂, T₂⟩ hST₂ hEq
        obtain ⟨hS₁, hT₁⟩ := Finset.mem_product.mp hST₁
        obtain ⟨hS₂, hT₂⟩ := Finset.mem_product.mp hST₂
        have hinj₁ : Function.Injective (List.map (Subtype.val : α₁ → Fin n)) :=
          List.map_injective_iff.mpr Subtype.val_injective
        have hinj₂ : Function.Injective (List.map (Subtype.val : α₂ → Fin n)) :=
          List.map_injective_iff.mpr Subtype.val_injective
        have hEq2 : S₁.image (List.map (Subtype.val : α₁ → Fin n)) =
            S₂.image (List.map (Subtype.val : α₁ → Fin n)) := congrArg Sigma.snd hEq
        have hS_eq : S₁ = S₂ := by
          ext L
          have hm := congrArg (L.map (Subtype.val : α₁ → Fin n) ∈ ·) hEq2
          simp only [Finset.mem_image] at hm
          exact ⟨fun hL ↦ by
              obtain ⟨L', hL', h⟩ := (eq_iff_iff.mp hm).mp ⟨L, hL, rfl⟩
              exact (hinj₁ h) ▸ hL',
            fun hL ↦ by
              obtain ⟨L', hL', h⟩ := (eq_iff_iff.mp hm).mpr ⟨L, hL, rfl⟩
              exact (hinj₁ h) ▸ hL'⟩
        have hEq1 : S₁.image (List.map (Subtype.val : α₁ → Fin n)) ∪
              T₁.image (List.map (Subtype.val : α₂ → Fin n)) =
            S₂.image (List.map (Subtype.val : α₁ → Fin n)) ∪
              T₂.image (List.map (Subtype.val : α₂ → Fin n)) := congrArg Sigma.fst hEq
        have hdisj₁ : Disjoint (S₁.image (List.map (Subtype.val : α₁ → Fin n)))
            (T₁.image (List.map (Subtype.val : α₂ → Fin n))) := by
          rw [Finset.disjoint_left]
          intro L hLS hLT
          obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hLS
          obtain ⟨L₂, _, hEq'⟩ := Finset.mem_image.mp hLT
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁
            ((mem_weightedLahSetOn_iff.mp hS₁).2.1 L₁ hL₁).1
          obtain ⟨y, _, hy⟩ := List.mem_map.mp (hEq' ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact y.property (hy ▸ x.property)
        have hdisj₂ : Disjoint (S₂.image (List.map (Subtype.val : α₁ → Fin n)))
            (T₂.image (List.map (Subtype.val : α₂ → Fin n))) := by
          rw [Finset.disjoint_left]
          intro L hLS hLT
          obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hLS
          obtain ⟨L₂, _, hEq'⟩ := Finset.mem_image.mp hLT
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁
            ((mem_weightedLahSetOn_iff.mp hS₂).2.1 L₁ hL₁).1
          obtain ⟨y, _, hy⟩ := List.mem_map.mp (hEq' ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact y.property (hy ▸ x.property)
        have hT_img : T₁.image (List.map (Subtype.val : α₂ → Fin n)) =
            T₂.image (List.map (Subtype.val : α₂ → Fin n)) := by
          have h1 := congrArg (· \ S₁.image (List.map (Subtype.val : α₁ → Fin n))) hEq1
          rw [Finset.union_sdiff_cancel_left hdisj₁, hS_eq,
            Finset.union_sdiff_cancel_left hdisj₂] at h1
          exact h1
        have hT_eq : T₁ = T₂ := by
          ext L
          have hm := congrArg (L.map (Subtype.val : α₂ → Fin n) ∈ ·) hT_img
          simp only [Finset.mem_image] at hm
          exact ⟨fun hL ↦ by
              obtain ⟨L', hL', h⟩ := (eq_iff_iff.mp hm).mp ⟨L, hL, rfl⟩
              exact (hinj₂ h) ▸ hL',
            fun hL ↦ by
              obtain ⟨L', hL', h⟩ := (eq_iff_iff.mp hm).mpr ⟨L, hL, rfl⟩
              exact (hinj₂ h) ▸ hL'⟩
        exact Prod.ext hS_eq hT_eq
      · rintro ⟨P, S₀⟩ hPS
        obtain ⟨hPS', hbiU⟩ := Finset.mem_filter.mp hPS
        obtain ⟨hPS1, hck, _⟩ := Finset.mem_filter.mp hPS'
        obtain ⟨hP, hSP⟩ := Finset.mem_sigma.mp hPS1
        have hSP' : S₀ ⊆ P := Finset.mem_powerset.mp hSP
        obtain ⟨hcP, hndP, hdisjP, hunivP, hwtP⟩ := mem_weightedLahSet_iff.mp hP
        let f₁ : List (Fin n) → List α₁ := filterSubtype (· ∈ A)
        let f₂ : List (Fin n) → List α₂ := filterSubtype (· ∉ A)
        have hf₁_all : ∀ L ∈ S₀, ∀ x ∈ L, x ∈ A := fun L hLS x hxL ↦ by
          rw [← hbiU]
          exact Finset.mem_biUnion.mpr ⟨L, hLS, List.mem_toFinset.mpr hxL⟩
        have hf₂_all : ∀ L ∈ P \ S₀, ∀ x ∈ L, x ∉ A := fun L hLT x hxL hxA ↦ by
          rw [← hbiU] at hxA
          obtain ⟨L', hL'S, hxL'⟩ := Finset.mem_biUnion.mp hxA
          obtain ⟨hLP, hLnotS⟩ := Finset.mem_sdiff.mp hLT
          have hne : L ≠ L' := fun h ↦ hLnotS (h ▸ hL'S)
          exact Finset.disjoint_left.mp (hdisjP hLP (hSP' hL'S) hne)
            (List.mem_toFinset.mpr hxL) hxL'
        have hf₁_map : ∀ L ∈ S₀, (f₁ L).map Subtype.val = L := fun L hL ↦
          map_val_filterSubtype _ (hf₁_all L hL)
        have hf₂_map : ∀ L ∈ P \ S₀, (f₂ L).map Subtype.val = L := fun L hL ↦
          map_val_filterSubtype _ (hf₂_all L hL)
        have hf₁_inj : Set.InjOn f₁ (S₀ : Set (List (Fin n))) := fun L₁ h₁ L₂ h₂ hEq ↦ by
          rw [← hf₁_map L₁ h₁, ← hf₁_map L₂ h₂, hEq]
        have hf₂_inj : Set.InjOn f₂ ((P \ S₀ : Finset (List (Fin n))) : Set (List (Fin n))) :=
          fun L₁ h₁ L₂ h₂ hEq ↦ by
            rw [← hf₂_map L₁ h₁, ← hf₂_map L₂ h₂, hEq]
        let S : Finset (List α₁) := S₀.image f₁
        let T : Finset (List α₂) := (P \ S₀).image f₂
        refine ⟨(S, T), Finset.mem_product.mpr ⟨mem_weightedLahSetOn_iff.mpr
          ⟨?_, ?_, ?_, ?_, ?_⟩, mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
        · rw [Finset.card_image_of_injOn hf₁_inj, hck]
        · intro L' hL'
          obtain ⟨L, hLS, rfl⟩ := Finset.mem_image.mp hL'
          have hLP := hSP' hLS
          refine ⟨fun hemp ↦ (hndP L hLP).1 ?_, ?_⟩
          · have h0 := hf₁_map L hLS; rw [hemp, List.map_nil] at h0; exact h0.symm
          · exact (by
              rw [hf₁_map L hLS]
              exact (hndP L hLP).2 : ((f₁ L).map Subtype.val).Nodup).of_map
        · intro L₁' hL₁' L₂' hL₂' hne
          obtain ⟨L₁, h₁, rfl⟩ := Finset.mem_image.mp hL₁'
          obtain ⟨L₂, h₂, rfl⟩ := Finset.mem_image.mp hL₂'
          have hd := hdisjP (hSP' h₁) (hSP' h₂) (fun h ↦ hne (congrArg f₁ h))
          rw [Function.onFun, Finset.disjoint_left] at hd ⊢
          intro y hy₁ hy₂
          exact hd
            (List.mem_toFinset.mpr (by
              rw [← hf₁_map L₁ h₁]
              exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₁, rfl⟩))
            (List.mem_toFinset.mpr (by
              rw [← hf₁_map L₂ h₂]
              exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₂, rfl⟩))
        · ext y
          simp only [S, Finset.mem_biUnion, Finset.mem_image, mem_toFinset_lo, Finset.mem_univ,
            iff_true]
          have hyA : y.val ∈ S₀.biUnion List.toFinset := by rw [hbiU]; exact y.property
          obtain ⟨L, hLS, hyL⟩ := Finset.mem_biUnion.mp hyA
          refine ⟨f₁ L, ⟨L, hLS, rfl⟩, ?_⟩
          have hym : y.val ∈ (f₁ L).map Subtype.val := by
            rw [hf₁_map L hLS]; exact List.mem_toFinset.mp hyL
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hym
          rwa [show y = z from Subtype.val_injective hzy.symm]
        · rw [Finset.sum_image hf₁_inj]
          refine Finset.sum_eq_zero fun L hL ↦ ?_
          have hbw : (f₁ L).blockWeight = L.blockWeight := by
            simpa [hf₁_map L hL] using (map_val_blockWeight (f₁ L)).symm
          rw [hbw]
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (hSP' hL)).trans_eq hwtP)
        · rw [Finset.card_image_of_injOn hf₂_inj, Finset.card_sdiff_of_subset hSP', hcP, hck]
        · intro L' hL'
          obtain ⟨L, hLT, rfl⟩ := Finset.mem_image.mp hL'
          have hLP := (Finset.mem_sdiff.mp hLT).1
          refine ⟨fun hemp ↦ (hndP L hLP).1 ?_, ?_⟩
          · have h0 := hf₂_map L hLT; rw [hemp, List.map_nil] at h0; exact h0.symm
          · exact (by
              rw [hf₂_map L hLT]
              exact (hndP L hLP).2 : ((f₂ L).map Subtype.val).Nodup).of_map
        · intro L₁' hL₁' L₂' hL₂' hne
          obtain ⟨L₁, h₁, rfl⟩ := Finset.mem_image.mp hL₁'
          obtain ⟨L₂, h₂, rfl⟩ := Finset.mem_image.mp hL₂'
          have hd := hdisjP (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1
            (fun h ↦ hne (congrArg f₂ h))
          rw [Function.onFun, Finset.disjoint_left] at hd ⊢
          intro y hy₁ hy₂
          exact hd
            (List.mem_toFinset.mpr (by
              rw [← hf₂_map L₁ h₁]
              exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₁, rfl⟩))
            (List.mem_toFinset.mpr (by
              rw [← hf₂_map L₂ h₂]
              exact List.mem_map.mpr ⟨y, mem_toFinset_lo.mp hy₂, rfl⟩))
        · ext y
          simp only [T, Finset.mem_biUnion, Finset.mem_image, mem_toFinset_lo, Finset.mem_univ,
            iff_true]
          have hyP : y.val ∈ P.biUnion List.toFinset := by rw [hunivP]; exact Finset.mem_univ _
          obtain ⟨L, hLP, hyL⟩ := Finset.mem_biUnion.mp hyP
          have hnotS : L ∉ S₀ := fun hLS ↦ by
            have hyS : y.val ∈ S₀.biUnion List.toFinset := Finset.mem_biUnion.mpr ⟨L, hLS, hyL⟩
            have hbiU' : S₀.biUnion List.toFinset = A := hbiU
            rw [hbiU'] at hyS
            exact y.property hyS
          have hLT : L ∈ P \ S₀ := Finset.mem_sdiff.mpr ⟨hLP, hnotS⟩
          refine ⟨f₂ L, ⟨L, hLT, rfl⟩, ?_⟩
          have hym : y.val ∈ (f₂ L).map Subtype.val := by
            rw [hf₂_map L hLT]; exact List.mem_toFinset.mp hyL
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hym
          rwa [show y = z from Subtype.val_injective hzy.symm]
        · rw [Finset.sum_image hf₂_inj]
          refine Finset.sum_eq_zero fun L hL ↦ ?_
          have hbw : (f₂ L).blockWeight = L.blockWeight := by
            simpa [hf₂_map L hL] using (map_val_blockWeight (f₂ L)).symm
          rw [hbw]
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_sdiff.mp hL).1).trans_eq hwtP)
        · have hSimg : S.image (List.map (Subtype.val : α₁ → Fin n)) = S₀ := by
            rw [Finset.image_image]
            ext L
            simp only [Finset.mem_image, Function.comp_def]
            exact ⟨fun ⟨L', hL', hEq⟩ ↦ (hf₁_map L' hL' ▸ hEq) ▸ hL',
              fun hL ↦ ⟨L, hL, hf₁_map L hL⟩⟩
          have hTimg : T.image (List.map (Subtype.val : α₂ → Fin n)) = P \ S₀ := by
            rw [Finset.image_image]
            ext L
            simp only [Finset.mem_image, Function.comp_def]
            exact ⟨fun ⟨L', hL', hEq⟩ ↦ (hf₂_map L' hL' ▸ hEq) ▸ hL',
              fun hL ↦ ⟨L, hL, hf₂_map L hL⟩⟩
          have hU : S₀ ∪ (P \ S₀) = P := Finset.union_sdiff_of_subset hSP'
          exact Sigma.ext (by rw [hSimg, hTimg, hU]) (heq_of_eq hSimg)
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · have hlt : n < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, zero_mul, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨P, S⟩ hPS ⟨_, hsum⟩
    obtain ⟨hP, hSP⟩ := Finset.mem_sigma.mp hPS
    dsimp only at hP hSP hsum
    have hSP' : S ⊆ P := Finset.mem_powerset.mp hSP
    have hle : ∑ B ∈ S, B.length ≤ ∑ B ∈ P, B.length :=
      Finset.sum_le_sum_of_subset hSP'
    have hsumP := weightedLahOn_sum_length hP
    rw [Fintype.card_fin] at hsumP
    omega

section PolyPowerSeries
open scoped PowerSeries

/-- **Ferroni's closed formula for weighted Lah numbers**: for all $\ell, n, m \in \mathbb{N}$
with $m \ge 1$,
$$W(\ell, n, m) = \sum_{j = 0}^{\ell} \sum_{k = 0}^{m} (-1)^k \binom{n}{j}
\binom{m + \ell - j - 1}{m - 1} \genfrac{[}{]}{0pt}{}{j}{k}
\genfrac{[}{]}{0pt}{}{n - j}{m - k}$$
in $\mathbb{Z}$. -/
theorem weightedLah_eq_sum_stirlingFirst {l n m : ℕ} (hm : 1 ≤ m) :
    (weightedLah l n m : ℤ) =
      ∑ j ∈ Finset.range (l + 1), ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * ((n.choose j * (m + l - j - 1).choose (m - 1) *
          Nat.stirlingFirst j k * Nat.stirlingFirst (n - j) (m - k) : ℕ) : ℤ) := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let W : ℤ[X] := (weightPoly (Fin n) (m' + 1)).map (Nat.castRingHom ℤ)
  let R : ℤ[X] :=
    ∑ P ∈ weightedLahSet 0 n (m' + 1), ∏ B ∈ P, (1 - (X : ℤ[X]) ^ B.length)
  have hpoly : (1 - (X : ℤ[X])) ^ (m' + 1) * W = R := by
    have hwp : W = ∑ P ∈ weightedLahSet 0 n (m' + 1),
        ∏ B ∈ P, ∑ r ∈ Finset.range B.length, (X : ℤ[X]) ^ r := by
      simp only [W, weightPoly_eq_sum, weightedLahSet_def, Polynomial.map_sum,
        Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X]
    rw [hwp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hc : P.card = m' + 1 := (mem_weightedLahSet_iff.mp hP).1
    rw [← hc, show (1 - (X : ℤ[X])) ^ P.card = ∏ _B ∈ P, (1 - (X : ℤ[X])) by
        rw [Finset.prod_const], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [mul_comm]
    exact geom_sum_mul_neg (X : ℤ[X]) B.length
  have hps : (R : ℤ⟦X⟧) * (PowerSeries.invOneSubPow ℤ (m' + 1) : ℤ⟦X⟧) = (W : ℤ⟦X⟧) := by
    have hcoe := congrArg (Polynomial.toPowerSeries (R := ℤ)) hpoly
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X] at hcoe
    rw [← hcoe]
    calc
      ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (m' + 1) * (W : ℤ⟦X⟧)) *
          (PowerSeries.invOneSubPow ℤ (m' + 1) : ℤ⟦X⟧)
          = (W : ℤ⟦X⟧) * ((PowerSeries.invOneSubPow ℤ (m' + 1) : ℤ⟦X⟧) *
              (1 - PowerSeries.X : ℤ⟦X⟧) ^ (m' + 1)) := by ring
      _ = (W : ℤ⟦X⟧) * 1 := by
            rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
              PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one]
      _ = (W : ℤ⟦X⟧) := mul_one _
  have hcoeff_W : PowerSeries.coeff l (W : ℤ⟦X⟧) = (weightedLah l n (m' + 1) : ℤ) := by
    dsimp only [W]
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_weightPoly, ← weightedLah_def]
    simp
  have hcoeff_R : ∀ j : ℕ, R.coeff j =
      ∑ k ∈ Finset.range (m' + 1 + 1), (-1 : ℤ) ^ k *
        ((n.choose j * Nat.stirlingFirst j k * Nat.stirlingFirst (n - j) (m' + 1 - k) : ℕ) : ℤ) :=
    fun j ↦ by
      have hexp : R = ∑ P ∈ weightedLahSet 0 n (m' + 1), ∑ S ∈ P.powerset,
          C ((-1 : ℤ) ^ S.card) * (X : ℤ[X]) ^ ∑ B ∈ S, B.length :=
        Finset.sum_congr rfl fun P _ ↦ prod_one_sub_X_pow P List.length
      rw [hexp, finsetSum_coeff]
      simp_rw [finsetSum_coeff, coeff_C_mul_X_pow, @eq_comm ℕ j _]
      rw [Finset.sum_sigma']
      have hpart :
          ∑ x ∈ (weightedLahSet 0 n (m' + 1)).sigma Finset.powerset,
              (if ∑ B ∈ x.2, B.length = j then (-1 : ℤ) ^ x.2.card else 0) =
            ∑ k ∈ Finset.range (m' + 1 + 1), (-1 : ℤ) ^ k *
              ((((weightedLahSet 0 n (m' + 1)).sigma Finset.powerset).filter
                (fun PS ↦ PS.2.card = k ∧ ∑ B ∈ PS.2, B.length = j)).card : ℤ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := ((weightedLahSet 0 n (m' + 1)).sigma Finset.powerset).filter
            fun PS ↦ ∑ B ∈ PS.2, B.length = j)
          (t := Finset.range (m' + 1 + 1)) (g := fun PS ↦ PS.2.card)
          (fun PS hPS ↦ by
            obtain ⟨hPS1, _⟩ := Finset.mem_filter.mp hPS
            obtain ⟨hP, hSP⟩ := Finset.mem_sigma.mp hPS1
            have hc := (mem_weightedLahSet_iff.mp hP).1
            have hle : PS.2.card ≤ PS.1.card := Finset.card_le_card (Finset.mem_powerset.mp hSP)
            exact Finset.mem_range.mpr (by omega))
          (fun PS ↦ (-1 : ℤ) ^ PS.2.card)
        rw [← Finset.sum_filter]
        rw [← hfib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.filter_filter]
        have heq : ∑ x ∈ ((weightedLahSet 0 n (m' + 1)).sigma Finset.powerset).filter
            (fun PS ↦ ∑ B ∈ PS.2, B.length = j ∧ PS.2.card = k), (-1 : ℤ) ^ x.2.card =
            ∑ _x ∈ ((weightedLahSet 0 n (m' + 1)).sigma Finset.powerset).filter
              (fun PS ↦ PS.2.card = k ∧ ∑ B ∈ PS.2, B.length = j), (-1 : ℤ) ^ k := by
          refine Finset.sum_bij (fun PS _ ↦ PS) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
          · intro PS hPS
            obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hPS
            exact Finset.mem_filter.mpr ⟨h1, h3, h2⟩
          · intro PS hPS
            obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hPS
            exact ⟨PS, Finset.mem_filter.mpr ⟨h1, h3, h2⟩, rfl⟩
          · intro PS hPS
            rw [(Finset.mem_filter.mp hPS).2.2]
        rw [heq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hpart]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [card_fiber_partition_powerset n (m' + 1) j k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hmain := congrArg (PowerSeries.coeff l) hps
  rw [hcoeff_W, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j r ↦
      PowerSeries.coeff j (R : ℤ⟦X⟧) *
        PowerSeries.coeff r (PowerSeries.invOneSubPow ℤ (m' + 1) : ℤ⟦X⟧)) l] at hmain
  rw [← hmain]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_coe, hcoeff_R j, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub1 : m' + (l - j) = m' + 1 + l - j - 1 := by omega
  have hsub2 : m' = m' + 1 - 1 := by omega
  rw [hsub1, hsub2]
  push_cast
  ring

end PolyPowerSeries

end ClosedFormula

end Nat
