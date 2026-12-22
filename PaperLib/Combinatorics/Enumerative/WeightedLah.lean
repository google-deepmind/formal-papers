/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Rotate

/-!
# Weighted Lah Numbers, Linearly Ordered Block Partitions, and Generating Polynomial

This module develops Ferroni's weighted Lah numbers $W(\ell, n, m)$ counting partitions of an
$n$-element linearly ordered set into $m$ nonempty linearly ordered blocks of total weight $\ell$,
where the weight of a nonempty block $(b_1, \dots, b_s)$ is the number of entries $b_i < b_1$.

## Main declarations

- `List.blockWeight`: number of elements in a list strictly smaller than its head.
- `Nat.weightedLahSetOn`, `Nat.weightedLahOn`, `Nat.weightedLahSet`, `Nat.weightedLah`:
  set and cardinality of weight-$\ell$ partitions into $m$ nonempty linearly ordered blocks, with
  order invariance (`Nat.weightedLahOn_congr`), boundary vanishing (`Nat.weightedLah_eq_zero_of_lt`,
  `Nat.weightedLah_eq_zero_of_weight_gt`), and positivity witness (`Nat.weightedLah_pos_of_le`).
- `Nat.weightPoly`, `Nat.weightPoly_eq_sum`: blockwise rotation bijection establishing the
  polynomial factorization
  $\sum_{\ell} W(\ell, n, m) X^\ell = \sum_{\pi \in \mathcal{W}(0, n, m)} \prod_{B \in \pi}
  (1 + X + \cdots + X^{|B| - 1})$.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset Polynomial

/-! ### Block Weights, List Rotations, and Enumerating `Nodup` Lists -/

namespace List

/-- Number of elements in a list `L` strictly smaller than its first element (`0` if empty). -/
@[expose] def blockWeight {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)] : List α → ℕ
  | [] => 0
  | a :: t => (t.filter (· < a)).length

@[simp] lemma blockWeight_nil {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)] :
    ([] : List α).blockWeight = 0 := rfl

lemma blockWeight_cons {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)] (a : α)
    (t : List α) : (a :: t).blockWeight = (t.filter (· < a)).length := rfl

/-- On a nonempty duplicate-free list `L` over a linear order, `L.blockWeight` equals the
cardinality of `{x ∈ L.toFinset | x < L[0]}`. -/
lemma blockWeight_eq_card_filter {α : Type*} [LinearOrder α] {L : List α} (hL : L ≠ [])
    (hnd : L.Nodup) :
    L.blockWeight = (L.toFinset.filter (· < L[0]'(List.length_pos_iff.mpr hL))).card := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    rw [blockWeight_cons]
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hflt : (t.filter (· < a)).Nodup := hnd_t.filter _
    rw [← List.toFinset_card_of_nodup hflt]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      List.toFinset_cons, Finset.mem_insert, List.getElem_cons_zero]
    exact ⟨fun ⟨hx, hxa⟩ ↦ ⟨Or.inr hx, hxa⟩,
      fun ⟨hx, hxa⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hxa) (lt_irrefl a)) id, hxa⟩⟩

/-- For any nonempty duplicate-free list `L` over a linear order, `L.blockWeight < L.length`. -/
lemma blockWeight_lt_length {α : Type*} [LinearOrder α] {L : List α} (hL : L ≠ [])
    (hnd : L.Nodup) : L.blockWeight < L.length := by
  have hpos := List.length_pos_iff.mpr hL
  have hss : L.toFinset.filter (· < L[0]'hpos) ⊂ L.toFinset :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦ by
      have hall := Finset.filter_eq_self.mp hEq
      exact (lt_irrefl _) (hall _ (List.mem_toFinset.mpr (List.getElem_mem hpos)))⟩
  calc L.blockWeight = (L.toFinset.filter (· < L[0]'hpos)).card :=
        blockWeight_eq_card_filter hL hnd
    _ < L.toFinset.card := Finset.card_lt_card hss
    _ = L.length := List.toFinset_card_of_nodup hnd

/-- A nonempty duplicate-free list over a linear order has block weight `0` iff its first element
is the minimum of its entries. -/
lemma blockWeight_eq_zero_iff {α : Type*} [LinearOrder α] {L : List α} (hL : L ≠ [])
    (hnd : L.Nodup) :
    L.blockWeight = 0 ↔ ∀ x ∈ L, L[0]'(List.length_pos_iff.mpr hL) ≤ x := by
  rw [blockWeight_eq_card_filter hL hnd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [List.mem_toFinset, not_lt]

end List

private def allNodupLists (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => (allNodupLists α k).biUnion fun L ↦ (Finset.univ.filter (· ∉ L)).image (· :: L)

private lemma mem_allNodupLists_iff {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {L : List α} : L ∈ allNodupLists α k ↔ L.length = k ∧ L.Nodup := by
  induction k generalizing L with
  | zero =>
    simp only [allNodupLists, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ List.nodup_nil⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ k ih =>
    simp only [allNodupLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, a, hat, rfl⟩
      obtain ⟨hlen, hnd⟩ := ih.mp ht
      exact ⟨by simp [hlen], List.nodup_cons.mpr ⟨hat, hnd⟩⟩
    · rintro ⟨hlen, hnd⟩
      cases L with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hat, hnd_t⟩ := List.nodup_cons.mp hnd
        exact ⟨t, ih.mpr ⟨hlen, hnd_t⟩, a, hat, rfl⟩

private def nonemptyNodupLists (α : Type*) [Fintype α] [DecidableEq α] : Finset (List α) :=
  (Finset.Icc 1 (Fintype.card α)).biUnion (allNodupLists α)

private lemma mem_nonemptyNodupLists_iff {α : Type*} [Fintype α] [DecidableEq α] {L : List α} :
    L ∈ nonemptyNodupLists α ↔ L ≠ [] ∧ L.Nodup := by
  simp only [nonemptyNodupLists, Finset.mem_biUnion, Finset.mem_Icc, mem_allNodupLists_iff]
  constructor
  · rintro ⟨k, ⟨hk1, _⟩, rfl, hnd⟩
    exact ⟨List.ne_nil_of_length_pos hk1, hnd⟩
  · rintro ⟨hne, hnd⟩
    have hlen : L.length ≤ Fintype.card α := by
      rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
    exact ⟨L.length, ⟨List.length_pos_iff.mpr hne, hlen⟩, rfl, hnd⟩

private lemma perm_toFinset_eq {α : Type*} [DecidableEq α] {a b : List α} (h : List.Perm a b) :
    a.toFinset = b.toFinset :=
  Finset.ext fun x ↦ by simp [h.mem_iff]

/-! ### Weighted Lah Partitions and Basic Properties -/

namespace Nat

section WeightedLahDef

/-- The finite set of partitions of a finite linearly ordered type `α` into `m` nonempty
linearly ordered blocks of total weight `l`. -/
noncomputable def weightedLahSetOn (α : Type*) [Fintype α] [LinearOrder α] (l m : ℕ) :
    Finset (Finset (List α)) :=
  ((nonemptyNodupLists α).powersetCard m).filter fun P ↦
    (∀ L₁ ∈ P, ∀ L₂ ∈ P, L₁ ≠ L₂ → L₁.toFinset ∩ L₂.toFinset = ∅) ∧
    P.biUnion List.toFinset = Finset.univ ∧
    ∑ L ∈ P, L.blockWeight = l

/-- The number of partitions of `α` into `m` nonempty linearly ordered blocks of total weight `l`.
-/
@[expose] noncomputable def weightedLahOn (α : Type*) [Fintype α] [LinearOrder α] (l m : ℕ) :
    ℕ :=
  (weightedLahSetOn α l m).card

/-- The finite set of weight-`l` partitions of `Fin n` into `m` nonempty linearly ordered blocks.
-/
@[expose] noncomputable def weightedLahSet (l n m : ℕ) : Finset (Finset (List (Fin n))) :=
  weightedLahSetOn (Fin n) l m

/-- Ferroni's weighted Lah number $W(\ell, n, m)$: the number of partitions of an $n$-element
linearly ordered set into $m$ nonempty linearly ordered blocks of total weight $\ell$. -/
@[expose] noncomputable def weightedLah (l n m : ℕ) : ℕ :=
  weightedLahOn (Fin n) l m

/-- Unfolded definition of `Nat.weightedLahOn`. -/
lemma weightedLahOn_def (α : Type*) [Fintype α] [LinearOrder α] (l m : ℕ) :
    weightedLahOn α l m = (weightedLahSetOn α l m).card := rfl

/-- Unfolded definition of `Nat.weightedLahSet`. -/
lemma weightedLahSet_def (l n m : ℕ) :
    weightedLahSet l n m = weightedLahSetOn (Fin n) l m := rfl

/-- Unfolded definition of `Nat.weightedLah`. -/
lemma weightedLah_def (l n m : ℕ) :
    weightedLah l n m = weightedLahOn (Fin n) l m := rfl

/-- Membership characterization for `Nat.weightedLahSetOn`. -/
lemma mem_weightedLahSetOn_iff {α : Type*} [Fintype α] [LinearOrder α] {l m : ℕ}
    {P : Finset (List α)} :
    P ∈ weightedLahSetOn α l m ↔
      P.card = m ∧ (∀ L ∈ P, L ≠ [] ∧ L.Nodup) ∧
      (P : Set (List α)).PairwiseDisjoint List.toFinset ∧
      P.biUnion List.toFinset = Finset.univ ∧
      ∑ L ∈ P, L.blockWeight = l := by
  classical
  simp only [weightedLahSetOn, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_iff, mem_nonemptyNodupLists_iff]
  have hp : (∀ L₁ ∈ P, ∀ L₂ ∈ P, L₁ ≠ L₂ → L₁.toFinset ∩ L₂.toFinset = ∅) ↔
      (P : Set (List α)).PairwiseDisjoint List.toFinset := by
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, Function.onFun,
      Finset.disjoint_iff_inter_eq_empty]
  rw [hp]
  tauto

/-- Membership characterization for `Nat.weightedLahSet`. -/
lemma mem_weightedLahSet_iff {l n m : ℕ} {P : Finset (List (Fin n))} :
    P ∈ weightedLahSet l n m ↔
      P.card = m ∧ (∀ L ∈ P, L ≠ [] ∧ L.Nodup) ∧
      (P : Set (List (Fin n))).PairwiseDisjoint List.toFinset ∧
      P.biUnion List.toFinset = Finset.univ ∧
      ∑ L ∈ P, L.blockWeight = l :=
  mem_weightedLahSetOn_iff

/-- Sum of block lengths across any partition `P ∈ weightedLahSetOn α l m` equals `Fintype.card α`.
-/
lemma weightedLahOn_sum_length {α : Type*} [Fintype α] [LinearOrder α] {l m : ℕ}
    {P : Finset (List α)} (hP : P ∈ weightedLahSetOn α l m) :
    ∑ L ∈ P, L.length = Fintype.card α := by
  obtain ⟨_, hnd, hdisj, huniv, _⟩ := mem_weightedLahSetOn_iff.mp hP
  calc
    ∑ L ∈ P, L.length = ∑ L ∈ P, L.toFinset.card :=
      Finset.sum_congr rfl fun L hL ↦ (List.toFinset_card_of_nodup (hnd L hL).2).symm
    _ = (P.biUnion List.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card α := by rw [huniv, Finset.card_univ]

/-- Vanishing of `weightedLahOn` when the number of blocks exceeds the ground cardinality. -/
lemma weightedLahOn_eq_zero_of_lt {α : Type*} [Fintype α] [LinearOrder α] {l m : ℕ}
    (h : Fintype.card α < m) : weightedLahOn α l m = 0 := by
  rw [weightedLahOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hm, hne, _, _, _⟩ := mem_weightedLahSetOn_iff.mp hP
  have hle : P.card ≤ ∑ L ∈ P, L.length := by
    calc P.card = ∑ _L ∈ P, 1 := by simp
      _ ≤ ∑ L ∈ P, L.length := Finset.sum_le_sum fun L hL ↦ List.length_pos_iff.mpr (hne L hL).1
  rw [weightedLahOn_sum_length hP, hm] at hle
  omega

/-- Vanishing of $W(\ell, n, m)$ whenever $n < m$. -/
theorem weightedLah_eq_zero_of_lt {l n m : ℕ} (h : n < m) : weightedLah l n m = 0 :=
  weightedLahOn_eq_zero_of_lt (by simpa using h)

/-- Vanishing of `weightedLahOn` when the weight exceeds `Fintype.card α - m`. -/
lemma weightedLahOn_eq_zero_of_weight_gt {α : Type*} [Fintype α] [LinearOrder α] {l m : ℕ}
    (h : Fintype.card α - m < l) : weightedLahOn α l m = 0 := by
  rw [weightedLahOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hm, hnd, _, _, hwt⟩ := mem_weightedLahSetOn_iff.mp hP
  have hle : ∑ L ∈ P, L.blockWeight + P.card ≤ ∑ L ∈ P, L.length := by
    rw [show P.card = ∑ _L ∈ P, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun L hL ↦ List.blockWeight_lt_length (hnd L hL).1 (hnd L hL).2
  rw [hwt, hm, weightedLahOn_sum_length hP] at hle
  omega

/-- Vanishing of $W(\ell, n, m)$ whenever $n - m < \ell$. -/
theorem weightedLah_eq_zero_of_weight_gt {l n m : ℕ} (h : n - m < l) :
    weightedLah l n m = 0 :=
  weightedLahOn_eq_zero_of_weight_gt (by simpa using h)

@[simp] lemma weightedLah_zero_zero_zero : weightedLah 0 0 0 = 1 := by
  rw [weightedLah_def, weightedLahOn_def, Finset.card_eq_one]
  refine ⟨∅, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_weightedLahSetOn_iff.mpr
    ⟨rfl, by simp, by simp, by ext x; exact x.elim0, rfl⟩,
    fun P hP ↦ Finset.card_eq_zero.mp (mem_weightedLahSetOn_iff.mp hP).1⟩⟩

/-- $W(\ell, n + 1, 0) = 0$ for any nonempty ground set. -/
lemma weightedLah_succ_zero (l n : ℕ) : weightedLah l (n + 1) 0 = 0 := by
  rw [weightedLah_def, weightedLahOn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hc, _, _, huniv, _⟩ := mem_weightedLahSetOn_iff.mp hP
  rw [Finset.card_eq_zero.mp hc, Finset.biUnion_empty] at huniv
  have hmem : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∈
      (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  rw [← huniv] at hmem
  simp at hmem

/-- $W(\ell, 0, m + 1) = 0$ when partitioning an empty set into at least one block. -/
lemma weightedLah_zero_succ (l m : ℕ) : weightedLah l 0 (m + 1) = 0 :=
  weightedLah_eq_zero_of_lt (by omega)

/-- Order-isomorphic finite linear orders have equal weighted Lah counts. -/
theorem weightedLahOn_congr {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α]
    [LinearOrder β] (e : α ≃o β) (l m : ℕ) :
    weightedLahOn α l m = weightedLahOn β l m := by
  have hmap_bw : ∀ L : List α, (L.map e).blockWeight = L.blockWeight := fun L ↦ by
    cases L with
    | nil => rfl
    | cons a t =>
      simp only [List.map_cons, List.blockWeight_cons, List.filter_map, List.length_map]
      congr 2; ext x; simp [e.lt_iff_lt]
  have hmap_inj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hmap_symm_inj : Function.Injective (List.map e.symm) :=
    List.map_injective_iff.mpr e.symm.injective
  refine Finset.card_bij (fun P _ ↦ P.image (List.map e)) ?_ ?_ ?_
  · intro P hP
    obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hP
    refine mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hmap_inj, hc]
    · intro L' hL'
      obtain ⟨L, hLP, rfl⟩ := Finset.mem_image.mp hL'
      exact ⟨by simp [(hnd L hLP).1], (hnd L hLP).2.map e.injective⟩
    · intro L₁' hL₁' L₂' hL₂' hne
      obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hL₁'
      obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hL₂'
      have hd := hdisj hL₁ hL₂ (fun h ↦ hne (congrArg _ h))
      rw [Function.onFun, Finset.disjoint_left] at hd ⊢
      intro y hy₁ hy₂
      rw [List.mem_toFinset, List.mem_map] at hy₁ hy₂
      obtain ⟨a₁, ha₁, rfl⟩ := hy₁
      obtain ⟨a₂, ha₂, haeq⟩ := hy₂
      exact hd (List.mem_toFinset.mpr ha₁) (List.mem_toFinset.mpr ((e.injective haeq) ▸ ha₂))
    · ext b
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      have ha : e.symm b ∈ P.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
      obtain ⟨L, hLP, haL⟩ := Finset.mem_biUnion.mp ha
      exact ⟨L.map e, ⟨L, hLP, rfl⟩, List.mem_map.mpr ⟨e.symm b, List.mem_toFinset.mp haL,
        e.apply_symm_apply b⟩⟩
    · rw [Finset.sum_image (fun L₁ _ L₂ _ h ↦ hmap_inj h)]
      exact (Finset.sum_congr rfl fun L _ ↦ hmap_bw L).trans hwt
  · intro P₁ _ P₂ _ hEq
    ext L
    have h := Finset.ext_iff.mp hEq (L.map e)
    simp only [Finset.mem_image] at h
    exact ⟨fun hL ↦ by obtain ⟨L₂, hL₂, hm⟩ := h.mp ⟨L, hL, rfl⟩; exact (hmap_inj hm) ▸ hL₂,
      fun hL ↦ by obtain ⟨L₁, hL₁, hm⟩ := h.mpr ⟨L, hL, rfl⟩; exact (hmap_inj hm) ▸ hL₁⟩
  · intro Q hQ
    obtain ⟨hc, hnd, hdisj, huniv, hwt⟩ := mem_weightedLahSetOn_iff.mp hQ
    refine ⟨Q.image (List.map e.symm), mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hmap_symm_inj, hc]
    · intro L hL
      obtain ⟨L', hL'Q, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨by simp [(hnd L' hL'Q).1], (hnd L' hL'Q).2.map e.symm.injective⟩
    · intro L₁ hL₁ L₂ hL₂ hne
      obtain ⟨L₁', hL₁', rfl⟩ := Finset.mem_image.mp hL₁
      obtain ⟨L₂', hL₂', rfl⟩ := Finset.mem_image.mp hL₂
      have hd := hdisj hL₁' hL₂' (fun h ↦ hne (congrArg _ h))
      rw [Function.onFun, Finset.disjoint_left] at hd ⊢
      intro x hx₁ hx₂
      rw [List.mem_toFinset, List.mem_map] at hx₁ hx₂
      obtain ⟨b₁, hb₁, rfl⟩ := hx₁
      obtain ⟨b₂, hb₂, hbeq⟩ := hx₂
      exact hd (List.mem_toFinset.mpr hb₁) (List.mem_toFinset.mpr ((e.symm.injective hbeq) ▸ hb₂))
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      have hb : e a ∈ Q.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
      obtain ⟨L', hL'Q, hbL'⟩ := Finset.mem_biUnion.mp hb
      exact ⟨L'.map e.symm, ⟨L', hL'Q, rfl⟩, List.mem_map.mpr ⟨e a, List.mem_toFinset.mp hbL',
        e.symm_apply_apply a⟩⟩
    · rw [Finset.sum_image (fun L₁ _ L₂ _ h ↦ hmap_symm_inj h)]
      have hmap_symm : ∀ L' : List β, (L'.map e.symm).blockWeight = L'.blockWeight := fun L' ↦ by
        cases L' with
        | nil => rfl
        | cons b t =>
          simp only [List.map_cons, List.blockWeight_cons, List.filter_map, List.length_map]
          congr 2; ext y; simp [e.symm.lt_iff_lt]
      exact (Finset.sum_congr rfl fun L' _ ↦ hmap_symm L').trans hwt
    · ext L'
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨L, ⟨L₂, hL₂, rfl⟩, rfl⟩
        simpa [List.map_map, Function.comp_def] using hL₂
      · exact fun hL' ↦ ⟨L'.map e.symm, ⟨L', hL', rfl⟩, by simp [List.map_map, Function.comp_def]⟩

/-- Reduction of `weightedLahOn α` to `weightedLah` via `Fintype.card α`. -/
theorem weightedLahOn_eq_weightedLah (α : Type*) [Fintype α] [LinearOrder α] (l m : ℕ) :
    weightedLahOn α l m = weightedLah l (Fintype.card α) m :=
  (weightedLahOn_congr (Fintype.orderIsoFinOfCardEq α rfl) l m).symm

/-- Positivity witness: whenever `1 ≤ m ≤ n` and `l ≤ n - m`, there exists a weight-`l`
partition of `Fin n` into `m` nonempty linearly ordered blocks. -/
theorem weightedLah_pos_of_le {l n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hl : l ≤ n - m) :
    0 < weightedLah l n m := by
  rw [weightedLah_def, weightedLahOn_def, Finset.card_pos]
  let len₀ : ℕ := n - m + 1
  have hlen₀ : 1 ≤ len₀ := by omega
  have hlen_le : len₀ ≤ n := by omega
  let base₀ : List (Fin n) := (List.finRange len₀).map (Fin.castLE hlen_le)
  let B₀ : List (Fin n) := base₀.rotate l
  let sing : Fin (m - 1) → List (Fin n) := fun i ↦ [⟨len₀ + i.val, by omega⟩]
  let P : Finset (List (Fin n)) := insert B₀ (Finset.univ.image sing)
  have hblen : base₀.length = len₀ := by simp [base₀]
  have hB₀_len : B₀.length = len₀ := by simp [B₀, hblen]
  have hB₀_nd : B₀.Nodup := (List.rotate_perm _ _).nodup_iff.mpr
    (List.Nodup.map (Fin.castLE_injective hlen_le) (List.nodup_finRange len₀))
  have hB₀_ne : B₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hB₀_pos : 0 < B₀.length := List.length_pos_iff.mpr hB₀_ne
  have hB₀_mem : ∀ x, x ∈ B₀ ↔ x.val < len₀ := fun x ↦ by
    simp only [B₀, (List.rotate_perm _ _).mem_iff, base₀, List.mem_map, List.mem_finRange]
    exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, trivial, Fin.ext rfl⟩⟩
  have hB₀_0 : B₀[0]'hB₀_pos = ⟨l, by omega⟩ := by
    simp only [B₀, List.getElem_rotate, Nat.zero_add, hblen,
      Nat.mod_eq_of_lt (by omega : l < len₀), base₀, List.getElem_map, List.getElem_finRange]
    rfl
  have hB₀_wt : B₀.blockWeight = l := by
    rw [List.blockWeight_eq_card_filter hB₀_ne hB₀_nd, hB₀_0]
    have hbij : (B₀.toFinset.filter (· < ⟨l, by omega⟩)).card = (Finset.range l).card := by
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, List.mem_toFinset, Fin.lt_def] at hx
        exact Finset.mem_range.mpr hx.2
      · intro x _ y _ h; exact Fin.ext h
      · intro k hk
        have hkl : k < l := Finset.mem_range.mp hk
        have hkn : k < n := by omega
        have hklen : k < len₀ := by omega
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((hB₀_mem _).mpr hklen), Fin.lt_def.mpr hkl⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hnot : B₀ ∉ Finset.univ.image sing := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hge : B₀[0]'hB₀_pos ∈ B₀ := List.getElem_mem hB₀_pos
    rw [hB₀_0, ← hi, List.mem_singleton] at hge
    have hval : l = len₀ + i.val := congrArg Fin.val hge
    omega
  have hsing_inj : Function.Injective sing := fun i j h ↦ by
    have h0 := congrArg (fun L ↦ L[0]?.map Fin.val) h
    simp only [sing, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h0
    exact Fin.ext (by omega)
  refine ⟨P, mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hsing_inj,
      Finset.card_fin]
    omega
  · intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hL'
    · exact ⟨hB₀_ne, hB₀_nd⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL'
      exact ⟨by simp [sing], List.nodup_singleton _⟩
  · intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [List.mem_toFinset] at hx₁ hx₂
    rcases Finset.mem_insert.mp hL₁ with rfl | h₁ <;>
      rcases Finset.mem_insert.mp hL₂ with rfl | h₂
    · exact hne rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₂
      simp only [sing, List.mem_singleton] at hx₂
      have hxlt : x.val < len₀ := (hB₀_mem x).mp hx₁
      have hxeq : x.val = len₀ + i.val := congrArg Fin.val hx₂
      omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
      simp only [sing, List.mem_singleton] at hx₁
      have hxlt : x.val < len₀ := (hB₀_mem x).mp hx₂
      have hxeq : x.val = len₀ + i.val := congrArg Fin.val hx₁
      omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
      simp only [sing, List.mem_singleton] at hx₁ hx₂
      have hveq : len₀ + i.val = len₀ + j.val := congrArg Fin.val (hx₁.symm.trans hx₂)
      have hij : i = j := Fin.ext (by omega)
      exact hne (by subst hij; rfl)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, List.mem_toFinset, iff_true, P]
    by_cases hx : x.val < len₀
    · exact ⟨B₀, Or.inl rfl, (hB₀_mem x).mpr hx⟩
    · refine ⟨sing ⟨x.val - len₀, by omega⟩, Or.inr ⟨⟨x.val - len₀, by omega⟩, rfl⟩, ?_⟩
      simp [sing, Fin.ext_iff]; omega
  · rw [Finset.sum_insert hnot, hB₀_wt, Finset.sum_image (fun _ _ _ _ h ↦ hsing_inj h)]
    simp [sing, List.blockWeight_cons]

end WeightedLahDef

/-! ### Blockwise Rotation Bijection and Generating Polynomial -/

section WeightPoly

private lemma rotate_inj_on_head {α : Type*} {L : List α} (hL : L ≠ []) (hnd : L.Nodup)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length)
    (h0 : (L.rotate a)[0]'(by simp [List.length_pos_iff.mpr hL]) =
      (L.rotate b)[0]'(by simp [List.length_pos_iff.mpr hL])) : a = b := by
  simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h0
  exact (List.Nodup.getElem_inj_iff hnd).mp h0

private noncomputable def canonMinHead {α : Type*} [LinearOrder α] (L : List α) : List α :=
  if h : L.toFinset.Nonempty then L.rotate (L.idxOf (L.toFinset.min' h)) else L

private lemma canonMinHead_perm {α : Type*} [LinearOrder α] (L : List α) :
    List.Perm (canonMinHead L) L := by
  unfold canonMinHead
  split_ifs with h
  · exact List.rotate_perm _ _
  · exact List.Perm.refl L

private lemma canonMinHead_props {α : Type*} [LinearOrder α] {L : List α}
    (hne : L ≠ []) (hnd : L.Nodup) :
    canonMinHead L ≠ [] ∧ (canonMinHead L).Nodup ∧
    (canonMinHead L).toFinset = L.toFinset ∧ (canonMinHead L).length = L.length ∧
    (canonMinHead L).blockWeight = 0 := by
  have hperm := canonMinHead_perm L
  have hne' : canonMinHead L ≠ [] := fun h0 ↦ hne (by simpa [h0] using hperm)
  have hnd' : (canonMinHead L).Nodup := hperm.nodup_iff.mpr hnd
  have hfin' : (canonMinHead L).toFinset = L.toFinset := perm_toFinset_eq hperm
  have hlen' : (canonMinHead L).length = L.length := hperm.length_eq
  refine ⟨hne', hnd', hfin', hlen', ?_⟩
  rw [List.blockWeight_eq_zero_iff hne' hnd']
  have hne_fs : L.toFinset.Nonempty := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨a, by simp⟩
  have hmin_mem : L.toFinset.min' hne_fs ∈ L := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hidx : L.idxOf (L.toFinset.min' hne_fs) < L.length := List.idxOf_lt_length_of_mem hmin_mem
  have hhead : (canonMinHead L)[0]'(List.length_pos_iff.mpr hne') = L.toFinset.min' hne_fs := by
    simp only [canonMinHead, hne_fs, ↓reduceDIte, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt hidx, List.getElem_idxOf]
  intro x hx
  rw [hhead]
  exact Finset.min'_le _ x (List.mem_toFinset.mpr (hperm.mem_iff.mp hx))

private noncomputable def rotateToRank {α : Type*} [LinearOrder α] (L₀ : List α) (r : ℕ) :
    List α :=
  let s := L₀.toFinset.sort (· ≤ ·)
  if _ : r < s.length then L₀.rotate (L₀.idxOf s[r]) else L₀

private lemma rotateToRank_perm {α : Type*} [LinearOrder α] (L₀ : List α) (r : ℕ) :
    List.Perm (rotateToRank L₀ r) L₀ := by
  unfold rotateToRank
  dsimp only
  split_ifs
  · exact List.rotate_perm _ _
  · exact List.Perm.refl _

private lemma rotateToRank_eq_rotate {α : Type*} [LinearOrder α] {L₀ : List α}
    (hnd : L₀.Nodup) {r : ℕ} (hr : r < L₀.length) :
    let s := L₀.toFinset.sort (· ≤ ·)
    have hrs : r < s.length := by
      rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]; exact hr
    rotateToRank L₀ r = L₀.rotate (L₀.idxOf (s[r]'hrs)) := by
  intro s hrs
  unfold rotateToRank
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hrs h

private lemma canonMinHead_eq_rotate {α : Type*} [LinearOrder α] {L : List α}
    (h : L.toFinset.Nonempty) :
    canonMinHead L = L.rotate (L.idxOf (L.toFinset.min' h)) := by
  unfold canonMinHead
  split_ifs
  rfl

private lemma rotateToRank_props {α : Type*} [LinearOrder α] {L₀ : List α}
    (hne : L₀ ≠ []) (hnd : L₀.Nodup) {r : ℕ} (hr : r < L₀.length) :
    rotateToRank L₀ r ≠ [] ∧ (rotateToRank L₀ r).Nodup ∧
    (rotateToRank L₀ r).toFinset = L₀.toFinset ∧
    (rotateToRank L₀ r).length = L₀.length ∧
    (rotateToRank L₀ r).blockWeight = r := by
  have hperm := rotateToRank_perm L₀ r
  have hne' : rotateToRank L₀ r ≠ [] := fun h0 ↦ hne (by simpa [h0] using hperm)
  have hnd' : (rotateToRank L₀ r).Nodup := hperm.nodup_iff.mpr hnd
  have hfin' : (rotateToRank L₀ r).toFinset = L₀.toFinset := perm_toFinset_eq hperm
  have hlen' : (rotateToRank L₀ r).length = L₀.length := hperm.length_eq
  refine ⟨hne', hnd', hfin', hlen', ?_⟩
  let s := L₀.toFinset.sort (· ≤ ·)
  have hslen : s.length = L₀.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
  have hrs : r < s.length := hslen ▸ hr
  have hx_mem : s[r]'hrs ∈ L₀ := by
    rw [← List.mem_toFinset, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem hrs
  have hidx : L₀.idxOf (s[r]'hrs) < L₀.length := List.idxOf_lt_length_of_mem hx_mem
  have hhead : (rotateToRank L₀ r)[0]'(List.length_pos_iff.mpr hne') = s[r]'hrs := by
    have hrot := rotateToRank_eq_rotate hnd hr
    have h0 : (L₀.rotate (L₀.idxOf (s[r]'hrs)))[0]'(by simp [List.length_pos_iff.mpr hne]) =
        s[r]'hrs := by
      simp only [List.getElem_rotate, Nat.zero_add]
      simp [Nat.mod_eq_of_lt hidx]
    simpa [hrot] using h0
  rw [List.blockWeight_eq_card_filter hne' hnd', hhead, hfin']
  have hs_sort : s.Pairwise (· < ·) := (L₀.toFinset.sortedLT_sort).pairwise
  have hbij : (L₀.toFinset.filter (· < s[r]'hrs)).card = (Finset.range r).card := by
    refine Finset.card_bij (fun x _ ↦ s.idxOf x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxL, hlt⟩ := Finset.mem_filter.mp hx
      have hxs : x ∈ s := (Finset.mem_sort (· ≤ ·)).mpr hxL
      have hix : s.idxOf x < s.length := List.idxOf_lt_length_of_mem hxs
      have hlt_idx : s.idxOf x < r := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : s[s.idxOf x]'hix = s[r]'hrs := by simp [heq]
          rw [List.getElem_idxOf] at this
          exact (lt_irrefl x) (this ▸ hlt)
        · have hpair := (List.pairwise_iff_getElem.mp hs_sort) r (s.idxOf x) hrs hix hgt
          rw [List.getElem_idxOf] at hpair
          exact lt_asymm hlt hpair
      exact Finset.mem_range.mpr hlt_idx
    · intro x hx y hy hEq
      have hxs : x ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hx).1
      have hys : y ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hy).1
      have := congrArg (fun k ↦ s[k]?) hEq
      simpa [List.getElem?_idxOf hxs, List.getElem?_idxOf hys] using this
    · intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      have his : i < s.length := hir.trans hrs
      have hsi_mem : s[i]'his ∈ L₀.toFinset := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hsi_lt : s[i]'his < s[r]'hrs :=
        (List.pairwise_iff_getElem.mp hs_sort) i r his hrs hir
      refine ⟨s[i]'his, Finset.mem_filter.mpr ⟨hsi_mem, hsi_lt⟩, ?_⟩
      exact (Finset.sort_nodup _ _).idxOf_getElem i his
  rw [hbij, Finset.card_range]

private lemma canonMinHead_rotateToRank {α : Type*} [LinearOrder α] {L₀ : List α}
    (hne : L₀ ≠ []) (hnd : L₀.Nodup) (hw0 : L₀.blockWeight = 0) {r : ℕ} (hr : r < L₀.length) :
    canonMinHead (rotateToRank L₀ r) = L₀ := by
  let s := L₀.toFinset.sort (· ≤ ·)
  have hslen : s.length = L₀.length := by rw [Finset.length_sort, List.toFinset_card_of_nodup hnd]
  have hrs : r < s.length := hslen ▸ hr
  have hne_fs : (rotateToRank L₀ r).toFinset.Nonempty := by
    rw [perm_toFinset_eq (rotateToRank_perm L₀ r)]
    cases L₀ with | nil => exact absurd rfl hne | cons a t => exact ⟨a, by simp⟩
  let idx₁ := L₀.idxOf (s[r]'hrs)
  let L₁ := L₀.rotate idx₁
  have hL1 : rotateToRank L₀ r = L₁ := rotateToRank_eq_rotate hnd hr
  have hne_fs1 : L₁.toFinset.Nonempty := hL1 ▸ hne_fs
  let idx₂ := L₁.idxOf (L₁.toFinset.min' hne_fs1)
  have hk_def : canonMinHead (rotateToRank L₀ r) = L₀.rotate ((idx₁ + idx₂) % L₀.length) := by
    rw [hL1, canonMinHead_eq_rotate hne_fs1, List.rotate_rotate, List.rotate_mod]
  let k := (idx₁ + idx₂) % L₀.length
  have hk : k < L₀.length := Nat.mod_lt _ (List.length_pos_iff.mpr hne)
  have hrot : canonMinHead (rotateToRank L₀ r) = L₀.rotate k := hk_def
  have hpos0 : 0 < L₀.length := List.length_pos_iff.mpr hne
  have hposk : 0 < (L₀.rotate k).length := by simp [hpos0]
  have hposz : 0 < (L₀.rotate 0).length := by simp [hpos0]
  have h0_eq : (L₀.rotate k)[0]'hposk = (L₀.rotate 0)[0]'hposz := by
    have hr_props := rotateToRank_props hne hnd hr
    have hc_props := canonMinHead_props hr_props.1 hr_props.2.1
    have h0_canon : (canonMinHead (rotateToRank L₀ r))[0]'(List.length_pos_iff.mpr hc_props.1) =
        (rotateToRank L₀ r).toFinset.min' hne_fs := by
      have hidx : (rotateToRank L₀ r).idxOf ((rotateToRank L₀ r).toFinset.min' hne_fs) <
          (rotateToRank L₀ r).length :=
        List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.min'_mem _ _))
      simp only [canonMinHead_eq_rotate hne_fs, List.getElem_rotate, Nat.zero_add,
        Nat.mod_eq_of_lt hidx, List.getElem_idxOf]
    have hmin_eq : (rotateToRank L₀ r).toFinset.min' hne_fs = L₀[0]'hpos0 := by
      have hmin_L0 := (List.blockWeight_eq_zero_iff hne hnd).mp hw0
      exact _root_.le_antisymm
        (Finset.min'_le _ _ (List.mem_toFinset.mpr
          ((rotateToRank_perm L₀ r).mem_iff.mpr (List.getElem_mem hpos0))))
        ((Finset.le_min'_iff _ _).mpr fun x hx ↦
          hmin_L0 x (List.mem_toFinset.mp ((perm_toFinset_eq (rotateToRank_perm L₀ r)) ▸ hx)))
    have hLHS : (L₀.rotate k)[0]'hposk =
        (canonMinHead (rotateToRank L₀ r))[0]'(List.length_pos_iff.mpr hc_props.1) := by
      simp [hrot]
    rw [hLHS, h0_canon, hmin_eq]
    simp [List.rotate_zero]
  have hk0 : k = 0 := rotate_inj_on_head hne hnd hk hpos0 h0_eq
  rw [hrot, hk0, List.rotate_zero]

private lemma rotateToRank_canonMinHead {α : Type*} [LinearOrder α] {L : List α}
    (hne : L ≠ []) (hnd : L.Nodup) :
    rotateToRank (canonMinHead L) L.blockWeight = L := by
  have hc := canonMinHead_props hne hnd
  have hwt_lt : L.blockWeight < (canonMinHead L).length :=
    hc.2.2.2.1 ▸ List.blockWeight_lt_length hne hnd
  have hr := rotateToRank_props hc.1 hc.2.1 hwt_lt
  have hne_fs : L.toFinset.Nonempty := by
    cases L with | nil => exact absurd rfl hne | cons a t => exact ⟨a, by simp⟩
  let L₀ := canonMinHead L
  let s := L₀.toFinset.sort (· ≤ ·)
  have hslen : s.length = L₀.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup hc.2.1]
  have hrs : L.blockWeight < s.length := hslen ▸ hwt_lt
  let idx₁ := L.idxOf (L.toFinset.min' hne_fs)
  let idx₂ := L₀.idxOf (s[L.blockWeight]'hrs)
  have hL0 : L₀ = L.rotate idx₁ := canonMinHead_eq_rotate hne_fs
  have hR : rotateToRank L₀ L.blockWeight = L₀.rotate idx₂ :=
    rotateToRank_eq_rotate hc.2.1 hwt_lt
  let k := (idx₁ + idx₂) % L.length
  have hk : k < L.length := Nat.mod_lt _ (List.length_pos_iff.mpr hne)
  have hrot : rotateToRank L₀ L.blockWeight = L.rotate k := by
    rw [hR, hL0, List.rotate_rotate, List.rotate_mod]
  have hpos0 : 0 < L.length := List.length_pos_iff.mpr hne
  have hposk : 0 < (L.rotate k).length := by simp [hpos0]
  have hposz : 0 < (L.rotate 0).length := by simp [hpos0]
  have h0_eq : (L.rotate k)[0]'hposk = (L.rotate 0)[0]'hposz := by
    have hidx : L₀.idxOf (s[L.blockWeight]'hrs) < L₀.length :=
      List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp
        (List.getElem_mem hrs)))
    have h0_R : (rotateToRank L₀ L.blockWeight)[0]'(List.length_pos_iff.mpr hr.1) =
        s[L.blockWeight]'hrs := by
      have h0 : (L₀.rotate idx₂)[0]'(by
          rw [List.length_rotate]; exact List.length_pos_iff.mpr hc.1) =
          s[L.blockWeight]'hrs := by
        simp only [List.getElem_rotate, Nat.zero_add]
        simp [idx₂, Nat.mod_eq_of_lt hidx]
      simpa [hR] using h0
    have hs_sort : s.Pairwise (· < ·) := (L₀.toFinset.sortedLT_sort).pairwise
    have hmem_s : L[0]'hpos0 ∈ s := by
      rw [Finset.mem_sort, hc.2.2.1, List.mem_toFinset]; exact List.getElem_mem hpos0
    have hidx_0 : s.idxOf (L[0]'hpos0) < s.length := List.idxOf_lt_length_of_mem hmem_s
    have hidx_eq : s.idxOf (L[0]'hpos0) = L.blockWeight := by
      rw [List.blockWeight_eq_card_filter hne hnd, ← hc.2.2.1]
      have hbij : (L₀.toFinset.filter (· < L[0]'hpos0)).card =
          (Finset.range (s.idxOf (L[0]'hpos0))).card := by
        refine Finset.card_bij (fun x _ ↦ s.idxOf x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxL, hlt⟩ := Finset.mem_filter.mp hx
          have hxs : x ∈ s := (Finset.mem_sort (· ≤ ·)).mpr hxL
          have hix : s.idxOf x < s.length := List.idxOf_lt_length_of_mem hxs
          have hlt_idx : s.idxOf x < s.idxOf (L[0]'hpos0) := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have := congrArg (fun idx ↦ s[idx]?) heq
              simp only [List.getElem?_idxOf hxs, List.getElem?_idxOf hmem_s,
                Option.some.injEq] at this
              exact (lt_irrefl x) (this ▸ hlt)
            · have hpair := (List.pairwise_iff_getElem.mp hs_sort) _ _ hidx_0 hix hgt
              rw [List.getElem_idxOf, List.getElem_idxOf] at hpair
              exact lt_asymm hlt hpair
          exact Finset.mem_range.mpr hlt_idx
        · intro x hx y hy hEq
          have hxs : x ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hx).1
          have hys : y ∈ s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hy).1
          have := congrArg (fun idx ↦ s[idx]?) hEq
          simpa [List.getElem?_idxOf hxs, List.getElem?_idxOf hys] using this
        · intro i hi
          have hi_lt : i < s.idxOf (L[0]'hpos0) := Finset.mem_range.mp hi
          have his : i < s.length := hi_lt.trans hidx_0
          have hpair := (List.pairwise_iff_getElem.mp hs_sort) _ _ his hidx_0 hi_lt
          rw [List.getElem_idxOf] at hpair
          refine ⟨s[i]'his, Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp
            (List.getElem_mem his), hpair⟩, (Finset.sort_nodup _ _).idxOf_getElem i his⟩
      rw [hbij, Finset.card_range]
    have h0_eq_s : s[L.blockWeight]'hrs = s[s.idxOf (L[0]'hpos0)]'hidx_0 := by
      simp [hidx_eq]
    have hLHS : (L.rotate k)[0]'hposk =
        (rotateToRank L₀ L.blockWeight)[0]'(List.length_pos_iff.mpr hr.1) := by
      simp [hrot]
    rw [hLHS, h0_R, h0_eq_s, List.getElem_idxOf]
    simp [List.rotate_zero]
  have hk0 : k = 0 := rotate_inj_on_head hne hnd hk hpos0 h0_eq
  rw [hrot, hk0, List.rotate_zero]

/-- Weight generating polynomial $\sum_{\ell=0}^{|\alpha|} W(\ell, |\alpha|, m) X^\ell$ over
`ℕ[X]`. -/
@[expose] noncomputable def weightPoly (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ) :
    Polynomial ℕ :=
  ∑ l ∈ Finset.range (Fintype.card α + 1), C (weightedLahOn α l m) * X ^ l

/-- Unfolded definition of `Nat.weightPoly`. -/
lemma weightPoly_def (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ) :
    weightPoly α m =
      ∑ l ∈ Finset.range (Fintype.card α + 1), C (weightedLahOn α l m) * X ^ l := rfl

@[simp] lemma coeff_weightPoly (α : Type*) [Fintype α] [LinearOrder α] (m l : ℕ) :
    (weightPoly α m).coeff l = weightedLahOn α l m := by
  rw [weightPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hl
  · rfl
  · symm
    exact weightedLahOn_eq_zero_of_weight_gt (by omega)

private lemma prod_X_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ x ∈ s, (X : Polynomial ℕ) ^ f x = (X : Polynomial ℕ) ^ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, ih, pow_add]

/-- Blockwise generating polynomial factorization:
$\sum_{\ell} W(\ell, |\alpha|, m) X^\ell = \sum_{\pi \in \mathcal{W}(0, \alpha, m)}
\prod_{L \in \pi} \sum_{j=0}^{|L|-1} X^j$. -/
theorem weightPoly_eq_sum (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ) :
    weightPoly α m =
      ∑ P ∈ weightedLahSetOn α 0 m,
        ∏ L ∈ P, ∑ j ∈ Finset.range L.length, (X : Polynomial ℕ) ^ j := by
  classical
  ext l
  rw [coeff_weightPoly, finsetSum_coeff]
  have hprod_coeff : ∀ P ∈ weightedLahSetOn α 0 m,
      (∏ L ∈ P, ∑ j ∈ Finset.range L.length, (X : Polynomial ℕ) ^ j).coeff l =
        (P.pi (fun L ↦ Finset.range L.length) |>.filter fun w ↦
          ∑ L ∈ P.attach, w L.val L.property = l).card := by
    intro P _
    rw [Finset.prod_sum]
    simp_rw [prod_X_pow, finsetSum_coeff, coeff_X_pow, Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [Finset.sum_congr rfl hprod_coeff, ← Finset.card_sigma, weightedLahOn_def]
  symm
  refine Finset.card_bij
    (fun (pw : Σ P : Finset (List α), _) _ ↦ pw.1.image fun L ↦
      if hL : L ∈ pw.1 then rotateToRank L (pw.2 L hL) else L) ?_ ?_ ?_
  · rintro ⟨P, w⟩ hpw
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_pi, Finset.mem_range] at hpw
    rcases hpw with ⟨hP, hw_dom, hw_sum⟩
    obtain ⟨hc, hnd, hdisj, huniv, _⟩ := mem_weightedLahSetOn_iff.mp hP
    have hinj : Set.InjOn (fun L ↦ if hL : L ∈ P then rotateToRank L (w L hL) else L) P := by
      intro L₁ hL₁ L₂ hL₂ hEq
      by_contra h12
      have hd := hdisj hL₁ hL₂ h12
      have hL₁' : L₁ ∈ P := hL₁
      have hL₂' : L₂ ∈ P := hL₂
      have h1 : (if hL : L₁ ∈ P then rotateToRank L₁ (w L₁ hL) else L₁) =
          rotateToRank L₁ (w L₁ hL₁') := by simp [hL₁']
      have h2 : (if hL : L₂ ∈ P then rotateToRank L₂ (w L₂ hL) else L₂) =
          rotateToRank L₂ (w L₂ hL₂') := by simp [hL₂']
      have hEq' : rotateToRank L₁ (w L₁ hL₁) = rotateToRank L₂ (w L₂ hL₂) := by
        simpa [h1, h2] using hEq
      have hfin_eq : L₁.toFinset = L₂.toFinset := by
        rw [← perm_toFinset_eq (rotateToRank_perm L₁ (w L₁ hL₁)),
          ← perm_toFinset_eq (rotateToRank_perm L₂ (w L₂ hL₂)), hEq']
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁ (hnd L₁ hL₁).1
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx)
        (hfin_eq ▸ List.mem_toFinset.mpr hx)
    refine mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, hc]
    · intro L' hL'
      obtain ⟨L, hLP, rfl⟩ := Finset.mem_image.mp hL'
      simp only [hLP, ↓reduceDIte]
      have hr := rotateToRank_props (hnd L hLP).1 (hnd L hLP).2 (hw_dom L hLP)
      exact ⟨hr.1, hr.2.1⟩
    · intro L₁' hL₁' L₂' hL₂' hne
      obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hL₁'
      obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hL₂'
      have h12 : L₁ ≠ L₂ := fun h ↦ hne (by subst h; rfl)
      simp only [hL₁, hL₂, ↓reduceDIte]
      rw [Function.onFun, perm_toFinset_eq (rotateToRank_perm L₁ (w L₁ hL₁)),
        perm_toFinset_eq (rotateToRank_perm L₂ (w L₂ hL₂))]
      exact hdisj hL₁ hL₂ h12
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      have ha : a ∈ P.biUnion List.toFinset := by rw [huniv]; exact Finset.mem_univ _
      obtain ⟨L, hLP, haL⟩ := Finset.mem_biUnion.mp ha
      refine ⟨_, ⟨L, hLP, rfl⟩, ?_⟩
      simp only [hLP, ↓reduceDIte]
      exact (rotateToRank_perm L (w L hLP)).mem_iff.mpr (List.mem_toFinset.mp haL)
    · rw [Finset.sum_image hinj]
      calc ∑ L ∈ P, (if hL : L ∈ P then rotateToRank L (w L hL) else L).blockWeight
          = ∑ L ∈ P.attach, (rotateToRank L.val (w L.val L.property)).blockWeight := by
            rw [← Finset.sum_attach P]
            refine Finset.sum_congr rfl fun L _ ↦ by simp [L.property]
        _ = ∑ L ∈ P.attach, w L.val L.property := Finset.sum_congr rfl fun L _ ↦
            (rotateToRank_props (hnd L.val L.property).1 (hnd L.val L.property).2
              (hw_dom L.val L.property)).2.2.2.2
        _ = l := hw_sum
  · rintro ⟨P₁, w₁⟩ hpw₁ ⟨P₂, w₂⟩ hpw₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_pi, Finset.mem_range] at hpw₁ hpw₂
    have hP₁ := hpw₁.1
    have hP₂ := hpw₂.1
    have hnd₁ := (mem_weightedLahSetOn_iff.mp hP₁).2.1
    have hnd₂ := (mem_weightedLahSetOn_iff.mp hP₂).2.1
    have hwt₁ := (mem_weightedLahSetOn_iff.mp hP₁).2.2.2.2
    have hwt₂ := (mem_weightedLahSetOn_iff.mp hP₂).2.2.2.2
    have hcm₁ : ∀ L ∈ P₁,
        canonMinHead (if h : L ∈ P₁ then rotateToRank L (w₁ L h) else L) = L := fun L hL ↦ by
      simp only [hL, ↓reduceDIte]
      have hw0 : L.blockWeight = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL).trans_eq hwt₁)
      exact canonMinHead_rotateToRank (hnd₁ L hL).1 (hnd₁ L hL).2 hw0 (hpw₁.2.1 L hL)
    have hcm₂ : ∀ L ∈ P₂,
        canonMinHead (if h : L ∈ P₂ then rotateToRank L (w₂ L h) else L) = L := fun L hL ↦ by
      simp only [hL, ↓reduceDIte]
      have hw0 : L.blockWeight = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL).trans_eq hwt₂)
      exact canonMinHead_rotateToRank (hnd₂ L hL).1 (hnd₂ L hL).2 hw0 (hpw₂.2.1 L hL)
    have hP_eq : P₁ = P₂ := by
      have himg := congrArg (Finset.image canonMinHead) hEq
      have hleft : (P₁.image fun L ↦
          if h : L ∈ P₁ then rotateToRank L (w₁ L h) else L).image canonMinHead = P₁ := by
        rw [Finset.image_image]
        ext L; simp only [Finset.mem_image, Function.comp_def]
        exact ⟨fun ⟨x, hx, he⟩ ↦ (hcm₁ x hx ▸ he) ▸ hx, fun hL ↦ ⟨L, hL, hcm₁ L hL⟩⟩
      have hright : (P₂.image fun L ↦
          if h : L ∈ P₂ then rotateToRank L (w₂ L h) else L).image canonMinHead = P₂ := by
        rw [Finset.image_image]
        ext L; simp only [Finset.mem_image, Function.comp_def]
        exact ⟨fun ⟨x, hx, he⟩ ↦ (hcm₂ x hx ▸ he) ▸ hx, fun hL ↦ ⟨L, hL, hcm₂ L hL⟩⟩
      change _ = _ at himg
      rw [hleft, hright] at himg
      exact himg
    subst hP_eq
    have hw_eq : w₁ = w₂ := by
      funext L hL
      have hmem1 : rotateToRank L (w₁ L hL) ∈
          (P₁.image fun x ↦ if h : x ∈ P₁ then rotateToRank x (w₂ x h) else x) := by
        change rotateToRank L (w₁ L hL) ∈ (⟨P₁, w₂⟩ : Σ P, _).1.image _
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨L, hL, by simp [hL]⟩
      obtain ⟨L', hL', hL'eq⟩ := Finset.mem_image.mp hmem1
      simp only [hL', ↓reduceDIte] at hL'eq
      have hcm := congrArg canonMinHead hL'eq
      have hw0 : L.blockWeight = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL).trans_eq hwt₁)
      have hw0' : L'.blockWeight = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hL').trans_eq hwt₁)
      rw [canonMinHead_rotateToRank (hnd₁ L hL).1 (hnd₁ L hL).2 hw0 (hpw₁.2.1 L hL),
        canonMinHead_rotateToRank (hnd₁ L' hL').1 (hnd₁ L' hL').2 hw0' (hpw₂.2.1 L' hL')] at hcm
      subst hcm
      have hbw1 := (rotateToRank_props (hnd₁ L' hL').1 (hnd₁ L' hL').2 (hpw₁.2.1 L' hL')).2.2.2.2
      have hbw2 := (rotateToRank_props (hnd₁ L' hL').1 (hnd₁ L' hL').2 (hpw₂.2.1 L' hL')).2.2.2.2
      rw [← hbw1, ← hbw2, hL'eq]
    subst hw_eq
    rfl
  · intro P' hP'
    obtain ⟨hc', hnd', hdisj', huniv', hwt'⟩ := mem_weightedLahSetOn_iff.mp hP'
    let P : Finset (List α) := P'.image canonMinHead
    have hinj_cm : Set.InjOn canonMinHead (P' : Set (List α)) := by
      intro L₁ hL₁ L₂ hL₂ hEq
      by_contra h12
      have hd := hdisj' hL₁ hL₂ h12
      have hfin : L₁.toFinset = L₂.toFinset := by
        rw [← perm_toFinset_eq (canonMinHead_perm L₁), ← perm_toFinset_eq (canonMinHead_perm L₂),
          hEq]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁ (hnd' L₁ hL₁).1
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx)
        (hfin ▸ List.mem_toFinset.mpr hx)
    have hP : P ∈ weightedLahSetOn α 0 m := by
      refine mem_weightedLahSetOn_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hinj_cm, hc']
      · intro L hL
        obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
        have hc := canonMinHead_props (hnd' L' hL').1 (hnd' L' hL').2
        exact ⟨hc.1, hc.2.1⟩
      · intro L₁ hL₁ L₂ hL₂ hne
        obtain ⟨L₁', hL₁', rfl⟩ := Finset.mem_image.mp hL₁
        obtain ⟨L₂', hL₂', rfl⟩ := Finset.mem_image.mp hL₂
        rw [Function.onFun, perm_toFinset_eq (canonMinHead_perm L₁'),
          perm_toFinset_eq (canonMinHead_perm L₂')]
        exact hdisj' hL₁' hL₂' (fun h ↦ hne (congrArg _ h))
      · ext a
        simp only [P, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_univ,
          iff_true]
        have ha : a ∈ P'.biUnion List.toFinset := by rw [huniv']; exact Finset.mem_univ _
        obtain ⟨L', hL', haL'⟩ := Finset.mem_biUnion.mp ha
        exact ⟨canonMinHead L', ⟨L', hL', rfl⟩,
          (canonMinHead_perm L').mem_iff.mpr (List.mem_toFinset.mp haL')⟩
      · rw [Finset.sum_image hinj_cm]
        exact Finset.sum_eq_zero fun L' hL' ↦
          (canonMinHead_props (hnd' L' hL').1 (hnd' L' hL').2).2.2.2.2
    let invL : ∀ L ∈ P, List α := fun L hL ↦ Classical.choose (Finset.mem_image.mp hL)
    have hinvL_mem : ∀ (L : List α) (hL : L ∈ P), invL L hL ∈ P' := fun L hL ↦
      (Classical.choose_spec (Finset.mem_image.mp hL)).1
    have hinvL_cm : ∀ (L : List α) (hL : L ∈ P), canonMinHead (invL L hL) = L := fun L hL ↦
      (Classical.choose_spec (Finset.mem_image.mp hL)).2
    let w : ∀ L ∈ P, ℕ := fun L hL ↦ (invL L hL).blockWeight
    have hw_dom : ∀ L (hL : L ∈ P), w L hL < L.length := fun L hL ↦ by
      have hmem := hinvL_mem L hL
      have hlen : L.length = (invL L hL).length := by
        have hlen0 : (canonMinHead (invL L hL)).length = (invL L hL).length :=
          (canonMinHead_perm _).length_eq
        simpa [hinvL_cm L hL] using hlen0
      rw [hlen]
      exact List.blockWeight_lt_length (hnd' _ hmem).1 (hnd' _ hmem).2
    have hw_sum : ∑ L ∈ P.attach, w L.val L.property = l := by
      have hbij_inv : ∑ L ∈ P.attach, w L.val L.property = ∑ L' ∈ P', L'.blockWeight := by
        refine Finset.sum_bij (fun L _ ↦ invL L.val L.property)
          (fun L _ ↦ hinvL_mem L.val L.property) ?_ ?_ ?_
        · intro L₁ _ L₂ _ hEq
          have hcm1 := hinvL_cm L₁.val L₁.property
          have hcm2 := hinvL_cm L₂.val L₂.property
          exact Subtype.ext (by rw [← hcm1, ← hcm2, hEq])
        · intro L' hL'
          have hmem : canonMinHead L' ∈ P := Finset.mem_image.mpr ⟨L', hL', rfl⟩
          exact ⟨⟨canonMinHead L', hmem⟩, Finset.mem_attach _ _,
            hinj_cm (hinvL_mem _ hmem) hL' (hinvL_cm _ hmem)⟩
        · intro _ _; rfl
      exact hbij_inv.trans hwt'
    refine ⟨⟨P, w⟩, Finset.mem_sigma.mpr ⟨hP, Finset.mem_filter.mpr
      ⟨Finset.mem_pi.mpr fun L hL ↦ Finset.mem_range.mpr (hw_dom L hL), hw_sum⟩⟩, ?_⟩
    ext L'
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨L, hLP, rfl⟩
      simp only [hLP, ↓reduceDIte, w]
      have hcm := hinvL_cm L hLP
      have hmem := hinvL_mem L hLP
      have hrot_eq := rotateToRank_canonMinHead (hnd' _ hmem).1 (hnd' _ hmem).2
      rw [hcm] at hrot_eq
      rw [hrot_eq]
      exact hmem
    · intro hL'
      have hLP : canonMinHead L' ∈ P := Finset.mem_image.mpr ⟨L', hL', rfl⟩
      refine ⟨canonMinHead L', hLP, ?_⟩
      simp only [hLP, ↓reduceDIte, w]
      have hmem := hinvL_mem (canonMinHead L') hLP
      have heq : invL (canonMinHead L') hLP = L' :=
        hinj_cm hmem hL' (hinvL_cm (canonMinHead L') hLP)
      rw [heq, rotateToRank_canonMinHead (hnd' L' hL').1 (hnd' L' hL').2]

end WeightPoly

end Nat
