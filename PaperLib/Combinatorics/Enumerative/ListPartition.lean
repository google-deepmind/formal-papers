/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Ordered Lists and Partitions into Lists

Finite duplicate-free ordered lists (`OrderedList`) and partitions of finite sets into nonempty
pairwise-disjoint ordered lists (`ListPartition`), together with exact Lah-number block-count and
total enumerations.

## Main declarations

- `Combinatorics.OrderedList`, `Combinatorics.orderedListsOfLength`,
  `Combinatorics.orderedListsOfLengthEquivEmbedding`, `Combinatorics.card_orderedListsOfLength`.
- `Combinatorics.ListPartition`, `Combinatorics.ListPartition.empty`,
  `Combinatorics.ListPartition.discrete`, `Combinatorics.ListPartition.indiscrete`,
  `Combinatorics.ListPartition.toFinpartition`.
- `Combinatorics.card_filter_card_parts_eq_lahNumber`, `Combinatorics.card_listPartition`,
  `Combinatorics.card_listPartition_fin`, `Combinatorics.exists_listPartition_witness`.

## References

* Mark Colarusso, Sam Evens, *Orbits on a product of two flags and a line and the Bruhat Order,
  I*, arXiv:2502.10912 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Ordered lists (`OrderedList`) -/

/-- A finite ordered list of distinct elements of `α`. -/
@[ext]
structure OrderedList (α : Type*) where
  /-- The underlying duplicate-free list. -/
  toList : List α
  /-- Elements appearing in the list are pairwise distinct. -/
  nodup : toList.Nodup

namespace OrderedList
section Basic
variable {α : Type*}

/-- Decidable equality on ordered lists over a type with decidable equality. -/
instance [DecidableEq α] : DecidableEq (OrderedList α) :=
  fun σ τ ↦ decidable_of_iff (σ.toList = τ.toList) OrderedList.ext_iff.symm

/-- Membership in an ordered list means membership in its underlying list. -/
instance : Membership α (OrderedList α) := ⟨fun σ a ↦ a ∈ σ.toList⟩

/-- Membership in an ordered list is equivalent to membership in its underlying list. -/
@[grind =] theorem mem_iff {σ : OrderedList α} {a : α} : a ∈ σ ↔ a ∈ σ.toList := Iff.rfl

@[simp] theorem mem_mk {l : List α} (h : l.Nodup) {a : α} : a ∈ mk l h ↔ a ∈ l := Iff.rfl

/-- The length of an ordered list. -/
def length (σ : OrderedList α) : ℕ := σ.toList.length

/-- The empty ordered list. -/
def nil : OrderedList α := ⟨[], List.nodup_nil⟩

@[simp] theorem nil_toList : (nil : OrderedList α).toList = [] := rfl

@[simp] theorem length_nil : (nil : OrderedList α).length = 0 := rfl

theorem eq_nil_iff_length_eq_zero {σ : OrderedList α} : σ = nil ↔ σ.length = 0 := by
  rw [OrderedList.ext_iff, nil_toList, ← List.length_eq_zero_iff]; rfl

/-- The singleton ordered list `[a]`. -/
def singleton (a : α) : OrderedList α := ⟨[a], List.nodup_singleton a⟩

@[simp] theorem length_singleton (a : α) : (singleton a).length = 1 := rfl

@[simp] theorem mem_singleton_iff {a b : α} : b ∈ singleton a ↔ b = a := List.mem_singleton

@[simp] theorem singleton_ne_nil (a : α) : singleton a ≠ nil := fun h ↦ by
  have := congrArg length h; simp at this

/-- Prepend a fresh element `a ∉ σ` to an ordered list `σ`. -/
def cons (a : α) (σ : OrderedList α) (ha : a ∉ σ) : OrderedList α :=
  ⟨a :: σ.toList, List.nodup_cons.mpr ⟨ha, σ.nodup⟩⟩

@[simp] theorem length_cons (a : α) (σ : OrderedList α) (ha : a ∉ σ) :
    (σ.cons a ha).length = σ.length + 1 := rfl

/-- Insert a fresh element `a ∉ σ` at index `i` (no-op when `σ.length < i`). -/
def insertIdx (σ : OrderedList α) (i : ℕ) (a : α) (ha : a ∉ σ) : OrderedList α :=
  ⟨σ.toList.insertIdx i a, by
    by_cases hi : i ≤ σ.toList.length
    · exact (List.perm_insertIdx a σ.toList hi).nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, σ.nodup⟩)
    · rw [List.insertIdx_of_length_lt (Nat.lt_of_not_ge hi)]; exact σ.nodup⟩

theorem length_insertIdx_of_le (σ : OrderedList α) {i : ℕ} (hi : i ≤ σ.length) (a : α)
    (ha : a ∉ σ) : (σ.insertIdx i a ha).length = σ.length + 1 :=
  List.length_insertIdx_of_le_length hi a

theorem mem_insertIdx_iff {σ : OrderedList α} {i : ℕ} (hi : i ≤ σ.length) {a b : α}
    (ha : a ∉ σ) : b ∈ σ.insertIdx i a ha ↔ b = a ∨ b ∈ σ := List.mem_insertIdx hi

/-- Erase the element at index `i` from `σ`. -/
def eraseIdx (σ : OrderedList α) (i : ℕ) : OrderedList α :=
  ⟨σ.toList.eraseIdx i, (List.eraseIdx_sublist σ.toList i).nodup σ.nodup⟩

@[simp] theorem eraseIdx_toList (σ : OrderedList α) (i : ℕ) :
    (σ.eraseIdx i).toList = σ.toList.eraseIdx i := rfl

theorem length_eraseIdx_of_lt {σ : OrderedList α} {i : ℕ} (hi : i < σ.length) :
    (σ.eraseIdx i).length = σ.length - 1 := List.length_eraseIdx_of_lt hi

@[simp] theorem eraseIdx_insertIdx_self (σ : OrderedList α) (i : ℕ) (a : α) (ha : a ∉ σ) :
    (σ.insertIdx i a ha).eraseIdx i = σ := by ext1; simp [insertIdx]

theorem notMem_eraseIdx_getElem {σ : OrderedList α} {i : ℕ} (hi : i < σ.length) :
    σ.toList[i] ∉ σ.eraseIdx i := fun hmem ↦ by
  rw [mem_iff, eraseIdx_toList, List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, hget⟩; rw [List.length_eraseIdx_of_lt hi, List.getElem_eraseIdx] at *
  split_ifs at hget <;> have := σ.nodup.getElem_inj_iff.mp hget <;> omega
end Basic

section Support
variable {α : Type*} [DecidableEq α]

/-- The support finset of elements occurring in an ordered list. -/
def support (σ : OrderedList α) : Finset α := σ.toList.toFinset

@[simp] theorem support_mk (l : List α) (h : l.Nodup) : (mk l h).support = l.toFinset := rfl

@[simp] theorem mem_support_iff {σ : OrderedList α} {a : α} : a ∈ σ.support ↔ a ∈ σ :=
  List.mem_toFinset

@[simp] theorem card_support (σ : OrderedList α) : #σ.support = σ.length :=
  List.toFinset_card_of_nodup σ.nodup

@[simp] theorem support_nil : (nil : OrderedList α).support = ∅ := rfl

theorem eq_nil_iff_support_eq_empty {σ : OrderedList α} : σ = nil ↔ σ.support = ∅ := by
  rw [eq_nil_iff_length_eq_zero, ← card_support, Finset.card_eq_zero]

@[simp] theorem support_singleton (a : α) : (singleton a).support = {a} := by
  ext x; simp [singleton]

@[simp] theorem support_cons (a : α) (σ : OrderedList α) (ha : a ∉ σ) :
    (σ.cons a ha).support = insert a σ.support := by ext x; simp [cons, mem_iff]

theorem support_insertIdx_of_le (σ : OrderedList α) {i : ℕ} (hi : i ≤ σ.length) (a : α)
    (ha : a ∉ σ) : (σ.insertIdx i a ha).support = insert a σ.support := by
  ext x; simp only [mem_support_iff, Finset.mem_insert]; exact mem_insertIdx_iff hi ha

theorem support_eraseIdx_of_lt {σ : OrderedList α} {i : ℕ} (hi : i < σ.length) :
    (σ.eraseIdx i).support = σ.support.erase σ.toList[i] := by
  have h := congrArg support (OrderedList.ext (List.insertIdx_eraseIdx_getElem hi) :
    ((σ.eraseIdx i).insertIdx i σ.toList[i] (notMem_eraseIdx_getElem hi)) = σ)
  rw [support_insertIdx_of_le _ (by rw [length_eraseIdx_of_lt hi]; omega) _
    (notMem_eraseIdx_getElem hi)] at h
  rw [← h, Finset.erase_insert (by simp [notMem_eraseIdx_getElem hi])]

theorem idxOf_insertIdx_self {σ : OrderedList α} {i : ℕ} (hi : i ≤ σ.length) {a : α}
    (ha : a ∉ σ) : (σ.insertIdx i a ha).toList.idxOf a = i := by
  obtain ⟨l, hl⟩ := σ; change (l.insertIdx i a).idxOf a = i
  change i ≤ l.length at hi; change a ∉ l at ha
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons b l =>
      rw [List.mem_cons, not_or] at ha; rw [List.nodup_cons] at hl
      rw [List.insertIdx_succ_cons, List.idxOf_cons_ne _ (Ne.symm ha.1),
        ih l hl.2 (Nat.le_of_succ_le_succ hi) ha.2]
end Support
end OrderedList

section OrderedListEnumeration
variable {α : Type*} [DecidableEq α]

/-- The finite set of ordered lists on `s : Finset α` of exact length `k`, modeling $Li(n, k)$. -/
def orderedListsOfLength (s : Finset α) : ℕ → Finset (OrderedList α)
  | 0 => {OrderedList.nil}
  | k + 1 => (orderedListsOfLength s k).biUnion fun σ ↦ (s \ σ.support).attach.image
      fun ⟨a, ha⟩ ↦ σ.cons a (by simpa using (Finset.mem_sdiff.mp ha).2)

@[simp] theorem orderedListsOfLength_zero (s : Finset α) :
    orderedListsOfLength s 0 = {OrderedList.nil} := rfl

@[simp, grind =]
theorem mem_orderedListsOfLength_iff {s : Finset α} {k : ℕ} {σ : OrderedList α} :
    σ ∈ orderedListsOfLength s k ↔ σ.support ⊆ s ∧ σ.length = k := by
  induction k generalizing σ with
  | zero =>
    simp only [orderedListsOfLength_zero, Finset.mem_singleton,
      OrderedList.eq_nil_iff_length_eq_zero]
    exact ⟨fun h ↦ ⟨by rw [OrderedList.eq_nil_iff_length_eq_zero.mpr h]; simp, h⟩, (·.2)⟩
  | succ k ih =>
    simp only [orderedListsOfLength, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, ih]; constructor
    · rintro ⟨τ, ⟨hτs, hτlen⟩, a, ha, rfl⟩
      refine ⟨?_, by simp [hτlen]⟩
      rw [OrderedList.support_cons]
      exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha).1, hτs⟩
    · rintro ⟨hσs, hσlen⟩; obtain ⟨l, hl⟩ := σ
      cases l with
      | nil => simp [OrderedList.length] at hσlen
      | cons a l =>
        let τ : OrderedList α := ⟨l, (List.nodup_cons.mp hl).2⟩
        refine ⟨τ, ⟨fun x hx ↦ hσs (OrderedList.mem_support_iff.mpr
            (List.mem_cons_of_mem a (OrderedList.mem_support_iff.mp hx))),
          Nat.succ.inj (by simpa [τ, OrderedList.length] using hσlen)⟩, a,
          Finset.mem_sdiff.mpr ⟨hσs (by simp), by simp [τ, (List.nodup_cons.mp hl).1]⟩,
          OrderedList.ext rfl⟩

/-- Bijection between `orderedListsOfLength s k` (as a subtype) and embeddings `Fin k ↪ s`. -/
def orderedListsOfLengthEquivEmbedding (s : Finset α) (k : ℕ) :
    {σ : OrderedList α // σ.support ⊆ s ∧ σ.length = k} ≃ (Fin k ↪ s) where
  toFun σ := ⟨fun i ↦ ⟨σ.val.toList[i.val]'(lt_of_lt_of_eq i.isLt σ.property.2.symm),
      σ.property.1 (OrderedList.mem_support_iff.mpr (List.getElem_mem _))⟩,
    fun _ _ h ↦ Fin.ext (σ.val.nodup.getElem_inj_iff.mp (congrArg Subtype.val h))⟩
  invFun f :=
    ⟨⟨List.ofFn fun i ↦ (f i).val, List.nodup_ofFn.mpr fun _ _ h ↦ f.injective (Subtype.ext h)⟩,
      fun _ ha ↦ by
        simp only [OrderedList.mem_support_iff, OrderedList.mem_mk, List.mem_ofFn] at ha
        rcases ha with ⟨i, rfl⟩; exact (f i).property, by simp [OrderedList.length]⟩
  left_inv σ := Subtype.ext (OrderedList.ext (List.ext_getElem
    (by rw [List.length_ofFn, ← OrderedList.length, σ.property.2]) fun _ _ _ ↦ by
      simp only [List.getElem_ofFn]; rfl))
  right_inv f := by ext i; exact List.getElem_ofFn _

/-- Exact cardinality of `orderedListsOfLength s k`: `(#s).descFactorial k`. -/
theorem card_orderedListsOfLength (s : Finset α) (k : ℕ) :
    #(orderedListsOfLength s k) = (#s).descFactorial k := by
  rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight
    fun _ ↦ mem_orderedListsOfLength_iff).trans (orderedListsOfLengthEquivEmbedding s k)),
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
end OrderedListEnumeration

/-! ### Partitions into lists (`ListPartition`) -/

/-- A partition of a finite set `s` into nonempty pairwise-disjoint ordered lists (`PIL(s)`). -/
@[ext]
structure ListPartition {α : Type*} [DecidableEq α] (s : Finset α) where
  /-- The finite set of nonempty ordered lists forming the blocks. -/
  parts : Finset (OrderedList α)
  /-- Distinct parts have pairwise disjoint supports. -/
  disjoint : (parts : Set (OrderedList α)).PairwiseDisjoint OrderedList.support
  /-- The supports of all parts cover `s`. -/
  biUnion_support : parts.biUnion OrderedList.support = s
  /-- Empty ordered lists are excluded. -/
  nil_notMem : OrderedList.nil ∉ parts

namespace ListPartition
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Decidable equality on list partitions via extensionality of `parts`. -/
instance : DecidableEq (ListPartition s) :=
  fun L₁ L₂ ↦ decidable_of_iff (L₁.parts = L₂.parts) ListPartition.ext_iff.symm

/-- Every block of `L : ListPartition s` has support contained in `s`. -/
theorem support_subset (L : ListPartition s) {σ : OrderedList α} (hσ : σ ∈ L.parts) :
    σ.support ⊆ s := by
  rw [← L.biUnion_support]; exact Finset.subset_biUnion_of_mem OrderedList.support hσ

/-- Any element appearing in a block of `L : ListPartition s` lies in `s`. -/
theorem mem_support_of_mem (L : ListPartition s) {σ : OrderedList α} (hσ : σ ∈ L.parts) {a : α}
    (ha : a ∈ σ) : a ∈ s := L.support_subset hσ (OrderedList.mem_support_iff.mpr ha)

/-- Every block of `L : ListPartition s` has length at least `1`. -/
theorem one_le_length_of_mem (L : ListPartition s) {σ : OrderedList α} (hσ : σ ∈ L.parts) :
    1 ≤ σ.length := by
  by_contra h
  exact L.nil_notMem (OrderedList.eq_nil_iff_length_eq_zero.mpr (Nat.eq_zero_of_not_pos (by
    intro hp; exact h hp)) ▸ hσ)

/-- Every block of `L : ListPartition s` has nonempty support. -/
theorem support_nonempty_of_mem (L : ListPartition s) {σ : OrderedList α} (hσ : σ ∈ L.parts) :
    σ.support.Nonempty := by
  rw [← Finset.card_pos, OrderedList.card_support]; exact L.one_le_length_of_mem hσ

theorem eq_of_mem_parts (L : ListPartition s) {σ₁ σ₂ : OrderedList α} (h₁ : σ₁ ∈ L.parts)
    (h₂ : σ₂ ∈ L.parts) {a : α} (ha₁ : a ∈ σ₁) (ha₂ : a ∈ σ₂) : σ₁ = σ₂ :=
  L.disjoint.elim h₁ h₂ (Finset.not_disjoint_iff.mpr ⟨a, OrderedList.mem_support_iff.mpr ha₁,
    OrderedList.mem_support_iff.mpr ha₂⟩)

theorem existsUnique_mem (L : ListPartition s) {a : α} (ha : a ∈ s) :
    ∃! σ, σ ∈ L.parts ∧ a ∈ σ := by
  rw [← L.biUnion_support, Finset.mem_biUnion] at ha; rcases ha with ⟨σ, hσ, haσ⟩
  exact ⟨σ, ⟨hσ, OrderedList.mem_support_iff.mp haσ⟩, fun τ ⟨hτ, haτ⟩ ↦
    L.eq_of_mem_parts hτ hσ haτ (OrderedList.mem_support_iff.mp haσ)⟩

/-- The sum of lengths of all parts of `L : ListPartition s` equals `#s`. -/
theorem sum_length_parts (L : ListPartition s) : ∑ σ ∈ L.parts, σ.length = #s := by
  calc ∑ σ ∈ L.parts, σ.length = ∑ σ ∈ L.parts, #σ.support :=
        Finset.sum_congr rfl fun σ _ ↦ (OrderedList.card_support σ).symm
    _ = #(L.parts.biUnion OrderedList.support) := (Finset.card_biUnion L.disjoint).symm
    _ = #s := by rw [L.biUnion_support]

theorem card_parts_le_card (L : ListPartition s) : #L.parts ≤ #s := by
  calc #L.parts = ∑ _σ ∈ L.parts, 1 := by simp
    _ ≤ ∑ σ ∈ L.parts, σ.length := Finset.sum_le_sum fun σ hσ ↦ L.one_le_length_of_mem hσ
    _ = #s := L.sum_length_parts

/-- The empty list partition of `∅`. -/
def empty : ListPartition (∅ : Finset α) := ⟨∅, by simp, by simp, by simp⟩

@[simp] theorem empty_parts : (empty (α := α)).parts = ∅ := rfl

/-- The empty set admits a unique list partition. -/
instance : Unique (ListPartition (∅ : Finset α)) where
  default := empty
  uniq L := by
    ext1; rw [empty_parts, Finset.eq_empty_iff_forall_notMem]; intro σ hσ
    obtain ⟨a, ha⟩ := L.support_nonempty_of_mem hσ
    exact Finset.notMem_empty a (L.support_subset hσ ha)

/-- The discrete list partition of `s` into singleton lists `[a]`. -/
def discrete (s : Finset α) : ListPartition s where
  parts := s.image OrderedList.singleton
  disjoint := fun σ₁ h₁ σ₂ h₂ hne ↦ by
    simp only [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨a₁, _, rfl⟩; rcases h₂ with ⟨a₂, _, rfl⟩
    have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg OrderedList.singleton h)
    simp [Finset.disjoint_left, ha]
  biUnion_support := by ext a; simp [Finset.mem_biUnion]
  nil_notMem := by
    simp only [Finset.mem_image]; rintro ⟨a, _, h⟩; exact OrderedList.singleton_ne_nil a h

@[simp] theorem discrete_parts (s : Finset α) :
    (discrete s).parts = s.image OrderedList.singleton := rfl

/-- Every finite set `s` has a canonical list partition given by `ListPartition.discrete s`. -/
instance (s : Finset α) : Inhabited (ListPartition s) := ⟨discrete s⟩

/-- A single-block list partition of a nonempty finset `s` formed from a full ordered list `σ`. -/
def indiscrete {s : Finset α} (hs : s.Nonempty) (σ : OrderedList α) (hσ : σ.support = s) :
    ListPartition s :=
  ⟨{σ}, by simp, by simp [hσ], by
    simp only [Finset.mem_singleton]; intro h
    have : σ.support = ∅ := by rw [← h, OrderedList.support_nil]
    rw [hσ] at this; exact hs.ne_empty this⟩

@[simp] theorem indiscrete_parts {s : Finset α} (hs : s.Nonempty) (σ : OrderedList α)
    (hσ : σ.support = s) : (indiscrete hs σ hσ).parts = {σ} := rfl

/-- Finite-type instance on `ListPartition s` for any type `α` with `[DecidableEq α]`. -/
instance (s : Finset α) : Fintype (ListPartition s) where
  elems := ((Finset.range (#s + 1)).biUnion (orderedListsOfLength s)).powerset.image
    fun (ps : Finset (OrderedList α)) ↦
      if h : (∀ σ₁ ∈ ps, ∀ σ₂ ∈ ps, σ₁ ≠ σ₂ → Disjoint σ₁.support σ₂.support) ∧
          ps.biUnion OrderedList.support = s ∧ OrderedList.nil ∉ ps then
        ⟨ps, fun σ₁ h₁ σ₂ h₂ hne ↦ h.1 σ₁ h₁ σ₂ h₂ hne, h.2.1, h.2.2⟩
      else discrete s
  complete L := by
    refine Finset.mem_image.mpr ⟨L.parts, Finset.mem_powerset.mpr fun σ hσ ↦
      Finset.mem_biUnion.mpr ⟨σ.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        rw [← OrderedList.card_support]; exact Finset.card_le_card (L.support_subset hσ))),
        mem_orderedListsOfLength_iff.mpr ⟨L.support_subset hσ, rfl⟩⟩, ?_⟩
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨fun σ₁ h₁ σ₂ h₂ hne ↦ L.disjoint h₁ h₂ hne, L.biUnion_support,
        L.nil_notMem⟩)

/-- Underlying set partition obtained by taking the support of each ordered list. -/
def toFinpartition (L : ListPartition s) : Finpartition s where
  parts := L.parts.image OrderedList.support
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ h₁ B₂ h₂ hne ↦ by
    simp only [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨σ₁, hσ₁, rfl⟩; rcases h₂ with ⟨σ₂, hσ₂, rfl⟩
    exact L.disjoint hσ₁ hσ₂ fun h ↦ hne (congrArg OrderedList.support h)
  sup_parts := by rw [Finset.sup_image]; simpa [Finset.sup_eq_biUnion] using L.biUnion_support
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨σ, hσ, h0⟩
    exact L.nil_notMem ((OrderedList.eq_nil_iff_support_eq_empty.mpr h0) ▸ hσ)

@[simp] theorem toFinpartition_parts (L : ListPartition s) :
    L.toFinpartition.parts = L.parts.image OrderedList.support := rfl
end ListPartition

/-! ### Block-count and total enumeration of `ListPartition` via Lah numbers -/

section ListPartitionEnumeration
open ListPartition
variable {α : Type*} [DecidableEq α]

private def insertAtPart {s : Finset α} {a : α} (ha : a ∉ s) (L : ListPartition s)
    (τ : OrderedList α) (hτ : τ ∈ L.parts) (i : ℕ) (hi : i ≤ τ.length) :
    ListPartition (insert a s) :=
  let τ' := τ.insertIdx i a fun h ↦ ha (L.mem_support_of_mem hτ h)
  have hτ' : τ'.support = insert a τ.support := OrderedList.support_insertIdx_of_le τ hi a _
  { parts := insert τ' (L.parts.erase τ)
    disjoint := fun σ₁ h₁ σ₂ h₂ hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at h₁ h₂
      rcases h₁ with rfl | ⟨hne₁, h₁⟩ <;> rcases h₂ with rfl | ⟨hne₂, h₂⟩
      · exact absurd rfl hne
      · rw [Function.onFun, hτ', Finset.disjoint_insert_left]
        exact ⟨fun h ↦ ha (L.support_subset h₂ h), L.disjoint hτ h₂ hne₂.symm⟩
      · rw [Function.onFun, hτ', Finset.disjoint_insert_right]
        exact ⟨fun h ↦ ha (L.support_subset h₁ h), L.disjoint h₁ hτ hne₁⟩
      · exact L.disjoint h₁ h₂ hne
    biUnion_support := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]; constructor
      · rintro ⟨σ, rfl | ⟨_, hσ⟩, hx⟩
        · rw [hτ'] at hx; exact (Finset.mem_insert.mp hx).imp id (fun h ↦ L.support_subset hτ h)
        · exact Or.inr (L.support_subset hσ hx)
      · rintro (rfl | hx); · exact ⟨τ', Or.inl rfl, hτ'.symm ▸ Finset.mem_insert_self _ _⟩
        · obtain ⟨σ, ⟨hσ, hxσ⟩, _⟩ := L.existsUnique_mem hx; by_cases hστ : σ = τ
          · exact ⟨τ', Or.inl rfl, hτ'.symm ▸ Finset.mem_insert_of_mem
              (OrderedList.mem_support_iff.mpr (hστ ▸ hxσ))⟩
          · exact ⟨σ, Or.inr ⟨hστ, hσ⟩, OrderedList.mem_support_iff.mpr hxσ⟩
    nil_notMem := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨fun hnil ↦ ?_, fun ⟨_, h⟩ ↦ L.nil_notMem h⟩
      have hlen := congrArg OrderedList.length hnil
      rw [OrderedList.length_nil, OrderedList.length_insertIdx_of_le τ hi] at hlen; omega }

private lemma insertAtPart_notMem {s : Finset α} {a : α} (ha : a ∉ s) (L : ListPartition s)
    (τ : OrderedList α) (hτ : τ ∈ L.parts) (i : ℕ) (hi : i ≤ τ.length) :
    τ.insertIdx i a (fun h ↦ ha (L.mem_support_of_mem hτ h)) ∉ L.parts.erase τ :=
  fun h ↦ ha (L.mem_support_of_mem (Finset.mem_of_mem_erase h)
    ((OrderedList.mem_insertIdx_iff hi _).mpr (Or.inl rfl)))

private lemma singleton_notMem_insertAtPart {s : Finset α} {a : α} (ha : a ∉ s)
    (L : ListPartition s) (τ : OrderedList α) (hτ : τ ∈ L.parts) (i : ℕ) (hi : i ≤ τ.length) :
    OrderedList.singleton a ∉ (insertAtPart ha L τ hτ i hi).parts := by
  simp only [insertAtPart, Finset.mem_insert, Finset.mem_erase, not_or]
  refine ⟨fun heq ↦ ?_, fun ⟨_, h⟩ ↦ ha (L.mem_support_of_mem h (by simp))⟩
  have hlen := congrArg OrderedList.length heq
  rw [OrderedList.length_singleton, OrderedList.length_insertIdx_of_le τ hi] at hlen
  have h1 := L.one_le_length_of_mem hτ; omega

private def eraseSingletonPart {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) :
    {L : ListPartition (insert a s) // #L.parts = k + 1 ∧ OrderedList.singleton a ∈ L.parts} ≃
      {Θ : ListPartition s // #Θ.parts = k} where
  toFun L :=
    ⟨{ parts := L.val.parts.erase (OrderedList.singleton a)
       disjoint := L.val.disjoint.subset (Finset.erase_subset _ _)
       biUnion_support := by
         ext x; simp only [Finset.mem_biUnion, Finset.mem_erase]; constructor
         · rintro ⟨σ, ⟨hne, hσ⟩, hx⟩
           exact (Finset.mem_insert.mp (L.val.support_subset hσ hx)).resolve_left fun h ↦ hne
             (L.val.eq_of_mem_parts hσ L.property.2 (OrderedList.mem_support_iff.mp (h ▸ hx))
               (by simp))
         · intro hx; obtain ⟨σ, ⟨hσ, hxσ⟩, _⟩ :=
           L.val.existsUnique_mem (Finset.mem_insert_of_mem hx)
           exact ⟨σ, ⟨fun heq ↦ ha ((OrderedList.mem_singleton_iff.mp (heq ▸ hxσ)) ▸ hx), hσ⟩,
             OrderedList.mem_support_iff.mpr hxσ⟩
       nil_notMem := fun h ↦ L.val.nil_notMem (Finset.mem_of_mem_erase h) },
      by rw [Finset.card_erase_of_mem L.property.2, L.property.1]; omega⟩
  invFun Θ :=
    ⟨{ parts := insert (OrderedList.singleton a) Θ.val.parts
       disjoint := fun σ₁ h₁ σ₂ h₂ hne ↦ by
         simp only [Finset.mem_coe, Finset.mem_insert] at h₁ h₂
         rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
         · exact absurd rfl hne
         · rw [Function.onFun, OrderedList.support_singleton, Finset.disjoint_singleton_left]
           exact fun h ↦ ha (Θ.val.support_subset h₂ h)
         · rw [Function.onFun, OrderedList.support_singleton, Finset.disjoint_singleton_right]
           exact fun h ↦ ha (Θ.val.support_subset h₁ h)
         · exact Θ.val.disjoint h₁ h₂ hne
       biUnion_support := by rw [Finset.biUnion_insert, OrderedList.support_singleton,
         Θ.val.biUnion_support, Finset.insert_eq]
       nil_notMem := by simp [(OrderedList.singleton_ne_nil a).symm, Θ.val.nil_notMem] },
      by rw [Finset.card_insert_of_notMem fun h ↦ ha (Θ.val.mem_support_of_mem h (by simp)),
        Θ.property]
         exact ⟨rfl, Finset.mem_insert_self _ _⟩⟩
  left_inv L := Subtype.ext (ListPartition.ext (Finset.insert_erase L.property.2))
  right_inv Θ := Subtype.ext (ListPartition.ext
    (Finset.erase_insert fun h ↦ ha (Θ.val.mem_support_of_mem h (by simp))))

private def eraseNonSingleton {s : Finset α} {a : α} (ha : a ∉ s) (L : ListPartition (insert a s))
    (hnot : OrderedList.singleton a ∉ L.parts) (σ : OrderedList α) (hσ : σ ∈ L.parts)
    (haσ : a ∈ σ) : ListPartition s :=
  let i := σ.toList.idxOf a; have hi : i < σ.length := List.idxOf_lt_length_of_mem haσ
  let τ := σ.eraseIdx i
  have hτ_sup : τ.support = σ.support.erase a := by
    rw [show τ = σ.eraseIdx i from rfl, OrderedList.support_eraseIdx_of_lt hi,
      List.getElem_idxOf hi]
  { parts := insert τ (L.parts.erase σ)
    disjoint := fun ρ₁ h₁ ρ₂ h₂ hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at h₁ h₂
      rcases h₁ with rfl | ⟨hne₁, h₁⟩ <;> rcases h₂ with rfl | ⟨hne₂, h₂⟩
      · exact absurd rfl hne
      · rw [Function.onFun, hτ_sup]
        exact (L.disjoint hσ h₂ hne₂.symm).mono_left (Finset.erase_subset _ _)
      · rw [Function.onFun, hτ_sup]
        exact (L.disjoint h₁ hσ hne₁).mono_right (Finset.erase_subset _ _)
      · exact L.disjoint h₁ h₂ hne
    biUnion_support := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]; constructor
      · rintro ⟨ρ, rfl | ⟨hne, hρ⟩, hx⟩
        · rw [hτ_sup] at hx; exact (Finset.mem_insert.mp (L.support_subset hσ
            (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
        · exact (Finset.mem_insert.mp (L.support_subset hρ hx)).resolve_left fun h ↦
            hne (L.eq_of_mem_parts hρ hσ (OrderedList.mem_support_iff.mp (h ▸ hx)) haσ)
      · intro hx; obtain ⟨ρ, ⟨hρ, hxρ⟩, _⟩ := L.existsUnique_mem (Finset.mem_insert_of_mem hx)
        by_cases hρσ : ρ = σ
        · exact ⟨τ, Or.inl rfl, hτ_sup.symm ▸ Finset.mem_erase.mpr
            ⟨fun h ↦ ha (h ▸ hx), OrderedList.mem_support_iff.mpr (hρσ ▸ hxρ)⟩⟩
        · exact ⟨ρ, Or.inr ⟨hρσ, hρ⟩, OrderedList.mem_support_iff.mpr hxρ⟩
    nil_notMem := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨fun hnil ↦ ?_, fun ⟨_, h⟩ ↦ L.nil_notMem h⟩
      have hne1 : σ.length ≠ 1 := fun h1 ↦ by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
        have hax : a = x := by simpa [OrderedList.mem_iff, hx] using haσ
        rw [OrderedList.ext (by rw [hx, hax]; rfl : σ.toList = (OrderedList.singleton a).toList)]
          at hσ
        exact hnot hσ
      have h1 := L.one_le_length_of_mem hσ; have hlen := congrArg OrderedList.length hnil
      rw [OrderedList.length_nil, OrderedList.length_eraseIdx_of_lt hi] at hlen; omega }

/-- Block-count enumeration of `ListPartition s`: the number of list partitions of `s` with
exactly `k` blocks equals `(#s).lahNumber k`. -/
theorem card_filter_card_parts_eq_lahNumber (s : Finset α) (k : ℕ) :
    #{L : ListPartition s | #L.parts = k} = (#s).lahNumber k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.card_empty]; cases k with
    | zero => rw [show ({L : ListPartition (∅ : Finset α) | #L.parts = 0} :
        Finset (ListPartition (∅ : Finset α))) = Finset.univ from by
        ext L; simp [Subsingleton.elim L empty], Finset.card_univ, Fintype.card_unique]; rfl
    | succ k => rw [Nat.lahNumber_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro L _; simp [Subsingleton.elim L empty]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]; cases k with
    | zero =>
      rw [Nat.lahNumber_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro L _ h0; obtain ⟨σ, ⟨hσ, _⟩, _⟩ := L.existsUnique_mem (Finset.mem_insert_self a s)
      have hpos : 0 < #L.parts := Finset.card_pos.mpr ⟨σ, hσ⟩; omega
    | succ k =>
      rw [Nat.lahNumber_succ_succ]
      have hsplit : #{L : ListPartition (insert a s) | #L.parts = k + 1} =
          #{L : ListPartition (insert a s) | #L.parts = k + 1 ∧ OrderedList.singleton a ∈ L.parts} +
          #{L : ListPartition (insert a s) |
            #L.parts = k + 1 ∧ OrderedList.singleton a ∉ L.parts} := by
        simpa only [Finset.filter_filter] using (Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun L : ListPartition (insert a s) ↦ #L.parts = k + 1)
          (fun L ↦ OrderedList.singleton a ∈ L.parts)).symm
      have h1 : #{L : ListPartition (insert a s) |
            #L.parts = k + 1 ∧ OrderedList.singleton a ∈ L.parts} = (#s).lahNumber k := by
        rw [← Fintype.card_coe]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fintype.card_congr (eraseSingletonPart ha k), Fintype.card_subtype, ← ih k]
      let T : Finset (ListPartition s × OrderedList α × ℕ) :=
        (Finset.univ.filter fun Θ : ListPartition s ↦ #Θ.parts = k + 1).biUnion fun Θ ↦
          Θ.parts.biUnion fun τ ↦ (Finset.range (τ.length + 1)).image fun i ↦ (Θ, τ, i)
      have hmemT : ∀ {x}, x ∈ T ↔ #x.1.parts = k + 1 ∧ x.2.1 ∈ x.1.parts ∧ x.2.2 ≤ x.2.1.length :=
        fun {x} ↦ by
          rcases x with ⟨Θ, τ, i⟩; simp only [T, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
          exact ⟨fun ⟨_, hΘ, _, hτ, _, hi, rfl, rfl, rfl⟩ ↦ ⟨hΘ, hτ, Nat.lt_succ_iff.mp hi⟩,
            fun ⟨hΘ, hτ, hi⟩ ↦ ⟨Θ, hΘ, τ, hτ, i, Nat.lt_succ_of_le hi, rfl, rfl, rfl⟩⟩
      have h2_bij : #T = #{L : ListPartition (insert a s) |
            #L.parts = k + 1 ∧ OrderedList.singleton a ∉ L.parts} := by
        refine Finset.card_bij (fun x hx ↦ insertAtPart ha x.1 x.2.1 (hmemT.mp hx).2.1 x.2.2
            (hmemT.mp hx).2.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun L hL ↦ ?_)
        · rcases hmemT.mp hx with ⟨hΘ, hτ, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ,
            true_and]; refine ⟨?_, singleton_notMem_insertAtPart ha x.1 x.2.1 hτ x.2.2 hi⟩
          change #(insert _ _) = k + 1; rw [Finset.card_insert_of_notMem
            (insertAtPart_notMem ha x.1 x.2.1 hτ x.2.2 hi), Finset.card_erase_of_mem hτ, hΘ]; omega
        · rcases x₁ with ⟨Θ₁, τ₁, i₁⟩; rcases x₂ with ⟨Θ₂, τ₂, i₂⟩
          rcases hmemT.mp hx₁ with ⟨_, hτ₁, hi₁⟩; rcases hmemT.mp hx₂ with ⟨_, hτ₂, hi₂⟩
          dsimp only at hτ₁ hi₁ hτ₂ hi₂
          have ha₁ : a ∉ τ₁ := fun h ↦ ha (Θ₁.mem_support_of_mem hτ₁ h)
          have ha₂ : a ∉ τ₂ := fun h ↦ ha (Θ₂.mem_support_of_mem hτ₂ h)
          let τ'₁ := τ₁.insertIdx i₁ a ha₁; let τ'₂ := τ₂.insertIdx i₂ a ha₂
          have hmem1 : τ'₁ ∈ (insertAtPart ha Θ₂ τ₂ hτ₂ i₂ hi₂).parts :=
            heq ▸ Finset.mem_insert_self _ _
          have ha1 : a ∈ τ'₁ := (OrderedList.mem_insertIdx_iff hi₁ _).mpr (Or.inl rfl)
          have hτ'eq : τ'₁ = τ'₂ := by
            simp only [insertAtPart, Finset.mem_insert, Finset.mem_erase] at hmem1
            exact hmem1.elim id fun ⟨_, h⟩ ↦ absurd (ha (Θ₂.mem_support_of_mem h ha1)) id
          have hi_eq : i₁ = i₂ := by
            rw [← OrderedList.idxOf_insertIdx_self hi₁ ha₁,
              ← OrderedList.idxOf_insertIdx_self hi₂ ha₂]
            exact congrArg (fun σ : OrderedList α ↦ σ.toList.idxOf a) hτ'eq
          subst hi_eq
          have hτ_eq : τ₁ = τ₂ := by
            rw [← OrderedList.eraseIdx_insertIdx_self τ₁ i₁ a ha₁,
              ← OrderedList.eraseIdx_insertIdx_self τ₂ i₁ a ha₂]
            exact congrArg (·.eraseIdx i₁) hτ'eq
          subst hτ_eq
          have he1 := congrArg (·.erase τ'₁) (congrArg ListPartition.parts heq)
          dsimp only [insertAtPart] at he1
          rw [Finset.erase_insert (insertAtPart_notMem ha Θ₁ τ₁ hτ₁ i₁ hi₁), hτ'eq,
            Finset.erase_insert (insertAtPart_notMem ha Θ₂ τ₁ hτ₂ i₁ hi₂)] at he1
          exact Prod.ext (ListPartition.ext (by
            rw [← Finset.insert_erase hτ₁, ← Finset.insert_erase hτ₂, he1])) rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
          obtain ⟨σ, ⟨hσ, haσ⟩, _⟩ := L.existsUnique_mem (Finset.mem_insert_self a s)
          let i := σ.toList.idxOf a; have hi : i < σ.length := List.idxOf_lt_length_of_mem haσ
          have hget : σ.toList[i] = a := List.getElem_idxOf hi
          let τ := σ.eraseIdx i; let Θ := eraseNonSingleton ha L hL.2 σ hσ haσ
          have hτ_notMem : τ ∉ L.parts.erase σ := fun hmem ↦ by
            have hdisj := L.disjoint (Finset.mem_of_mem_erase hmem) hσ fun e ↦
              (by rw [← hget]; exact OrderedList.notMem_eraseIdx_getElem hi : a ∉ τ) (e ▸ haσ)
            have hsup_pos : 0 < #τ.support := by
              rw [OrderedList.card_support]
              exact Θ.one_le_length_of_mem (Finset.mem_insert_self _ _)
            obtain ⟨b, hb⟩ := Finset.card_pos.mp hsup_pos
            have hsup : τ.support = σ.support.erase a := by
              simpa [hget] using OrderedList.support_eraseIdx_of_lt hi
            exact Finset.disjoint_left.mp hdisj hb (Finset.mem_of_mem_erase (hsup ▸ hb))
          have hΘc : #Θ.parts = k + 1 := by
            change #(insert τ (L.parts.erase σ)) = k + 1
            rw [Finset.card_insert_of_notMem hτ_notMem, Finset.card_erase_of_mem hσ, hL.1]; omega
          refine ⟨(Θ, τ, i), hmemT.mpr ⟨hΘc, Finset.mem_insert_self _ _, by
            dsimp only [τ]; rw [OrderedList.length_eraseIdx_of_lt hi]; omega⟩, ListPartition.ext ?_⟩
          have hre : τ.insertIdx i a (fun h ↦ ha (Θ.mem_support_of_mem
              (Finset.mem_insert_self _ _) h)) = σ := by
            ext1; exact (show (σ.toList.eraseIdx i).insertIdx i a = σ.toList by
              rw [← hget]; exact List.insertIdx_eraseIdx_getElem hi)
          change insert _ ((insert τ (L.parts.erase σ)).erase τ) = L.parts
          rw [Finset.erase_insert hτ_notMem, hre, Finset.insert_erase hσ]
      have hT_card : #T = (#s + k + 1) * (#s).lahNumber (k + 1) := by
        rw [Finset.card_biUnion (fun Θ₁ _ Θ₂ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _, _⟩ h₁ h₂ ↦
          by simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h₁ h₂
             rcases h₁ with ⟨_, _, _, _, hΘ1, _, _⟩; rcases h₂ with ⟨_, _, _, _, hΘ2, _, _⟩
             exact hne (hΘ1.trans hΘ2.symm))]
        have hstep : ∀ Θ ∈ Finset.univ.filter (fun Θ : ListPartition s ↦ #Θ.parts = k + 1),
            #(Θ.parts.biUnion fun τ ↦ (Finset.range (τ.length + 1)).image fun i ↦ (Θ, τ, i)) =
              #s + k + 1 := fun Θ hΘ ↦ by
          rw [Finset.card_biUnion (fun τ₁ _ τ₂ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _, _⟩
            h₁ h₂ ↦ by simp only [Finset.mem_image, Prod.mk.injEq] at h₁ h₂
                       rcases h₁ with ⟨_, _, _, hτ1, _⟩; rcases h₂ with ⟨_, _, _, hτ2, _⟩
                       exact hne (hτ1.trans hτ2.symm))]
          rw [Finset.sum_congr rfl (fun τ _ ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
              Finset.card_range]), Finset.sum_add_distrib, Θ.sum_length_parts, Finset.sum_const,
            smul_eq_mul, mul_one, (Finset.mem_filter.mp hΘ).2]; omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul, mul_comm, ih (k + 1)]
      rw [hsplit, h1, ← h2_bij, hT_card, add_comm]

/-- Total cardinality of `ListPartition s`: `∑ k ≤ #s, (#s).lahNumber k`. -/
theorem card_listPartition (s : Finset α) :
    Fintype.card (ListPartition s) = ∑ k ∈ Finset.range (#s + 1), (#s).lahNumber k := by
  calc Fintype.card (ListPartition s) = #(Finset.univ : Finset (ListPartition s)) := rfl
    _ = ∑ k ∈ Finset.range (#s + 1), #{L : ListPartition s | #L.parts = k} := by
      rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun L h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
      congr 1; ext L; simpa using Nat.lt_succ_of_le L.card_parts_le_card
    _ = ∑ k ∈ Finset.range (#s + 1), (#s).lahNumber k :=
      Finset.sum_congr rfl fun k _ ↦ card_filter_card_parts_eq_lahNumber s k

/-- Total cardinality of `ListPartition (Finset.univ : Finset (Fin n))`. -/
theorem card_listPartition_fin (n : ℕ) :
    Fintype.card (ListPartition (Finset.univ : Finset (Fin n))) =
      ∑ k ∈ Finset.range (n + 1), n.lahNumber k := by
  rw [card_listPartition, Finset.card_univ, Fintype.card_fin]

/-- Non-vacuity and separation witness on `Fin 3`: `|PIL(3)| = 13` and distinct list partitions can
induce the same underlying `Finpartition`. -/
theorem exists_listPartition_witness :
    Fintype.card (ListPartition (Finset.univ : Finset (Fin 3))) = 13 ∧
      ∃ L₁ L₂ : ListPartition (Finset.univ : Finset (Fin 3)),
        L₁ ≠ L₂ ∧ L₁.toFinpartition = L₂.toFinpartition := by
  refine ⟨by simp [card_listPartition_fin, Finset.sum_range_succ, Nat.lahNumber_zero_succ,
      Nat.lahNumber_succ_zero, Nat.lahNumber_succ_succ], ?_⟩
  let s : Finset (Fin 3) := Finset.univ; have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  let σ₁ : OrderedList (Fin 3) := ⟨[0, 1, 2], by decide⟩
  let σ₂ : OrderedList (Fin 3) := ⟨[0, 2, 1], by decide⟩
  have hσ₁ : σ₁.support = s := by decide
  have hσ₂ : σ₂.support = s := by decide
  refine ⟨ListPartition.indiscrete hs σ₁ hσ₁, ListPartition.indiscrete hs σ₂ hσ₂, fun h ↦ by
      have := congrArg OrderedList.toList (Finset.mem_singleton.mp
        ((congrArg ListPartition.parts h).subset (Finset.mem_singleton_self _)))
      simp [σ₁, σ₂] at this,
    by ext B; simp only [ListPartition.toFinpartition_parts, ListPartition.indiscrete_parts,
      Finset.mem_image, Finset.mem_singleton, exists_eq_left]; rw [hσ₁, hσ₂]⟩
end ListPartitionEnumeration

end Combinatorics
