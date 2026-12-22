module

public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.Partition.Coarsening
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius Function, Block Enumeration, and Interval Coarsening for Finite Partitions

Bounded locally finite order structure, sub-block restriction, equivalence transport, canonical
linear-order block enumeration, disjoint-union factorization, coarsening order isomorphisms (via
`Finpartition.comap`/`pushforward`), interval decompositions, and Rota's Möbius function formula.
-/

@[expose] public section

open Finset

namespace Finpartition

/-- Strict refinement on `Finpartition a` is decidable whenever the lattice order is decidable. -/
instance instDecidableLT {α : Type*} [Lattice α] [OrderBot α] [DecidableLE α] {a : α} :
    DecidableLT (Finpartition a) := decidableLTOfDecidableLE

/-- Finite partitions of a finite set `s` form a bounded order. -/
instance instBoundedOrder {α : Type*} [DecidableEq α] {s : Finset α} :
    BoundedOrder (Finpartition s) where

/-- Finite partitions of a finite set `s` form a locally finite partial order. -/
instance instLocallyFiniteOrder {α : Type*} [DecidableEq α] {s : Finset α} :
    LocallyFiniteOrder (Finpartition s) := Fintype.toLocallyFiniteOrder

/-! ### 1. Subparts, subpart counts, and block restriction -/

section Subparts
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The finset of blocks of `P` contained in a finset `B`. -/
def subparts (P : Finpartition s) (B : Finset α) : Finset (Finset α) := P.parts.filter (· ⊆ B)

theorem subparts_def (P : Finpartition s) (B) : P.subparts B = P.parts.filter (· ⊆ B) := rfl

@[simp, grind =] theorem mem_subparts_iff {P : Finpartition s} {B C : Finset α} :
    C ∈ P.subparts B ↔ C ∈ P.parts ∧ C ⊆ B := mem_filter

theorem subparts_subset_parts (P : Finpartition s) (B) : P.subparts B ⊆ P.parts := filter_subset _ _

@[simp] theorem subparts_self (P : Finpartition s) : P.subparts s = P.parts :=
  filter_true_of_mem fun _ hC ↦ P.le hC

theorem subparts_of_mem_parts (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    P.subparts B = {B} := by
  ext C; simp only [mem_subparts_iff, mem_singleton]
  refine ⟨fun ⟨hC, hCB⟩ ↦ ?_, by rintro rfl; exact ⟨hB, Subset.rfl⟩⟩
  obtain ⟨_, hx⟩ := P.nonempty_of_mem_parts hC; exact P.eq_of_mem_parts hC hB hx (hCB hx)

/-- If `P ≤ Q`, then every block `B ∈ Q.parts` is the union of `P.subparts B`. -/
theorem biUnion_subparts_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) {B : Finset α}
    (hB : B ∈ Q.parts) : (P.subparts B).biUnion id = B := biUnion_filter_subset_eq_of_le hPQ hB

/-- If `P ≤ Q`, then the subparts `P.subparts B` over `B ∈ Q.parts` cover `P.parts`. -/
theorem biUnion_subparts_eq_parts {P Q : Finpartition s} (hPQ : P ≤ Q) :
    Q.parts.biUnion P.subparts = P.parts := by
  ext C; simp only [mem_biUnion, mem_subparts_iff]
  exact ⟨fun ⟨_, _, hC, _⟩ ↦ hC, fun hC ↦ let ⟨B, hB, hCB⟩ := hPQ hC; ⟨B, hB, hC, hCB⟩⟩

/-- For any `P, Q : Finpartition s`, the families `P.subparts B` (`B ∈ Q.parts`) are disjoint. -/
theorem pairwiseDisjoint_subparts (P Q : Finpartition s) :
    (Q.parts : Set (Finset α)).PairwiseDisjoint P.subparts := fun _ hB₁ _ hB₂ hne ↦
  disjoint_left.mpr fun _ hC₁ hC₂ ↦ by
    obtain ⟨hCP, hCB₁⟩ := mem_subparts_iff.mp hC₁; obtain ⟨_, hx⟩ := P.nonempty_of_mem_parts hCP
    exact hne (Q.eq_of_mem_parts hB₁ hB₂ (hCB₁ hx) ((mem_subparts_iff.mp hC₂).2 hx))

/-- If `P ≤ Q` and `B ∈ Q.parts`, then `P.subparts B` is nonempty. -/
theorem subparts_nonempty_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) {B : Finset α}
    (hB : B ∈ Q.parts) : (P.subparts B).Nonempty :=
  let ⟨C, hC, hCB⟩ := exists_le_of_le hPQ hB; ⟨C, mem_subparts_iff.mpr ⟨hC, hCB⟩⟩

theorem subparts_bot {B : Finset α} (hB : B ⊆ s) :
    (⊥ : Finpartition s).subparts B = B.image singleton := by
  ext C; simp only [mem_subparts_iff, mem_bot_iff, mem_image]
  exact ⟨by rintro ⟨⟨x, _, rfl⟩, h⟩; exact ⟨x, singleton_subset_iff.mp h, rfl⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hB hx, rfl⟩, singleton_subset_iff.mpr hx⟩⟩

/-- The number of blocks of `P` contained in a finset `B`. -/
def subpartCount (P : Finpartition s) (B : Finset α) : ℕ := #(P.subparts B)

theorem subpartCount_def (P : Finpartition s) (B) : P.subpartCount B = #(P.subparts B) := rfl

theorem subpartCount_pos_of_le {P Q : Finpartition s} (hPQ : P ≤ Q) {B : Finset α}
    (hB : B ∈ Q.parts) : 0 < P.subpartCount B := (subparts_nonempty_of_le hPQ hB).card_pos

@[simp] theorem subpartCount_self (P : Finpartition s) : P.subpartCount s = #P.parts := by
  rw [subpartCount_def, subparts_self]

theorem subpartCount_of_mem_parts (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    P.subpartCount B = 1 := by rw [subpartCount_def, subparts_of_mem_parts P hB, card_singleton]

theorem subpartCount_bot {B : Finset α} (hB : B ⊆ s) : (⊥ : Finpartition s).subpartCount B = #B :=
  by rw [subpartCount_def, subparts_bot hB, card_image_of_injective _ singleton_injective]

/-- If `P ≤ Q`, the subpart counts `P.subpartCount B` summed over `B ∈ Q.parts` equal `#P.parts`. -/
theorem sum_subpartCount_eq_card_parts {P Q : Finpartition s} (hPQ : P ≤ Q) :
    ∑ B ∈ Q.parts, P.subpartCount B = #P.parts := by
  rw [← biUnion_subparts_eq_parts hPQ, card_biUnion (pairwiseDisjoint_subparts P Q)]; rfl

/-- If `P ≤ Q`, then `∑ B ∈ Q.parts, (P.subpartCount B - 1) = #P.parts - #Q.parts`. -/
theorem sum_subpartCount_sub_one_eq {P Q : Finpartition s} (hPQ : P ≤ Q) :
    ∑ B ∈ Q.parts, (P.subpartCount B - 1) = #P.parts - #Q.parts := by
  have h : (∑ B ∈ Q.parts, (P.subpartCount B - 1)) + #Q.parts = #P.parts := by
    rw [← sum_subpartCount_eq_card_parts hPQ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun B hB ↦ Nat.sub_add_cancel (subpartCount_pos_of_le hPQ hB)
  omega

/-- If `P ≤ Q`, `B ∈ Q.parts`, and `P.subpartCount B = 1`, then `P.subparts B = {B}`. -/
theorem subparts_eq_singleton_of_subpartCount_eq_one {P Q : Finpartition s} (hPQ : P ≤ Q)
    {B : Finset α} (hB : B ∈ Q.parts) (h1 : P.subpartCount B = 1) : P.subparts B = {B} := by
  obtain ⟨C, hC⟩ := card_eq_one.mp h1
  exact hC.trans (congrArg singleton (by simpa [hC] using biUnion_subparts_of_le hPQ hB))

/-- Restriction of a finer partition `P ≤ Q` to a block `B ∈ Q.parts`, with parts `P.subparts B`. -/
def restrictPart (P : Finpartition s) {Q : Finpartition s} (hPQ : P ≤ Q) {B : Finset α}
    (hB : B ∈ Q.parts) : Finpartition B where
  parts := P.subparts B; supIndep := P.supIndep.subset (P.subparts_subset_parts B)
  sup_parts := by rw [sup_eq_biUnion, biUnion_subparts_of_le hPQ hB]
  bot_notMem h := P.bot_notMem (P.subparts_subset_parts B h)

@[simp, grind =] theorem parts_restrictPart (P : Finpartition s) {Q : Finpartition s}
    (hPQ : P ≤ Q) {B : Finset α} (hB : B ∈ Q.parts) :
    (P.restrictPart hPQ hB).parts = P.subparts B := rfl

theorem card_parts_restrictPart (P : Finpartition s) {Q : Finpartition s} (hPQ : P ≤ Q)
    {B : Finset α} (hB : B ∈ Q.parts) : #(P.restrictPart hPQ hB).parts = P.subpartCount B := rfl

/-- For `P ≤ Q` and `B ∈ Q.parts`, `P.restrictPart hPQ hB` equals `P.restrict (Q.le hB)`. -/
theorem restrictPart_eq_restrict (P : Finpartition s) {Q : Finpartition s} (hPQ : P ≤ Q)
    {B : Finset α} (hB : B ∈ Q.parts) : P.restrictPart hPQ hB = P.restrict (Q.le hB) := by
  ext C; simp only [parts_restrictPart, mem_subparts_iff, parts_restrict, mem_erase, mem_image,
    bot_eq_empty]
  refine ⟨fun ⟨hCP, hCB⟩ ↦ ⟨P.ne_empty hCP, C, hCP, inter_eq_left.mpr hCB⟩, ?_⟩
  rintro ⟨hCne, D, hDP, rfl⟩; obtain ⟨B', hB', hDB'⟩ := hPQ hDP
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hCne
  have := Q.eq_of_mem_parts hB' hB (hDB' (mem_inter.mp hx).1) (mem_inter.mp hx).2
  subst this; rw [inter_eq_left.mpr hDB']; exact ⟨hDP, hDB'⟩

theorem restrictPart_mono {P₁ P₂ Q : Finpartition s} (h₁₂ : P₁ ≤ P₂) (h₂ : P₂ ≤ Q)
    {B : Finset α} (hB : B ∈ Q.parts) :
    P₁.restrictPart (h₁₂.trans h₂) hB ≤ P₂.restrictPart h₂ hB := fun _ hC ↦ by
  obtain ⟨hCP₁, hCB⟩ := mem_subparts_iff.mp hC; obtain ⟨D, hDP₂, hCD⟩ := h₁₂ hCP₁
  obtain ⟨B', hB', hDB'⟩ := h₂ hDP₂; obtain ⟨_, hx⟩ := P₁.nonempty_of_mem_parts hCP₁
  exact ⟨D, mem_subparts_iff.mpr ⟨hDP₂,
    (Q.eq_of_mem_parts hB' hB (hDB' (hCD hx)) (hCB hx)) ▸ hDB'⟩, hCD⟩

@[simp] theorem restrictPart_self (Q : Finpartition s) {B : Finset α} (hB : B ∈ Q.parts) :
    Q.restrictPart le_rfl hB = ⊤ := by
  ext C; simp [parts_top (Q.ne_empty hB), subparts_of_mem_parts Q hB]

end Subparts

/-! ### 2. Transport along equivalences -/

section EquivTransport
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section SetEquiv
variable {s : Finset α} {t : Finset β}

/-- Push a subset `B` forward along a subtype bijection `e : s ≃ t`. -/
def mapBlock (e : s ≃ t) (B : Finset α) : Finset β :=
  (s.attach.filter fun x ↦ x.val ∈ B).image fun x ↦ (e x).val

theorem mem_mapBlock (e : s ≃ t) {B : Finset α} {y : β} :
    y ∈ mapBlock e B ↔ ∃ hy : y ∈ t, (e.symm ⟨y, hy⟩).val ∈ B := by
  simp only [mapBlock, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨x, hx, hxB, hy⟩ ↦ ⟨hy ▸ (e ⟨x, hx⟩).property, by simpa [← hy] using hxB⟩,
    fun ⟨hy, hmem⟩ ↦ ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, hmem, by simp⟩⟩

theorem mapBlock_symm_self (e : s ≃ t) {B : Finset α} (hBs : B ⊆ s) :
    mapBlock e.symm (mapBlock e B) = B := by
  ext x; rw [mem_mapBlock]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using ((mem_mapBlock e).mp h).2, fun hxB ↦
    ⟨hBs hxB, (mem_mapBlock e).mpr ⟨(e ⟨x, hBs hxB⟩).property, by simpa using hxB⟩⟩⟩

/-- Transport a finite partition of `s` along a subtype bijection `e : s ≃ t`. -/
def mapSetEquiv (e : s ≃ t) (P : Finpartition s) : Finpartition t where
  parts := P.parts.image (mapBlock e)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]; rintro _ hX _ hY hne
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hX)
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hY)
    refine disjoint_left.mpr fun _ hyA hyB ↦ hne ?_
    rw [P.eq_of_mem_parts hA hB ((mem_mapBlock e).mp hyA).2 ((mem_mapBlock e).mp hyB).2]
  sup_parts := by
    ext y; rw [sup_eq_biUnion, mem_biUnion]
    refine ⟨fun ⟨_, hC, hy⟩ ↦ ?_, fun hyt ↦ ?_⟩
    · obtain ⟨_, -, rfl⟩ := mem_image.mp hC; exact ((mem_mapBlock e).mp hy).1
    · obtain ⟨A, hA, hxA⟩ := P.exists_mem (e.symm ⟨y, hyt⟩).property
      exact ⟨mapBlock e A, mem_image_of_mem _ hA, (mem_mapBlock e).mpr ⟨hyt, hxA⟩⟩
  bot_notMem h := by
    obtain ⟨A, hA, hAe⟩ := mem_image.mp h; obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hA
    have hm : (e ⟨x, P.le hA hxA⟩).val ∈ mapBlock e A :=
      (mem_mapBlock e).mpr ⟨(e ⟨x, P.le hA hxA⟩).property, by simpa using hxA⟩
    rw [hAe] at hm; exact notMem_empty _ hm

theorem mapSetEquiv_def (e : s ≃ t) (P : Finpartition s) :
    (mapSetEquiv e P).parts = P.parts.image (mapBlock e) := rfl

@[simp] theorem card_parts_mapSetEquiv (e : s ≃ t) (P : Finpartition s) :
    #(mapSetEquiv e P).parts = #P.parts :=
  card_image_of_injOn fun _ hA _ hB heq ↦ by
    rw [← mapBlock_symm_self e (P.le hA), ← mapBlock_symm_self e (P.le hB), heq]

@[simp] theorem mapSetEquiv_symm_self (e : s ≃ t) (P : Finpartition s) :
    mapSetEquiv e.symm (mapSetEquiv e P) = P := by
  ext B; change B ∈ (P.parts.image (mapBlock e)).image (mapBlock e.symm) ↔ B ∈ P.parts
  rw [image_image]; simp only [mem_image, Function.comp_apply]
  exact ⟨fun ⟨A, hA, h⟩ ↦ by rwa [← h, mapBlock_symm_self e (P.le hA)],
    fun hB ↦ ⟨B, hB, mapBlock_symm_self e (P.le hB)⟩⟩

theorem mapSetEquiv_le_iff (e : s ≃ t) {P Q : Finpartition s} :
    mapSetEquiv e P ≤ mapSetEquiv e Q ↔ P ≤ Q := by
  refine ⟨fun h B hB ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨D', hD', hBD'⟩ := h (mem_image_of_mem _ hB); obtain ⟨D, hD, rfl⟩ := mem_image.mp hD'
    exact ⟨D, hD, fun x hx ↦ by simpa using ((mem_mapBlock e).mp
      (hBD' ((mem_mapBlock e).mpr ⟨(e ⟨x, P.le hB hx⟩).property, by simpa using hx⟩))).2⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hC; obtain ⟨D, hD, hBD⟩ := h hB
    exact ⟨mapBlock e D, mem_image_of_mem _ hD, fun _ hy ↦
      let ⟨hyt, hm⟩ := (mem_mapBlock e).mp hy; (mem_mapBlock e).mpr ⟨hyt, hBD hm⟩⟩

/-- Order isomorphism `Finpartition s ≃o Finpartition t` induced by a bijection `e : s ≃ t`. -/
def orderIsoOfSetEquiv (e : s ≃ t) : Finpartition s ≃o Finpartition t where
  toFun := mapSetEquiv e; invFun := mapSetEquiv e.symm
  left_inv := mapSetEquiv_symm_self e; right_inv := mapSetEquiv_symm_self e.symm
  map_rel_iff' := mapSetEquiv_le_iff e

@[simp, grind =] theorem orderIsoOfSetEquiv_apply (e : s ≃ t) (P) :
    orderIsoOfSetEquiv e P = mapSetEquiv e P := rfl

@[simp, grind =] theorem orderIsoOfSetEquiv_symm_apply (e : s ≃ t) (Q) :
    (orderIsoOfSetEquiv e).symm Q = mapSetEquiv e.symm Q := rfl
end SetEquiv

/-- Order isomorphism `Finpartition s ≃o Finpartition (s.map e.toEmbedding)` for `e : α ≃ β`. -/
def orderIsoOfEquiv (e : α ≃ β) (s : Finset α) :
    Finpartition s ≃o Finpartition (s.map e.toEmbedding) := orderIsoOfSetEquiv
  { toFun := fun x ↦ ⟨e x.val, mem_map_of_mem e.toEmbedding x.property⟩
    invFun := fun y ↦ ⟨e.symm y.val, by
      obtain ⟨_, hx, hxy⟩ := mem_map.mp y.property; simpa [← hxy]⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }

@[simp, grind =] theorem parts_orderIsoOfEquiv (e : α ≃ β) (s : Finset α) (P : Finpartition s) :
    (orderIsoOfEquiv e s P).parts = P.parts.image (Finset.map e.toEmbedding) := by
  dsimp only [orderIsoOfEquiv, orderIsoOfSetEquiv_apply, mapSetEquiv_def]
  refine image_congr fun B hB ↦ ?_; ext y; rw [mem_mapBlock]; conv_rhs => rw [mem_map]
  exact ⟨fun ⟨_, hm⟩ ↦ ⟨e.symm y, hm, e.apply_symm_apply y⟩,
    fun ⟨x, hxB, hxy⟩ ↦ hxy ▸ ⟨mem_map_of_mem e.toEmbedding (P.le hB hxB), by simpa using hxB⟩⟩

theorem card_parts_orderIsoOfEquiv (e : α ≃ β) (s : Finset α) (P : Finpartition s) :
    #(orderIsoOfEquiv e s P).parts = #P.parts := card_parts_mapSetEquiv _ P
end EquivTransport

/-! ### 3. Canonical linear-order block enumeration -/

section BlockEnumeration
variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- The minimum element of a block `B : P.parts` in a linear order. -/
def blockMin (P : Finpartition s) (B : P.parts) : α :=
  B.val.min' (P.nonempty_of_mem_parts B.property)

theorem blockMin_def (P : Finpartition s) (B) :
    P.blockMin B = B.val.min' (P.nonempty_of_mem_parts B.property) := rfl

@[simp, grind .] theorem blockMin_mem (P : Finpartition s) (B) : P.blockMin B ∈ B.val :=
  min'_mem _ _

theorem blockMin_le (P : Finpartition s) (B) {x : α} (hx : x ∈ B.val) : P.blockMin B ≤ x :=
  min'_le _ _ hx

@[simp] theorem part_blockMin (P : Finpartition s) (B) : P.part (P.blockMin B) = B.val :=
  P.part_eq_of_mem B.property (P.blockMin_mem B)

theorem blockMin_injective (P : Finpartition s) : Function.Injective P.blockMin := fun B₁ B₂ h ↦
  Subtype.ext
    (P.eq_of_mem_parts B₁.property B₂.property (P.blockMin_mem B₁) (h ▸ P.blockMin_mem B₂))

/-- The finset of minimum elements of all blocks of `P`. -/
def blockMinSet (P : Finpartition s) : Finset α := P.parts.attach.image P.blockMin

theorem blockMinSet_def (P : Finpartition s) :
    P.blockMinSet = P.parts.attach.image P.blockMin := rfl

@[simp, grind =] theorem mem_blockMinSet_iff {P : Finpartition s} {x : α} :
    x ∈ P.blockMinSet ↔ ∃ B : P.parts, P.blockMin B = x := by simp [blockMinSet_def]

theorem blockMinSet_subset (P : Finpartition s) : P.blockMinSet ⊆ s := fun _ hx ↦
  let ⟨B, hB⟩ := mem_blockMinSet_iff.mp hx; hB ▸ P.le B.property (P.blockMin_mem B)

@[simp] theorem card_blockMinSet (P : Finpartition s) : #P.blockMinSet = #P.parts := by
  rw [blockMinSet_def, card_image_of_injective _ P.blockMin_injective, card_attach]

/-- Canonical order isomorphism enumerating `P.blockMinSet` in strictly increasing order. -/
def blockMinEquiv (P : Finpartition s) : Fin #P.parts ≃o P.blockMinSet :=
  P.blockMinSet.orderIsoOfFin P.card_blockMinSet

theorem blockMinEquiv_def (P : Finpartition s) :
    P.blockMinEquiv = P.blockMinSet.orderIsoOfFin P.card_blockMinSet := rfl

/-- Canonical equivalence enumerating blocks of `P` in strictly increasing order of `blockMin`. -/
def blockEnumEquiv (P : Finpartition s) : Fin #P.parts ≃ P.parts where
  toFun i := ⟨P.part (P.blockMinEquiv i).val,
    P.part_mem.mpr (P.blockMinSet_subset (P.blockMinEquiv i).property)⟩
  invFun B := P.blockMinEquiv.symm ⟨P.blockMin B, mem_blockMinSet_iff.mpr ⟨B, rfl⟩⟩
  left_inv i := by
    obtain ⟨B, hB⟩ := mem_blockMinSet_iff.mp (P.blockMinEquiv i).property
    have hsub : (⟨P.part (P.blockMinEquiv i).val, P.part_mem.mpr (P.blockMinSet_subset
        (P.blockMinEquiv i).property)⟩ : P.parts) = B :=
      Subtype.ext (by dsimp; rw [← hB, part_blockMin])
    exact P.blockMinEquiv.injective (Subtype.ext (by simp [hsub, hB]))
  right_inv B := Subtype.ext (by simp [part_blockMin])

@[simp] theorem blockMin_blockEnumEquiv (P : Finpartition s) (i) :
    P.blockMin (P.blockEnumEquiv i) = (P.blockMinEquiv i).val := by
  obtain ⟨B, hB⟩ := mem_blockMinSet_iff.mp (P.blockMinEquiv i).property
  have hsub : P.blockEnumEquiv i = B := Subtype.ext (by
    change P.part (P.blockMinEquiv i).val = B.val; rw [← hB, part_blockMin])
  rw [hsub, hB]

/-- The block minima of `P.blockEnumEquiv` are strictly increasing in `i : Fin #P.parts`. -/
theorem blockMin_blockEnumEquiv_strictMono (P : Finpartition s) :
    StrictMono fun i ↦ P.blockMin (P.blockEnumEquiv i) := fun _ _ hij ↦ by
  simp only [blockMin_blockEnumEquiv]; exact Subtype.coe_lt_coe.mpr (P.blockMinEquiv.strictMono hij)

@[simp] theorem blockMinEquiv_blockEnumEquiv_symm (P : Finpartition s) (B) :
    (P.blockMinEquiv (P.blockEnumEquiv.symm B)).val = P.blockMin B := by
  rw [← blockMin_blockEnumEquiv, Equiv.apply_symm_apply]

/-- For nonempty `s`, the `0`-th enumerated block has minimum element `s.min' hs`. -/
theorem blockEnumEquiv_zero_min' (P : Finpartition s) (hs : s.Nonempty) :
    P.blockMin (P.blockEnumEquiv ⟨0, (P.parts_nonempty hs.ne_empty).card_pos⟩) = s.min' hs := by
  set hpos : 0 < #P.parts := (P.parts_nonempty hs.ne_empty).card_pos
  have hm := min'_mem s hs; let B₀ : P.parts := ⟨P.part (s.min' hs), P.part_mem.mpr hm⟩
  have hmin : P.blockMin B₀ = s.min' hs :=
    le_antisymm (P.blockMin_le B₀ (P.mem_part hm))
      (min'_le s _ (P.le B₀.property (P.blockMin_mem B₀)))
  refine le_antisymm ?_
    (min'_le s _ (P.le (P.blockEnumEquiv ⟨0, hpos⟩).property (P.blockMin_mem _)))
  simpa [hmin] using P.blockMin_blockEnumEquiv_strictMono.monotone
    (show (⟨0, hpos⟩ : Fin #P.parts) ≤ P.blockEnumEquiv.symm B₀ from Nat.zero_le _)

/-- For nonempty `s`, the global minimum `s.min' hs` belongs to the `0`-th enumerated block. -/
theorem min'_mem_blockEnumEquiv_zero (P : Finpartition s) (hs : s.Nonempty) :
    s.min' hs ∈ (P.blockEnumEquiv ⟨0, (P.parts_nonempty hs.ne_empty).card_pos⟩).val := by
  rw [← P.blockEnumEquiv_zero_min' hs]; exact P.blockMin_mem _
end BlockEnumeration

/-! ### 4. Disjoint-union and complement factorization -/

section DisjUnionCompl
variable {α : Type*} [DecidableEq α] {s u : Finset α}

/-- Any partition of `u` and any partition of `s \ u` have disjoint sets of blocks. -/
theorem disjoint_parts_compl (P : Finpartition u) (Q : Finpartition (s \ u)) :
    Disjoint P.parts Q.parts := disjoint_left.mpr fun _ hBP hBQ ↦
  let ⟨_, hx⟩ := P.nonempty_of_mem_parts hBP; (mem_sdiff.mp (Q.le hBQ hx)).2 (P.le hBP hx)

/-- Union of a partition `P` of `u ⊆ s` and a partition `Q` of `s \ u`. -/
def disjUnionCompl (hu : u ⊆ s) (P : Finpartition u) (Q : Finpartition (s \ u)) :
    Finpartition s where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]; intro _ hA _ hB hne
    rcases mem_union.mp (mem_coe.mp hA) with hA | hA <;>
      rcases mem_union.mp (mem_coe.mp hB) with hB | hB
    · exact P.disjoint hA hB hne
    · exact disjoint_sdiff_self_right.mono (P.le hA) (Q.le hB)
    · exact disjoint_sdiff_self_left.mono (Q.le hA) (P.le hB)
    · exact Q.disjoint hA hB hne
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts, union_sdiff_of_subset hu]
  bot_notMem h := (mem_union.mp h).elim P.bot_notMem Q.bot_notMem

@[simp, grind =] theorem parts_disjUnionCompl (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) : (disjUnionCompl hu P Q).parts = P.parts ∪ Q.parts := rfl

theorem card_parts_disjUnionCompl (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) : #(disjUnionCompl hu P Q).parts = #P.parts + #Q.parts :=
  card_union_of_disjoint (disjoint_parts_compl P Q)

theorem part_disjUnionCompl_of_mem (hu : u ⊆ s) (P : Finpartition u) (Q : Finpartition (s \ u))
    {x : α} (hx : x ∈ u) : (disjUnionCompl hu P Q).part x = P.part x :=
  part_eq_of_mem _ (mem_union_left _ (P.part_mem.mpr hx)) (P.mem_part hx)

theorem part_disjUnionCompl_of_notMem (hu : u ⊆ s) (P : Finpartition u) (Q : Finpartition (s \ u))
    {x : α} (hxs : x ∈ s) (hxu : x ∉ u) : (disjUnionCompl hu P Q).part x = Q.part x :=
  part_eq_of_mem _ (mem_union_right _ (Q.part_mem.mpr (mem_sdiff.mpr ⟨hxs, hxu⟩)))
    (Q.mem_part (mem_sdiff.mpr ⟨hxs, hxu⟩))

/-- Refinement characterization for `Finpartition.disjUnionCompl`. -/
theorem disjUnionCompl_le_disjUnionCompl_iff (hu : u ⊆ s) {P₁ P₂ : Finpartition u}
    {Q₁ Q₂ : Finpartition (s \ u)} :
    disjUnionCompl hu P₁ Q₁ ≤ disjUnionCompl hu P₂ Q₂ ↔ P₁ ≤ P₂ ∧ Q₁ ≤ Q₂ := by
  refine ⟨fun h ↦ ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩, fun ⟨hP, hQ⟩ B hB ↦ ?_⟩
  · obtain ⟨C, hC, hBC⟩ := h (mem_union_left _ hB)
    exact (mem_union.mp hC).elim (fun hCP ↦ ⟨C, hCP, hBC⟩) fun hCQ ↦
      let ⟨_, hx⟩ := P₁.nonempty_of_mem_parts hB
      absurd (P₁.le hB hx) (mem_sdiff.mp (Q₂.le hCQ (hBC hx))).2
  · obtain ⟨C, hC, hBC⟩ := h (mem_union_right _ hB)
    exact (mem_union.mp hC).elim (fun hCP ↦
      let ⟨_, hx⟩ := Q₁.nonempty_of_mem_parts hB
      absurd (P₂.le hCP (hBC hx)) (mem_sdiff.mp (Q₁.le hB hx)).2) fun hCQ ↦ ⟨C, hCQ, hBC⟩
  · exact (mem_union.mp hB).elim (fun hBP ↦ let ⟨C, hC, h⟩ := hP hBP; ⟨C, mem_union_left _ hC, h⟩)
      fun hBQ ↦ let ⟨C, hC, h⟩ := hQ hBQ; ⟨C, mem_union_right _ hC, h⟩

@[simp] theorem disjUnionCompl_bot_bot (hu : u ⊆ s) :
    disjUnionCompl hu (⊥ : Finpartition u) (⊥ : Finpartition (s \ u)) = ⊥ :=
  ext_of_part fun x hx ↦ by
    by_cases hxu : x ∈ u
    · rw [part_disjUnionCompl_of_mem hu _ _ hxu, part_bot hxu, part_bot hx]
    · have hxs := mem_sdiff.mpr ⟨hx, hxu⟩
      rw [part_disjUnionCompl_of_notMem hu _ _ hx hxu, part_bot hxs, part_bot hx]

/-- Order isomorphism `Finpartition u × Finpartition (s \ u) ≃o Set.Iic (disjUnionCompl hu ⊤ ⊤)`. -/
def disjUnionComplOrderIso (hu : u ⊆ s) :
    Finpartition u × Finpartition (s \ u) ≃o Set.Iic (disjUnionCompl hu ⊤ ⊤) where
  toFun PQ := ⟨disjUnionCompl hu PQ.1 PQ.2,
    (disjUnionCompl_le_disjUnionCompl_iff hu).mpr ⟨le_top, le_top⟩⟩
  invFun R := (R.val.restrict hu, R.val.restrict sdiff_subset)
  left_inv := fun ⟨P, Q⟩ ↦ Prod.ext
    (ext_of_part fun x hx ↦ by rw [part_restrict _ hu hx, part_disjUnionCompl_of_mem hu P Q hx,
      inter_eq_left.mpr (P.part_subset x)])
    (ext_of_part fun x hx ↦ by rw [part_restrict _ sdiff_subset hx,
      part_disjUnionCompl_of_notMem hu P Q (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,
      inter_eq_left.mpr (Q.part_subset x)])
  right_inv := fun ⟨R, hR⟩ ↦ Subtype.ext <| ext_of_part fun x hx ↦ by
    have hs := part_mono hR x
    by_cases hxu : x ∈ u
    · rw [part_disjUnionCompl_of_mem hu ⊤ ⊤ hxu, part_top hxu] at hs
      rw [part_disjUnionCompl_of_mem hu _ _ hxu, part_restrict _ hu hxu, inter_eq_left.mpr hs]
    · have hxs := mem_sdiff.mpr ⟨hx, hxu⟩
      rw [part_disjUnionCompl_of_notMem hu ⊤ ⊤ hx hxu, part_top hxs] at hs
      rw [part_disjUnionCompl_of_notMem hu _ _ hx hxu, part_restrict _ sdiff_subset hxs,
        inter_eq_left.mpr hs]
  map_rel_iff' := disjUnionCompl_le_disjUnionCompl_iff hu

@[simp, grind =] theorem coe_disjUnionComplOrderIso_apply (hu : u ⊆ s) (PQ) :
    (disjUnionComplOrderIso hu PQ).val = disjUnionCompl hu PQ.1 PQ.2 := rfl

/-- Partition of `T.biUnion id` formed by selecting a subset `T ⊆ P.parts` of blocks of `P`. -/
def restrictParts (P : Finpartition s) {T : Finset (Finset α)} (hT : T ⊆ P.parts) :
    Finpartition (T.biUnion id) where
  parts := T; supIndep := P.supIndep.subset hT
  sup_parts := by rw [sup_eq_biUnion]
  bot_notMem h := P.bot_notMem (hT h)

@[simp, grind =] theorem parts_restrictParts (P : Finpartition s) {T : Finset (Finset α)}
    (hT : T ⊆ P.parts) : (P.restrictParts hT).parts = T := rfl

/-- Partition of the complement `s \ T.biUnion id` formed by the remaining blocks `P.parts \ T`. -/
def sdiffParts (P : Finpartition s) {T : Finset (Finset α)} (hT : T ⊆ P.parts) :
    Finpartition (s \ T.biUnion id) where
  parts := P.parts \ T; supIndep := P.supIndep.subset sdiff_subset
  sup_parts := by
    rw [sup_eq_biUnion]; ext x; simp only [mem_biUnion, id_eq, mem_sdiff]
    refine ⟨fun ⟨_, ⟨hBP, hBT⟩, hxB⟩ ↦ ⟨P.le hBP hxB, fun ⟨_, hCT, hxC⟩ ↦
        hBT (P.eq_of_mem_parts hBP (hT hCT) hxB hxC ▸ hCT)⟩, fun ⟨hxs, hxnot⟩ ↦ ?_⟩
    obtain ⟨B, hBP, hxB⟩ := P.exists_mem hxs; exact ⟨B, ⟨hBP, fun hBT ↦ hxnot ⟨B, hBT, hxB⟩⟩, hxB⟩
  bot_notMem h := P.bot_notMem (sdiff_subset h)

@[simp, grind =] theorem parts_sdiffParts (P : Finpartition s) {T : Finset (Finset α)}
    (hT : T ⊆ P.parts) : (P.sdiffParts hT).parts = P.parts \ T := rfl

/-- Reassembling `P.restrictParts hT` and `P.sdiffParts hT` via `disjUnionCompl` recovers `P`. -/
theorem disjUnionCompl_restrictParts_sdiffParts (P : Finpartition s) {T : Finset (Finset α)}
    (hT : T ⊆ P.parts) : disjUnionCompl (biUnion_subset.mpr fun _ hB ↦ P.le (hT hB))
      (P.restrictParts hT) (P.sdiffParts hT) = P := by ext B; simp [union_sdiff_of_subset hT]

end DisjUnionCompl

/-! ### 5. Coarsening order isomorphisms (via `comap` and `pushforward`) -/

section CoarseningParts
variable {α : Type*} [DecidableEq α] {s : Finset α}

theorem image_part_eq_parts (R : Finpartition s) : s.image R.part = R.parts := by
  ext B; simp only [mem_image]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ R.part_mem.mpr hx, fun hB ↦
    let ⟨x, hx⟩ := R.nonempty_of_mem_parts hB; ⟨x, R.le hB hx, R.part_eq_of_mem hB hx⟩⟩

private lemma comap_bot_part_eq (R : Finpartition s) :
    (⊥ : Finpartition (s.image R.part)).comap R.part = R :=
  ext_of_part fun x hx ↦ by
    rw [part_comap_bot hx]; ext y; simp only [mem_filter]
    exact ⟨fun ⟨hy, h⟩ ↦ (R.mem_part_iff_part_eq_part hy hx).mpr h,
      fun hy ↦ ⟨R.part_subset x hy, (R.mem_part_iff_part_eq_part (R.part_subset x hy) hx).mp hy⟩⟩

/-- Coarsen `R : Finpartition s` along `Q : Finpartition R.parts` via `Finpartition.comap`. -/
def coarsenPartitionParts (R : Finpartition s) (Q : Finpartition R.parts) : Finpartition s :=
  (Q.copy (image_part_eq_parts R).symm).comap R.part

/-- Inverse coarsening: express `S ≥ R` as a partition of `R.parts` via `pushforward`. -/
def uncoarsenPartitionParts (R : Finpartition s) {S : Finpartition s} (hRS : R ≤ S) :
    Finpartition R.parts :=
  (S.pushforward R.part (by rwa [comap_bot_part_eq])).copy (image_part_eq_parts R)

@[simp, grind =] theorem parts_coarsenPartitionParts (R : Finpartition s)
    (Q : Finpartition R.parts) :
    (R.coarsenPartitionParts Q).parts = Q.parts.image (fun C ↦ C.biUnion id) := by
  rw [coarsenPartitionParts, parts_comap, copy_parts]
  refine image_congr fun C hC ↦ ?_; ext x; simp only [mem_filter, mem_biUnion, id_eq]
  exact ⟨fun ⟨hx, hm⟩ ↦ ⟨R.part x, hm, R.mem_part hx⟩, fun ⟨_, hBC, hxB⟩ ↦
    ⟨R.le (Q.le hC hBC) hxB, by rwa [R.part_eq_of_mem (Q.le hC hBC) hxB]⟩⟩

theorem le_coarsenPartitionParts (R : Finpartition s) (Q : Finpartition R.parts) :
    R ≤ R.coarsenPartitionParts Q := le_of_eq_of_le (comap_bot_part_eq R).symm (comap_mono bot_le)

@[simp] theorem coarsenPartitionParts_uncoarsenPartitionParts (R : Finpartition s)
    {S : Finpartition s} (hRS : R ≤ S) :
    R.coarsenPartitionParts (R.uncoarsenPartitionParts hRS) = S := by
  have hc : ((S.pushforward R.part (by rwa [comap_bot_part_eq])).copy (image_part_eq_parts R)).copy
      (image_part_eq_parts R).symm = S.pushforward R.part (by rwa [comap_bot_part_eq]) := by
    ext; simp
  rw [coarsenPartitionParts, uncoarsenPartitionParts, hc, comap_pushforward]

@[simp] theorem uncoarsenPartitionParts_coarsenPartitionParts (R : Finpartition s)
    (Q : Finpartition R.parts) : R.uncoarsenPartitionParts (R.le_coarsenPartitionParts Q) = Q := by
  ext C; change C ∈ ((((Q.copy (image_part_eq_parts R).symm).comap R.part).pushforward R.part
      (by rw [comap_bot_part_eq]; exact R.le_coarsenPartitionParts Q)).copy
      (image_part_eq_parts R)).parts ↔ C ∈ Q.parts
  rw [copy_parts, pushforward_comap, copy_parts]

theorem coarsenPartitionParts_le_iff (R : Finpartition s) {Q₁ Q₂ : Finpartition R.parts} :
    R.coarsenPartitionParts Q₁ ≤ R.coarsenPartitionParts Q₂ ↔ Q₁ ≤ Q₂ := by
  rw [coarsenPartitionParts, coarsenPartitionParts, comap_le_comap_iff]; exact Iff.rfl

theorem card_parts_coarsenPartitionParts (R : Finpartition s) (Q : Finpartition R.parts) :
    #(R.coarsenPartitionParts Q).parts = #Q.parts := by
  rw [coarsenPartitionParts, parts_comap, copy_parts]
  refine card_image_of_injOn fun _ hC _ hD hCD ↦ ?_
  rw [← image_filter_mem_of_mem_parts (P := Q.copy (image_part_eq_parts R).symm) hC, hCD,
    image_filter_mem_of_mem_parts (P := Q.copy (image_part_eq_parts R).symm) hD]

/-- Order isomorphism `Finpartition R.parts ≃o Set.Ici R` (requiring no linear order on `α`). -/
def coarseningOrderIsoParts (R : Finpartition s) : Finpartition R.parts ≃o Set.Ici R where
  toFun Q := ⟨R.coarsenPartitionParts Q, R.le_coarsenPartitionParts Q⟩
  invFun S := R.uncoarsenPartitionParts S.property
  left_inv := R.uncoarsenPartitionParts_coarsenPartitionParts
  right_inv S := Subtype.ext (R.coarsenPartitionParts_uncoarsenPartitionParts S.property)
  map_rel_iff' := R.coarsenPartitionParts_le_iff

@[simp, grind =] theorem coe_coarseningOrderIsoParts_apply (R : Finpartition s) (Q) :
    (R.coarseningOrderIsoParts Q).val = R.coarsenPartitionParts Q := rfl

@[simp] theorem coarsenPartitionParts_bot (R : Finpartition s) : R.coarsenPartitionParts ⊥ = R := by
  rw [← coe_coarseningOrderIsoParts_apply, OrderIso.map_bot]; rfl

@[simp] theorem coarsenPartitionParts_top (R : Finpartition s) : R.coarsenPartitionParts ⊤ = ⊤ := by
  rw [← coe_coarseningOrderIsoParts_apply, OrderIso.map_top]; rfl

end CoarseningParts

section CoarseningLinear
variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- Union of the enumerated blocks `(R.blockEnumEquiv i).val` for `i ∈ B`. -/
def coarsenBlock (R : Finpartition s) (B : Finset (Fin #R.parts)) : Finset α :=
  B.biUnion fun i ↦ (R.blockEnumEquiv i).val

theorem coarsenBlock_def (R : Finpartition s) (B : Finset (Fin #R.parts)) :
    R.coarsenBlock B = B.biUnion fun i ↦ (R.blockEnumEquiv i).val := rfl

/-- Order isomorphism `Finpartition (univ : Finset (Fin #R.parts)) ≃o Set.Ici R` indexed by
`R.blockEnumEquiv`. -/
def coarseningOrderIso (R : Finpartition s) :
    Finpartition (univ : Finset (Fin #R.parts)) ≃o Set.Ici R :=
  (orderIsoOfSetEquiv
    { toFun := fun i ↦ R.blockEnumEquiv i.val
      invFun := fun B ↦ ⟨R.blockEnumEquiv.symm B, mem_univ _⟩
      left_inv := fun i ↦ Subtype.ext (R.blockEnumEquiv.symm_apply_apply i.val)
      right_inv := fun B ↦ R.blockEnumEquiv.apply_symm_apply B }).trans R.coarseningOrderIsoParts

/-- Coarsen `R : Finpartition s` along `Q : Finpartition (univ : Finset (Fin #R.parts))`. -/
def coarsenPartition (R : Finpartition s) (Q : Finpartition (univ : Finset (Fin #R.parts))) :
    Finpartition s := (R.coarseningOrderIso Q).val

/-- Inverse coarsening: express `S ≥ R` as a partition of `univ : Finset (Fin #R.parts)`. -/
def uncoarsenPartition (R : Finpartition s) {S : Finpartition s} (hRS : R ≤ S) :
    Finpartition (univ : Finset (Fin #R.parts)) := R.coarseningOrderIso.symm ⟨S, hRS⟩

@[simp, grind =] theorem coe_coarseningOrderIso_apply (R : Finpartition s) (Q) :
    (R.coarseningOrderIso Q).val = R.coarsenPartition Q := rfl

@[simp, grind =] theorem parts_coarsenPartition (R : Finpartition s) (Q) :
    (R.coarsenPartition Q).parts = Q.parts.image R.coarsenBlock := by
  dsimp only [coarsenPartition, coarseningOrderIso, OrderIso.trans_apply,
    coe_coarseningOrderIsoParts_apply]
  rw [parts_coarsenPartitionParts, orderIsoOfSetEquiv_apply, mapSetEquiv_def, image_image]
  refine image_congr fun B _ ↦ ?_; ext x
  simp only [Function.comp_apply, coarsenBlock_def, mem_biUnion, id_eq]
  refine ⟨fun ⟨A, hA, hxA⟩ ↦ ?_, fun ⟨i, hi, hxi⟩ ↦ ⟨(R.blockEnumEquiv i).val,
    (mem_mapBlock _).mpr ⟨(R.blockEnumEquiv i).property, by simpa using hi⟩, hxi⟩⟩
  obtain ⟨hAR, hm⟩ := (mem_mapBlock _).mp hA
  exact ⟨R.blockEnumEquiv.symm ⟨A, hAR⟩, hm, by simpa using hxA⟩

theorem card_parts_coarsenPartition (R : Finpartition s) (Q) :
    #(R.coarsenPartition Q).parts = #Q.parts := by
  dsimp only [coarsenPartition, coarseningOrderIso, OrderIso.trans_apply,
    coe_coarseningOrderIsoParts_apply]
  rw [card_parts_coarsenPartitionParts, orderIsoOfSetEquiv_apply, card_parts_mapSetEquiv]

theorem le_coarsenPartition (R : Finpartition s) (Q) : R ≤ R.coarsenPartition Q :=
  (R.coarseningOrderIso Q).property

@[simp] theorem coarsenPartition_uncoarsenPartition (R : Finpartition s) {S : Finpartition s}
    (hRS : R ≤ S) : R.coarsenPartition (R.uncoarsenPartition hRS) = S :=
  congrArg Subtype.val (R.coarseningOrderIso.apply_symm_apply ⟨S, hRS⟩)

@[simp] theorem uncoarsenPartition_coarsenPartition (R : Finpartition s) (Q) :
    R.uncoarsenPartition (R.le_coarsenPartition Q) = Q := R.coarseningOrderIso.symm_apply_apply Q

theorem coarsenPartition_le_iff (R : Finpartition s) {Q₁ Q₂} :
    R.coarsenPartition Q₁ ≤ R.coarsenPartition Q₂ ↔ Q₁ ≤ Q₂ := R.coarseningOrderIso.map_rel_iff

@[simp] theorem coarsenPartition_bot (R : Finpartition s) : R.coarsenPartition ⊥ = R := by
  rw [← coe_coarseningOrderIso_apply, OrderIso.map_bot]; rfl

@[simp] theorem coarsenPartition_top (R : Finpartition s) : R.coarsenPartition ⊤ = ⊤ := by
  rw [← coe_coarseningOrderIso_apply, OrderIso.map_top]; rfl

/-- The minimum element of `R.coarsenBlock B` is `(R.blockMinEquiv (B.min' hB)).val`. -/
theorem min'_coarsenBlock (R : Finpartition s) {B : Finset (Fin #R.parts)} (hB : B.Nonempty) :
    (R.coarsenBlock B).min' (let ⟨i, hi⟩ := hB
      let ⟨x, hx⟩ := R.nonempty_of_mem_parts (R.blockEnumEquiv i).property
      ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩) = (R.blockMinEquiv (B.min' hB)).val := by
  refine le_antisymm (min'_le _ _ (mem_biUnion.mpr ⟨B.min' hB, min'_mem B hB, by
      rw [← R.blockMin_blockEnumEquiv]; exact R.blockMin_mem _⟩)) (le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨i, hi, hxB⟩ := mem_biUnion.mp hx
  exact (R.blockMin_blockEnumEquiv _).symm.le.trans
    ((R.blockMin_blockEnumEquiv_strictMono.monotone (min'_le B i hi)).trans (R.blockMin_le _ hxB))

/-- Coarsening preserves the canonical `blockEnumEquiv` block ordering: the `i`-th block of
`R.coarsenPartition Q` is `R.coarsenBlock (Q.blockEnumEquiv i).val`. -/
theorem blockEnumEquiv_coarsenPartition (R : Finpartition s) (Q) (i : Fin #Q.parts) :
    ((R.coarsenPartition Q).blockEnumEquiv
      (i.cast (R.card_parts_coarsenPartition Q).symm)).val =
      R.coarsenBlock (Q.blockEnumEquiv i).val := by
  set S := R.coarsenPartition Q
  have hset : S.blockMinSet = Q.blockMinSet.image (fun k ↦ (R.blockMinEquiv k).val) := by
    ext x; simp only [mem_blockMinSet_iff, mem_image]
    refine ⟨fun ⟨⟨C, hC⟩, hx⟩ ↦ ?_, fun ⟨k, ⟨⟨B, hBQ⟩, hk⟩, hx⟩ ↦ ?_⟩
    · obtain ⟨B, hBQ, rfl⟩ := mem_image.mp (parts_coarsenPartition R Q ▸ hC)
      exact ⟨Q.blockMin ⟨B, hBQ⟩, ⟨⟨B, hBQ⟩, rfl⟩,
        hx ▸ (min'_coarsenBlock R (Q.nonempty_of_mem_parts hBQ)).symm⟩
    · subst hk hx; exact ⟨⟨R.coarsenBlock B, parts_coarsenPartition R Q ▸ mem_image_of_mem _ hBQ⟩,
        min'_coarsenBlock R (Q.nonempty_of_mem_parts hBQ)⟩
  let f : Fin #Q.parts → S.blockMinSet := fun j ↦
    ⟨(R.blockMinEquiv (Q.blockMinEquiv j).val).val,
      hset ▸ mem_image_of_mem _ (Q.blockMinEquiv j).property⟩
  have hf_m : StrictMono f := fun _ _ h ↦ Subtype.mk_lt_mk.mpr <| Subtype.coe_lt_coe.mpr <|
    R.blockMinEquiv.strictMono (Subtype.coe_lt_coe.mpr (Q.blockMinEquiv.strictMono h))
  have hf_s : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (hset ▸ hy)
    exact ⟨Q.blockMinEquiv.symm ⟨k, hk⟩, Subtype.ext (by simp [f])⟩
  let e : Fin #S.parts ≃o S.blockMinSet :=
    (Fin.castOrderIso (R.card_parts_coarsenPartition Q)).trans
      { toEquiv := Equiv.ofBijective f ⟨hf_m.injective, hf_s⟩, map_rel_iff' := hf_m.le_iff_le }
  have heq : (S.blockMinEquiv (i.cast (R.card_parts_coarsenPartition Q).symm)).val =
      (R.blockMinEquiv (Q.blockMinEquiv i).val).val := by
    have hcast : Fin.castOrderIso (R.card_parts_coarsenPartition Q)
        (i.cast (R.card_parts_coarsenPartition Q).symm) = i := by ext; rfl
    rw [Subsingleton.elim S.blockMinEquiv e]; dsimp only [e, OrderIso.trans_apply]; rw [hcast]; rfl
  have hmin : S.blockMin ⟨R.coarsenBlock (Q.blockEnumEquiv i).val,
      parts_coarsenPartition R Q ▸ mem_image_of_mem _ (Q.blockEnumEquiv i).property⟩ =
      (R.blockMinEquiv (Q.blockMinEquiv i).val).val := by
    change (R.coarsenBlock (Q.blockEnumEquiv i).val).min' _ = _
    rw [min'_coarsenBlock R (Q.nonempty_of_mem_parts (Q.blockEnumEquiv i).property)]
    exact congrArg (fun k ↦ (R.blockMinEquiv k).val) (Q.blockMin_blockEnumEquiv i)
  exact congrArg Subtype.val (S.blockMin_injective
    ((blockMin_blockEnumEquiv S _).trans (heq.trans hmin.symm)))

end CoarseningLinear

/-! ### 6. Interval factorizations (`IicOrderIso` and `IccOrderIso`) -/

section Intervals
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Order isomorphism identifying `Set.Iic Q` with `∀ B : Q.parts, Finpartition B.val`. -/
def IicOrderIso (Q : Finpartition s) : Set.Iic Q ≃o (∀ B : Q.parts, Finpartition B.val) where
  toFun P B := P.val.restrict (Q.le B.property)
  invFun f := ⟨Q.bind fun B hB ↦ f ⟨B, hB⟩, Q.bind_le _⟩
  left_inv P := Subtype.ext (bind_restrict P.property)
  right_inv f := funext fun B ↦ restrict_bind B.property
  map_rel_iff' {P₁ P₂} :=
    ⟨fun h ↦ by
      change P₁.val ≤ P₂.val; rw [← bind_restrict P₁.property, ← bind_restrict P₂.property]
      exact bind_mono fun B hB ↦ h ⟨B, hB⟩, fun h B ↦ by
      change P₁.val.restrict (Q.le B.property) ≤ P₂.val.restrict (Q.le B.property)
      rw [← restrictPart_eq_restrict P₁.val P₁.property B.property,
        ← restrictPart_eq_restrict P₂.val P₂.property B.property]
      exact restrictPart_mono h P₂.property B.property⟩

@[simp, grind =] theorem IicOrderIso_apply (Q : Finpartition s) (P : Set.Iic Q) (B : Q.parts) :
    Q.IicOrderIso P B = P.val.restrict (Q.le B.property) := rfl

/-- Order isomorphism identifying `Set.Icc P Q` (`P ≤ Q`) with
`∀ B : Q.parts, Finpartition (P.subparts B.val)`. -/
def IccOrderIso {P Q : Finpartition s} (hPQ : P ≤ Q) :
    Set.Icc P Q ≃o (∀ B : Q.parts, Finpartition (P.subparts B.val)) where
  toFun R B := (P.restrictPart hPQ B.property).coarseningOrderIsoParts.symm
    ⟨R.val.restrictPart R.property.2 B.property,
      restrictPart_mono R.property.1 R.property.2 B.property⟩
  invFun f := ⟨Q.bind fun B hB ↦ ((P.restrictPart hPQ hB).coarseningOrderIsoParts (f ⟨B, hB⟩)).val,
    by conv_lhs => rw [← bind_restrict hPQ]
       exact bind_mono fun B hB ↦ by
         rw [← restrictPart_eq_restrict P hPQ hB]
         exact ((P.restrictPart hPQ hB).coarseningOrderIsoParts _).property, Q.bind_le _⟩
  left_inv R := Subtype.ext <| by
    have h (B) (hB : B ∈ Q.parts) : ((P.restrictPart hPQ hB).coarseningOrderIsoParts
        ((P.restrictPart hPQ hB).coarseningOrderIsoParts.symm
          ⟨R.val.restrictPart R.property.2 hB,
            restrictPart_mono R.property.1 R.property.2 hB⟩)).val =
        R.val.restrict (Q.le hB) := by
      rw [OrderIso.apply_symm_apply]; exact restrictPart_eq_restrict R.val R.property.2 hB
    simpa only [h] using bind_restrict R.property.2
  right_inv f := funext fun B ↦ by
    let e := (P.restrictPart hPQ B.property).coarseningOrderIsoParts
    have h : (Q.bind fun C hC ↦ ((P.restrictPart hPQ hC).coarseningOrderIsoParts
        (f ⟨C, hC⟩)).val).restrictPart (Q.bind_le _) B.property = (e (f B)).val := by
      rw [restrictPart_eq_restrict, restrict_bind B.property]
    exact (congrArg e.symm (Subtype.ext h)).trans (e.symm_apply_apply _)
  map_rel_iff' {R₁ R₂} :=
    ⟨fun h ↦ by
      change R₁.val ≤ R₂.val; rw [← bind_restrict R₁.property.2, ← bind_restrict R₂.property.2]
      refine bind_mono fun B hB ↦ ?_
      rw [← restrictPart_eq_restrict R₁.val R₁.property.2 hB,
        ← restrictPart_eq_restrict R₂.val R₂.property.2 hB]
      exact (P.restrictPart hPQ hB).coarseningOrderIsoParts.symm.map_rel_iff.mp (h ⟨B, hB⟩),
    fun h B ↦ (P.restrictPart hPQ B.property).coarseningOrderIsoParts.symm.monotone
      (restrictPart_mono h R₂.property.2 B.property)⟩

@[simp] theorem IccOrderIso_left_endpoint {P Q : Finpartition s} (hPQ : P ≤ Q) :
    IccOrderIso hPQ ⟨P, le_rfl, hPQ⟩ = ⊥ := funext fun B ↦ le_bot_iff.mp <| by
  have h : (⟨P, le_rfl, hPQ⟩ : Set.Icc P Q) ≤ (IccOrderIso hPQ).symm ⊥ :=
    Subtype.mk_le_mk.mpr ((IccOrderIso hPQ).symm ⊥).property.1
  simpa using (IccOrderIso hPQ).monotone h B

@[simp] theorem IccOrderIso_right_endpoint {P Q : Finpartition s} (hPQ : P ≤ Q) :
    IccOrderIso hPQ ⟨Q, hPQ, le_rfl⟩ = ⊤ := funext fun B ↦ top_le_iff.mp <| by
  have h : (IccOrderIso hPQ).symm ⊤ ≤ (⟨Q, hPQ, le_rfl⟩ : Set.Icc P Q) :=
    Subtype.mk_le_mk.mpr ((IccOrderIso hPQ).symm ⊤).property.2
  simpa using (IccOrderIso hPQ).monotone h B

end Intervals
end Finpartition

/-! ### 7. Möbius invariance and Rota's closed-form formula -/

namespace IncidenceAlgebra
open Finpartition OrderDual

section Invariance

variable {α β 𝕜 : Type*} [DecidableEq α] [DecidableEq β]

/-- Transporting along a bijection `e : s ≃ t` preserves `IncidenceAlgebra.mu`. -/
theorem mu_orderIsoOfSetEquiv [AddCommGroup 𝕜] [One 𝕜] {s : Finset α} {t : Finset β}
    (e : s ≃ t) (P Q : Finpartition s) :
    mu 𝕜 (orderIsoOfSetEquiv e P) (orderIsoOfSetEquiv e Q) = mu 𝕜 P Q :=
  (orderIsoOfSetEquiv e).mu_map P Q

/-- Transporting along a global equivalence `e : α ≃ β` preserves `IncidenceAlgebra.mu`. -/
theorem mu_orderIsoOfEquiv [AddCommGroup 𝕜] [One 𝕜] (e : α ≃ β) (s : Finset α)
    (P Q : Finpartition s) : mu 𝕜 (orderIsoOfEquiv e s P) (orderIsoOfEquiv e s Q) = mu 𝕜 P Q :=
  (orderIsoOfEquiv e s).mu_map P Q

/-- Equal-cardinality finite sets have identical top-to-bottom Möbius values `μ(⊥, ⊤)`. -/
theorem mu_bot_top_eq_of_card_eq [AddCommGroup 𝕜] [One 𝕜] {s : Finset α} {t : Finset β}
    (h : #s = #t) : mu 𝕜 (⊥ : Finpartition s) ⊤ = mu 𝕜 (⊥ : Finpartition t) ⊤ := by
  have hm := (orderIsoOfSetEquiv (Fintype.equivOfCardEq (by simp [h]) : s ≃ t)).mu_map (𝕜 := 𝕜) ⊥ ⊤
  rw [OrderIso.map_bot, OrderIso.map_top] at hm; exact hm.symm

/-- Multiplicativity of `IncidenceAlgebra.mu` on disjoint-union complement partitions. -/
theorem mu_disjUnionCompl [Ring 𝕜] {s u : Finset α} (hu : u ⊆ s)
    (P₁ P₂ : Finpartition u) (Q₁ Q₂ : Finpartition (s \ u)) :
    mu 𝕜 (disjUnionCompl hu P₁ Q₁) (disjUnionCompl hu P₂ Q₂) = mu 𝕜 P₁ P₂ * mu 𝕜 Q₁ Q₂ := by
  have hint : mu ℤ (disjUnionCompl hu P₁ Q₁) (disjUnionCompl hu P₂ Q₂) =
      mu ℤ P₁ P₂ * mu ℤ Q₁ Q₂ := by
    have hm := (disjUnionComplOrderIso hu).mu_map (𝕜 := ℤ) (P₁, Q₁) (P₂, Q₂)
    rw [mu_subtype, coe_disjUnionComplOrderIso_apply, coe_disjUnionComplOrderIso_apply] at hm
    rw [hm, ← mu_prod_mu]; rfl
  rw [← intCast_mu (α := Finpartition s), ← intCast_mu (α := Finpartition u),
    ← intCast_mu (α := Finpartition (s \ u)), ← Int.cast_mul, hint]

/-- Unconditional invariance of `IncidenceAlgebra.mu` under `Finpartition.coarsenPartitionParts`. -/
theorem mu_coarsenPartitionParts [AddCommGroup 𝕜] [One 𝕜] {s : Finset α} (R : Finpartition s)
    (Q₁ Q₂ : Finpartition R.parts) :
    mu 𝕜 (R.coarsenPartitionParts Q₁) (R.coarsenPartitionParts Q₂) = mu 𝕜 Q₁ Q₂ := by
  have h := R.coarseningOrderIsoParts.mu_map (𝕜 := 𝕜) Q₁ Q₂
  rwa [mu_subtype, coe_coarseningOrderIsoParts_apply, coe_coarseningOrderIsoParts_apply] at h

/-- Unconditional invariance of `IncidenceAlgebra.mu` under `Finpartition.coarsenPartition`. -/
theorem mu_coarsenPartition {α 𝕜 : Type*} [LinearOrder α] [AddCommGroup 𝕜] [One 𝕜] {s : Finset α}
    (R : Finpartition s) (Q₁ Q₂ : Finpartition (univ : Finset (Fin #R.parts))) :
    mu 𝕜 (R.coarsenPartition Q₁) (R.coarsenPartition Q₂) = mu 𝕜 Q₁ Q₂ := by
  have h := R.coarseningOrderIso.mu_map (𝕜 := 𝕜) Q₁ Q₂
  rwa [mu_subtype, coe_coarseningOrderIso_apply, coe_coarseningOrderIso_apply] at h

end Invariance

section RotaFormula
variable {α : Type*} [DecidableEq α]

/-- On the empty set, `⊥ = ⊤`, so `μ(⊥, ⊤) = 1`. -/
@[simp] theorem mu_bot_top_finpartition_empty {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] :
    (mu 𝕜 : IncidenceAlgebra 𝕜 (Finpartition (∅ : Finset α))) ⊥ ⊤ = 1 := by
  rw [show (⊥ : Finpartition (∅ : Finset α)) = ⊤ from
    ext_of_part fun _ hx ↦ (notMem_empty _ hx).elim, mu_self]

private theorem sum_filter_inf_eq_bot_mu_top_eq_zero {s : Finset α} {a : Finpartition s}
    (ha : a ≠ ⊤) : ∑ y ∈ (Icc (⊥ : Finpartition s) ⊤).filter (fun y ↦ y ⊓ a = ⊥),
      (mu ℤ : IncidenceAlgebra ℤ (Finpartition s)) y ⊤ = 0 := by
  refine Eq.trans ?_ (sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (α := (Finpartition s)ᵒᵈ)
    (a := toDual a) (c := ⊥) (d := ⊤) (fun h ↦ ha (toDual.injective (le_bot_iff.mp h))))
  exact sum_bij (fun y _ ↦ toDual y)
    (fun _ hy ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨bot_le, le_top⟩, congrArg toDual (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ toDual.injective h)
    (fun z hz ↦ ⟨ofDual z, mem_filter.mpr ⟨mem_Icc.mpr ⟨bot_le, le_top⟩,
      congrArg ofDual (mem_filter.mp hz).2⟩, toDual_ofDual z⟩)
    (fun y _ ↦ (mu_toDual (𝕜 := ℤ) (⊤ : Finpartition s) y).symm)

private theorem inf_splitPartition_singleton_eq_bot_iff {s : Finset α} {x : α} (hx : x ∈ s)
    {y : Finpartition s} :
    y ⊓ splitPartition s {x} = ⊥ ↔
      y = ⊥ ∨ ∃ z ∈ s.erase x, ∃ hxz : {x, z} ⊆ s, y = pairPartition s x z hxz := by
  refine ⟨fun hinf ↦ ?_, ?_⟩
  · have hother (w) (hw : w ∈ s) (hwx : w ≠ x) : y.part w ⊆ {x, w} := fun v hv ↦ by
      have hp : y.part w ∩ (s \ {x}) = {w} := by
        have h := congrArg (fun P : Finpartition s ↦ P.part w) hinf
        rwa [part_inf, part_bot hw, part_splitPartition_of_notMem hw (by simp [hwx])] at h
      exact if hvx : v = x then mem_insert.mpr (Or.inl hvx) else mem_insert_of_mem
        (hp ▸ mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨y.part_subset w hv, by simp [hvx]⟩⟩)
    have hsing (w) (hw : w ∈ s) (hwx : w ≠ x) (hnot : x ∉ y.part w) : y.part w = {w} :=
      Subset.antisymm (fun v hv ↦ (mem_insert.mp (hother w hw hwx hv)).elim
        (fun h ↦ absurd (h ▸ hv) hnot) id) (singleton_subset_iff.mpr (y.mem_part hw))
    by_cases hyx : y.part x = {x}
    · left; refine ext_of_part fun w hw ↦ ?_; rw [part_bot hw]
      by_cases hwx : w = x; · exact hwx ▸ hyx
      refine hsing w hw hwx fun hxw ↦ hwx (mem_singleton.mp
        (hyx ▸ ((y.mem_part_iff_part_eq_part hw hx).mp (mem_part_comm.mp hxw)) ▸ y.mem_part hw))
    · right; obtain ⟨z, hzx, hzne⟩ : ∃ z ∈ y.part x, z ≠ x := by
        by_contra h; push Not at h
        exact hyx (Subset.antisymm (fun _ hz ↦ mem_singleton.mpr (h _ hz))
          (singleton_subset_iff.mpr (y.mem_part hx)))
      have hzs := y.part_subset x hzx; have hxz := insert_subset hx (singleton_subset_iff.mpr hzs)
      have hpxz := (y.mem_part_iff_part_eq_part hzs hx).mp hzx
      have hyz : y.part x = {x, z} := Subset.antisymm (hpxz ▸ hother z hzs hzne)
        (insert_subset (y.mem_part hx) (singleton_subset_iff.mpr hzx))
      refine ⟨z, mem_erase.mpr ⟨hzne, hzs⟩, hxz, ext_of_part fun w hw ↦ ?_⟩
      by_cases hwx : w = x; · rw [hwx, part_pairPartition_of_mem (mem_insert_self x {z}), hyz]
      by_cases hwz : w = z
      · rw [hwz, part_pairPartition_of_mem (mem_insert_of_mem (mem_singleton_self z)), hpxz, hyz]
      rw [part_pairPartition_of_notMem hw (by simp [hwx, hwz])]
      refine hsing w hw hwx fun hxw ↦ (mem_insert.mp (hyz ▸
        ((y.mem_part_iff_part_eq_part hw hx).mp (mem_part_comm.mp hxw)) ▸ y.mem_part hw)).elim hwx
        (fun h ↦ hwz (mem_singleton.mp h))
  · rintro (rfl | ⟨z, _, hxz, rfl⟩); · exact bot_inf_eq _
    refine ext_of_part fun w hw ↦ ?_; rw [part_inf, part_bot hw]
    by_cases hwx : w = x
    · subst hwx
      rw [part_pairPartition_of_mem (mem_insert_self _ _),
        part_splitPartition_of_subset_of_mem (singleton_subset_iff.mpr hx) (mem_singleton_self _)]
      ext; simp
    by_cases hwz : w = z
    · subst hwz
      rw [part_pairPartition_of_mem (mem_insert_of_mem (mem_singleton_self _)),
        part_splitPartition_of_notMem hw (by simp [hwx])]
      ext u; simp only [mem_inter, mem_insert, mem_singleton, mem_sdiff]
      exact ⟨fun ⟨h, _, hx⟩ ↦ h.elim (fun h' ↦ absurd h' hx) id,
        fun h ↦ ⟨Or.inr h, h ▸ hw, h ▸ hwx⟩⟩
    · rw [part_pairPartition_of_notMem hw (by simp [hwx, hwz]),
        part_splitPartition_of_notMem hw (by simp [hwx])]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hw, by simp [hwx]⟩))

private lemma card_parts_pairPartition {s : Finset α} {x z : α} (hxz : {x, z} ⊆ s) (hne : x ≠ z) :
    #(pairPartition s x z hxz).parts = #s - 1 := by
  have hp : (pairPartition s x z hxz).parts = insert {x, z} (⊥ : Finpartition (s \ {x, z})).parts :=
    by ext B; simp [mem_parts_pairPartition]
  have hnot : {x, z} ∉ (⊥ : Finpartition (s \ {x, z})).parts := fun h ↦ by
    obtain ⟨_, -, hk⟩ := mem_bot_iff.mp h
    have : #({x, z} : Finset α) = 1 := by rw [← hk, card_singleton]
    rw [card_pair hne] at this; omega
  rw [hp, card_insert_of_notMem hnot, card_bot, card_sdiff_of_subset hxz, card_pair hne]
  have : 2 ≤ #s := (card_pair hne) ▸ card_le_card hxz; omega

private theorem mu_bot_top_fin_succ (n : ℕ) :
    (mu ℤ : IncidenceAlgebra ℤ (Finpartition (univ : Finset (Fin (n + 1))))) ⊥ ⊤ =
      (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
  induction n with
  | zero =>
    rw [show (⊥ : Finpartition (univ : Finset (Fin 1))) = ⊤ from ext_of_part fun x hx ↦ by
      rw [part_bot hx, part_top hx]; ext y; simp [Fin.eq_zero], mu_self]; simp
  | succ k ih =>
    let s : Finset (Fin (k + 2)) := univ
    let a := splitPartition s {0}
    have ha : a ≠ ⊤ := fun htop ↦ by
      have h := congrArg (fun P : Finpartition s ↦ (1 : Fin (k + 2)) ∈ P.part 0) htop
      simp [a, s, part_splitPartition_of_mem, part_top] at h
    have hW := sum_filter_inf_eq_bot_mu_top_eq_zero (s := s) ha
    let F := (Icc (⊥ : Finpartition s) ⊤).filter (fun y ↦ y ⊓ a = ⊥)
    rw [← add_sum_erase _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, bot_le⟩, bot_inf_eq a⟩ :
      (⊥ : Finpartition s) ∈ F)] at hW
    let p (z : Fin (k + 2)) : Finpartition s := pairPartition s 0 z (subset_univ _)
    have hsum : ∑ y ∈ F.erase ⊥, (mu ℤ : IncidenceAlgebra ℤ (Finpartition s)) y ⊤ =
        ∑ _z ∈ s.erase 0, ((-1 : ℤ) ^ k * (k.factorial : ℤ)) :=
      (sum_bij (fun z _ ↦ p z)
        (fun z hz ↦ mem_erase.mpr ⟨pairPartition_eq_bot_iff.not.mpr (ne_of_mem_erase hz).symm,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨bot_le, le_top⟩, (inf_splitPartition_singleton_eq_bot_iff
            (mem_univ 0)).mpr (Or.inr ⟨z, hz, subset_univ _, rfl⟩)⟩⟩)
        (fun z₁ hz₁ z₂ _ heq ↦ by
          have hp := congrArg (fun P : Finpartition s ↦ P.part 0) heq
          dsimp only [p] at hp
          rw [part_pairPartition_of_mem (mem_insert_self 0 _),
            part_pairPartition_of_mem (mem_insert_self 0 _)] at hp
          exact (mem_insert.mp (hp ▸ mem_insert_of_mem (mem_singleton_self z₁) :
            z₁ ∈ ({0, z₂} : Finset (Fin (k + 2))))).elim
            (fun h ↦ absurd h (ne_of_mem_erase hz₁)) mem_singleton.mp)
        (fun y hy ↦ by
          obtain ⟨hne, hf⟩ := mem_erase.mp hy
          rcases (inf_splitPartition_singleton_eq_bot_iff (mem_univ 0)).mp (mem_filter.mp hf).2
            with rfl | ⟨z, hz, _, rfl⟩
          · exact absurd rfl hne
          · exact ⟨z, hz, rfl⟩)
        (fun z hz ↦ by
          have hc := mu_coarsenPartitionParts (𝕜 := ℤ) (p z) ⊥ ⊤
          rw [coarsenPartitionParts_bot, coarsenPartitionParts_top] at hc
          have hcard : #(p z).parts = #(univ : Finset (Fin (k + 1))) := by
            simpa [s, p] using card_parts_pairPartition (subset_univ _) (ne_of_mem_erase hz).symm
          rw [hc, mu_bot_top_eq_of_card_eq hcard, ih])).symm
    rw [hsum, sum_const, card_erase_of_mem (mem_univ 0)] at hW
    have hmu : (mu ℤ : IncidenceAlgebra ℤ (Finpartition s)) ⊥ ⊤ =
        -((k + 1 : ℤ) * ((-1 : ℤ) ^ k * (k.factorial : ℤ))) := by
      simpa [s] using eq_neg_of_add_eq_zero_left hW
    rw [hmu, Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring

/-- **Rota's theorem (top-to-bottom integer form)**: for every nonempty finite set `s`,
`μ(⊥, ⊤) = (-1)^(|s| - 1) · (|s| - 1)!` on `Finpartition s`. -/
theorem mu_bot_top_finpartition_int {s : Finset α} (hs : s.Nonempty) :
    mu ℤ (⊥ : Finpartition s) ⊤ = (-1 : ℤ) ^ (#s - 1) * ((#s - 1).factorial : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, (Nat.sub_add_cancel hs.card_pos).symm⟩
  rw [mu_bot_top_eq_of_card_eq (by simp [hk] : #s = #(univ : Finset (Fin (k + 1)))),
    mu_bot_top_fin_succ k, hk, Nat.add_sub_cancel]

/-- **Rota's theorem (top-to-bottom, unital ring)**: `μ_𝕜(⊥, ⊤) = (-1)^(|s| - 1) · (|s| - 1)!`. -/
theorem mu_bot_top_finpartition {𝕜 : Type*} [Ring 𝕜] {s : Finset α} (hs : s.Nonempty) :
    mu 𝕜 (⊥ : Finpartition s) ⊤ = (-1 : 𝕜) ^ (#s - 1) * ((#s - 1).factorial : 𝕜) := by
  rw [← intCast_mu, mu_bot_top_finpartition_int hs]; simp

private lemma mu_pi_apply_aux {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, PartialOrder (β i)] [∀ i, LocallyFiniteOrder (β i)] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) : mu ℤ x y = ∏ i, mu ℤ (x i) (y i) := by
  classical
  let mkPi (f : ∀ i, IncidenceAlgebra ℤ (β i)) : IncidenceAlgebra ℤ (∀ i, β i) :=
    ⟨fun a b ↦ ∏ i, f i (a i) (b i), fun a b hab ↦ by
      obtain ⟨i, hi⟩ := not_forall.mp (mt Pi.le_def.mpr hab)
      exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)⟩
  have hmul : mkPi (fun i ↦ mu ℤ) * zeta ℤ = 1 := by
    ext a b _; simp only [mul_apply, one_apply, Pi.Icc_eq]
    have h1 : ∑ c ∈ Fintype.piFinset (fun i ↦ Icc (a i) (b i)),
        (mkPi fun i ↦ mu ℤ) a c * zeta ℤ c b = ∑ c ∈ Fintype.piFinset (fun i ↦ Icc (a i) (b i)),
          ∏ i, mu ℤ (a i) (c i) * zeta ℤ (c i) (b i) :=
      sum_congr rfl fun c hc ↦ by
        have hcb : ∀ i, c i ≤ b i := fun i ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp hc i)).2
        change (∏ i, mu ℤ (a i) (c i)) * zeta ℤ c b = _
        rw [zeta_of_le (Pi.le_def.mpr hcb), mul_one]
        exact prod_congr rfl fun i _ ↦ by rw [zeta_of_le (hcb i), mul_one]
    rw [h1, ← prod_univ_sum (t := fun i ↦ Icc (a i) (b i))
      (f := fun i c ↦ mu ℤ (a i) c * zeta ℤ c (b i))]
    have hfac (i : ι) : ∑ c ∈ Icc (a i) (b i), mu ℤ (a i) c * zeta ℤ c (b i) =
        if a i = b i then 1 else 0 :=
      (congrFun (DFunLike.congr_fun (mu_mul_zeta ℤ (β i)) (a i)) (b i)).trans (by simp)
    simp_rw [hfac]; split_ifs with hab
    · subst b; simp
    · obtain ⟨i, hi⟩ := not_forall.mp (mt funext hab)
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  exact (congrFun (DFunLike.congr_fun (left_inv_eq_right_inv hmul zeta_mul_mu) x) y).symm

/-- **Rota's Möbius function formula (integer form)**: for `P ≤ Q` in `Finpartition s`,
`μ(P, Q) = (-1)^(|P| - |Q|) · ∏_{B ∈ Q} (subpartCount P B - 1)!`. -/
theorem mu_finpartition_int {s : Finset α} (P Q : Finpartition s) (hPQ : P ≤ Q) :
    mu ℤ P Q = (-1 : ℤ) ^ (#P.parts - #Q.parts) *
      ∏ B ∈ Q.parts, ((P.subpartCount B - 1).factorial : ℤ) := by
  have h1 := (mu_subtype (𝕜 := ℤ) (s := Set.Icc P Q) ⟨P, le_rfl, hPQ⟩ ⟨Q, hPQ, le_rfl⟩).symm
  have h2 := (IccOrderIso hPQ).mu_map (𝕜 := ℤ) ⟨P, le_rfl, hPQ⟩ ⟨Q, hPQ, le_rfl⟩
  rw [IccOrderIso_left_endpoint, IccOrderIso_right_endpoint, mu_pi_apply_aux] at h2
  rw [h1, ← h2]; simp only [Pi.bot_apply, Pi.top_apply]
  have hprod : ∏ B : Q.parts, mu ℤ (⊥ : Finpartition (P.subparts B.val)) ⊤ =
      ∏ B ∈ Q.parts, ((-1 : ℤ) ^ (P.subpartCount B - 1) *
        ((P.subpartCount B - 1).factorial : ℤ)) := by
    rw [← prod_coe_sort Q.parts]
    exact prod_congr rfl fun B _ ↦
      mu_bot_top_finpartition_int (subparts_nonempty_of_le hPQ B.property)
  rw [hprod, prod_mul_distrib, prod_pow_eq_pow_sum, sum_subpartCount_sub_one_eq hPQ]

/-- **Rota's Möbius function formula (unital ring)**: arbitrary noncommutative ring `𝕜`. -/
theorem mu_finpartition_ring {𝕜 : Type*} [Ring 𝕜] {s : Finset α} (P Q : Finpartition s)
    (hPQ : P ≤ Q) : mu 𝕜 P Q = (-1 : 𝕜) ^ (#P.parts - #Q.parts) *
      ((∏ B ∈ Q.parts, (P.subpartCount B - 1).factorial : ℕ) : 𝕜) := by
  rw [← intCast_mu, mu_finpartition_int P Q hPQ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← Nat.cast_prod, Int.cast_natCast]

/-- **Rota's Möbius function formula (commutative ring)**: `μ_𝕜(P, Q)` over `[CommRing 𝕜]`. -/
theorem mu_finpartition {𝕜 : Type*} [CommRing 𝕜] {s : Finset α} (P Q : Finpartition s)
    (hPQ : P ≤ Q) : mu 𝕜 P Q = (-1 : 𝕜) ^ (#P.parts - #Q.parts) *
      ∏ B ∈ Q.parts, ((P.subpartCount B - 1).factorial : 𝕜) := by
  rw [mu_finpartition_ring P Q hPQ, Nat.cast_prod]

/-- Lower-endpoint specialization: `μ_𝕜(⊥, Q) = (-1)^(|s| - |Q|) · ∏_{B ∈ Q} (|B| - 1)!`. -/
theorem mu_bot_finpartition {𝕜 : Type*} [CommRing 𝕜] {s : Finset α} (Q : Finpartition s) :
    mu 𝕜 ⊥ Q = (-1 : 𝕜) ^ (#s - #Q.parts) * ∏ B ∈ Q.parts, ((#B - 1).factorial : 𝕜) := by
  rw [mu_finpartition ⊥ Q bot_le, card_bot]
  congr 1; exact prod_congr rfl fun B hB ↦ by rw [subpartCount_bot (Q.le hB)]

/-- Upper-endpoint specialization: for nonempty `s`, `μ_𝕜(P, ⊤) = (-1)^(|P| - 1) · (|P| - 1)!`. -/
theorem mu_top_finpartition {𝕜 : Type*} [Ring 𝕜] {s : Finset α} (hs : s.Nonempty)
    (P : Finpartition s) : mu 𝕜 P ⊤ = (-1 : 𝕜) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : 𝕜) :=
  by rw [mu_finpartition_ring P ⊤ le_top, parts_top hs.ne_empty, card_singleton, prod_singleton,
    subpartCount_self]

/-- For every comparable pair `P ≤ Q` in `Finpartition s`, the integer Möbius value is nonzero. -/
theorem mu_finpartition_int_ne_zero {s : Finset α} {P Q : Finpartition s} (hPQ : P ≤ Q) :
    mu ℤ P Q ≠ 0 := by
  rw [mu_finpartition_int P Q hPQ]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Every lower-interval integer Möbius value `μ(⊥, Q)` on `Finpartition s` is nonzero. -/
theorem mu_bot_finpartition_ne_zero {s : Finset α} (Q : Finpartition s) : mu ℤ ⊥ Q ≠ 0 :=
  mu_finpartition_int_ne_zero bot_le
end RotaFormula

/-! ### 8. Nontrivial witnesses -/

section Witnesses

/-- Explicit witness on `Fin 3`: `μ(⊥, ⊤) = (-1)^2 · 2! = 2`. -/
theorem mu_bot_top_fin_three :
    mu ℤ (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ = 2 := by
  rw [mu_bot_top_finpartition_int univ_nonempty]; norm_num [Nat.factorial]

/-- Explicit witness on `Fin 4`: `μ(⊥, ⊤) = (-1)^3 · 3! = -6`. -/
theorem mu_bot_top_fin_four :
    mu ℤ (⊥ : Finpartition (univ : Finset (Fin 4))) ⊤ = -6 := by
  rw [mu_bot_top_finpartition_int univ_nonempty]; norm_num [Nat.factorial]

/-- Explicit witness on `Fin 3` exhibiting incomparable partitions `P, Q` with `μ(P, Q) = 0`. -/
theorem exists_incomparable_mu_finpartition_eq_zero :
    ∃ P Q : Finpartition (univ : Finset (Fin 3)), ¬ P ≤ Q ∧ ¬ Q ≤ P ∧ mu ℤ P Q = 0 := by
  let P : Finpartition (univ : Finset (Fin 3)) := pairPartition univ 0 1 (by simp)
  let Q : Finpartition (univ : Finset (Fin 3)) := pairPartition univ 1 2 (by simp)
  have hPQ : ¬ P ≤ Q := fun h ↦ by
    have h0 : (1 : Fin 3) ∈ Q.part 0 := pairPartition_le_iff.mp h
    rw [part_pairPartition_of_notMem (mem_univ 0) (by decide)] at h0
    exact absurd h0 (by decide)
  have hQP : ¬ Q ≤ P := fun h ↦ by
    have h2 : (1 : Fin 3) ∈ P.part 2 := mem_part_comm.mp (pairPartition_le_iff.mp h)
    rw [part_pairPartition_of_notMem (mem_univ 2) (by decide)] at h2
    exact absurd h2 (by decide)
  exact ⟨P, Q, hPQ, hQP, apply_eq_zero_of_not_le hPQ _⟩
end Witnesses
end IncidenceAlgebra
