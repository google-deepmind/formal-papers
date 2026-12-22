/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SupClosed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Union-Closed Set Families, Simply Rooted Families, and Frankl's Conjecture

This module develops union-closed and simply rooted finite set families
(`PaperLib.Finset.IsUnionClosed`, `PaperLib.Finset.IsSimplyRooted`) over arbitrary ground types,
Balla–Bollobás–Eccles complementation duality
(`PaperLib.Finset.isSimplyRooted_iff_compl_isUnionClosed`), element frequencies
(`PaperLib.Finset.memberFreq`), abundant elements (`PaperLib.Finset.HasAbundantElement`), the
canonical open Frankl Union-Closed Sets Conjecture (`PaperLib.Finset.FranklUnionClosedFor`,
`PaperLib.Finset.FranklUnionClosedConjectureAt`, `PaperLib.Finset.FranklUnionClosedConjecture`),
equivalences under standard Lean axioms, and unconditional special cases and hypothesis-sharpness
counterexamples.

## Main definitions

* `PaperLib.Finset.IsUnionClosed`: finite union-closed set family
  (`SupClosed (ℱ : Set (Finset α))`).
* `PaperLib.Finset.IsSimplyRooted`: finite simply rooted set family
  (`∀ A ∈ ℱ, A.Nonempty → ∃ i ∈ A, [i, A] ⊆ ℱ`).
* `PaperLib.Finset.memberFreq`: member frequency `#(ℱ.filter (x ∈ ·))` of `x : α` in `ℱ`.
* `PaperLib.Finset.HasAbundantElement`: existence of `x ∈ ℱ.biUnion id` with
  `#ℱ ≤ 2 * memberFreq ℱ x`.
* `PaperLib.Finset.FranklUnionClosedFor`, `PaperLib.Finset.FranklUnionClosedConjectureAt`,
  `PaperLib.Finset.FranklUnionClosedConjecture`: pointwise, fixed-ambient-size, and global
  statements of Frankl's Union-Closed Sets Conjecture.

## Main results

* `PaperLib.Finset.IsUnionClosed.union_mem`, `PaperLib.Finset.isUnionClosed_empty`,
  `PaperLib.Finset.isUnionClosed_singleton`, `PaperLib.Finset.isUnionClosed_powerset`,
  `PaperLib.Finset.isUnionClosed_univ`, `PaperLib.Finset.IsUnionClosed.inter`,
  `PaperLib.Finset.IsUnionClosed.biUnion_mem`, `PaperLib.Finset.IsUnionClosed.sup_mem`,
  `PaperLib.Finset.IsUnionClosed.sup_mem_of_empty_mem`, `PaperLib.Finset.IsUnionClosed.erase_empty`,
  `PaperLib.Finset.IsUnionClosed.insert_empty`, `PaperLib.Finset.IsUnionClosed.filter_mem`,
  `PaperLib.Finset.IsUnionClosed.filter_notMem`, `PaperLib.Finset.IsUnionClosed.image_inter`,
  `PaperLib.Finset.IsUnionClosed.image_erase`, `PaperLib.Finset.IsUnionClosed.map`,
  `PaperLib.Finset.IsUnionClosed.mapEmbedding`, `PaperLib.Finset.isUnionClosed_image_map_iff`.
* `PaperLib.Finset.isSimplyRooted_empty`, `PaperLib.Finset.isSimplyRooted_singleton_empty`,
  `PaperLib.Finset.isSimplyRooted_univ`, `PaperLib.Finset.IsSimplyRooted.map`,
  `PaperLib.Finset.IsSimplyRooted.insert_empty`, `PaperLib.Finset.IsSimplyRooted.erase_empty`,
  `PaperLib.Finset.IsSimplyRooted.union`,
  `PaperLib.Finset.isSimplyRooted_iff_compl_isUnionClosed`,
  `PaperLib.Finset.isUnionClosed_iff_compl_isSimplyRooted`.
* `PaperLib.Finset.sum_memberFreq_eq_sum_card`,
  `PaperLib.Finset.HasAbundantElement.of_card_biUnion_mul_card_le`.
* `PaperLib.Finset.franklUnionClosedConjecture_iff_forall_type`,
  `PaperLib.Finset.franklUnionClosedConjecture_iff_forall_fintype`,
  `PaperLib.Finset.franklUnionClosedConjecture_iff_empty_notMem`,
  `PaperLib.Finset.franklUnionClosedConjecture_iff_forall_empty_notMem`,
  `PaperLib.Finset.franklUnionClosedConjectureAt_iff_infClosed`.
* `PaperLib.Finset.HasAbundantElement.of_singleton_mem`,
  `PaperLib.Finset.HasAbundantElement.of_card_eq_two_mem`,
  `PaperLib.Finset.franklUnionClosedFor_powerset`,
  `PaperLib.Finset.franklUnionClosedFor_of_card_le_four`,
  `PaperLib.Finset.franklUnionClosedConjectureAt_zero`,
  `PaperLib.Finset.franklUnionClosedConjectureAt_one`,
  `PaperLib.Finset.franklUnionClosedConjectureAt_two`,
  `PaperLib.Finset.franklUnionClosedConjectureAt_three`,
  `PaperLib.Finset.not_hasAbundantElement_empty`,
  `PaperLib.Finset.not_hasAbundantElement_singleton_empty`,
  `PaperLib.Finset.not_hasAbundantElement_singletons_fin_three`.

## References

* P. Frankl, "Extremal set systems", in *Handbook of Combinatorics*, Vol. 2, Elsevier, 1995,
  pp. 1293–1329.
* B. Poonen, "Union-closed families", *J. Combin. Theory Ser. A* **59** (1992), no. 2, 253–268,
  `doi:10.1016/0097-3165(92)90068-6`.
* I. Balla, B. Bollobás, and T. Eccles, "Union-closed families of sets", *J. Combin. Theory Ser. A*
  **120** (2013), no. 3, 531–544, `doi:10.1016/j.jcta.2012.10.005`.
* H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", *Graphs Combin.*
  **31** (2015), no. 6, 2043–2074, `doi:10.1007/s00373-014-1515-0`.
* S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, 2011,
  `doi:10.1007/978-3-642-17364-6`.
* D. Gerbner and B. Patkós, *Extremal Finite Set Theory*, Chapman and Hall/CRC, 2018,
  `doi:10.1201/9780429440809`.
* Samuel Ewing, G. Stacey Staples, *Zeon and Idem-Clifford Formulations of Hypergraph Problems*,
  arXiv:2201.05895 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Finset

section UnionClosed

variable {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)} {A B : Finset α}

/-- A finite set family `ℱ` is *union-closed* if `SupClosed (ℱ : Set (Finset α))`. -/
@[expose]
def IsUnionClosed (ℱ : Finset (Finset α)) : Prop := SupClosed (ℱ : Set (Finset α))

/-- Definitional expansion of `PaperLib.Finset.IsUnionClosed`. -/
theorem isUnionClosed_def (ℱ : Finset (Finset α)) :
    IsUnionClosed ℱ = SupClosed (ℱ : Set (Finset α)) := rfl

/-- Characterization of `PaperLib.Finset.IsUnionClosed` by closure under binary union. -/
@[grind =]
theorem isUnionClosed_iff : IsUnionClosed ℱ ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ := by
  simp [IsUnionClosed, SupClosed]

/-- Binary union closure for members of a union-closed family. -/
theorem IsUnionClosed.union_mem (hℱ : IsUnionClosed ℱ) (hA : A ∈ ℱ) (hB : B ∈ ℱ) : A ∪ B ∈ ℱ :=
  hℱ hA hB

/-- The empty set family is union-closed. -/
@[simp]
theorem isUnionClosed_empty : IsUnionClosed (∅ : Finset (Finset α)) := by
  simp [isUnionClosed_iff]

/-- Any singleton set family `{A}` is union-closed. -/
@[simp]
theorem isUnionClosed_singleton (A : Finset α) : IsUnionClosed ({A} : Finset (Finset α)) := by
  simp [isUnionClosed_iff]

/-- The powerset `S.powerset` of any finite set `S` is union-closed. -/
@[simp]
theorem isUnionClosed_powerset (S : Finset α) : IsUnionClosed S.powerset := by
  simp only [isUnionClosed_iff, mem_powerset]
  exact fun _ hA _ hB ↦ union_subset hA hB

/-- Over a finite type `α`, `Finset.univ` is union-closed. -/
@[simp]
theorem isUnionClosed_univ [Fintype α] : IsUnionClosed (Finset.univ : Finset (Finset α)) := by
  simp [isUnionClosed_iff]

/-- The intersection of two union-closed set families is union-closed. -/
theorem IsUnionClosed.inter (hℱ : IsUnionClosed ℱ) (h𝒢 : IsUnionClosed 𝒢) :
    IsUnionClosed (ℱ ∩ 𝒢) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rw [mem_inter] at hA hB ⊢
  exact ⟨hℱ.union_mem hA.1 hB.1, h𝒢.union_mem hA.2 hB.2⟩

/-- The union `𝒢.biUnion id` of any nonempty subfamily `𝒢 ⊆ ℱ` of a union-closed family `ℱ`
belongs to `ℱ`. -/
theorem IsUnionClosed.biUnion_mem (hℱ : IsUnionClosed ℱ) (h𝒢 : 𝒢.Nonempty) (hsub : 𝒢 ⊆ ℱ) :
    𝒢.biUnion id ∈ ℱ := by
  induction h𝒢 using Finset.Nonempty.cons_induction with
  | singleton C => simpa using hsub (mem_singleton_self C)
  | cons C ℋ _ _ ih =>
    rw [cons_eq_insert] at hsub ⊢
    rw [biUnion_insert, id_eq]
    exact hℱ.union_mem (hsub (mem_insert_self C ℋ)) (ih ((subset_insert C ℋ).trans hsub))

/-- The union support `ℱ.biUnion id` of a nonempty union-closed family `ℱ` belongs to `ℱ`. -/
theorem IsUnionClosed.biUnion_self_mem (hℱ : IsUnionClosed ℱ) (hne : ℱ.Nonempty) :
    ℱ.biUnion id ∈ ℱ :=
  hℱ.biUnion_mem hne Subset.rfl

/-- A union-closed family is closed under nonempty finite suprema indexed by any finset `s`. -/
theorem IsUnionClosed.sup_mem {ι : Type*} (hℱ : IsUnionClosed ℱ) {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Finset α} (hf : ∀ i ∈ s, f i ∈ ℱ) : s.sup f ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (mem_insert_self a ∅)
    · rw [sup_insert]
      exact hℱ.union_mem (hf a (mem_insert_self a t))
        (ih ht fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- A union-closed family containing `∅` is closed under arbitrary finite suprema. -/
theorem IsUnionClosed.sup_mem_of_empty_mem {ι : Type*} (hℱ : IsUnionClosed ℱ)
    (hempty : (∅ : Finset α) ∈ ℱ) {s : Finset ι} {f : ι → Finset α} (hf : ∀ i ∈ s, f i ∈ ℱ) :
    s.sup f ∈ ℱ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hempty
  · exact hℱ.sup_mem hs hf

/-- Erasing `∅` from a union-closed family preserves union-closure. -/
theorem IsUnionClosed.erase_empty (hℱ : IsUnionClosed ℱ) : IsUnionClosed (ℱ.erase ∅) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rw [mem_erase] at hA hB ⊢
  exact ⟨fun h ↦ hA.1 (union_eq_empty.mp h).1, hℱ.union_mem hA.2 hB.2⟩

/-- Inserting `∅` into a union-closed family preserves union-closure. -/
theorem IsUnionClosed.insert_empty (hℱ : IsUnionClosed ℱ) : IsUnionClosed (insert ∅ ℱ) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rcases mem_insert.mp hA with rfl | hA
  · simpa using hB
  · rcases mem_insert.mp hB with rfl | hB
    · simpa using mem_insert_of_mem hA
    · exact mem_insert_of_mem (hℱ.union_mem hA hB)

/-- Inserting `∅` preserves and reflects union-closure. -/
theorem isUnionClosed_insert_empty : IsUnionClosed (insert ∅ ℱ) ↔ IsUnionClosed ℱ := by
  refine ⟨fun h ↦ ?_, IsUnionClosed.insert_empty⟩
  by_cases hemp : ∅ ∈ ℱ
  · rwa [insert_eq_of_mem hemp] at h
  · simpa [erase_insert hemp] using h.erase_empty

/-- For a union-closed family `ℱ`, the element star `{A ∈ ℱ | x ∈ A}` is union-closed. -/
theorem IsUnionClosed.filter_mem (hℱ : IsUnionClosed ℱ) (x : α) :
    IsUnionClosed (ℱ.filter (x ∈ ·)) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rw [mem_filter] at hA hB ⊢
  exact ⟨hℱ.union_mem hA.1 hB.1, mem_union_left B hA.2⟩

/-- For a union-closed family `ℱ`, the avoidance subfamily `{A ∈ ℱ | x ∉ A}` is union-closed. -/
theorem IsUnionClosed.filter_notMem (hℱ : IsUnionClosed ℱ) (x : α) :
    IsUnionClosed (ℱ.filter (x ∉ ·)) := by
  rw [isUnionClosed_iff]
  intro A hA B hB
  rw [mem_filter] at hA hB ⊢
  exact ⟨hℱ.union_mem hA.1 hB.1, fun hx ↦ (mem_union.mp hx).elim hA.2 hB.2⟩

/-- Tracing a union-closed family `ℱ` onto a finite set `S` preserves union-closure. -/
theorem IsUnionClosed.image_inter (hℱ : IsUnionClosed ℱ) (S : Finset α) :
    IsUnionClosed (ℱ.image (· ∩ S)) := by
  rw [isUnionClosed_iff]
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  rw [← union_inter_distrib_right]
  exact mem_image_of_mem _ (hℱ.union_mem hA hB)

/-- Deleting an element `x` from every member of a union-closed family preserves union-closure. -/
theorem IsUnionClosed.image_erase (hℱ : IsUnionClosed ℱ) (x : α) :
    IsUnionClosed (ℱ.image (·.erase x)) := by
  rw [isUnionClosed_iff]
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  rw [← erase_union_distrib]
  exact mem_image_of_mem _ (hℱ.union_mem hA hB)

/-- Transporting a union-closed family along an embedding `e : α ↪ β` preserves union-closure. -/
theorem IsUnionClosed.map {β : Type*} [DecidableEq β] (hℱ : IsUnionClosed ℱ) (e : α ↪ β) :
    IsUnionClosed (ℱ.image (Finset.map e)) := by
  rw [isUnionClosed_iff]
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  rw [← map_union]
  exact mem_image_of_mem _ (hℱ.union_mem hA hB)

/-- Transporting a union-closed family along `Finset.mapEmbedding` preserves union-closure. -/
theorem IsUnionClosed.mapEmbedding {β : Type*} [DecidableEq β] (f : α ↪ β)
    (hℱ : IsUnionClosed ℱ) : IsUnionClosed (ℱ.map (Finset.mapEmbedding f).toEmbedding) := by
  rw [isUnionClosed_iff]
  intro X hX Y hY
  rw [mem_map] at hX hY ⊢
  obtain ⟨A, hAℱ, rfl⟩ := hX
  obtain ⟨B, hBℱ, rfl⟩ := hY
  refine ⟨A ∪ B, hℱ.union_mem hAℱ hBℱ, ?_⟩
  ext x
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map, mem_union]
  exact ⟨by rintro ⟨a, ha | ha, rfl⟩ <;> [left; right] <;> exact ⟨a, ha, rfl⟩,
    fun h ↦ h.elim (fun ⟨a, ha, hax⟩ ↦ ⟨a, Or.inl ha, hax⟩)
      fun ⟨b, hb, hbx⟩ ↦ ⟨b, Or.inr hb, hbx⟩⟩

/-- Injective ground-set transport preserves and reflects union-closure. -/
theorem isUnionClosed_image_map_iff {β : Type*} [DecidableEq β] (e : α ↪ β) :
    IsUnionClosed (ℱ.image (Finset.map e)) ↔ IsUnionClosed ℱ := by
  refine ⟨fun h ↦ isUnionClosed_iff.mpr fun A hA B hB ↦ ?_, fun h ↦ h.map e⟩
  have hmem := h.union_mem (mem_image_of_mem (Finset.map e) hA)
    (mem_image_of_mem (Finset.map e) hB)
  rw [← map_union, mem_image] at hmem
  obtain ⟨C, hC, hEq⟩ := hmem
  rwa [Finset.map_injective e hEq] at hC

end UnionClosed

section SimplyRooted

section SimplyRootedCore

variable {α : Type*}

/-- A finite family of finite sets `ℱ : Finset (Finset α)` is **simply rooted**
(Balla–Bollobás–Eccles, 2013) if for every nonempty member `A ∈ ℱ`, there exists an element
`i ∈ A` such that the entire interval `[i, A] = {C | {i} ⊆ C ∧ C ⊆ A}` lies in `ℱ`. -/
@[expose]
def IsSimplyRooted (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃A : Finset α⦄, A ∈ ℱ → A.Nonempty → ∃ i ∈ A, ∀ ⦃C : Finset α⦄, {i} ⊆ C → C ⊆ A → C ∈ ℱ

/-- Definitional expansion of `PaperLib.Finset.IsSimplyRooted`. -/
theorem isSimplyRooted_def (ℱ : Finset (Finset α)) :
    IsSimplyRooted ℱ =
      (∀ ⦃A : Finset α⦄, A ∈ ℱ → A.Nonempty →
        ∃ i ∈ A, ∀ ⦃C : Finset α⦄, {i} ⊆ C → C ⊆ A → C ∈ ℱ) := rfl

/-- Characterization of `PaperLib.Finset.IsSimplyRooted` via element containment
`i ∈ C ∧ C ⊆ A`. -/
theorem isSimplyRooted_iff {ℱ : Finset (Finset α)} :
    IsSimplyRooted ℱ ↔
      ∀ A ∈ ℱ, A.Nonempty → ∃ i ∈ A, ∀ C, i ∈ C → C ⊆ A → C ∈ ℱ := by
  simp only [isSimplyRooted_def, singleton_subset_iff]

/-- The empty family `∅` is vacuously simply rooted. -/
@[simp]
theorem isSimplyRooted_empty : IsSimplyRooted (∅ : Finset (Finset α)) :=
  fun _ hA _ ↦ (notMem_empty _ hA).elim

/-- The singleton family `{∅}` is vacuously simply rooted. -/
@[simp]
theorem isSimplyRooted_singleton_empty :
    IsSimplyRooted ({(∅ : Finset α)} : Finset (Finset α)) :=
  fun _ hA hAne ↦ absurd (mem_singleton.mp hA ▸ hAne) Finset.not_nonempty_empty

/-- Over a finite type `α`, the full power set `Finset.univ` is simply rooted. -/
@[simp]
theorem isSimplyRooted_univ [Fintype α] : IsSimplyRooted (Finset.univ : Finset (Finset α)) :=
  fun _ _ ⟨i, hiA⟩ ↦ ⟨i, hiA, fun _ _ _ ↦ mem_univ _⟩

/-- Mapping a family along an injective embedding preserves simply rootedness. -/
theorem IsSimplyRooted.map {β : Type*} (f : α ↪ β) {ℱ : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) : IsSimplyRooted (ℱ.map (Finset.mapEmbedding f).toEmbedding) := by
  classical
  intro B hB hBne
  rw [mem_map] at hB
  obtain ⟨A, hAℱ, rfl⟩ := hB
  have hAne : A.Nonempty := by
    obtain ⟨y, hy⟩ := hBne
    rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  obtain ⟨i, hiA, hroot⟩ := hℱ hAℱ hAne
  refine ⟨f i, ?_, fun C hiC hCA ↦ ?_⟩
  · simp [hiA]
  · rw [mem_map]
    have hCsub : C ⊆ A.map f := hCA
    let C₀ : Finset α := C.preimage f f.injective.injOn
    have hC₀_map : C₀.map f = C := by
      ext y
      simp only [C₀, mem_map, mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hyC
        have hyA : y ∈ A.map f := hCsub hyC
        rw [mem_map] at hyA
        obtain ⟨a, _, rfl⟩ := hyA
        exact ⟨a, hyC, rfl⟩
    refine ⟨C₀, hroot ?_ ?_, ?_⟩
    · rw [singleton_subset_iff, mem_preimage]
      exact singleton_subset_iff.mp hiC
    · intro x hx
      have hfx : f x ∈ A.map f := hCsub (mem_preimage.mp hx)
      rw [mem_map] at hfx
      obtain ⟨a, ha, haeq⟩ := hfx
      exact f.injective haeq ▸ ha
    · simpa [Finset.mapEmbedding_apply] using hC₀_map

end SimplyRootedCore

section SimplyRootedDuality

variable {α : Type*} [DecidableEq α]

/-- Inserting `∅` into a simply rooted family preserves simply rootedness. -/
theorem IsSimplyRooted.insert_empty {ℱ : Finset (Finset α)} (hℱ : IsSimplyRooted ℱ) :
    IsSimplyRooted (insert (∅ : Finset α) ℱ) := by
  intro A hA hAne
  rcases mem_insert.mp hA with rfl | hA'
  · exact absurd hAne Finset.not_nonempty_empty
  · obtain ⟨i, hiA, hroot⟩ := hℱ hA' hAne
    exact ⟨i, hiA, fun C hiC hCA ↦ mem_insert_of_mem (hroot hiC hCA)⟩

/-- Erasing `∅` from a simply rooted family preserves simply rootedness. -/
theorem IsSimplyRooted.erase_empty {ℱ : Finset (Finset α)} (hℱ : IsSimplyRooted ℱ) :
    IsSimplyRooted (ℱ.erase (∅ : Finset α)) := by
  intro A hA hAne
  obtain ⟨i, hiA, hroot⟩ := hℱ (mem_of_mem_erase hA) hAne
  refine ⟨i, hiA, fun C hiC hCA ↦ mem_erase_of_ne_of_mem ?_ (hroot hiC hCA)⟩
  intro hC
  have hi : i ∈ (∅ : Finset α) := hC ▸ singleton_subset_iff.mp hiC
  exact notMem_empty i hi

/-- The union of two simply rooted families is simply rooted. -/
theorem IsSimplyRooted.union {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : IsSimplyRooted ℱ) (h𝒢 : IsSimplyRooted 𝒢) : IsSimplyRooted (ℱ ∪ 𝒢) := by
  intro A hA hAne
  rcases mem_union.mp hA with hAℱ | hA𝒢
  · obtain ⟨i, hiA, hroot⟩ := hℱ hAℱ hAne
    exact ⟨i, hiA, fun _ hiC hCA ↦ mem_union_left _ (hroot hiC hCA)⟩
  · obtain ⟨i, hiA, hroot⟩ := h𝒢 hA𝒢 hAne
    exact ⟨i, hiA, fun _ hiC hCA ↦ mem_union_right _ (hroot hiC hCA)⟩

/-- **Balla–Bollobás–Eccles complementation duality (2013)**: on a finite ground type `α`, a
family `ℱ` is simply rooted if and only if its complement `Finset.univ \ ℱ` is union-closed. -/
theorem isSimplyRooted_iff_compl_isUnionClosed [Fintype α] (ℱ : Finset (Finset α)) :
    IsSimplyRooted ℱ ↔ IsUnionClosed (Finset.univ \ ℱ) := by
  constructor
  · intro hℱ
    rw [isUnionClosed_iff]
    intro A hA B hB
    rw [mem_sdiff] at hA hB ⊢
    refine ⟨mem_univ _, fun hAB ↦ ?_⟩
    rcases (A ∪ B).eq_empty_or_nonempty with h_empty | h_ne
    · have hAe : A = ∅ := subset_empty.mp (h_empty ▸ subset_union_left)
      exact hA.2 (hAe ▸ h_empty ▸ hAB)
    · obtain ⟨i, hiAB, hroot⟩ := hℱ hAB h_ne
      rcases mem_union.mp hiAB with hiA | hiB
      · exact hA.2 (hroot (singleton_subset_iff.mpr hiA) subset_union_left)
      · exact hB.2 (hroot (singleton_subset_iff.mpr hiB) subset_union_right)
  · intro hcomp A hA hAne
    by_contra hnot
    simp only [not_exists, not_and, not_forall] at hnot
    have hmem : ∀ i ∈ A, ∃ C ∈ Finset.univ \ ℱ, i ∈ C ∧ C ⊆ A := by
      intro i hiA
      obtain ⟨C, hiC, hCA, hCnF⟩ := hnot i hiA
      exact ⟨C, mem_sdiff.mpr ⟨mem_univ C, hCnF⟩, singleton_subset_iff.mp hiC, hCA⟩
    choose C hC_compl hiC hCA using hmem
    have hsup_eq : A.attach.sup (fun i ↦ C i.val i.property) = A := by
      apply Subset.antisymm
      · exact Finset.sup_le fun i _ ↦ hCA i.val i.property
      · intro x hx
        exact mem_sup.mpr ⟨⟨x, hx⟩, mem_attach A ⟨x, hx⟩, hiC x hx⟩
    have hattach_ne : A.attach.Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      exact ⟨⟨a, ha⟩, mem_attach A ⟨a, ha⟩⟩
    have hsup_compl : A.attach.sup (fun i ↦ C i.val i.property) ∈ Finset.univ \ ℱ :=
      hcomp.sup_mem hattach_ne fun i _ ↦ hC_compl i.val i.property
    rw [hsup_eq, mem_sdiff] at hsup_compl
    exact hsup_compl.2 hA

/-- **Dual Balla–Bollobás–Eccles equivalence**: on a finite ground type `α`, a family `ℱ` is
union-closed if and only if its complement `Finset.univ \ ℱ` is simply rooted. -/
theorem isUnionClosed_iff_compl_isSimplyRooted [Fintype α] (ℱ : Finset (Finset α)) :
    IsUnionClosed ℱ ↔ IsSimplyRooted (Finset.univ \ ℱ) := by
  rw [isSimplyRooted_iff_compl_isUnionClosed, Finset.sdiff_sdiff_eq_self (subset_univ ℱ)]

end SimplyRootedDuality

end SimplyRooted

section MemberFreq

variable {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}

/-- The *member frequency* (degree) of `x : α` in `ℱ`, counting members `A ∈ ℱ` with `x ∈ A`. -/
@[expose]
def memberFreq (ℱ : Finset (Finset α)) (x : α) : ℕ := #(ℱ.filter (x ∈ ·))

/-- Definitional expansion of `PaperLib.Finset.memberFreq`. -/
theorem memberFreq_def (ℱ : Finset (Finset α)) (x : α) :
    memberFreq ℱ x = #(ℱ.filter (x ∈ ·)) := rfl

@[simp]
theorem memberFreq_empty (x : α) : memberFreq (∅ : Finset (Finset α)) x = 0 := rfl

/-- Every element appears in at most `#ℱ` members of `ℱ`. -/
theorem memberFreq_le_card (ℱ : Finset (Finset α)) (x : α) : memberFreq ℱ x ≤ #ℱ :=
  card_filter_le ℱ _

/-- An element has positive frequency in `ℱ` if and only if it belongs to `ℱ.biUnion id`. -/
theorem memberFreq_pos_iff {x : α} : 0 < memberFreq ℱ x ↔ x ∈ ℱ.biUnion id := by
  simp [memberFreq_def, card_pos, Finset.Nonempty]

/-- An element has frequency `0` in `ℱ` if and only if it lies outside `ℱ.biUnion id`. -/
theorem memberFreq_eq_zero_iff {x : α} : memberFreq ℱ x = 0 ↔ x ∉ ℱ.biUnion id := by
  simp [memberFreq_def, filter_eq_empty_iff]

/-- Any element outside `ℱ.biUnion id` has member frequency `0` in `ℱ`. -/
theorem memberFreq_eq_zero_of_notMem_biUnion {x : α} (hx : x ∉ ℱ.biUnion id) :
    memberFreq ℱ x = 0 :=
  memberFreq_eq_zero_iff.mpr hx

/-- Any element of positive member frequency in `ℱ` belongs to `ℱ.biUnion id`. -/
theorem mem_biUnion_of_memberFreq_pos {x : α} (hx : 0 < memberFreq ℱ x) : x ∈ ℱ.biUnion id :=
  memberFreq_pos_iff.mp hx

/-- **First-Moment Incidence Identity**: summing member frequencies over `ℱ.biUnion id` equals
`∑ A ∈ ℱ, #A`. -/
theorem sum_memberFreq_eq_sum_card (ℱ : Finset (Finset α)) :
    ∑ x ∈ ℱ.biUnion id, memberFreq ℱ x = ∑ A ∈ ℱ, #A := by
  simp_rw [memberFreq_def, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [← card_filter]
  congr 1
  ext x
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun hx ↦ mem_biUnion.mpr ⟨A, hA, hx⟩

@[simp]
theorem memberFreq_erase_empty (ℱ : Finset (Finset α)) (x : α) :
    memberFreq (ℱ.erase ∅) x = memberFreq ℱ x := by
  rw [memberFreq_def, memberFreq_def]
  congr 1
  ext A
  simp only [mem_filter, mem_erase]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨ne_empty_of_mem h.2, h.1⟩, h.2⟩⟩

@[simp]
theorem memberFreq_insert_empty (ℱ : Finset (Finset α)) (x : α) :
    memberFreq (insert ∅ ℱ) x = memberFreq ℱ x := by
  by_cases hemp : ∅ ∈ ℱ
  · rw [insert_eq_of_mem hemp]
  · rw [← memberFreq_erase_empty (insert ∅ ℱ) x, erase_insert hemp]

@[simp]
theorem memberFreq_image_map {β : Type*} [DecidableEq β] (ℱ : Finset (Finset α)) (e : α ↪ β)
    (x : α) : memberFreq (ℱ.image (Finset.map e)) (e x) = memberFreq ℱ x := by
  rw [memberFreq_def, memberFreq_def]
  have hfilter : (ℱ.image (Finset.map e)).filter (e x ∈ ·) =
      (ℱ.filter (x ∈ ·)).image (Finset.map e) := by
    ext B
    simp only [mem_filter, mem_image]
    exact ⟨fun ⟨⟨A, hA, hAB⟩, hxB⟩ ↦ ⟨A, ⟨hA, (mem_map' e).mp (hAB ▸ hxB)⟩, hAB⟩,
      fun ⟨A, ⟨hA, hxA⟩, hAB⟩ ↦ ⟨⟨A, hA, hAB⟩, hAB ▸ mem_map_of_mem e hxA⟩⟩
  rw [hfilter, card_image_of_injective _ (Finset.map_injective e)]

/-- A set family `ℱ` *has an abundant element* if some `x ∈ ℱ.biUnion id` satisfies
`#ℱ ≤ 2 * memberFreq ℱ x`. -/
@[expose]
def HasAbundantElement (ℱ : Finset (Finset α)) : Prop :=
  ∃ x ∈ ℱ.biUnion id, #ℱ ≤ 2 * memberFreq ℱ x

/-- Definitional expansion of `PaperLib.Finset.HasAbundantElement`. -/
theorem hasAbundantElement_def (ℱ : Finset (Finset α)) :
    HasAbundantElement ℱ = (∃ x ∈ ℱ.biUnion id, #ℱ ≤ 2 * memberFreq ℱ x) := rfl

/-- Unfolding equivalence for `PaperLib.Finset.HasAbundantElement`. -/
theorem hasAbundantElement_iff :
    HasAbundantElement ℱ ↔ ∃ x ∈ ℱ.biUnion id, #ℱ ≤ 2 * memberFreq ℱ x := Iff.rfl

/-- For nonempty `ℱ`, `HasAbundantElement ℱ` is equivalent to
`∃ x : α, #ℱ ≤ 2 * memberFreq ℱ x`. -/
theorem hasAbundantElement_iff_exists (hℱ : ℱ.Nonempty) :
    HasAbundantElement ℱ ↔ ∃ x : α, #ℱ ≤ 2 * memberFreq ℱ x := by
  refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_, hx⟩⟩
  have hpos : 0 < #ℱ := card_pos.mpr hℱ
  exact mem_biUnion_of_memberFreq_pos (by omega)

/-- Real-valued half-density characterization of `PaperLib.Finset.HasAbundantElement`. -/
theorem hasAbundantElement_iff_real :
    HasAbundantElement ℱ ↔ ∃ x ∈ ℱ.biUnion id, (#ℱ : ℝ) / 2 ≤ (memberFreq ℱ x : ℝ) := by
  rw [hasAbundantElement_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (#ℱ : ℝ) ≤ 2 * (memberFreq ℱ x : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (#ℱ : ℝ) ≤ (2 * memberFreq ℱ x : ℕ) := by push_cast; linarith
    exact_mod_cast h'

@[simp]
theorem hasAbundantElement_map_iff {β : Type*} [DecidableEq β] (e : α ↪ β) :
    HasAbundantElement (ℱ.image (Finset.map e)) ↔ HasAbundantElement ℱ := by
  have hcard : #(ℱ.image (Finset.map e)) = #ℱ :=
    card_image_of_injective ℱ (Finset.map_injective e)
  have hbi : (ℱ.image (Finset.map e)).biUnion id = (ℱ.biUnion id).map e := by
    ext y
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
      obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact ⟨A.map e, ⟨A, hA, rfl⟩, mem_map_of_mem e hxA⟩
  simp only [hasAbundantElement_iff, hcard, hbi, mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hle⟩; exact ⟨x, hx, by simpa using hle⟩
  · rintro ⟨x, hx, hle⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simpa using hle⟩

/-- **First-Moment Pigeonhole Criterion**: if `ℱ.biUnion id` is nonempty and
`#(ℱ.biUnion id) * #ℱ ≤ 2 * ∑ A ∈ ℱ, #A`, then `ℱ` has an abundant element. -/
theorem HasAbundantElement.of_card_biUnion_mul_card_le (hne : (ℱ.biUnion id).Nonempty)
    (havg : #(ℱ.biUnion id) * #ℱ ≤ 2 * ∑ A ∈ ℱ, #A) : HasAbundantElement ℱ := by
  refine Finset.exists_le_of_sum_le hne ?_
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_memberFreq_eq_sum_card]
  exact havg

end MemberFreq

section ConjectureDefs

/-- Pointwise **Frankl Union-Closed Property** for a finite set family `ℱ`: if `ℱ` is union-closed
and contains at least one nonempty set, then `ℱ` has an abundant element. -/
@[expose]
def FranklUnionClosedFor {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) → HasAbundantElement ℱ

/-- Definitional expansion of `PaperLib.Finset.FranklUnionClosedFor`. -/
theorem franklUnionClosedFor_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    FranklUnionClosedFor ℱ =
      (IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) → HasAbundantElement ℱ) := rfl

/-- Unfolding equivalence for `PaperLib.Finset.FranklUnionClosedFor`. -/
theorem franklUnionClosedFor_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    FranklUnionClosedFor ℱ ↔
      (IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) → HasAbundantElement ℱ) := Iff.rfl

/-- Characterization of `PaperLib.Finset.FranklUnionClosedFor` using `ℱ.Nonempty`, `ℱ ≠ {∅}`,
and `#(ℱ.filter (i ∈ ·))`. -/
theorem franklUnionClosedFor_iff_ne_singleton_empty {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    FranklUnionClosedFor ℱ ↔
      (IsUnionClosed ℱ → ℱ.Nonempty → ℱ ≠ {(∅ : Finset α)} →
        ∃ i : α, #ℱ ≤ 2 * #(ℱ.filter (fun A ↦ i ∈ A))) := by
  have hne_iff : (∃ A ∈ ℱ, A.Nonempty) ↔ (ℱ.Nonempty ∧ ℱ ≠ {(∅ : Finset α)}) := by
    constructor
    · rintro ⟨A, hA, hAne⟩
      refine ⟨⟨A, hA⟩, fun heq ↦ ?_⟩
      rw [heq, mem_singleton] at hA
      exact hAne.ne_empty hA
    · rintro ⟨⟨B, hB⟩, hnot⟩
      by_contra h
      push Not at h
      apply hnot
      ext A
      simp only [mem_singleton]
      exact ⟨fun hA ↦ h A hA, fun hA ↦ hA ▸ (h B hB) ▸ hB⟩
  constructor
  · intro h huc hne hnot
    obtain ⟨x, _, hx⟩ := h huc (hne_iff.mpr ⟨hne, hnot⟩)
    exact ⟨x, by simpa [memberFreq_def] using hx⟩
  · intro h huc hmem
    obtain ⟨hne, hnot⟩ := hne_iff.mp hmem
    obtain ⟨x, hx⟩ := h huc hne hnot
    exact (hasAbundantElement_iff_exists hne).mpr ⟨x, by simpa [memberFreq_def] using hx⟩

/-- Real-valued half-cardinality characterization of `PaperLib.Finset.FranklUnionClosedFor`. -/
theorem franklUnionClosedFor_iff_real {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    FranklUnionClosedFor ℱ ↔
      (IsUnionClosed ℱ → ℱ.Nonempty → ℱ ≠ {(∅ : Finset α)} →
        ∃ i : α, (#ℱ : ℝ) / 2 ≤ ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ)) := by
  rw [franklUnionClosedFor_iff_ne_singleton_empty]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    exists_congr fun i ↦ ?_
  constructor <;> intro h
  · have h' : (#ℱ : ℝ) ≤ 2 * ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (#ℱ : ℝ) ≤ 2 * ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) := by linarith
    exact_mod_cast h'

/-- **Frankl's Union-Closed Sets Conjecture** at ambient size `n : ℕ`. -/
@[expose]
def FranklUnionClosedConjectureAt (n : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n)), FranklUnionClosedFor ℱ

/-- Definitional expansion of `PaperLib.Finset.FranklUnionClosedConjectureAt`. -/
theorem franklUnionClosedConjectureAt_def (n : ℕ) :
    FranklUnionClosedConjectureAt n =
      (∀ ℱ : Finset (Finset (Fin n)), FranklUnionClosedFor ℱ) := rfl

/-- Unfolding equivalence for `PaperLib.Finset.FranklUnionClosedConjectureAt`. -/
theorem franklUnionClosedConjectureAt_iff (n : ℕ) :
    FranklUnionClosedConjectureAt n ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) → HasAbundantElement ℱ := Iff.rfl

/-- **Frankl's Union-Closed Sets Conjecture** (Frankl, 1979): `FranklUnionClosedConjectureAt n`
holds for every `n : ℕ`. -/
@[expose]
def FranklUnionClosedConjecture : Prop := ∀ n : ℕ, FranklUnionClosedConjectureAt n

/-- Definitional expansion of `PaperLib.Finset.FranklUnionClosedConjecture`. -/
theorem franklUnionClosedConjecture_def :
    FranklUnionClosedConjecture = (∀ n : ℕ, FranklUnionClosedConjectureAt n) := rfl

/-- Unfolding equivalence for `PaperLib.Finset.FranklUnionClosedConjecture`. -/
theorem franklUnionClosedConjecture_iff :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) → HasAbundantElement ℱ := Iff.rfl

/-- Equivalence of `PaperLib.Finset.FranklUnionClosedConjecture` with the
`ℱ.Nonempty` / `ℱ ≠ {∅}` formulation on `Fin n`. -/
theorem franklUnionClosedConjecture_iff_ne_singleton_empty :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → ℱ.Nonempty → ℱ ≠ {(∅ : Finset (Fin n))} →
          ∃ i : Fin n, #ℱ ≤ 2 * #(ℱ.filter (fun A ↦ i ∈ A)) := by
  simp only [FranklUnionClosedConjecture, FranklUnionClosedConjectureAt,
    franklUnionClosedFor_iff_ne_singleton_empty]

end ConjectureDefs

section Equivalences

private lemma franklUnionClosedFor_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℱ : Finset (Finset α)} (e : α ↪ β) :
    FranklUnionClosedFor (ℱ.image (Finset.map e)) ↔ FranklUnionClosedFor ℱ := by
  have hne_iff : (∃ B ∈ ℱ.image (Finset.map e), B.Nonempty) ↔ ∃ A ∈ ℱ, A.Nonempty := by
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hne⟩; exact ⟨A, hA, map_nonempty.mp hne⟩
    · rintro ⟨A, hA, hne⟩; exact ⟨A.map e, ⟨A, hA, rfl⟩, map_nonempty.mpr hne⟩
  simp only [franklUnionClosedFor_iff, isUnionClosed_image_map_iff e, hne_iff,
    hasAbundantElement_map_iff e]

/-- `FranklUnionClosedConjectureAt` is antitone in the ambient ground-set size. -/
theorem franklUnionClosedConjectureAt_mono {m n : ℕ} (hmn : m ≤ n)
    (hn : FranklUnionClosedConjectureAt n) : FranklUnionClosedConjectureAt m := fun ℱ ↦
  (franklUnionClosedFor_image_map_iff (ℱ := ℱ) (Fin.castLEEmb hmn)).mp (hn _)

/-- Equivalence between `FranklUnionClosedConjectureAt n` on `Fin n` and on any `n`-element type.
-/
theorem franklUnionClosedConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : Fintype.card α = n) :
    FranklUnionClosedConjectureAt n ↔ ∀ ℱ : Finset (Finset α), FranklUnionClosedFor ℱ := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  exact ⟨fun h ℱ ↦ (franklUnionClosedFor_image_map_iff (ℱ := ℱ) e.toEmbedding).mp (h _),
    fun h ℱ ↦ (franklUnionClosedFor_image_map_iff (ℱ := ℱ) e.symm.toEmbedding).mp (h _)⟩

private lemma exists_fin_family_image_map_eq {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ∃ (n : ℕ) (j : Fin n ↪ α) (ℱ' : Finset (Finset (Fin n))), ℱ'.image (Finset.map j) = ℱ := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin (Fintype.card ↥U) := Fintype.equivFin ↥U
  let j : Fin (Fintype.card ↥U) ↪ α :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let g : Finset α → Finset (Fin (Fintype.card ↥U)) := fun A ↦ univ.filter (fun i ↦ j i ∈ A)
  refine ⟨Fintype.card ↥U, j, ℱ.image g, ?_⟩
  have hmap : ∀ A ∈ ℱ, (g A).map j = A := fun A hA ↦ by
    ext x
    simp only [g, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, hi, rfl⟩; exact hi
    · exact fun hxA ↦ ⟨e ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩⟩, by simpa [j] using hxA, by simp [j]⟩
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; rw [hmap B hB]; exact hB
  · exact fun hA ↦ ⟨g A, ⟨A, hA, rfl⟩, hmap A hA⟩

/-- **Universe-Polymorphic Ground-Set Equivalence**: `FranklUnionClosedConjecture` holds if and
only if `FranklUnionClosedFor ℱ` holds for every `ℱ : Finset (Finset α)` over `α : Type u`. -/
theorem franklUnionClosedConjecture_iff_forall_type.{u} :
    FranklUnionClosedConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)), FranklUnionClosedFor ℱ := by
  refine ⟨fun h {α} _ ℱ ↦ ?_, fun h n ℱ ↦
    (franklUnionClosedFor_image_map_iff (ℱ := ℱ) (Equiv.ulift.{u}.symm.toEmbedding)).mp (h _)⟩
  obtain ⟨n, j, ℱ', hℱ'⟩ := exists_fin_family_image_map_eq ℱ
  rw [← hℱ', franklUnionClosedFor_image_map_iff]
  exact h n ℱ'

/-- Equivalence of `PaperLib.Finset.FranklUnionClosedConjecture` with quantification over all
finite ground types `α : Type u`. -/
theorem franklUnionClosedConjecture_iff_forall_fintype.{u} :
    FranklUnionClosedConjecture ↔
      ∀ (α : Type u) [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)),
        FranklUnionClosedFor ℱ := by
  refine ⟨fun h α _ _ ℱ ↦ franklUnionClosedConjecture_iff_forall_type.mp h ℱ, fun h n ℱ ↦ ?_⟩
  exact (franklUnionClosedFor_image_map_iff (ℱ := ℱ)
    (Equiv.ulift.{u}.symm.toEmbedding)).mp (h (ULift.{u} (Fin n)) _)

/-- Conditional elimination of `FranklUnionClosedConjecture` over an arbitrary ground type `α`. -/
theorem FranklUnionClosedConjecture.hasAbundantElement {α : Type*} [DecidableEq α]
    (hconj : FranklUnionClosedConjecture) {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) : HasAbundantElement ℱ :=
  franklUnionClosedConjecture_iff_forall_type.mp hconj ℱ huc hne

section DeletedTensorSquare

variable {α : Type*} [DecidableEq α]

private def pairSet (p : Finset α × Finset α) : Finset (α × Bool) :=
  p.1 ×ˢ {false} ∪ p.2 ×ˢ {true}

private lemma pairSet_injective : Function.Injective (pairSet (α := α)) := by
  rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h
  refine Prod.ext (ext fun x ↦ ?_) (ext fun x ↦ ?_)
  · simpa [pairSet] using congrArg ((x, false) ∈ ·) h
  · simpa [pairSet] using congrArg ((x, true) ∈ ·) h

private lemma pairSet_union (p q : Finset α × Finset α) :
    pairSet p ∪ pairSet q = pairSet (p.1 ∪ q.1, p.2 ∪ q.2) := by
  ext ⟨x, b⟩
  cases b <;> simp [pairSet]

private lemma hasAbundantElement_of_empty_notMem_prod_bool
    (h_no_empty : ∀ 𝒢 : Finset (Finset (α × Bool)),
      IsUnionClosed 𝒢 → 𝒢.Nonempty → ∅ ∉ 𝒢 → HasAbundantElement 𝒢)
    {ℱ : Finset (Finset α)} (huc : IsUnionClosed ℱ) (hemp : ∅ ∈ ℱ)
    (hne : ∃ A ∈ ℱ, A.Nonempty) : HasAbundantElement ℱ := by
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  have hm2 : 2 ≤ #ℱ := one_lt_card.mpr ⟨A₀, hA₀, ∅, hemp, hA₀ne.ne_empty⟩
  let P : Finset (Finset α × Finset α) := (ℱ ×ˢ ℱ).erase (∅, ∅)
  let ℱ₂ : Finset (Finset (α × Bool)) := P.image pairSet
  have hℱ₂_uc : IsUnionClosed ℱ₂ := by
    rw [isUnionClosed_iff]
    intro S hS T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hT
    rw [pairSet_union]
    obtain ⟨hp_ne, hp_mem⟩ := mem_erase.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp_mem
    obtain ⟨hq1, hq2⟩ := mem_product.mp (mem_of_mem_erase hq)
    refine mem_image_of_mem _ (mem_erase.mpr ⟨fun hEq ↦ hp_ne ?_,
      mem_product.mpr ⟨huc.union_mem hp1 hq1, huc.union_mem hp2 hq2⟩⟩)
    exact Prod.ext (union_eq_empty.mp (Prod.mk.inj hEq).1).1
      (union_eq_empty.mp (Prod.mk.inj hEq).2).1
  have hℱ₂_ne : ℱ₂.Nonempty := ⟨pairSet (A₀, ∅), mem_image_of_mem _ (mem_erase.mpr
    ⟨fun h ↦ hA₀ne.ne_empty (Prod.mk.inj h).1, mem_product.mpr ⟨hA₀, hemp⟩⟩)⟩
  have hℱ₂_no_empty : ∅ ∉ ℱ₂ := by
    have hp0 : pairSet ((∅, ∅) : Finset α × Finset α) = ∅ := by simp [pairSet]
    rw [← hp0, mem_image]
    rintro ⟨p, hp, hpEq⟩
    exact (mem_erase.mp hp).1 (pairSet_injective hpEq)
  have hℱ₂_card : #ℱ₂ = #ℱ ^ 2 - 1 := by
    rw [card_image_of_injective _ pairSet_injective,
      card_erase_of_mem (mem_product.mpr ⟨hemp, hemp⟩), card_product, sq]
  have hℱ₂_freq : ∀ (x : α) (b : Bool), memberFreq ℱ₂ (x, b) = memberFreq ℱ x * #ℱ :=
      fun x b ↦ by
    have hfilter_img : ℱ₂.filter ((x, b) ∈ ·) =
        ((ℱ ×ˢ ℱ).filter (fun p ↦ (x, b) ∈ pairSet p)).image pairSet := by
      ext S
      simp only [ℱ₂, P, mem_filter, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨p, ⟨_, hp⟩, rfl⟩, hx⟩; exact ⟨p, ⟨hp, hx⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hx⟩, rfl⟩
        exact ⟨⟨p, ⟨fun h ↦ by simp [h, pairSet] at hx, hp⟩, rfl⟩, hx⟩
    rw [memberFreq_def, hfilter_img, card_image_of_injective _ pairSet_injective]
    cases b
    · have hprod : (ℱ ×ˢ ℱ).filter (fun p ↦ (x, false) ∈ pairSet p) =
          (ℱ.filter (x ∈ ·)) ×ˢ ℱ := by ext ⟨_, _⟩; simp [pairSet, and_right_comm]
      rw [hprod, card_product, memberFreq_def]
    · have hprod : (ℱ ×ˢ ℱ).filter (fun p ↦ (x, true) ∈ pairSet p) =
          ℱ ×ˢ (ℱ.filter (x ∈ ·)) := by ext ⟨_, _⟩; simp [pairSet, ← and_assoc]
      rw [hprod, card_product, mul_comm, memberFreq_def]
  obtain ⟨⟨x, b⟩, _, hle⟩ := h_no_empty ℱ₂ hℱ₂_uc hℱ₂_ne hℱ₂_no_empty
  rw [hℱ₂_card, hℱ₂_freq] at hle
  refine (hasAbundantElement_iff_exists ⟨A₀, hA₀⟩).mpr ⟨x, ?_⟩
  by_contra! hlt
  have hmul : (2 * memberFreq ℱ x + 1) * #ℱ ≤ #ℱ * #ℱ := Nat.mul_le_mul_right #ℱ (by omega)
  rw [add_mul, mul_assoc 2, one_mul, ← sq] at hmul
  omega

end DeletedTensorSquare

/-- **Reduction to `∅`-Free Families on `Fin n`**: `FranklUnionClosedConjecture` is equivalent to
the `∅`-free nonempty case on `Fin n`. -/
theorem franklUnionClosedConjecture_iff_empty_notMem :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → ℱ.Nonempty → ∅ ∉ ℱ → HasAbundantElement ℱ := by
  refine ⟨fun h n ℱ huc ⟨A, hA⟩ hemp ↦ h n ℱ huc ⟨A, hA, ne_empty_iff_nonempty.mp fun h0 ↦
    hemp (h0 ▸ hA)⟩, fun h ↦ ?_⟩
  have h_type : ∀ {β : Type} [DecidableEq β] (𝒢 : Finset (Finset β)),
      IsUnionClosed 𝒢 → 𝒢.Nonempty → ∅ ∉ 𝒢 → HasAbundantElement 𝒢 := fun 𝒢 huc hne hemp ↦ by
    obtain ⟨n, j, 𝒢', h𝒢'⟩ := exists_fin_family_image_map_eq 𝒢
    rw [← h𝒢'] at huc hne hemp ⊢
    rw [hasAbundantElement_map_iff]
    refine h n 𝒢' ((isUnionClosed_image_map_iff j).mp huc) hne.of_image fun h0 ↦ hemp ?_
    simpa using mem_image_of_mem (Finset.map j) h0
  intro n ℱ huc hne
  by_cases hemp : ∅ ∈ ℱ
  · exact hasAbundantElement_of_empty_notMem_prod_bool (fun 𝒢 ↦ h_type 𝒢) huc hemp hne
  · obtain ⟨A, hA, _⟩ := hne
    exact h n ℱ huc ⟨A, hA⟩ hemp

/-- **Universe-Polymorphic `∅`-Free Equivalence**: `FranklUnionClosedConjecture` holds if and only
if every nonempty union-closed family `ℱ : Finset (Finset α)` (`α : Type u`) with `∅ ∉ ℱ` has an
abundant element. -/
theorem franklUnionClosedConjecture_iff_forall_empty_notMem.{u} :
    FranklUnionClosedConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)),
        IsUnionClosed ℱ → ℱ.Nonempty → ∅ ∉ ℱ → HasAbundantElement ℱ := by
  refine ⟨fun h {α} _ ℱ huc ⟨A, hA⟩ hemp ↦
    h.hasAbundantElement huc ⟨A, hA, ne_empty_iff_nonempty.mp fun h0 ↦ hemp (h0 ▸ hA)⟩,
    fun h ↦ franklUnionClosedConjecture_iff_empty_notMem.mpr fun n ℱ huc hne hemp ↦ ?_⟩
  let e : Fin n ↪ ULift.{u} (Fin n) := Equiv.ulift.symm.toEmbedding
  refine (hasAbundantElement_map_iff e).mp (h (ℱ.image (Finset.map e)) (huc.map e)
    (hne.image _) fun h0 ↦ ?_)
  obtain ⟨B, hB, hBeq⟩ := mem_image.mp h0
  exact hemp ((map_eq_empty.mp hBeq) ▸ hB)

private lemma memberFreq_image_compl_add {α : Type*} [Fintype α] [DecidableEq α]
    (𝒢 : Finset (Finset α)) (x : α) : memberFreq (𝒢.image compl) x + memberFreq 𝒢 x = #𝒢 := by
  have hfilter : (𝒢.image compl).filter (x ∈ ·) = (𝒢.filter (x ∉ ·)).image compl := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hx⟩; exact ⟨B, ⟨hB, mem_compl.mp hx⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hx⟩, rfl⟩; exact ⟨⟨B, hB, rfl⟩, mem_compl.mpr hx⟩
  rw [memberFreq_def, hfilter, card_image_of_injective _ compl_involutive.injective,
    memberFreq_def, add_comm, card_filter_add_card_filter_not]

/-- **Intersection-Closed Duality on `Fin n`**: `FranklUnionClosedConjectureAt n` is equivalent via
`Finset.compl` to existence of an element of frequency at most `#𝒢 / 2` in every `InfClosed` family
`𝒢` on `Fin n` containing a proper subset `B ≠ univ`. -/
theorem franklUnionClosedConjectureAt_iff_infClosed (n : ℕ) :
    FranklUnionClosedConjectureAt n ↔
      ∀ 𝒢 : Finset (Finset (Fin n)),
        InfClosed (𝒢 : Set (Finset (Fin n))) →
          (∃ B ∈ 𝒢, B ≠ univ) → ∃ x : Fin n, 2 * memberFreq 𝒢 x ≤ #𝒢 := by
  refine ⟨fun h 𝒢 hinf ⟨B₀, hB₀, hB₀ne⟩ ↦ ?_, fun h ℱ huc ⟨A₀, hA₀, hA₀ne⟩ ↦ ?_⟩
  · have hℱ_uc : IsUnionClosed (𝒢.image compl) := by
      rw [isUnionClosed_iff]
      intro A₁ hA₁ A₂ hA₂
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hA₁
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hA₂
      rw [← compl_inter]
      exact mem_image_of_mem _ (hinf hB₁ hB₂)
    have hℱ_ne : ∃ A ∈ 𝒢.image compl, A.Nonempty := ⟨B₀ᶜ, mem_image_of_mem _ hB₀,
      ne_empty_iff_nonempty.mp fun h0 ↦ hB₀ne (by rw [← compl_compl B₀, h0, compl_empty])⟩
    obtain ⟨x, _, hx⟩ := h (𝒢.image compl) hℱ_uc hℱ_ne
    rw [card_image_of_injective _ compl_involutive.injective] at hx
    have hsum := memberFreq_image_compl_add 𝒢 x
    exact ⟨x, by omega⟩
  · let 𝒢 : Finset (Finset (Fin n)) := ℱ.image compl
    have h𝒢_inf : InfClosed (𝒢 : Set (Finset (Fin n))) := by
      intro B₁ hB₁ B₂ hB₂
      obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
      change A₁ᶜ ∩ A₂ᶜ ∈ 𝒢
      rw [← compl_union]
      exact mem_image_of_mem _ (huc.union_mem hA₁ hA₂)
    have h𝒢_ne : ∃ B ∈ 𝒢, B ≠ univ := ⟨A₀ᶜ, mem_image_of_mem _ hA₀,
      fun hu ↦ hA₀ne.ne_empty (by rw [← compl_compl A₀, hu, compl_univ])⟩
    obtain ⟨x, hx⟩ := h 𝒢 h𝒢_inf h𝒢_ne
    have hcard : #𝒢 = #ℱ := card_image_of_injective _ compl_involutive.injective
    have hsum : memberFreq 𝒢 x + memberFreq ℱ x = #ℱ := memberFreq_image_compl_add ℱ x
    exact (hasAbundantElement_iff_exists ⟨A₀, hA₀⟩).mpr ⟨x, by omega⟩

/-- Global intersection-closed duality characterization of `FranklUnionClosedConjecture`. -/
theorem franklUnionClosedConjecture_iff_infClosed :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (𝒢 : Finset (Finset (Fin n))),
        InfClosed (𝒢 : Set (Finset (Fin n))) →
          (∃ B ∈ 𝒢, B ≠ univ) → ∃ x : Fin n, 2 * memberFreq 𝒢 x ≤ #𝒢 :=
  forall_congr' franklUnionClosedConjectureAt_iff_infClosed

end Equivalences

section SpecialCases

variable {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}

/-- If a union-closed family `ℱ` contains `{x}`, then `#ℱ ≤ 2 * memberFreq ℱ x`. -/
theorem card_le_two_mul_memberFreq_of_singleton_mem {x : α} (hx : {x} ∈ ℱ)
    (huc : IsUnionClosed ℱ) : #ℱ ≤ 2 * memberFreq ℱ x := by
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := (x ∈ ·))
  have hinj : #(ℱ.filter (x ∉ ·)) ≤ #(ℱ.filter (x ∈ ·)) := by
    refine card_le_card_of_injOn (insert x) (fun A hA ↦ ?_) (fun A hA B hB hEq ↦ ?_)
    · rw [mem_coe, mem_filter] at hA ⊢
      rw [← singleton_union]
      exact ⟨huc.union_mem hx hA.1, mem_union_left A (mem_singleton_self x)⟩
    · rw [mem_coe, mem_filter] at hA hB
      simpa [erase_insert hA.2, erase_insert hB.2] using congrArg (·.erase x) hEq
  rw [memberFreq_def]
  omega

/-- If a union-closed family `ℱ` contains a singleton `{x}`, then `ℱ` has an abundant element. -/
theorem HasAbundantElement.of_singleton_mem {x : α} (hx : {x} ∈ ℱ) (huc : IsUnionClosed ℱ) :
    HasAbundantElement ℱ :=
  ⟨x, mem_biUnion.mpr ⟨{x}, hx, mem_singleton_self x⟩,
    card_le_two_mul_memberFreq_of_singleton_mem hx huc⟩

/-- For every nonempty finite set `S`, its powerset `S.powerset` has an abundant element. -/
theorem hasAbundantElement_powerset {S : Finset α} (hS : S.Nonempty) :
    HasAbundantElement S.powerset := by
  obtain ⟨x, hx⟩ := hS
  exact HasAbundantElement.of_singleton_mem
    (mem_powerset.mpr (singleton_subset_iff.mpr hx)) (isUnionClosed_powerset S)

/-- Unconditional attainment: `FranklUnionClosedFor S.powerset` holds for every finite set
`S : Finset α`. -/
theorem franklUnionClosedFor_powerset (S : Finset α) : FranklUnionClosedFor S.powerset := by
  intro _ ⟨A, hA, x, hxA⟩
  exact hasAbundantElement_powerset ⟨x, mem_powerset.mp hA hxA⟩

/-- If a union-closed family `ℱ` contains `{x, y}`, then
`#ℱ ≤ memberFreq ℱ x + memberFreq ℱ y`. -/
theorem card_le_memberFreq_add_memberFreq_of_pair_mem {x y : α}
    (hpair : {x, y} ∈ ℱ) (huc : IsUnionClosed ℱ) :
    #ℱ ≤ memberFreq ℱ x + memberFreq ℱ y := by
  let P : Finset α := {x, y}
  have hpt : ∀ B : Finset α,
      (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) + (if Disjoint B P then 1 else 0) =
        1 + (if P ⊆ B then 1 else 0) := fun B ↦ by
    have hdisj : Disjoint B P ↔ x ∉ B ∧ y ∉ B := by
      simp [P, disjoint_insert_right, disjoint_singleton_right]
    have hsub : P ⊆ B ↔ x ∈ B ∧ y ∈ B := by simp [P, insert_subset_iff]
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> simp [hdisj, hsub, hxB, hyB]
  have hsum := sum_congr (s₁ := ℱ) rfl fun B _ ↦ hpt B
  simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one] at hsum
  have hinj : #(ℱ.filter (Disjoint · P)) ≤ #(ℱ.filter (P ⊆ ·)) := by
    refine card_le_card_of_injOn (· ∪ P) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
    · rw [mem_coe, mem_filter] at hB ⊢
      exact ⟨huc.union_mem hB.1 hpair, subset_union_right⟩
    · rw [mem_coe, mem_filter] at hB₁ hB₂
      simpa [union_sdiff_cancel_right hB₁.2, union_sdiff_cancel_right hB₂.2] using
        congrArg (· \ P) hEq
  rw [memberFreq_def, memberFreq_def]
  omega

/-- If a union-closed family `ℱ` contains `A ∈ ℱ` with `#A = 2`, then `ℱ` has an abundant
element. -/
theorem HasAbundantElement.of_card_eq_two_mem {A : Finset α} (hA : A ∈ ℱ) (hcard : #A = 2)
    (huc : IsUnionClosed ℱ) : HasAbundantElement ℱ := by
  obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp hcard
  have hsum := card_le_memberFreq_add_memberFreq_of_pair_mem hA huc
  rcases (by omega : #ℱ ≤ 2 * memberFreq ℱ x ∨ #ℱ ≤ 2 * memberFreq ℱ y) with hx | hy
  · exact ⟨x, mem_biUnion.mpr ⟨{x, y}, hA, mem_insert_self x {y}⟩, hx⟩
  · exact ⟨y, mem_biUnion.mpr ⟨{x, y}, hA, mem_insert_of_mem (mem_singleton_self y)⟩, hy⟩

/-- Every union-closed family `ℱ` of cardinality at most `4` satisfies `FranklUnionClosedFor ℱ`. -/
theorem franklUnionClosedFor_of_card_le_four (hcard : #ℱ ≤ 4) : FranklUnionClosedFor ℱ := by
  intro huc ⟨A, hA, x, hxA⟩
  by_cases hle2 : #ℱ ≤ 2
  · have h1 : 1 ≤ memberFreq ℱ x := card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hxA⟩⟩
    exact ⟨x, mem_biUnion.mpr ⟨A, hA, hxA⟩, by omega⟩
  · let U : Finset α := ℱ.biUnion id
    have hU : U ∈ ℱ := huc.biUnion_self_mem ⟨A, hA⟩
    have hcard_eraseU : #(ℱ.erase U) + 1 = #ℱ := card_erase_add_one hU
    have hpos : 0 < #((ℱ.erase U).erase ∅) := by
      by_cases hemp : ∅ ∈ ℱ.erase U
      · have h2 := card_erase_add_one hemp; omega
      · rw [erase_eq_of_notMem hemp]; omega
    obtain ⟨B, hB⟩ := card_pos.mp hpos
    obtain ⟨hB0, hBU, hBℱ⟩ : B ≠ ∅ ∧ B ≠ U ∧ B ∈ ℱ := by simpa [mem_erase, and_assoc] using hB
    obtain ⟨y, hyB⟩ := ne_empty_iff_nonempty.mp hB0
    have hyU : y ∈ U := mem_biUnion.mpr ⟨B, hBℱ, hyB⟩
    have h2 : 2 ≤ memberFreq ℱ y :=
      one_lt_card.mpr ⟨B, mem_filter.mpr ⟨hBℱ, hyB⟩, U, mem_filter.mpr ⟨hU, hyU⟩, hBU⟩
    exact ⟨y, hyU, by omega⟩

/-- Every union-closed family `ℱ` of cardinality at most `3` satisfies `FranklUnionClosedFor ℱ`. -/
theorem franklUnionClosedFor_of_card_le_three (hcard : #ℱ ≤ 3) : FranklUnionClosedFor ℱ :=
  franklUnionClosedFor_of_card_le_four (by omega)

/-- Every union-closed family `ℱ` of cardinality at most `2` satisfies `FranklUnionClosedFor ℱ`. -/
theorem franklUnionClosedFor_of_card_le_two (hcard : #ℱ ≤ 2) : FranklUnionClosedFor ℱ :=
  franklUnionClosedFor_of_card_le_four (by omega)

end SpecialCases

section SmallGroundSetsAndSharpness

/-- Unconditional validity of Frankl's Union-Closed Sets Conjecture on `Fin 0`. -/
theorem franklUnionClosedConjectureAt_zero : FranklUnionClosedConjectureAt 0 := by
  rintro ℱ _ ⟨_, _, x, _⟩
  exact Fin.elim0 x

/-- Unconditional validity of Frankl's Union-Closed Sets Conjecture on `Fin 1`. -/
theorem franklUnionClosedConjectureAt_one : FranklUnionClosedConjectureAt 1 := by
  intro ℱ huc ⟨A, hA, x, hx⟩
  have hA_eq : A = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ ↦ Subsingleton.elim y x⟩
  exact HasAbundantElement.of_singleton_mem (hA_eq ▸ hA) huc

/-- Unconditional validity of Frankl's Union-Closed Sets Conjecture on `Fin 2`. -/
theorem franklUnionClosedConjectureAt_two : FranklUnionClosedConjectureAt 2 := by
  intro ℱ huc ⟨A, hA, hAne⟩
  have hpos : 1 ≤ #A := card_pos.mpr hAne
  have hle : #A ≤ 2 := by simpa using card_le_univ A
  rcases (by omega : #A = 1 ∨ #A = 2) with h1 | h2
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; exact HasAbundantElement.of_singleton_mem hA huc
  · exact HasAbundantElement.of_card_eq_two_mem hA h2 huc

/-- Unconditional validity of Frankl's Union-Closed Sets Conjecture on `Fin 3`. -/
theorem franklUnionClosedConjectureAt_three : FranklUnionClosedConjectureAt 3 := by
  intro ℱ huc hne
  by_cases h12 : ∃ B ∈ ℱ, #B = 1 ∨ #B = 2
  · obtain ⟨B, hB, h1 | h2⟩ := h12
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; exact HasAbundantElement.of_singleton_mem hB huc
    · exact HasAbundantElement.of_card_eq_two_mem hB h2 huc
  · push Not at h12
    have hsub : ℱ ⊆ {∅, univ} := fun B hB ↦ by
      have hle : #B ≤ 3 := by simpa using card_le_univ B
      obtain ⟨hne1, hne2⟩ := h12 B hB
      rcases (by omega : #B = 0 ∨ #B = 3) with h0 | h3
      · simp [card_eq_zero.mp h0]
      · simp [eq_univ_of_card B (by simpa using h3)]
    have hcard : #ℱ ≤ 2 := (card_le_card hsub).trans (card_insert_le ∅ {univ})
    exact franklUnionClosedFor_of_card_le_three (by omega) huc hne

/-- Unconditional validity of `FranklUnionClosedConjectureAt n` for every `n ≤ 3`. -/
theorem franklUnionClosedConjectureAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    FranklUnionClosedConjectureAt n :=
  franklUnionClosedConjectureAt_mono hn franklUnionClosedConjectureAt_three

/-- **Sharpness Witness (`ℱ = ∅`)**: the empty family admits no abundant element. -/
@[simp]
theorem not_hasAbundantElement_empty {α : Type*} [DecidableEq α] :
    ¬ HasAbundantElement (∅ : Finset (Finset α)) := by
  simp [hasAbundantElement_iff]

/-- **Sharpness Witness (`ℱ = {∅}`)**: the family `{∅}` admits no abundant element. -/
@[simp]
theorem not_hasAbundantElement_singleton_empty {α : Type*} [DecidableEq α] :
    ¬ HasAbundantElement ({∅} : Finset (Finset α)) := by
  simp [hasAbundantElement_iff]

/-- **Sharpness Witness (`ℱ = {∅}` on `Fin 1`)**: no `i : Fin 1` satisfies the half-frequency
inequality in `{∅}`. -/
theorem not_exists_card_le_two_mul_filter_singleton_empty :
    ¬ ∃ i : Fin 1, ({(∅ : Finset (Fin 1))} : Finset (Finset (Fin 1))).card ≤
      2 * (({(∅ : Finset (Fin 1))} : Finset (Finset (Fin 1))).filter (fun A ↦ i ∈ A)).card := by
  rintro ⟨i, hi⟩
  have hcard1 : ({(∅ : Finset (Fin 1))} : Finset (Finset (Fin 1))).card = 1 := card_singleton ∅
  have hfilt : (({(∅ : Finset (Fin 1))} : Finset (Finset (Fin 1))).filter (fun A ↦ i ∈ A)) = ∅ := by
    ext A
    simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
    intro hA
    subst hA
    exact notMem_empty i
  rw [hcard1, hfilt, card_empty, mul_zero] at hi
  omega

/-- The singleton family `{{0}, {1}, {2}}` on `Fin 3` is not union-closed. -/
theorem not_isUnionClosed_singletons_fin_three :
    ¬ IsUnionClosed ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) := by
  rw [isUnionClosed_iff]
  decide

/-- **Sharpness Witness (`ℱ = {{0}, {1}, {2}}` on `Fin 3`)**: the family of singletons on `Fin 3`
is nonempty and `∅`-free, yet (failing union-closure) admits no abundant element. -/
theorem not_hasAbundantElement_singletons_fin_three :
    ¬ HasAbundantElement ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) := by
  rw [hasAbundantElement_iff]
  simp only [memberFreq_def]
  decide

/-- **Sharpness Witness (`ℱ = {{0}, {1}, {2}}` on `Fin 3`)**: explicit non-union-closed family
distinct from `{∅}` with every element appearing in fewer than half (`1 < 3/2`) of its sets. -/
theorem exists_not_isUnionClosed_card_lt_two_mul_filter :
    ∃ ℱ : Finset (Finset (Fin 3)), ℱ.Nonempty ∧ ℱ ≠ {(∅ : Finset (Fin 3))} ∧
      ¬ IsUnionClosed ℱ ∧ ∀ i : Fin 3, 2 * (ℱ.filter (fun A ↦ i ∈ A)).card < ℱ.card := by
  let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}
  refine ⟨ℱ, ⟨({0} : Finset (Fin 3)), by decide⟩, by decide,
    not_isUnionClosed_singletons_fin_three, fun i ↦ ?_⟩
  fin_cases i <;> decide

end SmallGroundSetsAndSharpness

end PaperLib.Finset
