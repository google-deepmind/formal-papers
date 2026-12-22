/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import Mathlib.Combinatorics.Matroid.Minor.Order

import Mathlib.Tactic.TautoSet

/-!
# Base-Orderable and Strongly Base-Orderable Matroids

Develops base-orderable (`Matroid.IsBaseOrderable`) and strongly base-orderable
(`Matroid.IsStronglyBaseOrderable`) matroids on `Matroid α` at full generality: `Equiv`
characterizations, complement exchange, implication to base-orderability, automatic intersection
fixation on `B₁ ∩ B₂`, isomorphism invariance, direct sums (`Matroid.sum`,
`Matroid.disjointSum`, `Matroid.disjointSigma`), unconditional duality and minor permanence,
canonical classes (unique-base, loopy, free, uniform, partition), and the graphic counterexample
`M(K₄)`.

## Main declarations

- `Matroid.IsBaseOrderable`, `Matroid.IsStronglyBaseOrderable`,
  `Matroid.isBaseOrderable_iff_equiv`, `Matroid.isStronglyBaseOrderable_iff_equiv`.
- `Matroid.IsStronglyBaseOrderable.exists_bijOn_compl`,
  `Matroid.IsStronglyBaseOrderable.isBaseOrderable`,
  `Matroid.IsBaseOrderable.exists_bijOn_id_inter`,
  `Matroid.IsStronglyBaseOrderable.exists_bijOn_id_inter`.
- `Matroid.Iso.isBaseOrderable_iff`, `Matroid.IsIso.isBaseOrderable_iff`,
  `Matroid.Iso.isStronglyBaseOrderable_iff`, `Matroid.IsIso.isStronglyBaseOrderable_iff`.
- `Matroid.IsStronglyBaseOrderable.sum`, `Matroid.IsStronglyBaseOrderable.disjointSum`,
  `Matroid.IsStronglyBaseOrderable.disjointSigma`, `Matroid.IsBaseOrderable.sum`,
  `Matroid.IsBaseOrderable.disjointSum`, `Matroid.IsBaseOrderable.disjointSigma`.
- `Matroid.IsStronglyBaseOrderable.dual`, `Matroid.IsStronglyBaseOrderable.contract`,
  `Matroid.IsStronglyBaseOrderable.restrict`, `Matroid.IsStronglyBaseOrderable.delete`,
  `Matroid.IsStronglyBaseOrderable.minor`.
- `Matroid.uniqueBaseOn_isStronglyBaseOrderable`, `Matroid.loopyOn_isStronglyBaseOrderable`,
  `Matroid.freeOn_isStronglyBaseOrderable`, `Matroid.unifOn_isStronglyBaseOrderable`,
  `Matroid.unif_isStronglyBaseOrderable`, `Matroid.partitionMatroid_isStronglyBaseOrderable`.
- `Matroid.not_isBaseOrderable_cycleMatroid_completeFour`,
  `Matroid.not_isStronglyBaseOrderable_cycleMatroid_completeFour`.

## References

* Bence Garami, *A note on the list chromatic number of two matroids*, arXiv:2610.07318 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Set.Notation
open scoped Graph Matroid

namespace Matroid

/-! ### 1. Definitions and Basic API -/

section Basic

variable {α : Type*} {M : Matroid α} {B₁ B₂ : Set α}

/-- A matroid `M` is *base-orderable* if for every pair of bases `B₁, B₂`, there is a bijection
`φ` from `B₁` onto `B₂` such that `insert (φ x) (B₁ \ {x})` and `insert x (B₂ \ {φ x})` are
bases for every `x ∈ B₁`. -/
def IsBaseOrderable (M : Matroid α) : Prop :=
  ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧
    ∀ x ∈ B₁, M.IsBase (insert (φ x) (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {φ x}))

/-- Unfolded equality form of `Matroid.IsBaseOrderable`. -/
lemma isBaseOrderable_def (M : Matroid α) : M.IsBaseOrderable =
    (∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧
      ∀ x ∈ B₁, M.IsBase (insert (φ x) (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {φ x}))) := rfl

/-- Characterization of `Matroid.IsBaseOrderable`. -/
lemma isBaseOrderable_iff (M : Matroid α) : M.IsBaseOrderable ↔
    ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧
      ∀ x ∈ B₁, M.IsBase (insert (φ x) (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {φ x})) := Iff.rfl

/-- A matroid `M` is *strongly base-orderable* if for every pair of bases `B₁, B₂`, there is a
bijection `φ` from `B₁` onto `B₂` such that `(B₁ \ X) ∪ φ '' X` is a base for all `X ⊆ B₁`. -/
def IsStronglyBaseOrderable (M : Matroid α) : Prop :=
  ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X)

/-- Unfolded equality form of `Matroid.IsStronglyBaseOrderable`. -/
lemma isStronglyBaseOrderable_def (M : Matroid α) : M.IsStronglyBaseOrderable =
    (∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
      ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X)) := rfl

/-- Characterization of `Matroid.IsStronglyBaseOrderable`. -/
lemma isStronglyBaseOrderable_iff (M : Matroid α) : M.IsStronglyBaseOrderable ↔
    ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
      ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X) := Iff.rfl

private noncomputable def extendEquiv (S : Set α) {T : Set α} (ψ : S ≃ T) : α → α := by
  classical exact fun a ↦ if ha : a ∈ S then (ψ ⟨a, ha⟩ : α) else a

private lemma extendEquiv_apply {S T : Set α} (ψ : S ≃ T) {x : α} (hx : x ∈ S) :
    extendEquiv S ψ x = (ψ ⟨x, hx⟩ : α) := by simp [extendEquiv, hx]

private lemma extendEquiv_bijOn {S T : Set α} (ψ : S ≃ T) : Set.BijOn (extendEquiv S ψ) S T :=
  ⟨fun _ ha ↦ (extendEquiv_apply ψ ha).symm ▸ (ψ ⟨_, ha⟩).property,
    fun _ ha _ hb hab ↦ by
      rw [extendEquiv_apply ψ ha, extendEquiv_apply ψ hb] at hab
      exact congrArg Subtype.val (ψ.injective (Subtype.ext hab)),
    fun b hb ↦ ⟨(ψ.symm ⟨b, hb⟩).val, (ψ.symm ⟨b, hb⟩).property, (extendEquiv_apply ψ _).trans
      (congrArg Subtype.val (ψ.apply_symm_apply ⟨b, hb⟩))⟩⟩

private lemma extendEquiv_sdiff_bijOn {B₁ B₂ : Set α} (ψ : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁)) :
    Set.BijOn (extendEquiv (B₁ \ B₂) ψ) B₁ B₂ ∧
      ∀ z ∈ B₁ ∩ B₂, extendEquiv (B₁ \ B₂) ψ z = z := by
  have h0 := extendEquiv_bijOn ψ
  have hid : ∀ z ∈ B₁ ∩ B₂, extendEquiv (B₁ \ B₂) ψ z = z := fun z ⟨_, hz2⟩ ↦ by
    simp [extendEquiv, show z ∉ B₁ \ B₂ from fun h ↦ h.2 hz2]
  refine ⟨⟨fun a ha ↦ (em (a ∈ B₂)).elim (fun h ↦ (hid a ⟨ha, h⟩).symm ▸ h)
      (fun h ↦ (h0.mapsTo ⟨ha, h⟩).1), fun a ha b hb hab ↦ ?_, fun b hb ↦ ?_⟩, hid⟩
  · by_cases ha2 : a ∈ B₂ <;> by_cases hb2 : b ∈ B₂
    · rwa [hid a ⟨ha, ha2⟩, hid b ⟨hb, hb2⟩] at hab
    · rw [hid a ⟨ha, ha2⟩] at hab; exact False.elim ((h0.mapsTo ⟨hb, hb2⟩).2 (hab ▸ ha))
    · rw [hid b ⟨hb, hb2⟩] at hab; exact False.elim ((h0.mapsTo ⟨ha, ha2⟩).2 (hab.symm ▸ hb))
    · exact h0.injOn ⟨ha, ha2⟩ ⟨hb, hb2⟩ hab
  · exact (em (b ∈ B₁)).elim (fun h ↦ ⟨b, h, hid b ⟨h, hb⟩⟩)
      (fun h ↦ let ⟨a, ha, e⟩ := h0.surjOn ⟨hb, h⟩; ⟨a, ha.1, e⟩)

/-- Characterization of `Matroid.IsBaseOrderable` in terms of bundled equivalences `B₁ ≃ B₂`. -/
theorem isBaseOrderable_iff_equiv (M : Matroid α) :
    M.IsBaseOrderable ↔ ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
      ∃ φ : B₁ ≃ B₂, ∀ x : B₁, M.IsBase (insert (φ x : α) (B₁ \ {(x : α)})) ∧
        M.IsBase (insert (x : α) (B₂ \ {(φ x : α)})) := by
  refine ⟨fun hM _ _ hB₁ hB₂ ↦
      let ⟨φ, hbij, hex⟩ := hM hB₁ hB₂; ⟨hbij.equiv φ, fun x ↦ hex x.val x.property⟩,
    fun hM _ _ hB₁ hB₂ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hM hB₁ hB₂
  exact ⟨extendEquiv _ ψ, extendEquiv_bijOn ψ, fun x hx ↦ by
    simpa [extendEquiv_apply ψ hx] using hψ ⟨x, hx⟩⟩

/-- Characterization of `Matroid.IsStronglyBaseOrderable` in terms of bundled equivalences
`B₁ ≃ B₂`. -/
theorem isStronglyBaseOrderable_iff_equiv (M : Matroid α) :
    M.IsStronglyBaseOrderable ↔ ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
      ∃ φ : B₁ ≃ B₂, ∀ X : Set B₁, M.IsBase ((B₁ \ ((↑) '' X)) ∪ (↑) '' (φ '' X)) := by
  refine ⟨fun hM B₁ B₂ hB₁ hB₂ ↦ ?_, fun hM B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  · obtain ⟨φ, hbij, hstrong⟩ := hM hB₁ hB₂; refine ⟨hbij.equiv φ, fun X ↦ ?_⟩
    have himg : (↑) '' ((hbij.equiv φ) '' X) = φ '' ((↑) '' X) := by
      ext b; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨hbij.equiv φ x, ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [himg]; exact hstrong ((↑) '' X) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  · obtain ⟨ψ, hψ⟩ := hM hB₁ hB₂; refine ⟨extendEquiv B₁ ψ, extendEquiv_bijOn ψ, fun X hX ↦ ?_⟩
    have hcoe : (↑) '' (B₁ ↓∩ X) = X := by
      ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hX hx, hx⟩⟩
    have himg : extendEquiv B₁ ψ '' X = (↑) '' (ψ '' (B₁ ↓∩ X)) := by
      ext b; simp only [mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨a, haX, hab⟩ ↦ ⟨_, (ψ ⟨a, hX haX⟩).property, ⟨a, hX haX, haX, rfl⟩,
          (extendEquiv_apply ψ (hX haX)).symm.trans hab⟩,
        fun ⟨_, _, ⟨a, haB₁, haX, hψ⟩, hab⟩ ↦ ⟨a, haX,
          (extendEquiv_apply ψ haB₁).trans ((congrArg Subtype.val hψ).trans hab)⟩⟩
    have hres := hψ (B₁ ↓∩ X); rwa [hcoe, ← himg] at hres

/-- In a strongly base-orderable matroid, every pair of bases `B₁, B₂` admits a bijection
`φ` from `B₁` onto `B₂` satisfying both `(B₁ \ X) ∪ φ '' X` and `(B₂ \ φ '' X) ∪ X` being bases
for every `X ⊆ B₁`. -/
theorem IsStronglyBaseOrderable.exists_bijOn_compl (hM : M.IsStronglyBaseOrderable)
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧
      ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X) ∧ M.IsBase ((B₂ \ φ '' X) ∪ X) := by
  obtain ⟨φ, hbij, hstrong⟩ := hM hB₁ hB₂
  refine ⟨φ, hbij, fun X hX ↦ ⟨hstrong X hX, ?_⟩⟩
  have heq : (B₁ \ (B₁ \ X)) ∪ φ '' (B₁ \ X) = (B₂ \ φ '' X) ∪ X := by
    rw [sdiff_sdiff_eq_self hX, hbij.injOn.image_sdiff, inter_eq_self_of_subset_right hX,
      hbij.image_eq, union_comm]
  rw [← heq]; exact hstrong (B₁ \ X) sdiff_subset

/-- Every strongly base-orderable matroid is base-orderable. -/
theorem IsStronglyBaseOrderable.isBaseOrderable (hM : M.IsStronglyBaseOrderable) :
    M.IsBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; obtain ⟨φ, hbij, hcomp⟩ := hM.exists_bijOn_compl hB₁ hB₂
  refine ⟨φ, hbij, fun x hx ↦ ?_⟩
  obtain ⟨hfwd, hrev⟩ := hcomp {x} (singleton_subset_iff.mpr hx)
  rw [image_singleton, union_singleton] at hfwd hrev; exact ⟨hfwd, hrev⟩

private lemma bijOn_eq_id_of_inter_of_insert_isBase {M : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : M.IsBase B₁) {φ : α → α} (hbij : Set.BijOn φ B₁ B₂)
    (hex : ∀ x ∈ B₁, M.IsBase (insert (φ x) (B₁ \ {x}))) : ∀ z ∈ B₁ ∩ B₂, φ z = z := by
  intro z ⟨hz₁, hz₂⟩; obtain ⟨x, hx₁, hxz⟩ := hbij.surjOn hz₂
  by_cases hne : x = z
  · subst hne; exact hxz
  · have hmem : z ∈ B₁ \ {x} := ⟨hz₁, Ne.symm hne⟩
    have hbase : M.IsBase (B₁ \ {x}) := by simpa [hxz, insert_eq_of_mem hmem] using hex x hx₁
    have heq : B₁ \ {x} = B₁ := hbase.eq_of_subset_indep hB₁.indep sdiff_subset
    exact False.elim ((fun h : x ∈ B₁ \ {x} ↦ h.2 rfl) (heq.symm ▸ hx₁))

private lemma bijOn_sdiff_of_id_inter {φ : α → α} {B₁ B₂ : Set α}
    (hbij : Set.BijOn φ B₁ B₂) (hid : ∀ z ∈ B₁ ∩ B₂, φ z = z) :
    Set.BijOn φ (B₁ \ B₂) (B₂ \ B₁) := by
  refine ⟨fun x ⟨hx₁, hx₂⟩ ↦ ⟨hbij.mapsTo hx₁, fun hφx₁ ↦
      hx₂ (hbij.injOn hφx₁ hx₁ (hid (φ x) ⟨hφx₁, hbij.mapsTo hx₁⟩) ▸ hbij.mapsTo hx₁)⟩,
    hbij.injOn.mono sdiff_subset, fun y ⟨hy₂, hy₁⟩ ↦ ?_⟩
  obtain ⟨x, hx₁, rfl⟩ := hbij.surjOn hy₂
  exact ⟨x, ⟨hx₁, fun hx₂ ↦ hy₁ ((hid x ⟨hx₁, hx₂⟩).symm ▸ hx₁)⟩, rfl⟩

private lemma disjoint_sdiff_image_of_bijOn_id_inter {φ : α → α} {B₁ B₂ X : Set α}
    (hbij : Set.BijOn φ B₁ B₂) (hid : ∀ z ∈ B₁ ∩ B₂, φ z = z) (hX : X ⊆ B₁) :
    Disjoint (B₁ \ X) (φ '' X) := by
  rw [disjoint_left]; rintro z ⟨hzB₁, hzX⟩ ⟨x, hxX, rfl⟩
  exact hzX (hbij.injOn (hX hxX) hzB₁ (hid (φ x) ⟨hzB₁, hbij.mapsTo (hX hxX)⟩).symm ▸ hxX)

private lemma bijOn_of_union_id {φ : α → α} {A B K : Set α}
    (hAK : Disjoint A K) (hBK : Disjoint B K)
    (hbij : Set.BijOn φ (A ∪ K) (B ∪ K)) (hid : ∀ z ∈ K, φ z = z) : Set.BijOn φ A B := by
  refine ⟨fun a ha ↦ (hbij.mapsTo (Or.inl ha)).resolve_right fun hK ↦
      hAK.le_bot ⟨ha, hbij.injOn (Or.inr hK) (Or.inl ha) (hid (φ a) hK) ▸ hK⟩,
    hbij.injOn.mono subset_union_left, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hbij.surjOn (Or.inl hb)
  exact ⟨a, ha.resolve_right fun hK ↦ hBK.le_bot ⟨hid a hK ▸ hb, hK⟩, rfl⟩

/-- Any base-orderable exchange bijection between bases `B₁` and `B₂` automatically fixes
`B₁ ∩ B₂` pointwise (without any finiteness assumption). -/
theorem IsBaseOrderable.exists_bijOn_id_inter (hM : M.IsBaseOrderable)
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ (∀ z ∈ B₁ ∩ B₂, φ z = z) ∧
      ∀ x ∈ B₁, M.IsBase (insert (φ x) (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {φ x})) := by
  obtain ⟨φ, hbij, hex⟩ := hM hB₁ hB₂
  exact ⟨φ, hbij, bijOn_eq_id_of_inter_of_insert_isBase hB₁ hbij fun x hx ↦ (hex x hx).1, hex⟩

/-- Any strongly base-orderable exchange bijection between bases `B₁` and `B₂` automatically fixes
`B₁ ∩ B₂` pointwise (without any finiteness assumption). -/
theorem IsStronglyBaseOrderable.exists_bijOn_id_inter (hM : M.IsStronglyBaseOrderable)
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ (∀ z ∈ B₁ ∩ B₂, φ z = z) ∧
      ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ φ '' X) := by
  obtain ⟨φ, hbij, hstrong⟩ := hM hB₁ hB₂
  refine ⟨φ, hbij, bijOn_eq_id_of_inter_of_insert_isBase hB₁ hbij fun x hx ↦ ?_, hstrong⟩
  simpa [union_singleton] using hstrong {x} (singleton_subset_iff.mpr hx)

end Basic

/-! ### 2. Isomorphism Invariance -/

section Isomorphism

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

private lemma mapEquiv_bijOn {γ δ : Type*} (g : γ ≃ δ) {φ : γ → γ} {B₁ B₂ : Set δ}
    (hbij : Set.BijOn φ (g.symm '' B₁) (g.symm '' B₂)) : Set.BijOn (g ∘ φ ∘ g.symm) B₁ B₂ :=
  ⟨fun _ ha ↦ by simpa using hbij.mapsTo (mem_image_of_mem g.symm ha),
    fun _ ha _ hb hab ↦ g.symm.injective (hbij.injOn (mem_image_of_mem g.symm ha)
      (mem_image_of_mem g.symm hb) (g.injective hab)),
    fun _ hb ↦ by obtain ⟨a, ha, ha_eq⟩ := hbij.surjOn (mem_image_of_mem g.symm hb)
                  exact ⟨g a, by simpa using ha, by simp [ha_eq]⟩⟩

private lemma mapEquiv_isBaseOrderable {γ δ : Type*} {K : Matroid γ} (g : γ ≃ δ)
    (hK : K.IsBaseOrderable) : (K.mapEquiv g).IsBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [mapEquiv_isBase_iff] at hB₁ hB₂
  obtain ⟨φ, hbij, hex⟩ := hK hB₁ hB₂
  refine ⟨g ∘ φ ∘ g.symm, mapEquiv_bijOn g hbij, fun y hy ↦ ?_⟩
  rw [mapEquiv_isBase_iff, mapEquiv_isBase_iff, image_insert_eq,
    Set.image_sdiff g.symm.injective, image_singleton, image_insert_eq,
    Set.image_sdiff g.symm.injective, image_singleton]
  simpa using hex (g.symm y) (mem_image_of_mem g.symm hy)

private lemma mapEquiv_isStronglyBaseOrderable {γ δ : Type*} {K : Matroid γ} (g : γ ≃ δ)
    (hK : K.IsStronglyBaseOrderable) : (K.mapEquiv g).IsStronglyBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [mapEquiv_isBase_iff] at hB₁ hB₂
  obtain ⟨φ, hbij, hstrong⟩ := hK hB₁ hB₂
  refine ⟨g ∘ φ ∘ g.symm, mapEquiv_bijOn g hbij, fun X hX ↦ ?_⟩
  rw [mapEquiv_isBase_iff, image_union, Set.image_sdiff g.symm.injective]
  have himg : g.symm '' ((g ∘ φ ∘ g.symm) '' X) = φ '' (g.symm '' X) := by
    ext z; exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨g.symm y, ⟨y, hy, rfl⟩, by simp⟩,
      by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨g (φ (g.symm y)), ⟨y, hy, rfl⟩, by simp⟩⟩
  rw [himg]; exact hstrong (g.symm '' X) (Set.image_mono hX)

private lemma mapEquiv_symm_cancel (M : Matroid α) (f : α ≃ β) :
    (M.mapEquiv f).mapEquiv f.symm = M := ext_indep (by simp) fun I _ ↦ by simp [Set.image_image]

private noncomputable def restrictSubtypeFwd (ψ : M.E → M.E) (a : α) : α := by
  classical exact if ha : a ∈ M.E then (ψ ⟨a, ha⟩).val else a

private lemma restrictSubtypeFwd_apply (ψ : M.E → M.E) (x : M.E) :
    restrictSubtypeFwd ψ x.val = (ψ x).val := by simp [restrictSubtypeFwd]

private lemma restrictSubtypeFwd_bijOn {B₁ B₂ : Set M.E} {ψ : M.E → M.E}
    (hbij : Set.BijOn ψ B₁ B₂) : Set.BijOn (restrictSubtypeFwd ψ) ((↑) '' B₁) ((↑) '' B₂) :=
  ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨ψ x, hbij.mapsTo hx, (restrictSubtypeFwd_apply ψ x).symm⟩,
    by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
       exact congrArg Subtype.val (hbij.injOn hx hy (Subtype.ext
         (by simpa only [restrictSubtypeFwd_apply] using hxy))),
    by rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
       exact ⟨x.val, ⟨x, hx, rfl⟩, (restrictSubtypeFwd_apply ψ x).trans (congrArg Subtype.val hxy)⟩⟩

private noncomputable def restrictSubtypeBwd (M : Matroid α) (φ : α → α) (x : M.E) : M.E := by
  classical exact if hx : φ x.val ∈ M.E then ⟨φ x.val, hx⟩ else x

private lemma restrictSubtypeBwd_apply {B₁ B₂ : Set M.E} (hB₂ : M.IsBase ((↑) '' B₂))
    {φ : α → α} (hbij : Set.BijOn φ ((↑) '' B₁) ((↑) '' B₂)) {x : M.E} (hx : x ∈ B₁) :
    (restrictSubtypeBwd M φ x).val = φ x.val := by
  simp [restrictSubtypeBwd, hB₂.subset_ground (hbij.mapsTo ⟨x, hx, rfl⟩)]

private lemma restrictSubtypeBwd_bijOn {B₁ B₂ : Set M.E} (hB₂ : M.IsBase ((↑) '' B₂))
    {φ : α → α} (hbij : Set.BijOn φ ((↑) '' B₁) ((↑) '' B₂)) :
    Set.BijOn (restrictSubtypeBwd M φ) B₁ B₂ :=
  ⟨fun _ hx ↦ Subtype.val_injective.mem_set_image.mp <|
      (restrictSubtypeBwd_apply hB₂ hbij hx).symm ▸ hbij.mapsTo ⟨_, hx, rfl⟩,
    fun x hx y hy hxy ↦ Subtype.val_injective (hbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ((restrictSubtypeBwd_apply hB₂ hbij hx).symm.trans
        ((congrArg Subtype.val hxy).trans (restrictSubtypeBwd_apply hB₂ hbij hy)))),
    fun y hy ↦ let ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hbij.surjOn ⟨y, hy, rfl⟩
      ⟨x, hx, Subtype.ext ((restrictSubtypeBwd_apply hB₂ hbij hx).trans hxy)⟩⟩

private lemma restrictSubtype_preimage_base {B : Set α} (hB : M.IsBase B) :
    (M.restrictSubtype M.E).IsBase (M.E ↓∩ B) ∧ (↑) '' (M.E ↓∩ B) = B :=
  ⟨by rwa [restrictSubtype_ground_isBase_iff, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hB.subset_ground],
    by rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hB.subset_ground]⟩

private lemma restrictSubtype_ground_isBaseOrderable_iff (M : Matroid α) :
    (M.restrictSubtype M.E).IsBaseOrderable ↔ M.IsBaseOrderable := by
  refine ⟨fun hM B₁ B₂ hB₁ hB₂ ↦ ?_, fun hM B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  · obtain ⟨hb₁, hc₁⟩ := restrictSubtype_preimage_base hB₁
    obtain ⟨hb₂, hc₂⟩ := restrictSubtype_preimage_base hB₂
    obtain ⟨ψ, hbij, hex⟩ := hM hb₁ hb₂
    refine ⟨restrictSubtypeFwd ψ, hc₁ ▸ hc₂ ▸ restrictSubtypeFwd_bijOn hbij, fun x hx ↦ ?_⟩
    have hres := hex ⟨x, hB₁.subset_ground hx⟩ hx
    rw [restrictSubtype_ground_isBase_iff, restrictSubtype_ground_isBase_iff] at hres
    simpa only [image_insert_eq, Set.image_sdiff Subtype.val_injective, image_singleton,
      hc₁, hc₂, ← restrictSubtypeFwd_apply ψ ⟨x, hB₁.subset_ground hx⟩] using hres
  · rw [restrictSubtype_ground_isBase_iff] at hB₁ hB₂
    obtain ⟨φ, hbij, hex⟩ := hM hB₁ hB₂
    refine ⟨restrictSubtypeBwd M φ, restrictSubtypeBwd_bijOn hB₂ hbij, fun x hx ↦ ?_⟩
    rw [restrictSubtype_ground_isBase_iff, restrictSubtype_ground_isBase_iff,
      image_insert_eq, Set.image_sdiff Subtype.val_injective, image_singleton,
      image_insert_eq, Set.image_sdiff Subtype.val_injective, image_singleton]
    simp_rw [restrictSubtypeBwd_apply hB₂ hbij hx]; exact hex x.val ⟨x, hx, rfl⟩

private lemma restrictSubtype_ground_isStronglyBaseOrderable_iff (M : Matroid α) :
    (M.restrictSubtype M.E).IsStronglyBaseOrderable ↔ M.IsStronglyBaseOrderable := by
  refine ⟨fun hM B₁ B₂ hB₁ hB₂ ↦ ?_, fun hM B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  · obtain ⟨hb₁, hc₁⟩ := restrictSubtype_preimage_base hB₁
    obtain ⟨hb₂, hc₂⟩ := restrictSubtype_preimage_base hB₂
    obtain ⟨ψ, hbij, hstrong⟩ := hM hb₁ hb₂
    refine ⟨restrictSubtypeFwd ψ, hc₁ ▸ hc₂ ▸ restrictSubtypeFwd_bijOn hbij, fun X hX ↦ ?_⟩
    have hX_sub := hX.trans hB₁.subset_ground
    have hres := hstrong (M.E ↓∩ X) (preimage_mono hX)
    rw [restrictSubtype_ground_isBase_iff, image_union, Set.image_sdiff Subtype.val_injective,
      hc₁, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hX_sub] at hres
    have himg : (↑) '' (ψ '' (M.E ↓∩ X)) = restrictSubtypeFwd ψ '' X := by
      ext b; simp only [mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨a, haM, haX, hψ⟩, rfl⟩ ↦
          ⟨a, haX, (restrictSubtypeFwd_apply ψ ⟨a, haM⟩).trans (congrArg Subtype.val hψ)⟩,
        fun ⟨a, haX, hab⟩ ↦ ⟨_, (ψ ⟨a, hX_sub haX⟩).property, ⟨a, hX_sub haX, haX, rfl⟩,
          (restrictSubtypeFwd_apply ψ ⟨a, hX_sub haX⟩).symm.trans hab⟩⟩
    rwa [himg] at hres
  · rw [restrictSubtype_ground_isBase_iff] at hB₁ hB₂
    obtain ⟨φ, hbij, hstrong⟩ := hM hB₁ hB₂
    refine ⟨restrictSubtypeBwd M φ, restrictSubtypeBwd_bijOn hB₂ hbij, fun X hX ↦ ?_⟩
    rw [restrictSubtype_ground_isBase_iff, image_union, Set.image_sdiff Subtype.val_injective]
    have himg : (↑) '' (restrictSubtypeBwd M φ '' X) = φ '' ((↑) '' X) := by
      ext b; exact ⟨by rintro ⟨_, ⟨a, haX, rfl⟩, rfl⟩; exact ⟨a.val, ⟨a, haX, rfl⟩,
          (restrictSubtypeBwd_apply hB₂ hbij (hX haX)).symm⟩,
        by rintro ⟨_, ⟨a, haX, rfl⟩, rfl⟩; exact ⟨restrictSubtypeBwd M φ a, ⟨a, haX, rfl⟩,
          restrictSubtypeBwd_apply hB₂ hbij (hX haX)⟩⟩
    rw [himg]; exact hstrong ((↑) '' X) (Set.image_mono hX)

/-- Invariance of `Matroid.IsBaseOrderable` under bundled matroid isomorphism. -/
theorem Iso.isBaseOrderable_iff (e : M.Iso N) : M.IsBaseOrderable ↔ N.IsBaseOrderable := by
  rw [← M.restrictSubtype_ground_isBaseOrderable_iff,
    ← N.restrictSubtype_ground_isBaseOrderable_iff, ← e.mapEquiv_restrictSubtype]
  exact ⟨mapEquiv_isBaseOrderable e.toEquiv,
    fun h ↦ mapEquiv_symm_cancel (M.restrictSubtype M.E) e.toEquiv ▸
      mapEquiv_isBaseOrderable e.toEquiv.symm h⟩

/-- Invariance of `Matroid.IsBaseOrderable` under existence of a matroid isomorphism. -/
theorem IsIso.isBaseOrderable_iff (h : M.IsIso N) : M.IsBaseOrderable ↔ N.IsBaseOrderable :=
  let ⟨e⟩ := h; e.isBaseOrderable_iff

/-- Invariance of `Matroid.IsStronglyBaseOrderable` under bundled matroid isomorphism. -/
theorem Iso.isStronglyBaseOrderable_iff (e : M.Iso N) :
    M.IsStronglyBaseOrderable ↔ N.IsStronglyBaseOrderable := by
  rw [← M.restrictSubtype_ground_isStronglyBaseOrderable_iff,
    ← N.restrictSubtype_ground_isStronglyBaseOrderable_iff, ← e.mapEquiv_restrictSubtype]
  exact ⟨mapEquiv_isStronglyBaseOrderable e.toEquiv,
    fun h ↦ mapEquiv_symm_cancel (M.restrictSubtype M.E) e.toEquiv ▸
      mapEquiv_isStronglyBaseOrderable e.toEquiv.symm h⟩

/-- Invariance of `Matroid.IsStronglyBaseOrderable` under existence of a matroid isomorphism. -/
theorem IsIso.isStronglyBaseOrderable_iff (h : M.IsIso N) :
    M.IsStronglyBaseOrderable ↔ N.IsStronglyBaseOrderable :=
  let ⟨e⟩ := h; e.isStronglyBaseOrderable_iff

end Isomorphism

/-! ### 3. Direct Sums -/

section DirectSum

private lemma sum_map_bijOn {α β : Type*} {φ : α → α} {ψ : β → β} {B₁ B₂ : Set (α ⊕ β)}
    (hL : Set.BijOn φ (Sum.inl ⁻¹' B₁) (Sum.inl ⁻¹' B₂))
    (hR : Set.BijOn ψ (Sum.inr ⁻¹' B₁) (Sum.inr ⁻¹' B₂)) : Set.BijOn (Sum.map φ ψ) B₁ B₂ :=
  ⟨by rintro (a | b) h; exacts [hL.mapsTo h, hR.mapsTo h],
    by rintro (a₁ | b₁) h₁ (a₂ | b₂) h₂ hab
       · exact congrArg Sum.inl (hL.injOn h₁ h₂ (Sum.inl.inj hab))
       · simp at hab
       · simp at hab
       · exact congrArg Sum.inr (hR.injOn h₁ h₂ (Sum.inr.inj hab)),
    by rintro (a | b) h
       · obtain ⟨a', ha', rfl⟩ := hL.surjOn h; exact ⟨Sum.inl a', ha', rfl⟩
       · obtain ⟨b', hb', rfl⟩ := hR.surjOn h; exact ⟨Sum.inr b', hb', rfl⟩⟩

/-- Binary direct sums `M.sum N` of strongly base-orderable matroids are strongly
base-orderable. -/
theorem IsStronglyBaseOrderable.sum {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : M.IsStronglyBaseOrderable) (hN : N.IsStronglyBaseOrderable) :
    (M.sum N).IsStronglyBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [sum_isBase_iff] at hB₁ hB₂
  obtain ⟨φ, hbijL, hstrongL⟩ := hM hB₁.1 hB₂.1; obtain ⟨ψ, hbijR, hstrongR⟩ := hN hB₁.2 hB₂.2
  refine ⟨Sum.map φ ψ, sum_map_bijOn hbijL hbijR, fun X hX ↦ ?_⟩
  rw [sum_isBase_iff, preimage_union, preimage_sdiff, preimage_union, preimage_sdiff,
    show Sum.inl ⁻¹' (Sum.map φ ψ '' X) = φ '' (Sum.inl ⁻¹' X) from by
      ext a; exact ⟨by rintro ⟨x | y, hx, h⟩; exacts [⟨x, hx, Sum.inl.inj h⟩, by simp at h],
        fun ⟨x, hx, h⟩ ↦ ⟨Sum.inl x, hx, by simp [h]⟩⟩,
    show Sum.inr ⁻¹' (Sum.map φ ψ '' X) = ψ '' (Sum.inr ⁻¹' X) from by
      ext b; exact ⟨by rintro ⟨x | y, hy, h⟩; exacts [by simp at h, ⟨y, hy, Sum.inr.inj h⟩],
        fun ⟨y, hy, h⟩ ↦ ⟨Sum.inr y, hy, by simp [h]⟩⟩]
  exact ⟨hstrongL (Sum.inl ⁻¹' X) (preimage_mono hX), hstrongR (Sum.inr ⁻¹' X) (preimage_mono hX)⟩

/-- Binary direct sums `M.sum N` of base-orderable matroids are base-orderable. -/
theorem IsBaseOrderable.sum {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : M.IsBaseOrderable) (hN : N.IsBaseOrderable) : (M.sum N).IsBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [sum_isBase_iff] at hB₁ hB₂
  obtain ⟨φ, hbijL, hexL⟩ := hM hB₁.1 hB₂.1; obtain ⟨ψ, hbijR, hexR⟩ := hN hB₁.2 hB₂.2
  refine ⟨Sum.map φ ψ, sum_map_bijOn hbijL hbijR, ?_⟩
  rintro (a | b) h <;> rw [sum_isBase_iff, sum_isBase_iff]
  · exact ⟨⟨by convert (hexL a h).1 using 1; ext; simp, by convert hB₁.2 using 1; ext; simp⟩,
      ⟨by convert (hexL a h).2 using 1; ext; simp, by convert hB₂.2 using 1; ext; simp⟩⟩
  · exact ⟨⟨by convert hB₁.1 using 1; ext; simp, by convert (hexR b h).1 using 1; ext; simp⟩,
      ⟨by convert hB₂.1 using 1; ext; simp, by convert (hexR b h).2 using 1; ext; simp⟩⟩

private noncomputable def disjointSigmaFun {ι α : Type*} (M : ι → Matroid α)
    (φ : ι → α → α) (a : α) : α := by
  classical exact if ha : ∃ i, a ∈ (M i).E then φ ha.choose a else a

private lemma disjointSigmaFun_apply {ι α : Type*} {M : ι → Matroid α}
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (φ : ι → α → α) {i : ι} {a : α}
    (ha : a ∈ (M i).E) : disjointSigmaFun M φ a = φ i a := by
  have hex : ∃ j, a ∈ (M j).E := ⟨i, ha⟩
  have hchoose : hex.choose = i := by by_contra hne; exact (h hne).le_bot ⟨hex.choose_spec, ha⟩
  simp [disjointSigmaFun, hex, hchoose]

private lemma disjointSigmaFun_bijOn {ι α : Type*} {M : ι → Matroid α}
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) {φ : ι → α → α} {B₁ B₂ : Set α}
    (hB₁sub : B₁ ⊆ ⋃ i, (M i).E) (hB₂sub : B₂ ⊆ ⋃ i, (M i).E)
    (hbij : ∀ i, Set.BijOn (φ i) (B₁ ∩ (M i).E) (B₂ ∩ (M i).E)) :
    Set.BijOn (disjointSigmaFun M φ) B₁ B₂ :=
  ⟨fun _ ha ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hB₁sub ha)
      (disjointSigmaFun_apply h φ hi).symm ▸ ((hbij i).mapsTo ⟨ha, hi⟩).1,
    fun _ ha _ hb hab ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hB₁sub ha); obtain ⟨j, hj⟩ := mem_iUnion.mp (hB₁sub hb)
      rw [disjointSigmaFun_apply h φ hi, disjointSigmaFun_apply h φ hj] at hab
      obtain rfl : i = j := by
        by_contra hne
        exact (h hne).le_bot ⟨((hbij i).mapsTo ⟨ha, hi⟩).2, hab ▸ ((hbij j).mapsTo ⟨hb, hj⟩).2⟩
      exact (hbij i).injOn ⟨ha, hi⟩ ⟨hb, hj⟩ hab,
    fun _ hb ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hB₂sub hb)
      let ⟨a, ha, e⟩ := (hbij i).surjOn ⟨hb, hi⟩
      ⟨a, ha.1, (disjointSigmaFun_apply h φ ha.2).trans e⟩⟩

private lemma disjointSigmaFun_inter_image {ι α : Type*} {M : ι → Matroid α}
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) {φ : ι → α → α} {B₁ B₂ X : Set α}
    (hX : X ⊆ B₁) (hB₁sub : B₁ ⊆ ⋃ i, (M i).E)
    (hbij : ∀ i, Set.BijOn (φ i) (B₁ ∩ (M i).E) (B₂ ∩ (M i).E)) (i : ι) :
    (disjointSigmaFun M φ '' X) ∩ (M i).E = φ i '' (X ∩ (M i).E) := by
  ext b; constructor
  · rintro ⟨⟨a, haX, rfl⟩, hb⟩; obtain ⟨j, hj⟩ := mem_iUnion.mp (hB₁sub (hX haX))
    rw [disjointSigmaFun_apply h φ hj] at hb ⊢
    obtain rfl : j = i := by
      by_contra hne; exact (h hne).le_bot ⟨((hbij j).mapsTo ⟨hX haX, hj⟩).2, hb⟩
    exact ⟨a, ⟨haX, hj⟩, rfl⟩
  · rintro ⟨a, ⟨haX, ha⟩, rfl⟩
    exact ⟨⟨a, haX, disjointSigmaFun_apply h φ ha⟩, ((hbij i).mapsTo ⟨hX haX, ha⟩).2⟩

private lemma disjointSigma_insert_sdiff_inter_self {ι α : Type*} {M : ι → Matroid α}
    {B : Set α} {i : ι} {x y : α} (hy : y ∈ (M i).E) :
    insert y (B \ {x}) ∩ (M i).E = insert y ((B ∩ (M i).E) \ {x}) := by
  ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | h, hz⟩; exacts [Or.inl rfl, Or.inr ⟨⟨h.1, hz⟩, h.2⟩],
    by rintro (rfl | ⟨⟨hB, hz⟩, hzx⟩); exacts [⟨Or.inl rfl, hy⟩, ⟨Or.inr ⟨hB, hzx⟩, hz⟩]⟩

private lemma disjointSigma_insert_sdiff_inter_ne {ι α : Type*} {M : ι → Matroid α}
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) {B : Set α} {i j : ι} {x y : α}
    (hji : j ≠ i) (hx : x ∈ (M i).E) (hy : y ∈ (M i).E) :
    insert y (B \ {x}) ∩ (M j).E = B ∩ (M j).E := by
  have hx' : x ∉ (M j).E := fun hxj ↦ (h hji.symm).le_bot ⟨hx, hxj⟩
  have hy' : y ∉ (M j).E := fun hyj ↦ (h hji.symm).le_bot ⟨hy, hyj⟩
  ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨hz, hzE⟩ ↦ ⟨hz.elim (fun h ↦ (hy' (h ▸ hzE)).elim) And.left, hzE⟩,
    fun ⟨hz, hzE⟩ ↦ ⟨Or.inr ⟨hz, fun h ↦ hx' (h ▸ hzE)⟩, hzE⟩⟩

/-- Indexed disjoint sums `Matroid.disjointSigma M h` of strongly base-orderable matroids are
strongly base-orderable. -/
theorem IsStronglyBaseOrderable.disjointSigma {ι α : Type*} {M : ι → Matroid α}
    (hM : ∀ i, (M i).IsStronglyBaseOrderable) (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).IsStronglyBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [disjointSigma_isBase_iff] at hB₁ hB₂
  choose φ hbij hstrong using fun i ↦ hM i (hB₁.1 i) (hB₂.1 i)
  have hbij' := disjointSigmaFun_bijOn h hB₁.2 hB₂.2 hbij
  refine ⟨disjointSigmaFun M φ, hbij', fun X hX ↦ ?_⟩; rw [disjointSigma_isBase_iff]
  refine ⟨fun i ↦ ?_, union_subset (sdiff_subset.trans hB₁.2)
    ((Set.image_mono hX).trans (hbij'.image_eq.subset.trans hB₂.2))⟩
  have hsdiff : (B₁ \ X) ∩ (M i).E = (B₁ ∩ (M i).E) \ (X ∩ (M i).E) := by tauto_set
  rw [union_inter_distrib_right, hsdiff, disjointSigmaFun_inter_image h hX hB₁.2 hbij i]
  exact hstrong i (X ∩ (M i).E) (inter_subset_inter_left (M i).E hX)

/-- Indexed disjoint sums `Matroid.disjointSigma M h` of base-orderable matroids are
base-orderable. -/
theorem IsBaseOrderable.disjointSigma {ι α : Type*} {M : ι → Matroid α}
    (hM : ∀ i, (M i).IsBaseOrderable) (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).IsBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; rw [disjointSigma_isBase_iff] at hB₁ hB₂
  choose φ hbij hex using fun i ↦ hM i (hB₁.1 i) (hB₂.1 i)
  let f := disjointSigmaFun M φ; have hbij' := disjointSigmaFun_bijOn h hB₁.2 hB₂.2 hbij
  refine ⟨f, hbij', fun x hx ↦ ?_⟩; obtain ⟨i, hi⟩ := mem_iUnion.mp (hB₁.2 hx)
  have hfx : f x = φ i x := disjointSigmaFun_apply h φ hi
  have hfxi : f x ∈ (M i).E := hfx ▸ ((hbij i).mapsTo ⟨hx, hi⟩).2
  rw [disjointSigma_isBase_iff, disjointSigma_isBase_iff]
  refine ⟨⟨fun j ↦ ?_, insert_subset (mem_iUnion.mpr ⟨i, hfxi⟩) (sdiff_subset.trans hB₁.2)⟩,
    ⟨fun j ↦ ?_, insert_subset (mem_iUnion.mpr ⟨i, hi⟩) (sdiff_subset.trans hB₂.2)⟩⟩ <;>
  · obtain rfl | hji := eq_or_ne j i
    · first | (rw [disjointSigma_insert_sdiff_inter_self hfxi, hfx]; exact (hex j x ⟨hx, hi⟩).1)
            | (rw [disjointSigma_insert_sdiff_inter_self hi, hfx]; exact (hex j x ⟨hx, hi⟩).2)
    · first | (rw [disjointSigma_insert_sdiff_inter_ne h hji hi hfxi]; exact hB₁.1 j)
            | (rw [disjointSigma_insert_sdiff_inter_ne h hji hfxi hi]; exact hB₂.1 j)

private lemma disjointSum_eq_disjointSigma_bool {α : Type*} (M N : Matroid α)
    (h : Disjoint M.E N.E) :
    let F : Bool → Matroid α := fun b ↦ if b then M else N
    have hF : Pairwise (Disjoint on fun b ↦ (F b).E) := fun a b hab ↦ by
      cases a <;> cases b <;> simp [F, Function.onFun, h, h.symm] at hab ⊢
    M.disjointSum N h = Matroid.disjointSigma F hF := by
  intro F hF
  have hU : (⋃ i, (F i).E) = M.E ∪ N.E := by ext x; simp [F, Bool.exists_bool, or_comm]
  refine ext_indep ?_ fun I _ ↦ ?_
  · rw [disjointSum_ground_eq, disjointSigma_ground_eq, hU]
  · rw [disjointSum_indep_iff, disjointSigma_indep_iff, hU]
    simp [F, Bool.forall_bool, and_comm, and_left_comm]

/-- Disjoint binary sums `M.disjointSum N h` of strongly base-orderable matroids are strongly
base-orderable. -/
theorem IsStronglyBaseOrderable.disjointSum {α : Type*} {M N : Matroid α}
    (hM : M.IsStronglyBaseOrderable) (hN : N.IsStronglyBaseOrderable) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsStronglyBaseOrderable := by
  rw [disjointSum_eq_disjointSigma_bool]
  exact IsStronglyBaseOrderable.disjointSigma (fun b ↦ by cases b <;> assumption) _

/-- Disjoint binary sums `M.disjointSum N h` of base-orderable matroids are base-orderable. -/
theorem IsBaseOrderable.disjointSum {α : Type*} {M N : Matroid α}
    (hM : M.IsBaseOrderable) (hN : N.IsBaseOrderable) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).IsBaseOrderable := by
  rw [disjointSum_eq_disjointSigma_bool]
  exact IsBaseOrderable.disjointSigma (fun b ↦ by cases b <;> assumption) _

end DirectSum

/-! ### 4. Duality and Minors -/

section DualityAndMinors

variable {α : Type*} {M : Matroid α}

private lemma dual_exchange_setup {E B₁' B₂' : Set α} (hB₁' : B₁' ⊆ E) (hB₂' : B₂' ⊆ E)
    {φ : α → α} (hbij : Set.BijOn φ (E \ B₁') (E \ B₂'))
    (hid : ∀ z ∈ (E \ B₁') ∩ (E \ B₂'), φ z = z) :
    ∃ ψ : α → α, Set.BijOn ψ B₁' B₂' ∧ (∀ z ∈ B₁' ∩ B₂', ψ z = z) ∧
      (∀ x ∈ B₁' \ B₂', ψ x ∈ (E \ B₁') \ (E \ B₂') ∧ φ (ψ x) = x) ∧
      (∀ X ⊆ B₁', let Y := ψ '' (X \ B₂');
        Y ⊆ E \ B₁' ∧ E \ ((B₁' \ X) ∪ ψ '' X) = ((E \ B₁') \ Y) ∪ φ '' Y) := by
  have hs1 : (E \ B₁') \ (E \ B₂') = B₂' \ B₁' := by tauto_set
  have hs2 : (E \ B₂') \ (E \ B₁') = B₁' \ B₂' := by tauto_set
  have hbij_diff : Set.BijOn φ (B₂' \ B₁') (B₁' \ B₂') :=
    hs1 ▸ hs2 ▸ bijOn_sdiff_of_id_inter hbij hid
  let e : ↑(B₁' \ B₂') ≃ ↑(B₂' \ B₁') := (hbij_diff.equiv φ).symm
  let ψ := extendEquiv (B₁' \ B₂') e
  obtain ⟨hψbij, hψid⟩ := extendEquiv_sdiff_bijOn e
  have hψ_mem : ∀ x ∈ B₁' \ B₂', ψ x ∈ (E \ B₁') \ (E \ B₂') ∧ φ (ψ x) = x := fun x hx ↦ by
    have he2 : φ (e ⟨x, hx⟩).val = x :=
      congrArg Subtype.val ((hbij_diff.equiv φ).apply_symm_apply ⟨x, hx⟩)
    rw [show ψ x = (e ⟨x, hx⟩).val from extendEquiv_apply e hx]
    exact ⟨⟨⟨hB₂' (e ⟨x, hx⟩).property.1, (e ⟨x, hx⟩).property.2⟩, fun h ↦ h.2
        (e ⟨x, hx⟩).property.1⟩, he2⟩
  refine ⟨ψ, hψbij, hψid, hψ_mem, fun X hX ↦ ?_⟩
  dsimp only; let Y := ψ '' (X \ B₂')
  have hYsub : Y ⊆ E \ B₁' := by rintro _ ⟨a, ha, rfl⟩; exact (hψ_mem a ⟨hX ha.1, ha.2⟩).1.1
  have hYB₂' : Y ⊆ B₂' := by rintro _ ⟨a, ha, rfl⟩; exact hψbij.mapsTo (hX ha.1)
  have hφY : φ '' Y = X \ B₂' := by
    ext a; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [(hψ_mem x ⟨hX hx.1, hx.2⟩).2],
      fun ha ↦ ⟨ψ a, ⟨a, ha, rfl⟩, (hψ_mem a ⟨hX ha.1, ha.2⟩).2⟩⟩
  have hψX : ψ '' X = (X ∩ B₂') ∪ Y := by
    ext b; constructor
    · rintro ⟨a, haX, rfl⟩
      by_cases ha2 : a ∈ B₂'
      · have heq : ψ a = a := hψid a ⟨hX haX, ha2⟩
        exact Or.inl ⟨heq.symm ▸ haX, heq.symm ▸ ha2⟩
      · exact Or.inr ⟨a, ⟨haX, ha2⟩, rfl⟩
    · rintro (⟨hbX, hb2⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨b, hbX, hψid b ⟨hX hbX, hb2⟩⟩
      · exact ⟨a, ha.1, rfl⟩
  refine ⟨hYsub, ?_⟩; rw [hφY, hψX]; ext z; simp only [mem_sdiff, mem_union, mem_inter_iff]
  have hz1 : z ∈ B₁' → z ∈ E := fun h ↦ hB₁' h
  have hz2 : z ∈ Y → z ∈ B₂' ∧ z ∈ E ∧ z ∉ B₁' := fun h ↦ ⟨hYB₂' h, (hYsub h).1, (hYsub h).2⟩
  have hzX : z ∈ X → z ∈ B₁' := fun h ↦ hX h
  tauto

/-- The dual of a strongly base-orderable matroid is strongly base-orderable (without finiteness
hypotheses). -/
theorem IsStronglyBaseOrderable.dual (hM : M.IsStronglyBaseOrderable) :
    M✶.IsStronglyBaseOrderable := by
  intro B₁' B₂' hB₁' hB₂'; rw [dual_isBase_iff'] at hB₁' hB₂'
  obtain ⟨φ, hbij, hid, hstrong⟩ := hM.exists_bijOn_id_inter hB₁'.1 hB₂'.1
  obtain ⟨ψ, hψbij, -, -, hcompl⟩ := dual_exchange_setup hB₁'.2 hB₂'.2 hbij hid
  refine ⟨ψ, hψbij, fun X hX ↦ ?_⟩
  rw [dual_isBase_iff (union_subset (sdiff_subset.trans hB₁'.2)
    ((Set.image_mono hX).trans (hψbij.image_eq.subset.trans hB₂'.2)))]
  obtain ⟨hYsub, heq⟩ := hcompl X hX; rw [heq]; exact hstrong _ hYsub

private lemma contract_isBase_iff_of_isBasis' {C I B : Set α} (hI : M.IsBasis' I C) :
    (M ／ C).IsBase B ↔ B ⊆ M.E \ C ∧ M.IsBase (B ∪ I) := by
  have hcl : M.closure (B ∪ C) = M.closure (B ∪ I) :=
    closure_union_congr_right hI.closure_eq_closure.symm
  constructor
  · intro hB
    refine ⟨hB.subset_ground,
      (hI.contract_indep_iff.mp hB.indep).1.isBase_of_ground_subset_closure ?_⟩
    intro e heE; by_cases heC : e ∈ C
    · exact M.closure_subset_closure subset_union_right
        (hI.isBasis_inter_ground.subset_closure ⟨heC, heE⟩)
    · have he_c : e ∈ (M ／ C).closure B := by rw [hB.closure_eq, contract_ground]; exact ⟨heE, heC⟩
      rw [contract_closure_eq, hcl] at he_c; exact he_c.1
  · rintro ⟨hBC, hBI⟩
    have hInd : (M ／ C).Indep B :=
      hI.contract_indep_iff.mpr ⟨hBI.indep, (subset_sdiff.mp hBC).2.symm⟩
    refine hInd.isBase_of_ground_subset_closure ?_
    rw [contract_ground, contract_closure_eq, hcl, hBI.closure_eq]

/-- Contractions of strongly base-orderable matroids are strongly base-orderable (without
finiteness hypotheses). -/
theorem IsStronglyBaseOrderable.contract (hM : M.IsStronglyBaseOrderable) (C : Set α) :
    (M ／ C).IsStronglyBaseOrderable := by
  intro B₁ B₂ hB₁ hB₂; obtain ⟨I, hI⟩ := M.exists_isBasis' C
  rw [contract_isBase_iff_of_isBasis' hI] at hB₁ hB₂
  obtain ⟨φ, hbij, hid, hstrong⟩ := hM.exists_bijOn_id_inter hB₁.2 hB₂.2
  have hdj₁ := disjoint_of_subset_right hI.subset (subset_sdiff.mp hB₁.1).2
  have hdj₂ := disjoint_of_subset_right hI.subset (subset_sdiff.mp hB₂.1).2
  have hbij' := bijOn_of_union_id hdj₁ hdj₂ hbij (fun z hz ↦ hid z ⟨Or.inr hz, Or.inr hz⟩)
  refine ⟨φ, hbij', fun X hX ↦ ?_⟩; rw [contract_isBase_iff_of_isBasis' hI]
  refine ⟨union_subset (sdiff_subset.trans hB₁.1)
    ((Set.image_mono hX).trans (hbij'.image_eq.subset.trans hB₂.1)), ?_⟩
  have hunion : ((B₁ ∪ I) \ X) ∪ φ '' X = ((B₁ \ X) ∪ φ '' X) ∪ I := by
    rw [union_sdiff_distrib, (disjoint_of_subset_left hX hdj₁).sdiff_eq_right, union_right_comm]
  rw [← hunion]; exact hstrong X (hX.trans subset_union_left)

private lemma restrict_isBase_of_union {R J K : Set α} (hK : (M ／ (R ∩ M.E)).IsBase K)
    (hJK : M.IsBase (J ∪ K)) (hJR : J ⊆ R ∩ M.E) : (M ↾ R).IsBase J := by
  have hJind : (M ↾ R).Indep J :=
    restrict_indep_iff.mpr ⟨hJK.indep.subset subset_union_left, hJR.trans inter_subset_left⟩
  obtain ⟨J'', hJ'', hJJ''⟩ := hJind.exists_isBase_superset
  have hJ''_basis : M.IsBasis J'' (R ∩ M.E) :=
    isBasis'_iff_isBasis_inter_ground.mp (isBase_restrict_iff'.mp hJ'')
  have heq_union : J ∪ K = J'' ∪ K := hJK.eq_of_subset_indep
    (by rw [union_comm]; exact (hJ''_basis.contract_indep_iff.mp hK.indep).1)
    (union_subset_union_left K hJJ'')
  have h1 : (J ∪ K) ∩ (R ∩ M.E) = J := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hJR,
      (disjoint_sdiff_left.mono_left hK.subset_ground).inter_eq, union_empty]
  have h2 : (J'' ∪ K) ∩ (R ∩ M.E) = J'' := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hJ''_basis.subset,
      (disjoint_sdiff_left.mono_left hK.subset_ground).inter_eq, union_empty]
  rwa [show J = J'' from h1.symm.trans (heq_union ▸ h2)]

/-- Restrictions of strongly base-orderable matroids are strongly base-orderable (without
finiteness hypotheses). -/
theorem IsStronglyBaseOrderable.restrict (hM : M.IsStronglyBaseOrderable) (R : Set α) :
    (M ↾ R).IsStronglyBaseOrderable := by
  intro I₁ I₂ hI₁ hI₂
  have hI₁' := isBasis'_iff_isBasis_inter_ground.mp (isBase_restrict_iff'.mp hI₁)
  have hI₂' := isBasis'_iff_isBasis_inter_ground.mp (isBase_restrict_iff'.mp hI₂)
  obtain ⟨K, hK⟩ := (M ／ (R ∩ M.E)).exists_isBase
  have hKI₁ := (contract_isBase_iff_of_isBasis' hI₁'.isBasis').mp hK
  have hKI₂ := (contract_isBase_iff_of_isBasis' hI₂'.isBasis').mp hK
  have hdj₁ := disjoint_sdiff_right.mono hI₁'.subset hKI₁.1
  have hdj₂ := disjoint_sdiff_right.mono hI₂'.subset hKI₂.1
  obtain ⟨φ, hbij, hid, hstrong⟩ :=
    hM.exists_bijOn_id_inter (union_comm K I₁ ▸ hKI₁.2) (union_comm K I₂ ▸ hKI₂.2)
  have hbij' := bijOn_of_union_id hdj₁ hdj₂ hbij (fun z hz ↦ hid z ⟨Or.inr hz, Or.inr hz⟩)
  refine ⟨φ, hbij', fun X hX ↦ restrict_isBase_of_union hK ?_ (union_subset
    (sdiff_subset.trans hI₁'.subset)
    ((Set.image_mono hX).trans (hbij'.image_eq.subset.trans hI₂'.subset)))⟩
  have hunion : ((I₁ ∪ K) \ X) ∪ φ '' X = ((I₁ \ X) ∪ φ '' X) ∪ K := by
    rw [union_sdiff_distrib, (disjoint_of_subset_left hX hdj₁).sdiff_eq_right, union_right_comm]
  rw [← hunion]; exact hstrong X (hX.trans subset_union_left)

/-- Deletions of strongly base-orderable matroids are strongly base-orderable. -/
theorem IsStronglyBaseOrderable.delete (hM : M.IsStronglyBaseOrderable) (D : Set α) :
    (M ＼ D).IsStronglyBaseOrderable := by rw [delete_eq_restrict]; exact hM.restrict (M.E \ D)

/-- Minors of strongly base-orderable matroids are strongly base-orderable. -/
theorem IsStronglyBaseOrderable.minor (hM : M.IsStronglyBaseOrderable) {N : Matroid α}
    (hNM : N ≤m M) : N.IsStronglyBaseOrderable := by
  obtain ⟨C, D, rfl⟩ := hNM; exact (hM.contract C).delete D

end DualityAndMinors

/-! ### 5. Canonical Examples -/

section Examples

variable {α : Type*}

/-- Every unique-base matroid `uniqueBaseOn I E` is strongly base-orderable. -/
theorem uniqueBaseOn_isStronglyBaseOrderable (I E : Set α) :
    (uniqueBaseOn I E).IsStronglyBaseOrderable := by
  rw [← uniqueBaseOn_inter_ground_eq]
  intro B₁ B₂ hB₁ hB₂; rw [uniqueBaseOn_isBase_iff inter_subset_right] at hB₁ hB₂
  subst hB₁ hB₂; refine ⟨id, bijOn_id _, fun X hX ↦ ?_⟩
  rw [uniqueBaseOn_isBase_iff inter_subset_right, image_id, sdiff_union_of_subset hX]

/-- Every loopy matroid `loopyOn E` is strongly base-orderable. -/
@[simp] theorem loopyOn_isStronglyBaseOrderable (E : Set α) :
    (loopyOn E).IsStronglyBaseOrderable := by
  rw [← uniqueBaseOn_empty]; exact uniqueBaseOn_isStronglyBaseOrderable ∅ E

/-- Every free matroid `freeOn E` is strongly base-orderable. -/
@[simp] theorem freeOn_isStronglyBaseOrderable (E : Set α) :
    (freeOn E).IsStronglyBaseOrderable := by
  rw [← uniqueBaseOn_self]; exact uniqueBaseOn_isStronglyBaseOrderable E E

/-- Every uniform matroid `unifOn E k` is strongly base-orderable. -/
@[simp] theorem unifOn_isStronglyBaseOrderable (E : Set α) (k : ℕ) :
    (unifOn E k).IsStronglyBaseOrderable := by
  classical
  by_cases hk : (k : ℕ∞) ≤ E.encard
  · intro B₁ B₂ hB₁ hB₂
    have hcard_eq : (B₁ \ B₂).encard = (B₂ \ B₁).encard := hB₁.encard_sdiff_eq hB₂
    rw [unifOn_isBase_iff_of_le hk] at hB₁ hB₂
    have hfin₁ := (finite_of_encard_eq_coe hB₁.2).subset (sdiff_subset : B₁ \ B₂ ⊆ B₁)
    have hfin₂ := (finite_of_encard_eq_coe hB₂.2).subset (sdiff_subset : B₂ \ B₁ ⊆ B₂)
    have hncard : (B₁ \ B₂).ncard = (B₂ \ B₁).ncard := by rw [ncard_def, hcard_eq, ← ncard_def]
    let _ : Fintype ↑(B₁ \ B₂) := hfin₁.fintype; let _ : Fintype ↑(B₂ \ B₁) := hfin₂.fintype
    let e : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁) := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, hncard])
    obtain ⟨hbij, hid⟩ := extendEquiv_sdiff_bijOn e
    refine ⟨extendEquiv (B₁ \ B₂) e, hbij, fun X hX ↦ ?_⟩; rw [unifOn_isBase_iff_of_le hk]
    refine ⟨union_subset (sdiff_subset.trans hB₁.1)
      ((Set.image_mono hX).trans (hbij.image_eq.subset.trans hB₂.1)), ?_⟩
    rw [encard_union_eq (disjoint_sdiff_image_of_bijOn_id_inter hbij hid hX),
      (hbij.injOn.mono hX).encard_image, encard_sdiff_add_encard_of_subset hX, hB₁.2]
  · rw [unifOn_eq_freeOn (le_of_not_ge hk)]; exact freeOn_isStronglyBaseOrderable E

/-- Every canonical uniform matroid `unif k n` on `Fin n` is strongly base-orderable. -/
@[simp] theorem unif_isStronglyBaseOrderable (k n : ℕ) :
    (unif k n).IsStronglyBaseOrderable := by rw [unif_def]; exact unifOn_isStronglyBaseOrderable _ k

/-- Every partition matroid `partitionMatroid E P d hP` is strongly base-orderable. -/
theorem partitionMatroid_isStronglyBaseOrderable {ι : Type*} (E : Set α) (P : ι → Set α)
    (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) :
    (partitionMatroid E P d hP).IsStronglyBaseOrderable := by
  let E₀ : Set α := E ∩ ⋃ i, P i; let L : Set α := E \ ⋃ i, P i
  have hdisj : Disjoint E₀ L := disjoint_sdiff_right.mono_left inter_subset_right
  have hdisjE : Disjoint (partitionMatroid E₀ P d hP).E (loopyOn L).E := by
    rw [partitionMatroid_ground, loopyOn_ground]; exact hdisj
  have heq : partitionMatroid E P d hP =
      (partitionMatroid E₀ P d hP).disjointSum (loopyOn L) hdisjE := by
    refine ext_indep (by rw [disjointSum_ground_eq, partitionMatroid_ground,
      partitionMatroid_ground, loopyOn_ground]; dsimp only [E₀, L]; tauto_set) fun I _ ↦ ?_
    rw [partitionMatroid_indep_iff, disjointSum_indep_iff, partitionMatroid_indep_iff,
      loopyOn_indep_iff, loopyOn_ground]
    refine ⟨fun ⟨hIE, hIU, hcap⟩ ↦ ⟨⟨inter_subset_right, inter_subset_left.trans hIU, fun i ↦
        (encard_le_encard (inter_subset_inter_left (P i) inter_subset_left)).trans (hcap i)⟩,
      (disjoint_sdiff_right.mono_left hIU).inter_eq,
      (subset_inter hIE hIU).trans subset_union_left⟩, ?_⟩
    rintro ⟨⟨_, _, hcap⟩, hIL, hIUL⟩
    have hIE : I ⊆ E := hIUL.trans (union_subset inter_subset_left sdiff_subset)
    have hIU : I ⊆ ⋃ i, P i := fun x hx ↦ by
      by_contra hxU; have hmem : x ∈ I ∩ L := ⟨hx, hIE hx, hxU⟩; rw [hIL] at hmem; exact hmem
    have hIE₀ : I ∩ E₀ = I := inter_eq_self_of_subset_left (subset_inter hIE hIU)
    refine ⟨hIE, hIU, fun i ↦ ?_⟩; simpa [hIE₀] using hcap i
  have hmain : (partitionMatroid E₀ P d hP).IsStronglyBaseOrderable := by
    rw [partitionMatroid_eq_disjointSigma_unifOn E₀ P d hP inter_subset_right]
    exact IsStronglyBaseOrderable.disjointSigma
      (fun i ↦ unifOn_isStronglyBaseOrderable (E₀ ∩ P i) (d i)) _
  rw [heq]; exact hmain.disjointSum (loopyOn_isStronglyBaseOrderable L) hdisjE

end Examples

/-! ### 6. Graphic Non-Example: `M(K₄)` -/

section NonExample

private noncomputable def completeFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

private lemma completeFourGraph_isLink {u v : Fin 4} (huv : u ≠ v) :
    completeFourGraph.IsLink s(u, v) u v := by simp [completeFourGraph, huv]

private lemma completeFourGraph_connected : completeFourGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [completeFourGraph]⟩, fun x y _ _ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x y
  · exact Graph.Reachable.refl (by simp [completeFourGraph])
  · exact (completeFourGraph_isLink hne).reachable

private lemma completeFour_isBase_path {a b c d : Fin 4} (hnd : [a, b, c, d].Nodup) :
    completeFourGraph.cycleMatroid.IsBase {s(a, b), s(b, c), s(c, d)} := by
  have h1 := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd, -⟩ := h1
  let B : Set (Sym2 (Fin 4)) := {s(a, b), s(b, c), s(c, d)}
  have hBE : B ⊆ E(completeFourGraph) := by
    rintro e (rfl | rfl | rfl) <;> exact (completeFourGraph_isLink (by assumption)).edge_mem
  rw [completeFourGraph_connected.cycleMatroid_isBase_iff, Graph.isSpanningTree_def]
  refine ⟨hBE, completeFourGraph.restrict_isSpanningSubgraph B,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, ?_⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [completeFourGraph]⟩, fun x y _ _ ↦ ?_⟩
    have hlab : (completeFourGraph.restrict B).IsLink s(a, b) a b :=
      ⟨mem_insert _ _, completeFourGraph_isLink hab⟩
    have hlbc : (completeFourGraph.restrict B).IsLink s(b, c) b c :=
      ⟨mem_insert_of_mem _ (mem_insert _ _), completeFourGraph_isLink hbc⟩
    have hlcd : (completeFourGraph.restrict B).IsLink s(c, d) c d :=
      ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), completeFourGraph_isLink hcd⟩
    have hmem : ∀ z : Fin 4, (completeFourGraph.restrict B).Reachable z a := fun z ↦ by
      have huniv : ([a, b, c, d].toFinset : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; rfl)
      have hz : z ∈ [a, b, c, d] := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Graph.Reachable.refl (by simp [completeFourGraph])
      · exact hlab.symm.reachable
      · exact hlbc.symm.reachable.trans hlab.symm.reachable
      · exact hlcd.symm.reachable.trans (hlbc.symm.reachable.trans hlab.symm.reachable)
    exact (hmem x).trans (hmem y).symm
  · have hne1 : s(a, b) ≠ s(b, c) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne2 : s(a, b) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hne3 : s(b, c) ≠ s(c, d) := by rw [ne_eq, Sym2.eq_iff]; tauto
    have hEB : E(completeFourGraph.restrict B) = B := by
      rw [Graph.edgeSet_restrict, inter_eq_right.mpr hBE]
    rw [show V(completeFourGraph.restrict B).ncard = 4 by simp [completeFourGraph], hEB,
      ncard_insert_of_notMem (by simp [hne1, hne2]),
      ncard_insert_of_notMem (by simp [hne3]), ncard_singleton]

private lemma completeFour_not_indep_triangle {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) {C : Set (Sym2 (Fin 4))} (hsub : {s(a, b), s(b, c), s(c, a)} ⊆ C) :
    ¬ completeFourGraph.cycleMatroid.Indep C := by
  intro hI; rw [Graph.cycleMatroid_indep_iff] at hI
  have h₁ : (completeFourGraph.restrict C).IsLink s(a, b) a b :=
    ⟨hsub (mem_insert _ _), completeFourGraph_isLink hab⟩
  have h₂ : (completeFourGraph.restrict C).IsLink s(b, c) b c :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert _ _)), completeFourGraph_isLink hbc⟩
  have h₃ : (completeFourGraph.restrict C).IsLink s(c, a) c a :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))),
      completeFourGraph_isLink hca⟩
  let q : (completeFourGraph.restrict C).Walk b a :=
    Graph.Walk.cons s(b, c) h₂ (Graph.Walk.cons s(c, a) h₃ Graph.Walk.nil)
  have he_not : s(a, b) ∉ q.edges := by
    simp only [q, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff]; exact ⟨by tauto, by tauto⟩
  exact Graph.isForest_def.mp hI.2 (Graph.Walk.cons s(a, b) h₁ q)
    ((Graph.Walk.cons_isCycle_iff s(a, b) h₁ q).mpr
      ⟨by simp [q, Graph.Walk.isPath_def, hbc, hca, hab.symm], he_not⟩)

/-- **Non-Example Witness**: the graphic cycle matroid `M(K₄)` on `Fin 4` is not base-orderable
(verified via the complementary spanning trees `{s(0, 1), s(0, 2), s(1, 3)}` and
`{s(2, 3), s(0, 3), s(1, 2)}`). -/
theorem not_isBaseOrderable_cycleMatroid_completeFour :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid.IsBaseOrderable := by
  change ¬ completeFourGraph.cycleMatroid.IsBaseOrderable; intro h
  let e01 : Sym2 (Fin 4) := s(0, 1); let e02 : Sym2 (Fin 4) := s(0, 2)
  let e13 : Sym2 (Fin 4) := s(1, 3); let e23 : Sym2 (Fin 4) := s(2, 3)
  let e03 : Sym2 (Fin 4) := s(0, 3); let e12 : Sym2 (Fin 4) := s(1, 2)
  let B₁ : Set (Sym2 (Fin 4)) := {e01, e02, e13}; let B₂ : Set (Sym2 (Fin 4)) := {e23, e03, e12}
  have hB₁ : completeFourGraph.cycleMatroid.IsBase B₁ :=
    (show ({s((2 : Fin 4), 0), s(0, 1), s(1, 3)} : Set (Sym2 (Fin 4))) = B₁ by
      ext e; simp [B₁, e01, e02, e13, Sym2.eq_swap]; tauto) ▸ completeFour_isBase_path (by decide)
  have hB₂ : completeFourGraph.cycleMatroid.IsBase B₂ :=
    (show ({s((0 : Fin 4), 3), s(3, 2), s(2, 1)} : Set (Sym2 (Fin 4))) = B₂ by
      ext e; simp [B₂, e23, e03, e12, Sym2.eq_swap]; tauto) ▸ completeFour_isBase_path (by decide)
  obtain ⟨φ, hbij, hex⟩ := h hB₁ hB₂
  have h02 : e02 ∈ B₁ := mem_insert_of_mem _ (mem_insert _ _)
  have h13 : e13 ∈ B₁ := mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
  have hφ02 : φ e02 = e23 := by
    rcases hbij.mapsTo h02 with h1 | h2 | h3
    · exact h1
    · exfalso; exact completeFour_not_indep_triangle (a := 0) (b := 1) (c := 3) (by decide)
        (by decide) (by decide) (by simp [insert_subset_iff, B₁, e01, e02, e13, e03, Sym2.eq_swap])
        (h2 ▸ (hex e02 h02).1.indep)
    · exfalso; exact completeFour_not_indep_triangle (a := 0) (b := 2) (c := 3) (by decide)
        (by decide) (by decide) (by simp [insert_subset_iff, B₂, e23, e03, e12, e02, Sym2.eq_swap])
        (h3 ▸ (hex e02 h02).2.indep)
  have hφ13 : φ e13 = e23 := by
    rcases hbij.mapsTo h13 with h1 | h2 | h3
    · exact h1
    · exfalso; exact completeFour_not_indep_triangle (a := 1) (b := 2) (c := 3) (by decide)
        (by decide) (by decide) (by simp [insert_subset_iff, B₂, e23, e03, e12, e13, Sym2.eq_swap])
        (h2 ▸ (hex e13 h13).2.indep)
    · exfalso; exact completeFour_not_indep_triangle (a := 0) (b := 1) (c := 2) (by decide)
        (by decide) (by decide) (by simp [insert_subset_iff, B₁, e01, e02, e13, e12, Sym2.eq_swap])
        (h3 ▸ (hex e13 h13).1.indep)
  exact absurd (hbij.injOn h02 h13 (hφ02.trans hφ13.symm)) (by decide)

/-- **Non-Example Witness**: the graphic cycle matroid `M(K₄)` on `Fin 4` is not strongly
base-orderable. -/
theorem not_isStronglyBaseOrderable_cycleMatroid_completeFour :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid.IsStronglyBaseOrderable :=
  fun h ↦ not_isBaseOrderable_cycleMatroid_completeFour h.isBaseOrderable

end NonExample

end Matroid
