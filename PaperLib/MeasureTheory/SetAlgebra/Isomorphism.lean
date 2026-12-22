module

public import PaperLib.MeasureTheory.SetAlgebra.Decompositions

import Mathlib.Algebra.BigOperators.Fin

/-!
# Set-Function Isomorphisms and Intended-Domain Witnesses

This module defines isomorphism of set functions on set algebras (`MeasureTheory.AreSetFnIso`),
proves its equivalence-relation properties and invariance of all properties from the
`PaperLib.MeasureTheory.SetAlgebra` hierarchy, and exhibits non-degenerate intended-domain
positive and separation witnesses:

- **Set-function isomorphism**: `MeasureTheory.AreSetFnIso` (`∃ e : α ≃ β`, preserving
  measurability in both directions and intertwining the set functions), equivalence-relation API
  (`.refl`, `.symm`, `.trans`), preimage characterization `MeasureTheory.areSetFnIso_iff_preimage`,
  and invariance of `IsSetAlgebra`, `IsBoundedOn`, `supNormOn`, `MonotoneOn`, `AntitoneOn`,
  `IsSubmodularOn`, `IsSupermodularOn`, `IsModularOn`, `IsSumDecompOn`, `IsDiffDecompOn`,
  `IsCBoundedSumDecompOn`, `IsCBoundedDiffDecompOn`, `sumDecompMin`, and `diffDecompMin`.
- **Finite-cofinite algebra and infinite-domain witness**: `MeasureTheory.finiteCofiniteAlgebra`,
  a proper set algebra on `ℕ`, and `MeasureTheory.singleEdgeCutNat`, a bounded non-monotone
  non-modular submodular cut function on `ℕ` admitting a `1`-bounded sum-decomposition with
  `sumDecompMin Set.univ singleEdgeCutNat = 1` and strict partition-sum increase under refinement
  (`MeasureTheory.partitionSum_strict_witness`).

## Main declarations

- `MeasureTheory.AreSetFnIso`, `MeasureTheory.areSetFnIso_def`, `MeasureTheory.areSetFnIso_iff`,
  `MeasureTheory.areSetFnIso_iff_mem_image`, `MeasureTheory.areSetFnIso_iff_preimage`,
  `MeasureTheory.AreSetFnIso.refl`, `MeasureTheory.AreSetFnIso.symm`,
  `MeasureTheory.AreSetFnIso.trans`, `MeasureTheory.AreSetFnIso.isSetAlgebra_iff`,
  `MeasureTheory.AreSetFnIso.isBoundedOn_iff`, `MeasureTheory.AreSetFnIso.supNormOn_eq`,
  `MeasureTheory.AreSetFnIso.monotoneOn_iff`, `MeasureTheory.AreSetFnIso.antitoneOn_iff`,
  `MeasureTheory.AreSetFnIso.isSubmodularOn_iff`,
  `MeasureTheory.AreSetFnIso.isSupermodularOn_iff`, `MeasureTheory.AreSetFnIso.isModularOn_iff`,
  `MeasureTheory.AreSetFnIso.exists_isSumDecompOn_iff`,
  `MeasureTheory.AreSetFnIso.exists_isDiffDecompOn_iff`,
  `MeasureTheory.AreSetFnIso.exists_isCBoundedSumDecompOn_iff`,
  `MeasureTheory.AreSetFnIso.exists_isCBoundedDiffDecompOn_iff`,
  `MeasureTheory.AreSetFnIso.sumDecompMin_eq`, `MeasureTheory.AreSetFnIso.diffDecompMin_eq`,
  `MeasureTheory.areSetFnIso_partitionQuotient_of_equiv`.
- `MeasureTheory.finiteCofiniteAlgebra`, `MeasureTheory.isSetAlgebra_finiteCofiniteAlgebra`,
  `MeasureTheory.finiteCofiniteAlgebra_nat_ne_univ`, `MeasureTheory.singleEdgeCutNat`,
  `MeasureTheory.singleEdgeCutNat_witness`, `MeasureTheory.partitionSum_strict_witness`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Finset

namespace MeasureTheory

/-! ### Set-Function Isomorphism and Invariance -/

section SetFnIso

/-- Two set functions `(ℬ₁, φ₁)` and `(ℬ₂, φ₂)` are *isomorphic* if there is a bijection
`e : α ≃ β` preserving measurability in both directions and intertwining `φ₁` and `φ₂`. -/
def AreSetFnIso {α β : Type*} (ℬ₁ : Set (Set α)) (φ₁ : Set α → ℝ)
    (ℬ₂ : Set (Set β)) (φ₂ : Set β → ℝ) : Prop :=
  ∃ e : α ≃ β, (∀ X : Set α, X ∈ ℬ₁ ↔ e '' X ∈ ℬ₂) ∧ ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X

/-- Definitional unfolding of `MeasureTheory.AreSetFnIso`. -/
theorem areSetFnIso_def {α β : Type*} (ℬ₁ : Set (Set α)) (φ₁ : Set α → ℝ)
    (ℬ₂ : Set (Set β)) (φ₂ : Set β → ℝ) :
    AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ =
      (∃ e : α ≃ β, (∀ X : Set α, X ∈ ℬ₁ ↔ e '' X ∈ ℬ₂) ∧ ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X) := rfl

/-- Logical characterization of `MeasureTheory.AreSetFnIso`. -/
@[simp, grind =]
theorem areSetFnIso_iff {α β : Type*} (ℬ₁ : Set (Set α)) (φ₁ : Set α → ℝ)
    (ℬ₂ : Set (Set β)) (φ₂ : Set β → ℝ) :
    AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ ↔
      ∃ e : α ≃ β, (∀ X : Set α, X ∈ ℬ₁ ↔ e '' X ∈ ℬ₂) ∧ ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X :=
  Iff.rfl

/-- Characterization of `MeasureTheory.AreSetFnIso` by explicit forward and inverse image
measurability. -/
theorem areSetFnIso_iff_mem_image {α β : Type*} (ℬ₁ : Set (Set α)) (φ₁ : Set α → ℝ)
    (ℬ₂ : Set (Set β)) (φ₂ : Set β → ℝ) :
    AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ ↔
      ∃ e : α ≃ β, (∀ X ∈ ℬ₁, e '' X ∈ ℬ₂) ∧ (∀ Y ∈ ℬ₂, e.symm '' Y ∈ ℬ₁) ∧
        ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X := by
  rw [areSetFnIso_iff]
  constructor
  · rintro ⟨e, hℬ, hφ⟩
    refine ⟨e, fun X hX ↦ (hℬ X).mp hX, fun Y hY ↦ ?_, hφ⟩
    refine (hℬ (e.symm '' Y)).mpr ?_
    simpa [Equiv.image_symm_eq_preimage] using hY
  · rintro ⟨e, hfwd, hbwd, hφ⟩
    refine ⟨e, fun X ↦ ⟨hfwd X, fun hX ↦ ?_⟩, hφ⟩
    have himg : e.symm '' (e '' X) = X := by ext a; simp
    exact himg ▸ hbwd (e '' X) hX

/-- Characterization of `MeasureTheory.AreSetFnIso` in preimage measurability form (`e` and
`e.symm` measurable). -/
theorem areSetFnIso_iff_preimage {α β : Type*} (ℬ₁ : Set (Set α)) (φ₁ : Set α → ℝ)
    (ℬ₂ : Set (Set β)) (φ₂ : Set β → ℝ) :
    AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ ↔
      ∃ e : α ≃ β, (∀ X ∈ ℬ₁, e.symm ⁻¹' X ∈ ℬ₂) ∧ (∀ Y ∈ ℬ₂, e ⁻¹' Y ∈ ℬ₁) ∧
        ∀ X ∈ ℬ₁, φ₂ (e.symm ⁻¹' X) = φ₁ X := by
  rw [areSetFnIso_iff_mem_image]
  refine exists_congr fun e ↦ ?_
  have h1 : ∀ X : Set α, e '' X = e.symm ⁻¹' X := fun X ↦ (Equiv.image_eq_preimage_symm e X)
  have h2 : ∀ Y : Set β, e.symm '' Y = e ⁻¹' Y := fun Y ↦ (Equiv.image_symm_eq_preimage e Y)
  simp_rw [h1, h2]

/-- Reflexivity of `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.refl {α : Type*} (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    AreSetFnIso ℬ φ ℬ φ :=
  ⟨Equiv.refl α, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Symmetry of `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.symm {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    AreSetFnIso ℬ₂ φ₂ ℬ₁ φ₁ := by
  rw [areSetFnIso_iff] at h ⊢
  obtain ⟨e, hℬ, hφ⟩ := h
  refine ⟨e.symm, fun Y ↦ ?_, fun Y hY ↦ ?_⟩
  · have himg : e '' (e.symm '' Y) = Y := by ext y; simp
    calc Y ∈ ℬ₂ ↔ e '' (e.symm '' Y) ∈ ℬ₂ := by rw [himg]
      _ ↔ e.symm '' Y ∈ ℬ₁ := (hℬ (e.symm '' Y)).symm
  · have hmem : e.symm '' Y ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
    have himg : e '' (e.symm '' Y) = Y := by ext y; simp
    simpa [himg] using (hφ (e.symm '' Y) hmem).symm

/-- Transitivity of `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.trans {α β γ : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} {ℬ₃ : Set (Set γ)} {φ₃ : Set γ → ℝ}
    (h₁₂ : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) (h₂₃ : AreSetFnIso ℬ₂ φ₂ ℬ₃ φ₃) :
    AreSetFnIso ℬ₁ φ₁ ℬ₃ φ₃ := by
  rw [areSetFnIso_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨e₁, hℬ₁, hφ₁⟩ := h₁₂
  obtain ⟨e₂, hℬ₂, hφ₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, fun X ↦ ?_, fun X hX ↦ ?_⟩
  · simpa only [Equiv.coe_trans, Set.image_comp] using (hℬ₁ X).trans (hℬ₂ (e₁ '' X))
  · have he₁ : e₁ '' X ∈ ℬ₂ := (hℬ₁ X).mp hX
    simpa only [Equiv.coe_trans, Set.image_comp] using (hφ₂ (e₁ '' X) he₁).trans (hφ₁ X hX)

private lemma areSetFnIso_isSetAlgebra_mp {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂)
    (h1 : IsSetAlgebra ℬ₁) : IsSetAlgebra ℬ₂ := by
  rw [areSetFnIso_iff] at h
  obtain ⟨e, hℬ, _⟩ := h
  refine ⟨by simpa using (hℬ ∅).mp h1.empty_mem, fun Y hY ↦ ?_, fun Y₁ Y₂ hY₁ hY₂ ↦ ?_⟩
  · have hmem : e.symm '' Y ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
    have hcm := h1.compl_mem hmem
    have heq : e '' (e.symm '' Y)ᶜ = Yᶜ := by ext y; simp
    exact heq ▸ (hℬ _).mp hcm
  · have hm1 : e.symm '' Y₁ ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY₁)
    have hm2 : e.symm '' Y₂ ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY₂)
    have hun := h1.union_mem hm1 hm2
    have heq : e '' (e.symm '' Y₁ ∪ e.symm '' Y₂) = Y₁ ∪ Y₂ := by
      rw [Set.image_union]; ext y; simp
    exact heq ▸ (hℬ _).mp hun

/-- Being a set algebra is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.isSetAlgebra_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsSetAlgebra ℬ₁ ↔ IsSetAlgebra ℬ₂ :=
  ⟨areSetFnIso_isSetAlgebra_mp h, areSetFnIso_isSetAlgebra_mp h.symm⟩

private lemma areSetFnIso_isBoundedOn_mpr {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂)
    (h2 : IsBoundedOn ℬ₂ φ₂) : IsBoundedOn ℬ₁ φ₁ := by
  rw [areSetFnIso_iff] at h
  rw [isBoundedOn_iff] at h2 ⊢
  obtain ⟨e, hℬ, hφ⟩ := h
  obtain ⟨b, hb⟩ := h2
  exact ⟨b, fun X hX ↦ by rw [← hφ X hX]; exact hb (e '' X) ((hℬ X).mp hX)⟩

/-- Boundedness is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.isBoundedOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsBoundedOn ℬ₁ φ₁ ↔ IsBoundedOn ℬ₂ φ₂ :=
  ⟨areSetFnIso_isBoundedOn_mpr h.symm, areSetFnIso_isBoundedOn_mpr h⟩

/-- `supNormOn` is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.supNormOn_eq {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    supNormOn ℬ₁ φ₁ = supNormOn ℬ₂ φ₂ := by
  rw [areSetFnIso_iff] at h
  obtain ⟨e, hℬ, hφ⟩ := h
  have himg : (fun X ↦ |φ₁ X|) '' ℬ₁ = (fun Y ↦ |φ₂ Y|) '' ℬ₂ := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨e '' X, (hℬ X).mp hX, by rw [hφ X hX]⟩
    · rintro ⟨Y, hY, rfl⟩
      have hmem : e.symm '' Y ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
      refine ⟨e.symm '' Y, hmem, ?_⟩
      have himgY : e '' (e.symm '' Y) = Y := by ext z; simp
      rw [← hφ _ hmem, himgY]
  rw [supNormOn_def, supNormOn_def, himg]

private lemma areSetFnIso_monotoneOn_mpr {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂)
    (hm : MonotoneOn φ₂ ℬ₂) : MonotoneOn φ₁ ℬ₁ := by
  rw [areSetFnIso_iff] at h
  obtain ⟨e, hℬ, hφ⟩ := h
  intro X hX Y hY hXY
  rw [← hφ X hX, ← hφ Y hY]
  exact hm ((hℬ X).mp hX) ((hℬ Y).mp hY) (Set.image_mono hXY)

/-- Monotonicity is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.monotoneOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    MonotoneOn φ₁ ℬ₁ ↔ MonotoneOn φ₂ ℬ₂ :=
  ⟨areSetFnIso_monotoneOn_mpr h.symm, areSetFnIso_monotoneOn_mpr h⟩

/-- Antitonicity is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.antitoneOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    AntitoneOn φ₁ ℬ₁ ↔ AntitoneOn φ₂ ℬ₂ := by
  have hneg : AreSetFnIso ℬ₁ (-φ₁) ℬ₂ (-φ₂) := by
    rw [areSetFnIso_iff] at h ⊢
    obtain ⟨e, hℬ, hφ⟩ := h
    exact ⟨e, hℬ, fun X hX ↦ by simp [hφ X hX]⟩
  simpa only [← monotoneOn_neg_iff] using hneg.monotoneOn_iff

private lemma areSetFnIso_isSubmodularOn_mpr {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) (hs : IsSubmodularOn ℬ₂ φ₂) : IsSubmodularOn ℬ₁ φ₁ := by
  rw [areSetFnIso_iff] at h
  obtain ⟨e, hℬ, hφ⟩ := h
  intro A hA B hB
  have hAuB : A ∪ B ∈ ℬ₁ := hℬ₁.union_mem hA hB
  have hAiB : A ∩ B ∈ ℬ₁ := hℬ₁.inter_mem hA hB
  rw [← hφ _ hAuB, ← hφ _ hAiB, ← hφ _ hA, ← hφ _ hB,
    Set.image_union, Set.image_inter e.injective]
  exact hs ((hℬ A).mp hA) ((hℬ B).mp hB)

/-- Submodularity on set algebras is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.isSubmodularOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsSubmodularOn ℬ₁ φ₁ ↔ IsSubmodularOn ℬ₂ φ₂ :=
  ⟨areSetFnIso_isSubmodularOn_mpr (h.isSetAlgebra_iff.mp hℬ₁) h.symm,
   areSetFnIso_isSubmodularOn_mpr hℬ₁ h⟩

/-- Supermodularity on set algebras is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.isSupermodularOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsSupermodularOn ℬ₁ φ₁ ↔ IsSupermodularOn ℬ₂ φ₂ := by
  have hneg : AreSetFnIso ℬ₁ (-φ₁) ℬ₂ (-φ₂) := by
    rw [areSetFnIso_iff] at h ⊢
    obtain ⟨e, hℬ, hφ⟩ := h
    exact ⟨e, hℬ, fun X hX ↦ by simp [hφ X hX]⟩
  simpa only [← isSubmodularOn_neg_iff] using hneg.isSubmodularOn_iff hℬ₁

/-- Modularity on set algebras is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.isModularOn_iff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsModularOn ℬ₁ φ₁ ↔ IsModularOn ℬ₂ φ₂ := by
  simp only [isModularOn_iff_isSubmodularOn_and_isSupermodularOn,
    h.isSubmodularOn_iff hℬ₁, h.isSupermodularOn_iff hℬ₁]

private lemma areSetFnIso_transport_sum {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (e : α ≃ β) (hℬ : ∀ X : Set α, X ∈ ℬ₁ ↔ e '' X ∈ ℬ₂)
    (hφ : ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X)
    {ψ₁ ψ₂ : Set α → ℝ} (hdec : IsSumDecompOn ℬ₁ φ₁ ψ₁ ψ₂) :
    IsSumDecompOn ℬ₂ φ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) (fun Y ↦ ψ₂ (e.symm '' Y)) := by
  have hiso₁ : AreSetFnIso ℬ₁ ψ₁ ℬ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) := by
    rw [areSetFnIso_iff]
    exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
  have hiso₂ : AreSetFnIso ℬ₁ ψ₂ ℬ₂ (fun Y ↦ ψ₂ (e.symm '' Y)) := by
    rw [areSetFnIso_iff]
    exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
  rw [isSumDecompOn_iff]
  refine ⟨(hiso₁.isSubmodularOn_iff hℬ₁).mp hdec.isSubmodularOn_fst,
    (hiso₂.isSubmodularOn_iff hℬ₁).mp hdec.isSubmodularOn_snd,
    hiso₁.monotoneOn_iff.mp hdec.monotoneOn_fst,
    hiso₂.antitoneOn_iff.mp hdec.antitoneOn_snd,
    by simpa using hdec.fst_empty,
    by simpa using hdec.snd_empty,
    fun Y hY ↦ ?_⟩
  have hmem : e.symm '' Y ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
  have himg : e '' (e.symm '' Y) = Y := by ext y; simp
  have h1 := hφ _ hmem
  rw [himg] at h1
  rw [h1]
  exact hdec.apply hmem

private lemma areSetFnIso_transport_diff {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (e : α ≃ β) (hℬ : ∀ X : Set α, X ∈ ℬ₁ ↔ e '' X ∈ ℬ₂)
    (hφ : ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X)
    {ψ₁ ψ₂ : Set α → ℝ} (hdec : IsDiffDecompOn ℬ₁ φ₁ ψ₁ ψ₂) :
    IsDiffDecompOn ℬ₂ φ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) (fun Y ↦ ψ₂ (e.symm '' Y)) := by
  have hiso₁ : AreSetFnIso ℬ₁ ψ₁ ℬ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) := by
    rw [areSetFnIso_iff]
    exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
  have hiso₂ : AreSetFnIso ℬ₁ ψ₂ ℬ₂ (fun Y ↦ ψ₂ (e.symm '' Y)) := by
    rw [areSetFnIso_iff]
    exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
  rw [isDiffDecompOn_iff]
  refine ⟨(hiso₁.isSubmodularOn_iff hℬ₁).mp hdec.isSubmodularOn_fst,
    (hiso₂.isSubmodularOn_iff hℬ₁).mp hdec.isSubmodularOn_snd,
    hiso₁.monotoneOn_iff.mp hdec.monotoneOn_fst,
    hiso₂.monotoneOn_iff.mp hdec.monotoneOn_snd,
    by simpa using hdec.fst_empty,
    by simpa using hdec.snd_empty,
    fun Y hY ↦ ?_⟩
  have hmem : e.symm '' Y ∈ ℬ₁ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
  have himg : e '' (e.symm '' Y) = Y := by ext y; simp
  have h1 := hφ _ hmem
  rw [himg] at h1
  rw [h1]
  exact hdec.apply hmem

/-- Existence of a monotonic sum-decomposition is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.exists_isSumDecompOn_iff {α β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    (∃ ψ₁ ψ₂, IsSumDecompOn ℬ₁ φ₁ ψ₁ ψ₂) ↔ (∃ ψ₁' ψ₂', IsSumDecompOn ℬ₂ φ₂ ψ₁' ψ₂') := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  constructor
  · rintro ⟨ψ₁, ψ₂, hdec⟩
    rw [areSetFnIso_iff] at h
    obtain ⟨e, hℬ, hφ⟩ := h
    exact ⟨_, _, areSetFnIso_transport_sum hℬ₁ e hℬ hφ hdec⟩
  · rintro ⟨ψ₁', ψ₂', hdec⟩
    have hs := h.symm
    rw [areSetFnIso_iff] at hs
    obtain ⟨e, hℬ, hφ⟩ := hs
    exact ⟨_, _, areSetFnIso_transport_sum hℬ₂ e hℬ hφ hdec⟩

/-- Existence of a monotonic diff-decomposition is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.exists_isDiffDecompOn_iff {α β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    (∃ ψ₁ ψ₂, IsDiffDecompOn ℬ₁ φ₁ ψ₁ ψ₂) ↔ (∃ ψ₁' ψ₂', IsDiffDecompOn ℬ₂ φ₂ ψ₁' ψ₂') := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  constructor
  · rintro ⟨ψ₁, ψ₂, hdec⟩
    rw [areSetFnIso_iff] at h
    obtain ⟨e, hℬ, hφ⟩ := h
    exact ⟨_, _, areSetFnIso_transport_diff hℬ₁ e hℬ hφ hdec⟩
  · rintro ⟨ψ₁', ψ₂', hdec⟩
    have hs := h.symm
    rw [areSetFnIso_iff] at hs
    obtain ⟨e, hℬ, hφ⟩ := hs
    exact ⟨_, _, areSetFnIso_transport_diff hℬ₂ e hℬ hφ hdec⟩

/-- Existence of a `c`-bounded monotonic sum-decomposition is invariant under
`MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.exists_isCBoundedSumDecompOn_iff {α β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (c : ℝ) (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    (∃ ψ₁ ψ₂, IsCBoundedSumDecompOn ℬ₁ c φ₁ ψ₁ ψ₂) ↔
      (∃ ψ₁' ψ₂', IsCBoundedSumDecompOn ℬ₂ c φ₂ ψ₁' ψ₂') := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  have hnorm : supNormOn ℬ₁ φ₁ = supNormOn ℬ₂ φ₂ := h.supNormOn_eq
  constructor
  · rintro ⟨ψ₁, ψ₂, hcbd⟩
    rw [isCBoundedSumDecompOn_iff] at hcbd
    obtain ⟨hdec, hb₁, hb₂, hn₁, hn₂⟩ := hcbd
    rw [areSetFnIso_iff] at h
    obtain ⟨e, hℬ, hφ⟩ := h
    have hiso₁ : AreSetFnIso ℬ₁ ψ₁ ℬ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
    have hiso₂ : AreSetFnIso ℬ₁ ψ₂ ℬ₂ (fun Y ↦ ψ₂ (e.symm '' Y)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
    refine ⟨fun Y ↦ ψ₁ (e.symm '' Y), fun Y ↦ ψ₂ (e.symm '' Y), ?_⟩
    rw [isCBoundedSumDecompOn_iff]
    exact ⟨areSetFnIso_transport_sum hℬ₁ e hℬ hφ hdec,
      hiso₁.isBoundedOn_iff.mp hb₁, hiso₂.isBoundedOn_iff.mp hb₂,
      by rw [← hiso₁.supNormOn_eq, ← hnorm]; exact hn₁,
      by rw [← hiso₂.supNormOn_eq, ← hnorm]; exact hn₂⟩
  · rintro ⟨ψ₁', ψ₂', hcbd⟩
    rw [isCBoundedSumDecompOn_iff] at hcbd
    obtain ⟨hdec, hb₁, hb₂, hn₁, hn₂⟩ := hcbd
    have hs := h.symm
    rw [areSetFnIso_iff] at hs
    obtain ⟨e, hℬ, hφ⟩ := hs
    have hiso₁ : AreSetFnIso ℬ₂ ψ₁' ℬ₁ (fun X ↦ ψ₁' (e.symm '' X)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun Y _ ↦ by rw [Equiv.symm_image_image]⟩
    have hiso₂ : AreSetFnIso ℬ₂ ψ₂' ℬ₁ (fun X ↦ ψ₂' (e.symm '' X)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun Y _ ↦ by rw [Equiv.symm_image_image]⟩
    refine ⟨fun X ↦ ψ₁' (e.symm '' X), fun X ↦ ψ₂' (e.symm '' X), ?_⟩
    rw [isCBoundedSumDecompOn_iff]
    exact ⟨areSetFnIso_transport_sum hℬ₂ e hℬ hφ hdec,
      hiso₁.isBoundedOn_iff.mp hb₁, hiso₂.isBoundedOn_iff.mp hb₂,
      by rw [← hiso₁.supNormOn_eq, hnorm]; exact hn₁,
      by rw [← hiso₂.supNormOn_eq, hnorm]; exact hn₂⟩

/-- Existence of a `c`-bounded monotonic diff-decomposition is invariant under
`MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.exists_isCBoundedDiffDecompOn_iff {α β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (c : ℝ) (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    (∃ ψ₁ ψ₂, IsCBoundedDiffDecompOn ℬ₁ c φ₁ ψ₁ ψ₂) ↔
      (∃ ψ₁' ψ₂', IsCBoundedDiffDecompOn ℬ₂ c φ₂ ψ₁' ψ₂') := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  have hnorm : supNormOn ℬ₁ φ₁ = supNormOn ℬ₂ φ₂ := h.supNormOn_eq
  constructor
  · rintro ⟨ψ₁, ψ₂, hcbd⟩
    rw [isCBoundedDiffDecompOn_iff] at hcbd
    obtain ⟨hdec, hb₁, hb₂, hn₁, hn₂⟩ := hcbd
    rw [areSetFnIso_iff] at h
    obtain ⟨e, hℬ, hφ⟩ := h
    have hiso₁ : AreSetFnIso ℬ₁ ψ₁ ℬ₂ (fun Y ↦ ψ₁ (e.symm '' Y)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
    have hiso₂ : AreSetFnIso ℬ₁ ψ₂ ℬ₂ (fun Y ↦ ψ₂ (e.symm '' Y)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun X _ ↦ by rw [Equiv.symm_image_image]⟩
    refine ⟨fun Y ↦ ψ₁ (e.symm '' Y), fun Y ↦ ψ₂ (e.symm '' Y), ?_⟩
    rw [isCBoundedDiffDecompOn_iff]
    exact ⟨areSetFnIso_transport_diff hℬ₁ e hℬ hφ hdec,
      hiso₁.isBoundedOn_iff.mp hb₁, hiso₂.isBoundedOn_iff.mp hb₂,
      by rw [← hiso₁.supNormOn_eq, ← hnorm]; exact hn₁,
      by rw [← hiso₂.supNormOn_eq, ← hnorm]; exact hn₂⟩
  · rintro ⟨ψ₁', ψ₂', hcbd⟩
    rw [isCBoundedDiffDecompOn_iff] at hcbd
    obtain ⟨hdec, hb₁, hb₂, hn₁, hn₂⟩ := hcbd
    have hs := h.symm
    rw [areSetFnIso_iff] at hs
    obtain ⟨e, hℬ, hφ⟩ := hs
    have hiso₁ : AreSetFnIso ℬ₂ ψ₁' ℬ₁ (fun X ↦ ψ₁' (e.symm '' X)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun Y _ ↦ by rw [Equiv.symm_image_image]⟩
    have hiso₂ : AreSetFnIso ℬ₂ ψ₂' ℬ₁ (fun X ↦ ψ₂' (e.symm '' X)) := by
      rw [areSetFnIso_iff]; exact ⟨e, hℬ, fun Y _ ↦ by rw [Equiv.symm_image_image]⟩
    refine ⟨fun X ↦ ψ₁' (e.symm '' X), fun X ↦ ψ₂' (e.symm '' X), ?_⟩
    rw [isCBoundedDiffDecompOn_iff]
    exact ⟨areSetFnIso_transport_diff hℬ₂ e hℬ hφ hdec,
      hiso₁.isBoundedOn_iff.mp hb₁, hiso₂.isBoundedOn_iff.mp hb₂,
      by rw [← hiso₁.supNormOn_eq, hnorm]; exact hn₁,
      by rw [← hiso₂.supNormOn_eq, hnorm]; exact hn₂⟩

/-- `MeasureTheory.sumDecompMin` is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.sumDecompMin_eq {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    sumDecompMin ℬ₁ φ₁ = sumDecompMin ℬ₂ φ₂ := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  have himg : ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
        {p | IsSumDecompOn ℬ₁ φ₁ p.1 p.2}) =
      ((fun p : (Set β → ℝ) × (Set β → ℝ) ↦ p.1 Set.univ) ''
        {p | IsSumDecompOn ℬ₂ φ₂ p.1 p.2}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨ψ₁, ψ₂, hdec, rfl⟩
      rw [areSetFnIso_iff] at h
      obtain ⟨e, hℬ, hφ⟩ := h
      refine ⟨fun Y ↦ ψ₁ (e.symm '' Y), fun Y ↦ ψ₂ (e.symm '' Y),
        areSetFnIso_transport_sum hℬ₁ e hℬ hφ hdec, ?_⟩
      simp
    · rintro ⟨ψ₁', ψ₂', hdec, rfl⟩
      have hs := h.symm
      rw [areSetFnIso_iff] at hs
      obtain ⟨e, hℬ, hφ⟩ := hs
      refine ⟨fun X ↦ ψ₁' (e.symm '' X), fun X ↦ ψ₂' (e.symm '' X),
        areSetFnIso_transport_sum hℬ₂ e hℬ hφ hdec, ?_⟩
      simp
  rw [sumDecompMin_def, sumDecompMin_def, himg]

/-- `MeasureTheory.diffDecompMin` is invariant under `MeasureTheory.AreSetFnIso`. -/
theorem AreSetFnIso.diffDecompMin_eq {α β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    diffDecompMin ℬ₁ φ₁ = diffDecompMin ℬ₂ φ₂ := by
  have hℬ₂ : IsSetAlgebra ℬ₂ := h.isSetAlgebra_iff.mp hℬ₁
  have himg : ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
        {p | IsDiffDecompOn ℬ₁ φ₁ p.1 p.2}) =
      ((fun p : (Set β → ℝ) × (Set β → ℝ) ↦ p.1 Set.univ) ''
        {p | IsDiffDecompOn ℬ₂ φ₂ p.1 p.2}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨ψ₁, ψ₂, hdec, rfl⟩
      rw [areSetFnIso_iff] at h
      obtain ⟨e, hℬ, hφ⟩ := h
      refine ⟨fun Y ↦ ψ₁ (e.symm '' Y), fun Y ↦ ψ₂ (e.symm '' Y),
        areSetFnIso_transport_diff hℬ₁ e hℬ hφ hdec, ?_⟩
      simp
    · rintro ⟨ψ₁', ψ₂', hdec, rfl⟩
      have hs := h.symm
      rw [areSetFnIso_iff] at hs
      obtain ⟨e, hℬ, hφ⟩ := hs
      refine ⟨fun X ↦ ψ₁' (e.symm '' X), fun X ↦ ψ₂' (e.symm '' X),
        areSetFnIso_transport_diff hℬ₂ e hℬ hφ hdec, ?_⟩
      simp
  rw [diffDecompMin_def, diffDecompMin_def, himg]

/-- Reindexing the parts of a partition `P` via an equivalence `e : P.parts ≃ ι` induces a
set-function isomorphism on `partitionQuotient P φ`. -/
theorem areSetFnIso_partitionQuotient_of_equiv {α ι : Type*} {S : Set α}
    (P : Finpartition S) (φ : Set α → ℝ) (e : P.parts ≃ ι) :
    AreSetFnIso Set.univ (partitionQuotient P φ)
      Set.univ (fun B : Set ι ↦ partitionQuotient P φ (e.symm '' B)) := by
  rw [areSetFnIso_iff]
  exact ⟨e, fun _ ↦ Iff.rfl, fun X _ ↦ by rw [Equiv.symm_image_image]⟩

end SetFnIso

/-! ### Genuine Intended-Domain and Non-Vacuity Witnesses -/

section Witnesses

/-- The algebra of finite and cofinite subsets of `α`, a canonical proper set subalgebra when `α`
is infinite. -/
def finiteCofiniteAlgebra (α : Type*) : Set (Set α) :=
  {X : Set α | X.Finite ∨ Xᶜ.Finite}

/-- `MeasureTheory.finiteCofiniteAlgebra α` is a set algebra. -/
theorem isSetAlgebra_finiteCofiniteAlgebra (α : Type*) :
    IsSetAlgebra (finiteCofiniteAlgebra α) where
  empty_mem := Or.inl Set.finite_empty
  compl_mem X hX := by
    rcases hX with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  union_mem X Y hX hY := by
    rcases hX with hX | hX
    · rcases hY with hY | hY
      · exact Or.inl (hX.union hY)
      · exact Or.inr (hY.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
    · exact Or.inr (hX.subset (Set.compl_subset_compl.mpr Set.subset_union_left))

/-- The finite-cofinite algebra on `ℕ` is a strict subalgebra of `Set.univ`. -/
theorem finiteCofiniteAlgebra_nat_ne_univ :
    finiteCofiniteAlgebra ℕ ≠ Set.univ := by
  intro h
  have heven : {n : ℕ | Even n} ∈ finiteCofiniteAlgebra ℕ := by
    rw [h]; exact Set.mem_univ _
  rcases heven with hfin | hcfin
  · obtain ⟨N, hN⟩ := (Set.Finite.bddAbove hfin)
    have hle := hN (show 2 * (N + 1) ∈ {n : ℕ | Even n} from ⟨N + 1, by omega⟩)
    omega
  · obtain ⟨N, hN⟩ := (Set.Finite.bddAbove hcfin)
    have hle := hN (show 2 * (N + 1) + 1 ∈ ({n : ℕ | Even n}ᶜ) from by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.even_iff]
      omega)
    omega

/-- Cut function of the single edge `{0, 1}` on the infinite ground type `ℕ`. -/
noncomputable def singleEdgeCutNat (X : Set ℕ) : ℝ :=
  by classical exact if (0 ∈ X ↔ 1 ∉ X) then 1 else 0

@[simp]
theorem singleEdgeCutNat_empty : singleEdgeCutNat ∅ = 0 := by
  simp [singleEdgeCutNat]

/-- `singleEdgeCutNat` is bounded, submodular, non-monotone, non-modular, and admits a `1`-bounded
sum-decomposition with optimal norm `sumDecompMin Set.univ singleEdgeCutNat = 1`. -/
theorem singleEdgeCutNat_witness :
    IsBoundedOn Set.univ singleEdgeCutNat ∧
    supNormOn Set.univ singleEdgeCutNat = 1 ∧
    IsSubmodularOn Set.univ singleEdgeCutNat ∧
    ¬ IsModularOn Set.univ singleEdgeCutNat ∧
    ¬ MonotoneOn singleEdgeCutNat Set.univ ∧
    ¬ AntitoneOn singleEdgeCutNat Set.univ ∧
    (∃ φ₁ φ₂ : Set ℕ → ℝ, IsCBoundedSumDecompOn Set.univ 1 singleEdgeCutNat φ₁ φ₂) ∧
    sumDecompMin Set.univ singleEdgeCutNat = 1 := by
  classical
  have hval : ∀ X : Set ℕ, singleEdgeCutNat X = (if 0 ∈ X ∨ 1 ∈ X then (1 : ℝ) else 0) +
      (if 0 ∈ X ∧ 1 ∈ X then (-1 : ℝ) else 0) := fun X ↦ by
    simp only [singleEdgeCutNat]
    by_cases h0 : 0 ∈ X <;> by_cases h1 : 1 ∈ X <;> simp [h0, h1]
  let φ₁ : Set ℕ → ℝ := fun X ↦ if 0 ∈ X ∨ 1 ∈ X then 1 else 0
  let φ₂ : Set ℕ → ℝ := fun X ↦ if 0 ∈ X ∧ 1 ∈ X then -1 else 0
  have hsub₁ : IsSubmodularOn Set.univ φ₁ := by
    rw [isSubmodularOn_iff]
    intro A _ B _
    dsimp only [φ₁]
    by_cases a0 : 0 ∈ A <;> by_cases a1 : 1 ∈ A <;>
      by_cases b0 : 0 ∈ B <;> by_cases b1 : 1 ∈ B <;>
      simp only [Set.mem_union, Set.mem_inter_iff, a0, a1, b0, b1] <;> norm_num
  have hsub₂ : IsSubmodularOn Set.univ φ₂ := by
    rw [isSubmodularOn_iff]
    intro A _ B _
    dsimp only [φ₂]
    by_cases a0 : 0 ∈ A <;> by_cases a1 : 1 ∈ A <;>
      by_cases b0 : 0 ∈ B <;> by_cases b1 : 1 ∈ B <;>
      simp only [Set.mem_union, Set.mem_inter_iff, a0, a1, b0, b1] <;> norm_num
  have hm₁ : MonotoneOn φ₁ Set.univ := fun A _ B _ hAB ↦ by
    dsimp only [φ₁]
    by_cases hA : 0 ∈ A ∨ 1 ∈ A <;> by_cases hB : 0 ∈ B ∨ 1 ∈ B
    · simp [hA, hB]
    · exfalso; exact hB (hA.elim (fun h ↦ Or.inl (hAB h)) (fun h ↦ Or.inr (hAB h)))
    · simp [hA, hB]
    · simp [hA, hB]
  have ha₂ : AntitoneOn φ₂ Set.univ := fun A _ B _ hAB ↦ by
    dsimp only [φ₂]
    by_cases hA : 0 ∈ A ∧ 1 ∈ A <;> by_cases hB : 0 ∈ B ∧ 1 ∈ B
    · simp [hA, hB]
    · exfalso; exact hB ⟨hAB hA.1, hAB hA.2⟩
    · simp only [hA, hB, ↓reduceIte]; norm_num
    · simp [hA, hB]
  have hsum : IsSumDecompOn Set.univ singleEdgeCutNat φ₁ φ₂ := by
    rw [isSumDecompOn_iff]
    exact ⟨hsub₁, hsub₂, hm₁, ha₂, by simp [φ₁], by simp [φ₂], fun X _ ↦ hval X⟩
  have hbdd : IsBoundedOn Set.univ singleEdgeCutNat := by
    rw [isBoundedOn_iff]
    exact ⟨1, fun X _ ↦ by
      rw [hval X]; by_cases h0 : 0 ∈ X <;> by_cases h1 : 1 ∈ X <;> simp [h0, h1]⟩
  have hnorm : supNormOn Set.univ singleEdgeCutNat = 1 := by
    apply le_antisymm
    · exact supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ by
        rw [hval X]; by_cases h0 : 0 ∈ X <;> by_cases h1 : 1 ∈ X <;> simp [h0, h1]
    · have h0 := abs_le_supNormOn hbdd (Set.mem_univ ({0} : Set ℕ))
      have hv0 : singleEdgeCutNat {0} = 1 := by rw [hval {0}]; simp
      simpa [hv0] using h0
  have hb₁ : IsBoundedOn Set.univ φ₁ := by
    rw [isBoundedOn_iff]; exact ⟨1, fun X _ ↦ by dsimp [φ₁]; split_ifs <;> norm_num⟩
  have hb₂ : IsBoundedOn Set.univ φ₂ := by
    rw [isBoundedOn_iff]; exact ⟨1, fun X _ ↦ by dsimp [φ₂]; split_ifs <;> norm_num⟩
  have hc : IsCBoundedSumDecompOn Set.univ 1 singleEdgeCutNat φ₁ φ₂ := by
    rw [isCBoundedSumDecompOn_iff]
    exact ⟨hsum, hb₁, hb₂,
      by rw [hnorm, one_mul]; exact supNormOn_le ⟨∅, Set.mem_univ _⟩
          fun X _ ↦ by dsimp [φ₁]; split_ifs <;> norm_num,
      by rw [hnorm, one_mul]; exact supNormOn_le ⟨∅, Set.mem_univ _⟩
          fun X _ ↦ by dsimp [φ₂]; split_ifs <;> norm_num⟩
  have hmin : sumDecompMin Set.univ singleEdgeCutNat = 1 := by
    apply le_antisymm
    · have hle := sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hsum
      have huv : φ₁ Set.univ = 1 := by simp [φ₁]
      exact hle.trans_eq huv
    · refine le_sumDecompMin_of_forall ⟨φ₁, φ₂, hsum⟩ fun ψ₁ ψ₂ hψ ↦ ?_
      have h1 : singleEdgeCutNat {0} ≤ ψ₁ {0} := hψ.le_fst (Set.mem_univ ∅) (Set.mem_univ {0})
      have h2 : ψ₁ {0} ≤ ψ₁ Set.univ :=
        hψ.monotoneOn_fst (Set.mem_univ {0}) (Set.mem_univ Set.univ) (Set.subset_univ _)
      have hv0 : singleEdgeCutNat {0} = 1 := by rw [hval {0}]; simp
      linarith
  refine ⟨hbdd, hnorm, hsum.isSubmodularOn isSetAlgebra_univ, ?_, ?_, ?_, ⟨φ₁, φ₂, hc⟩, hmin⟩
  · intro hm
    have heq := hm.apply (Set.mem_univ ({0} : Set ℕ)) (Set.mem_univ ({1} : Set ℕ))
    have h01 : ({0} : Set ℕ) ∪ {1} = {0, 1} := by ext x; simp [or_comm]
    have h0i1 : ({0} : Set ℕ) ∩ {1} = ∅ := by ext x; simp
    rw [h01, h0i1, hval {0, 1}, hval ∅, hval {0}, hval {1}] at heq
    simp at heq
    norm_num at heq
  · intro hm
    have hle := hm (Set.mem_univ ({0} : Set ℕ)) (Set.mem_univ ({0, 1} : Set ℕ)) (by simp)
    rw [hval {0}, hval {0, 1}] at hle
    simp at hle
    norm_num at hle
  · intro ha
    have hle := ha (Set.mem_univ (∅ : Set ℕ)) (Set.mem_univ ({0} : Set ℕ)) (by simp)
    rw [hval ∅, hval {0}] at hle
    simp at hle
    norm_num at hle

/-- Strict partition refinement inside `finiteCofiniteAlgebra ℕ` gives strict inequality in
`partitionSum`. -/
theorem partitionSum_strict_witness :
    ∃ Q P : Finpartition (Set.univ : Set ℕ),
      IsAlgebraPartition (finiteCofiniteAlgebra ℕ) Q ∧
      IsAlgebraPartition (finiteCofiniteAlgebra ℕ) P ∧
      Q < P ∧
      partitionSum P singleEdgeCutNat < partitionSum Q singleEdgeCutNat := by
  classical
  let q : Fin 2 → Set ℕ
    | 0 => {0}
    | 1 => ({0} : Set ℕ)ᶜ
  have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint q := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      simp_all [q, Function.onFun, disjoint_compl_left]
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), q i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  let Q := Finpartition.ofIndexed Finset.univ q hdisj hcov
  have hQ : IsAlgebraPartition (finiteCofiniteAlgebra ℕ) Q := by
    refine isAlgebraPartition_ofIndexed Finset.univ q hdisj hcov fun i _ ↦ ?_
    fin_cases i
    · exact Or.inl (Set.finite_singleton 0)
    · exact Or.inr (by simp [q])
  have hP : IsAlgebraPartition (finiteCofiniteAlgebra ℕ)
      (⊤ : Finpartition (Set.univ : Set ℕ)) :=
    isAlgebraPartition_top_univ (isSetAlgebra_finiteCofiniteAlgebra ℕ)
  have hlt : Q < (⊤ : Finpartition (Set.univ : Set ℕ)) := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have h0mem : ({0} : Set ℕ) ∈ Q.parts :=
      (Finpartition.mem_ofIndexed_parts Finset.univ q hdisj hcov).mpr
        ⟨(Set.singleton_nonempty 0).ne_empty, 0, Finset.mem_univ 0, rfl⟩
    rw [heq] at h0mem
    have h0univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ h0mem)
    have h1mem : (1 : ℕ) ∈ (Set.univ : Set ℕ) := Set.mem_univ 1
    rw [← h0univ, Set.mem_singleton_iff] at h1mem
    omega
  have hsumQ : partitionSum Q singleEdgeCutNat = 2 := by
    rw [partitionSum_def]
    have h0 : singleEdgeCutNat ∅ = 0 := by simp [singleEdgeCutNat]
    rw [Finpartition.sum_parts_ofIndexed Finset.univ q hdisj hcov h0, Fin.sum_univ_two]
    dsimp only [q]
    have hv0 : singleEdgeCutNat {0} = 1 := by simp [singleEdgeCutNat]
    have hv1 : singleEdgeCutNat ({0} : Set ℕ)ᶜ = 1 := by simp [singleEdgeCutNat]
    rw [hv0, hv1]; norm_num
  have hsumP : partitionSum (⊤ : Finpartition (Set.univ : Set ℕ)) singleEdgeCutNat = 0 := by
    rw [partitionSum_def]
    have htop : (⊤ : Finpartition (Set.univ : Set ℕ)).parts = {Set.univ} := by
      refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
      obtain ⟨p, hp⟩ := Finpartition.parts_nonempty
        (⊤ : Finpartition (Set.univ : Set ℕ)) Set.univ_nonempty.ne_empty
      rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hp)] at hp
      exact Finset.singleton_subset_iff.mpr hp
    rw [htop, Finset.sum_singleton]
    simp [singleEdgeCutNat]
  exact ⟨Q, ⊤, hQ, hP, hlt, by linarith⟩

end Witnesses

end MeasureTheory
