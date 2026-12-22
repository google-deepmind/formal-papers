/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.AffineFlat

/-!
# Flat Transversals, $(\aleph_0, q)$-Properties, and $k$-Collections

Reusable combinatorial and geometric transversal primitives in Euclidean and real vector spaces:
general set-family transversals and the $(\aleph_0, q)$-property, $k$-flat and hyperplane
transversals, $k$-collections, tail hyperplane collections, $k$-independence, pigeonhole and
pierced-removal stability, infinitude of $k$-flats, and injectivity of $(d - 1)$-independent
sequences.

## Main declarations

- **General transversals and $(\aleph_0, q)$-property (`Set`)**:
  - `Set.IsTransversal`, `Set.isTransversal_def`, `Set.isTransversal_iff`,
    `Set.IsTransversal.subset`, `Set.IsTransversal.exists_inter`, `Set.IsTransversal.mono_left`,
    `Set.IsTransversal.union_left`, `Set.isTransversal_empty_left`
  - `Set.HasFiniteTransversal`, `Set.hasFiniteTransversal_def`, `Set.hasFiniteTransversal_iff`,
    `Set.HasFiniteTransversal.mono`, `Set.HasFiniteTransversal.union`,
    `Set.hasFiniteTransversal_empty`, `Set.hasFiniteTransversal_iUnion_finset`
  - `Set.HasAlephZeroProperty`, `Set.hasAlephZeroProperty_def`, `Set.hasAlephZeroProperty_iff`
- **$k$-flats, $k$-collections, tail collections, and $k$-independence (`EuclideanGeometry`)**:
  - `EuclideanGeometry.kFlats`, `EuclideanGeometry.mem_kFlats_iff`,
    `EuclideanGeometry.hyperplanes`, `EuclideanGeometry.mem_hyperplanes_iff`,
    `EuclideanGeometry.hyperplanes_eq_kFlats_pred`, `EuclideanGeometry.infinite_kFlats`
  - `EuclideanGeometry.IsKTransversal`, `EuclideanGeometry.HasFiniteKTransversal`,
    `EuclideanGeometry.IsHyperplaneTransversal`, `EuclideanGeometry.HasFiniteHyperplaneTransversal`
  - `EuclideanGeometry.IsKCollection`, `EuclideanGeometry.IsHyperplaneCollection`,
    `EuclideanGeometry.isHyperplaneCollection_iff_isKCollection`,
    `EuclideanGeometry.IsTailHyperplaneCollection`,
    `EuclideanGeometry.isTailHyperplaneCollection_const_iff`,
    `EuclideanGeometry.not_isTailHyperplaneCollection_iff`
  - `EuclideanGeometry.IsKIndependent`, `EuclideanGeometry.IsKIndependentSeq`,
    `EuclideanGeometry.isKIndependentSeq_iff_hyperplane`,
    `EuclideanGeometry.IsKIndependentSeq.injective_of_nonempty`,
    `EuclideanGeometry.IsKIndependentSeq.infinite_range_of_nonempty`,
    `EuclideanGeometry.IsKIndependentSeq.isKIndependent_range`
  - Pigeonhole and pierced-removal stability lemmas (`exists_mem_of_subset_biUnion_finset`,
    `sdiff`, `diff_pierced`) for `IsKCollection`, `IsHyperplaneCollection`, and
    `IsTailHyperplaneCollection`, plus planar transversal witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi, *A geometric proof of the infinite $(p,
  q)$-theorem for hyperplane piercing*, arXiv:2402.10012 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace

/-! ### 1. General set-family transversals and the $(\aleph_0, q)$-property -/

namespace Set

section Transversals

variable {α : Type*}

/-- A family `𝒮` of sets is a `𝒢`-transversal of `ℱ` if `𝒮 ⊆ 𝒢` and every `B ∈ ℱ` meets some
`S ∈ 𝒮`. -/
def IsTransversal (ℱ 𝒢 𝒮 : Set (Set α)) : Prop :=
  𝒮 ⊆ 𝒢 ∧ ∀ B ∈ ℱ, ∃ S ∈ 𝒮, (B ∩ S).Nonempty

lemma isTransversal_def {ℱ 𝒢 𝒮 : Set (Set α)} :
    IsTransversal ℱ 𝒢 𝒮 = (𝒮 ⊆ 𝒢 ∧ ∀ B ∈ ℱ, ∃ S ∈ 𝒮, (B ∩ S).Nonempty) := by rfl

lemma isTransversal_iff {ℱ 𝒢 𝒮 : Set (Set α)} :
    IsTransversal ℱ 𝒢 𝒮 ↔ 𝒮 ⊆ 𝒢 ∧ ∀ B ∈ ℱ, ∃ S ∈ 𝒮, (B ∩ S).Nonempty := Iff.rfl

lemma IsTransversal.subset {ℱ 𝒢 𝒮 : Set (Set α)} (h : IsTransversal ℱ 𝒢 𝒮) : 𝒮 ⊆ 𝒢 := h.1

lemma IsTransversal.exists_inter {ℱ 𝒢 𝒮 : Set (Set α)} (h : IsTransversal ℱ 𝒢 𝒮) {B : Set α}
    (hB : B ∈ ℱ) : ∃ S ∈ 𝒮, (B ∩ S).Nonempty := h.2 B hB

lemma IsTransversal.mono_left {ℱ₁ ℱ₂ 𝒢 𝒮 : Set (Set α)} (h : IsTransversal ℱ₂ 𝒢 𝒮)
    (hsub : ℱ₁ ⊆ ℱ₂) : IsTransversal ℱ₁ 𝒢 𝒮 := ⟨h.1, fun B hB ↦ h.2 B (hsub hB)⟩

lemma IsTransversal.union_left {ℱ₁ ℱ₂ 𝒢 𝒮₁ 𝒮₂ : Set (Set α)} (h₁ : IsTransversal ℱ₁ 𝒢 𝒮₁)
    (h₂ : IsTransversal ℱ₂ 𝒢 𝒮₂) : IsTransversal (ℱ₁ ∪ ℱ₂) 𝒢 (𝒮₁ ∪ 𝒮₂) := by
  refine ⟨Set.union_subset h₁.1 h₂.1, fun B hB ↦ ?_⟩
  rcases hB with hB₁ | hB₂
  · obtain ⟨S, hS, hBS⟩ := h₁.2 B hB₁; exact ⟨S, Or.inl hS, hBS⟩
  · obtain ⟨S, hS, hBS⟩ := h₂.2 B hB₂; exact ⟨S, Or.inr hS, hBS⟩

@[simp]
lemma isTransversal_empty_left {𝒢 𝒮 : Set (Set α)} :
    IsTransversal (∅ : Set (Set α)) 𝒢 𝒮 ↔ 𝒮 ⊆ 𝒢 := by simp [isTransversal_def]

/-- A set family `ℱ` admits a finite `𝒢`-transversal. -/
def HasFiniteTransversal (ℱ 𝒢 : Set (Set α)) : Prop := ∃ 𝒮, 𝒮.Finite ∧ IsTransversal ℱ 𝒢 𝒮

lemma hasFiniteTransversal_def {ℱ 𝒢 : Set (Set α)} :
    HasFiniteTransversal ℱ 𝒢 = (∃ 𝒮, 𝒮.Finite ∧ IsTransversal ℱ 𝒢 𝒮) := by rfl

lemma hasFiniteTransversal_iff {ℱ 𝒢 : Set (Set α)} :
    HasFiniteTransversal ℱ 𝒢 ↔ ∃ 𝒮, 𝒮.Finite ∧ IsTransversal ℱ 𝒢 𝒮 := Iff.rfl

lemma HasFiniteTransversal.mono {ℱ₁ ℱ₂ 𝒢 : Set (Set α)} (h : HasFiniteTransversal ℱ₂ 𝒢)
    (hsub : ℱ₁ ⊆ ℱ₂) : HasFiniteTransversal ℱ₁ 𝒢 :=
  let ⟨𝒮, hfin, htrans⟩ := h; ⟨𝒮, hfin, htrans.mono_left hsub⟩

lemma HasFiniteTransversal.union {ℱ₁ ℱ₂ 𝒢 : Set (Set α)} (h₁ : HasFiniteTransversal ℱ₁ 𝒢)
    (h₂ : HasFiniteTransversal ℱ₂ 𝒢) : HasFiniteTransversal (ℱ₁ ∪ ℱ₂) 𝒢 := by
  obtain ⟨𝒮₁, hfin₁, htr₁⟩ := h₁; obtain ⟨𝒮₂, hfin₂, htr₂⟩ := h₂
  exact ⟨𝒮₁ ∪ 𝒮₂, hfin₁.union hfin₂, htr₁.union_left htr₂⟩

@[simp]
lemma hasFiniteTransversal_empty {𝒢 : Set (Set α)} : HasFiniteTransversal (∅ : Set (Set α)) 𝒢 :=
  ⟨∅, Set.finite_empty, isTransversal_empty_left.mpr (Set.empty_subset _)⟩

/-- A finite union of set families admitting finite `𝒢`-transversals admits a finite
`𝒢`-transversal. -/
theorem hasFiniteTransversal_iUnion_finset {ι : Type*} (I : Finset ι) (ℱ : ι → Set (Set α))
    {𝒢 : Set (Set α)} (h : ∀ i ∈ I, HasFiniteTransversal (ℱ i) 𝒢) :
    HasFiniteTransversal (⋃ i ∈ I, ℱ i) 𝒢 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A set family `ℱ` has the $(\aleph_0, q)$-property with respect to `𝒢` if every infinite
subfamily `ℱ' ⊆ ℱ` contains `q` distinct sets all pierced by a single member of `𝒢`. -/
def HasAlephZeroProperty (q : ℕ) (ℱ 𝒢 : Set (Set α)) : Prop :=
  ∀ ℱ' ⊆ ℱ, ℱ'.Infinite →
    ∃ T : Finset (Set α), T.card = q ∧ (T : Set (Set α)) ⊆ ℱ' ∧
      ∃ G ∈ 𝒢, ∀ B ∈ T, (B ∩ G).Nonempty

lemma hasAlephZeroProperty_def {q : ℕ} {ℱ 𝒢 : Set (Set α)} :
    HasAlephZeroProperty q ℱ 𝒢 =
      (∀ ℱ' ⊆ ℱ, ℱ'.Infinite →
        ∃ T : Finset (Set α), T.card = q ∧ (T : Set (Set α)) ⊆ ℱ' ∧
          ∃ G ∈ 𝒢, ∀ B ∈ T, (B ∩ G).Nonempty) := by rfl

lemma hasAlephZeroProperty_iff {q : ℕ} {ℱ 𝒢 : Set (Set α)} :
    HasAlephZeroProperty q ℱ 𝒢 ↔
      ∀ ℱ' ⊆ ℱ, ℱ'.Infinite →
        ∃ T : Finset (Set α), T.card = q ∧ (T : Set (Set α)) ⊆ ℱ' ∧
          ∃ G ∈ 𝒢, ∀ B ∈ T, (B ∩ G).Nonempty := Iff.rfl

end Transversals

end Set

/-! ### 2. $k$-flats, $k$-collections, tail collections, and $k$-independence -/

namespace EuclideanGeometry

/-- The family of carrier sets of all affine $k$-flats in `E`. -/
def kFlats (E : Type*) [AddCommGroup E] [Module ℝ E] (k : ℕ) : Set (Set E) :=
  {S : Set E | ∃ H : AffineSubspace ℝ E, H.IsKFlat k ∧ (H : Set E) = S}

/-- The family of carrier sets of all affine hyperplanes in `E`. -/
def hyperplanes (E : Type*) [AddCommGroup E] [Module ℝ E] : Set (Set E) :=
  {S : Set E | ∃ H : AffineSubspace ℝ E, H.IsAffineHyperplane ∧ (H : Set E) = S}

section FlatFamilies

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp]
lemma mem_kFlats_iff {k : ℕ} {S : Set E} :
    S ∈ kFlats E k ↔ ∃ H : AffineSubspace ℝ E, H.IsKFlat k ∧ (H : Set E) = S := Iff.rfl

@[simp]
lemma mem_hyperplanes_iff {S : Set E} :
    S ∈ hyperplanes E ↔ ∃ H : AffineSubspace ℝ E, H.IsAffineHyperplane ∧ (H : Set E) = S :=
  Iff.rfl

/-- In a positive-dimensional finite-dimensional real vector space `E`, the family of affine
hyperplanes coincides with the family of `(Module.finrank ℝ E - 1)`-flats. -/
theorem hyperplanes_eq_kFlats_pred [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) :
    hyperplanes E = kFlats E (Module.finrank ℝ E - 1) := by
  ext S; simp [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred hd]

/-- A $k$-transversal of a set family `ℱ` in `E` is a `kFlats E k`-transversal. -/
def IsKTransversal (k : ℕ) (ℱ 𝒮 : Set (Set E)) : Prop := Set.IsTransversal ℱ (kFlats E k) 𝒮

lemma isKTransversal_def {k : ℕ} {ℱ 𝒮 : Set (Set E)} :
    IsKTransversal k ℱ 𝒮 = Set.IsTransversal ℱ (kFlats E k) 𝒮 := by rfl

lemma isKTransversal_iff {k : ℕ} {ℱ 𝒮 : Set (Set E)} :
    IsKTransversal k ℱ 𝒮 ↔ Set.IsTransversal ℱ (kFlats E k) 𝒮 := Iff.rfl

/-- `ℱ` admits a finite $k$-transversal. -/
def HasFiniteKTransversal (k : ℕ) (ℱ : Set (Set E)) : Prop :=
  Set.HasFiniteTransversal ℱ (kFlats E k)

lemma hasFiniteKTransversal_def {k : ℕ} {ℱ : Set (Set E)} :
    HasFiniteKTransversal k ℱ = Set.HasFiniteTransversal ℱ (kFlats E k) := by rfl

lemma hasFiniteKTransversal_iff {k : ℕ} {ℱ : Set (Set E)} :
    HasFiniteKTransversal k ℱ ↔ Set.HasFiniteTransversal ℱ (kFlats E k) := Iff.rfl

/-- A hyperplane transversal of a set family `ℱ` in `E`. -/
def IsHyperplaneTransversal (ℱ 𝒮 : Set (Set E)) : Prop := Set.IsTransversal ℱ (hyperplanes E) 𝒮

lemma isHyperplaneTransversal_def {ℱ 𝒮 : Set (Set E)} :
    IsHyperplaneTransversal ℱ 𝒮 = Set.IsTransversal ℱ (hyperplanes E) 𝒮 := by rfl

lemma isHyperplaneTransversal_iff {ℱ 𝒮 : Set (Set E)} :
    IsHyperplaneTransversal ℱ 𝒮 ↔ Set.IsTransversal ℱ (hyperplanes E) 𝒮 := Iff.rfl

/-- `ℱ` admits a finite hyperplane transversal. -/
def HasFiniteHyperplaneTransversal (ℱ : Set (Set E)) : Prop :=
  Set.HasFiniteTransversal ℱ (hyperplanes E)

lemma hasFiniteHyperplaneTransversal_def {ℱ : Set (Set E)} :
    HasFiniteHyperplaneTransversal ℱ = Set.HasFiniteTransversal ℱ (hyperplanes E) := by rfl

lemma hasFiniteHyperplaneTransversal_iff {ℱ : Set (Set E)} :
    HasFiniteHyperplaneTransversal ℱ ↔ Set.HasFiniteTransversal ℱ (hyperplanes E) := Iff.rfl

/-- A family `ℱ` of sets in `E` is a $k$-collection if it does not admit a finite
$k$-transversal. -/
def IsKCollection (k : ℕ) (ℱ : Set (Set E)) : Prop := ¬ HasFiniteKTransversal k ℱ

lemma isKCollection_def {k : ℕ} {ℱ : Set (Set E)} :
    IsKCollection k ℱ = ¬ HasFiniteKTransversal k ℱ := by rfl

lemma isKCollection_iff {k : ℕ} {ℱ : Set (Set E)} :
    IsKCollection k ℱ ↔ ¬ HasFiniteKTransversal k ℱ := Iff.rfl

/-- A family `ℱ` of sets in `E` is a hyperplane collection if it does not admit a finite
hyperplane transversal. -/
def IsHyperplaneCollection (ℱ : Set (Set E)) : Prop := ¬ HasFiniteHyperplaneTransversal ℱ

lemma isHyperplaneCollection_def {ℱ : Set (Set E)} :
    IsHyperplaneCollection ℱ = ¬ HasFiniteHyperplaneTransversal ℱ := by rfl

lemma isHyperplaneCollection_iff {ℱ : Set (Set E)} :
    IsHyperplaneCollection ℱ ↔ ¬ HasFiniteHyperplaneTransversal ℱ := Iff.rfl

/-- In positive finite dimension, hyperplane collections coincide with
`(Module.finrank ℝ E - 1)`-collections. -/
theorem isHyperplaneCollection_iff_isKCollection [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) {ℱ : Set (Set E)} :
    IsHyperplaneCollection ℱ ↔ IsKCollection (Module.finrank ℝ E - 1) ℱ := by
  rw [isHyperplaneCollection_def, isKCollection_def, hasFiniteHyperplaneTransversal_def,
    hasFiniteKTransversal_def, hyperplanes_eq_kFlats_pred hd]

/-- A sequence `ℱ : ℕ → Set (Set E)` of set families is a tail hyperplane collection if every tail
union `⋃ n ≥ N, ℱ n` fails to admit a finite hyperplane transversal. -/
def IsTailHyperplaneCollection (ℱ : ℕ → Set (Set E)) : Prop :=
  ∀ N : ℕ, IsHyperplaneCollection (⋃ n ≥ N, ℱ n)

lemma isTailHyperplaneCollection_def {ℱ : ℕ → Set (Set E)} :
    IsTailHyperplaneCollection ℱ = (∀ N : ℕ, IsHyperplaneCollection (⋃ n ≥ N, ℱ n)) := by rfl

lemma isTailHyperplaneCollection_iff {ℱ : ℕ → Set (Set E)} :
    IsTailHyperplaneCollection ℱ ↔ ∀ N : ℕ, IsHyperplaneCollection (⋃ n ≥ N, ℱ n) := Iff.rfl

/-- A constant sequence `fun _ ↦ ℱ` is a tail hyperplane collection iff `ℱ` is a hyperplane
collection. -/
theorem isTailHyperplaneCollection_const_iff {ℱ : Set (Set E)} :
    IsTailHyperplaneCollection (fun _ : ℕ ↦ ℱ) ↔ IsHyperplaneCollection ℱ := by
  rw [isTailHyperplaneCollection_iff]
  refine ⟨fun h ↦ by have h0 := h 0; rwa [show (⋃ n ≥ (0 : ℕ), ℱ) = ℱ by ext B; simp] at h0,
    fun h N ↦ ?_⟩
  have heq : (⋃ n ≥ N, ℱ) = ℱ := by
    ext B; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, _, hB⟩ ↦ hB, fun hB ↦ ⟨N, le_rfl, hB⟩⟩
  rwa [heq]

/-- Negation of `IsTailHyperplaneCollection`: there exists a tail threshold `N` and a finite set of
hyperplanes piercing every `ℱ n` with `n ≥ N`. -/
theorem not_isTailHyperplaneCollection_iff {ℱ : ℕ → Set (Set E)} :
    ¬ IsTailHyperplaneCollection ℱ ↔
      ∃ N : ℕ, ∃ 𝒮 : Set (Set E), 𝒮.Finite ∧ ∀ n ≥ N, IsHyperplaneTransversal (ℱ n) 𝒮 := by
  rw [isTailHyperplaneCollection_iff]
  push Not
  refine exists_congr fun N ↦ ?_
  rw [isHyperplaneCollection_def, not_not, hasFiniteHyperplaneTransversal_def,
    Set.hasFiniteTransversal_def]
  refine exists_congr fun 𝒮 ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.isTransversal_def, isHyperplaneTransversal_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨hs, hp⟩ n hn ↦ ⟨hs, fun B hB ↦ hp B ⟨n, hn, hB⟩⟩,
    fun h ↦ ⟨(h N le_rfl).1, fun B ⟨n, hn, hB⟩ ↦ (h n hn).2 B hB⟩⟩

lemma IsKCollection.mono {k : ℕ} {ℱ₁ ℱ₂ : Set (Set E)} (h : IsKCollection k ℱ₁)
    (hsub : ℱ₁ ⊆ ℱ₂) : IsKCollection k ℱ₂ := fun hfin ↦ h (hfin.mono hsub)

lemma IsHyperplaneCollection.mono {ℱ₁ ℱ₂ : Set (Set E)} (h : IsHyperplaneCollection ℱ₁)
    (hsub : ℱ₁ ⊆ ℱ₂) : IsHyperplaneCollection ℱ₂ := fun hfin ↦ h (hfin.mono hsub)

lemma IsTailHyperplaneCollection.mono {ℱ₁ ℱ₂ : ℕ → Set (Set E)}
    (h : IsTailHyperplaneCollection ℱ₁) (hsub : ∀ n, ℱ₁ n ⊆ ℱ₂ n) :
    IsTailHyperplaneCollection ℱ₂ := fun N ↦ (h N).mono (Set.iUnion₂_mono fun n _ ↦ hsub n)

private lemma not_hasFiniteTransversal_sdiff {α : Type*} {ℱ ℱ' 𝒢 : Set (Set α)}
    (hℱ : ¬ Set.HasFiniteTransversal ℱ 𝒢) (hℱ' : Set.HasFiniteTransversal ℱ' 𝒢) :
    ¬ Set.HasFiniteTransversal (ℱ \ ℱ') 𝒢 := fun hrem ↦
  hℱ ((hℱ'.union hrem).mono fun B hB ↦ by
    by_cases h : B ∈ ℱ'
    · exact Or.inl h
    · exact Or.inr ⟨hB, h⟩)

/-- Pigeonhole principle for $k$-collections: if a $k$-collection `ℱ` is covered by finitely many
subfamilies `𝒢 i` (`i ∈ I`), then some `𝒢 i` is itself a $k$-collection. -/
theorem IsKCollection.exists_mem_of_subset_biUnion_finset {ι : Type*} {k : ℕ} {ℱ : Set (Set E)}
    (hℱ : IsKCollection k ℱ) (I : Finset ι) (𝒢 : ι → Set (Set E)) (hsub : ℱ ⊆ ⋃ i ∈ I, 𝒢 i) :
    ∃ i ∈ I, IsKCollection k (𝒢 i) := by
  by_contra hall; push Not at hall
  have hfin : ∀ i ∈ I, Set.HasFiniteTransversal (𝒢 i) (kFlats E k) := fun i hi ↦ by
    have hni := hall i hi
    rwa [isKCollection_def, not_not, hasFiniteKTransversal_def] at hni
  exact hℱ ((Set.hasFiniteTransversal_iUnion_finset I 𝒢 hfin).mono hsub)

/-- Removing any subfamily `ℱ'` admitting a finite $k$-transversal from a $k$-collection `ℱ`
leaves a $k$-collection `ℱ \ ℱ'`. -/
theorem IsKCollection.sdiff {k : ℕ} {ℱ ℱ' : Set (Set E)} (hℱ : IsKCollection k ℱ)
    (hℱ' : HasFiniteKTransversal k ℱ') : IsKCollection k (ℱ \ ℱ') :=
  not_hasFiniteTransversal_sdiff hℱ hℱ'

/-- Removing all sets pierced by a finite family of $k$-flats from a $k$-collection leaves a
$k$-collection. -/
theorem IsKCollection.diff_pierced {k : ℕ} {ℱ 𝒮 : Set (Set E)} (hℱ : IsKCollection k ℱ)
    (h𝒮_fin : 𝒮.Finite) (h𝒮_sub : 𝒮 ⊆ kFlats E k) :
    IsKCollection k {B ∈ ℱ | ∀ S ∈ 𝒮, ¬ (B ∩ S).Nonempty} := by
  have hpierced : HasFiniteKTransversal k {B : Set E | ∃ S ∈ 𝒮, (B ∩ S).Nonempty} :=
    ⟨𝒮, h𝒮_fin, h𝒮_sub, fun _ hB ↦ hB⟩
  exact (hℱ.sdiff hpierced).mono fun B ⟨hBℱ, hdisj⟩ ↦ ⟨hBℱ, fun S hS hne ↦ hdisj ⟨S, hS, hne⟩⟩

/-- Pigeonhole principle for hyperplane collections: if a hyperplane collection `ℱ` is covered by
finitely many subfamilies `𝒢 i` (`i ∈ I`), then some `𝒢 i` is a hyperplane collection. -/
theorem IsHyperplaneCollection.exists_mem_of_subset_biUnion_finset {ι : Type*} {ℱ : Set (Set E)}
    (hℱ : IsHyperplaneCollection ℱ) (I : Finset ι) (𝒢 : ι → Set (Set E))
    (hsub : ℱ ⊆ ⋃ i ∈ I, 𝒢 i) :
    ∃ i ∈ I, IsHyperplaneCollection (𝒢 i) := by
  by_contra hall; push Not at hall
  have hfin : ∀ i ∈ I, Set.HasFiniteTransversal (𝒢 i) (hyperplanes E) := fun i hi ↦ by
    have hni := hall i hi
    rwa [isHyperplaneCollection_def, not_not, hasFiniteHyperplaneTransversal_def] at hni
  exact hℱ ((Set.hasFiniteTransversal_iUnion_finset I 𝒢 hfin).mono hsub)

/-- Removing any subfamily `ℱ'` admitting a finite hyperplane transversal from a hyperplane
collection `ℱ` leaves a hyperplane collection `ℱ \ ℱ'`. -/
theorem IsHyperplaneCollection.sdiff {ℱ ℱ' : Set (Set E)} (hℱ : IsHyperplaneCollection ℱ)
    (hℱ' : HasFiniteHyperplaneTransversal ℱ') : IsHyperplaneCollection (ℱ \ ℱ') :=
  not_hasFiniteTransversal_sdiff hℱ hℱ'

/-- Removing all sets pierced by a finite family of hyperplanes from a hyperplane collection leaves
a hyperplane collection. -/
theorem IsHyperplaneCollection.diff_pierced {ℱ 𝒮 : Set (Set E)} (hℱ : IsHyperplaneCollection ℱ)
    (h𝒮_fin : 𝒮.Finite) (h𝒮_sub : 𝒮 ⊆ hyperplanes E) :
    IsHyperplaneCollection {B ∈ ℱ | ∀ S ∈ 𝒮, ¬ (B ∩ S).Nonempty} := by
  have hpierced : HasFiniteHyperplaneTransversal {B : Set E | ∃ S ∈ 𝒮, (B ∩ S).Nonempty} :=
    ⟨𝒮, h𝒮_fin, h𝒮_sub, fun _ hB ↦ hB⟩
  exact (hℱ.sdiff hpierced).mono fun B ⟨hBℱ, hdisj⟩ ↦ ⟨hBℱ, fun S hS hne ↦ hdisj ⟨S, hS, hne⟩⟩

/-- Pigeonhole principle for tail hyperplane collections: if `ℱ n ⊆ ⋃ i ∈ I, 𝒢 i n` for all `n`,
then some `𝒢 i` (`i ∈ I`) is a tail hyperplane collection. -/
theorem IsTailHyperplaneCollection.exists_mem_of_subset_biUnion_finset {ι : Type*}
    {ℱ : ℕ → Set (Set E)} (hℱ : IsTailHyperplaneCollection ℱ) (I : Finset ι)
    (𝒢 : ι → ℕ → Set (Set E)) (hsub : ∀ n, ℱ n ⊆ ⋃ i ∈ I, 𝒢 i n) :
    ∃ i ∈ I, IsTailHyperplaneCollection (𝒢 i) := by
  by_contra hall; push Not at hall
  have hchoose : ∀ i ∈ I, ∃ N, HasFiniteHyperplaneTransversal (⋃ n ≥ N, 𝒢 i n) := fun i hi ↦ by
    have hnot := hall i hi; rw [isTailHyperplaneCollection_iff] at hnot; push Not at hnot
    obtain ⟨N, hN⟩ := hnot; exact ⟨N, by rwa [isHyperplaneCollection_def, not_not] at hN⟩
  classical
  let N_fn : ι → ℕ := fun i ↦ if hi : i ∈ I then (hchoose i hi).choose else 0
  let N0 : ℕ := I.sup N_fn
  have htail_i : ∀ i ∈ I, HasFiniteHyperplaneTransversal (⋃ n ≥ N0, 𝒢 i n) := fun i hi ↦ by
    have hle : N_fn i ≤ N0 := Finset.le_sup (f := N_fn) hi
    have hN : HasFiniteHyperplaneTransversal (⋃ n ≥ N_fn i, 𝒢 i n) := by
      simpa [N_fn, hi] using (hchoose i hi).choose_spec
    exact hN.mono fun B hB ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hB ⊢
      obtain ⟨n, hn, hBn⟩ := hB; exact ⟨n, hle.trans hn, hBn⟩
  have hcover : (⋃ n ≥ N0, ℱ n) ⊆ ⋃ i ∈ I, ⋃ n ≥ N0, 𝒢 i n := fun B hB ↦ by
    simp only [Set.mem_iUnion, exists_prop] at hB ⊢
    obtain ⟨n, hn, hBn⟩ := hB
    have hBi := hsub n hBn; simp only [Set.mem_iUnion, exists_prop] at hBi
    obtain ⟨i, hi, hBgi⟩ := hBi; exact ⟨i, hi, n, hn, hBgi⟩
  exact hℱ N0 ((Set.hasFiniteTransversal_iUnion_finset I _ htail_i).mono hcover)

/-- Removing a sequence of subfamilies `𝒢 : ℕ → Set (Set E)` whose tail union
`⋃ n ≥ N₀, 𝒢 n` admits a finite hyperplane transversal from a tail hyperplane collection `ℱ`
leaves a tail hyperplane collection `fun n ↦ ℱ n \ 𝒢 n`. -/
theorem IsTailHyperplaneCollection.sdiff {ℱ 𝒢 : ℕ → Set (Set E)}
    (hℱ : IsTailHyperplaneCollection ℱ) {N₀ : ℕ}
    (h𝒢 : HasFiniteHyperplaneTransversal (⋃ n ≥ N₀, 𝒢 n)) :
    IsTailHyperplaneCollection (fun n ↦ ℱ n \ 𝒢 n) := fun N ↦ by
  have hsub : (⋃ n ≥ max N N₀, ℱ n) \ (⋃ n ≥ N₀, 𝒢 n) ⊆ ⋃ n ≥ N, ℱ n \ 𝒢 n := by
    rintro B ⟨hB_F, hB_notG⟩
    simp only [Set.mem_iUnion, exists_prop] at hB_F hB_notG
    obtain ⟨n, hn, hBn⟩ := hB_F
    refine Set.mem_iUnion₂.mpr ⟨n, (le_max_left N N₀).trans hn, hBn, fun hGn ↦ ?_⟩
    exact hB_notG ⟨n, (le_max_right N N₀).trans hn, hGn⟩
  exact ((hℱ (max N N₀)).sdiff h𝒢).mono hsub

/-- Removing all sets pierced by a finite family of hyperplanes from every level of a tail
hyperplane collection leaves a tail hyperplane collection. -/
theorem IsTailHyperplaneCollection.diff_pierced {ℱ : ℕ → Set (Set E)}
    (hℱ : IsTailHyperplaneCollection ℱ) {𝒮 : Set (Set E)} (h𝒮_fin : 𝒮.Finite)
    (h𝒮_sub : 𝒮 ⊆ hyperplanes E) :
    IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | ∀ S ∈ 𝒮, ¬ (B ∩ S).Nonempty}) := by
  let 𝒢 : Set (Set E) := {B : Set E | ∃ S ∈ 𝒮, (B ∩ S).Nonempty}
  have h𝒢 : HasFiniteHyperplaneTransversal (⋃ n ≥ (0 : ℕ), 𝒢) :=
    ⟨𝒮, h𝒮_fin, h𝒮_sub, fun _ hB ↦ by obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hB; exact h⟩
  exact (hℱ.sdiff h𝒢).mono fun n B ⟨hBn, hdisj⟩ ↦ ⟨hBn, fun S hS hne ↦ hdisj ⟨S, hS, hne⟩⟩

/-- Every tail of a tail hyperplane collection is nonempty: for every `N`, there exist `n ≥ N`
such that `ℱ n` is nonempty. -/
theorem IsTailHyperplaneCollection.exists_mem_ge {ℱ : ℕ → Set (Set E)}
    (hℱ : IsTailHyperplaneCollection ℱ) (N : ℕ) :
    ∃ n ≥ N, (ℱ n).Nonempty := by
  by_contra h; push Not at h
  have hempty : (⋃ n ≥ N, ℱ n) = ∅ := by
    ext B; simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    exact fun n hn hB ↦ Set.not_nonempty_iff_eq_empty.mpr (h n hn) ⟨B, hB⟩
  exact hℱ N (by rw [hempty]; exact Set.hasFiniteTransversal_empty)

/-- A family `𝒮` of sets in `E` is $k$-independent if no $k$-flat meets `k + 2` distinct sets
in `𝒮`. -/
def IsKIndependent (k : ℕ) (𝒮 : Set (Set E)) : Prop :=
  ∀ T : Finset (Set E), T.card = k + 2 → (T : Set (Set E)) ⊆ 𝒮 →
    ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ B ∈ T, (B ∩ (H : Set E)).Nonempty

lemma isKIndependent_def {k : ℕ} {𝒮 : Set (Set E)} :
    IsKIndependent k 𝒮 =
      (∀ T : Finset (Set E), T.card = k + 2 → (T : Set (Set E)) ⊆ 𝒮 →
        ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ B ∈ T, (B ∩ (H : Set E)).Nonempty) := by rfl

lemma isKIndependent_iff {k : ℕ} {𝒮 : Set (Set E)} :
    IsKIndependent k 𝒮 ↔
      ∀ T : Finset (Set E), T.card = k + 2 → (T : Set (Set E)) ⊆ 𝒮 →
        ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ B ∈ T, (B ∩ (H : Set E)).Nonempty := Iff.rfl

/-- A sequence `B : ℕ → Set E` of sets is $k$-independent if no $k$-flat meets `B i` for
`k + 2` distinct indices `i : ℕ`. -/
def IsKIndependentSeq (k : ℕ) (B : ℕ → Set E) : Prop :=
  ∀ I : Finset ℕ, I.card = k + 2 →
    ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ i ∈ I, (B i ∩ (H : Set E)).Nonempty

lemma isKIndependentSeq_def {k : ℕ} {B : ℕ → Set E} :
    IsKIndependentSeq k B =
      (∀ I : Finset ℕ, I.card = k + 2 →
        ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ i ∈ I, (B i ∩ (H : Set E)).Nonempty) := by rfl

lemma isKIndependentSeq_iff {k : ℕ} {B : ℕ → Set E} :
    IsKIndependentSeq k B ↔
      ∀ I : Finset ℕ, I.card = k + 2 →
        ∀ H : AffineSubspace ℝ E, H.IsKFlat k → ¬ ∀ i ∈ I, (B i ∩ (H : Set E)).Nonempty := Iff.rfl

/-- In a positive-dimensional finite-dimensional real vector space `E`, `(finrank ℝ E - 1)`-
independence of a sequence `B` is equivalent to no affine hyperplane meeting `finrank ℝ E + 1`
terms of `B`. -/
theorem isKIndependentSeq_iff_hyperplane [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E)
    {B : ℕ → Set E} :
    IsKIndependentSeq (Module.finrank ℝ E - 1) B ↔
      ∀ I : Finset ℕ, I.card = Module.finrank ℝ E + 1 →
        ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
          ¬ ∀ i ∈ I, (B i ∩ (H : Set E)).Nonempty := by
  have hcard : Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ E + 1 := by omega
  simp only [isKIndependentSeq_iff, hcard, AffineSubspace.isAffineHyperplane_iff_isKFlat_pred hd]

/-- A `(Module.finrank ℝ E - 1)`-independent sequence of nonempty sets in a positive-dimensional
finite-dimensional real vector space `E` is injective. -/
theorem IsKIndependentSeq.injective_of_nonempty [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) {B : ℕ → Set E}
    (hB : IsKIndependentSeq (Module.finrank ℝ E - 1) B) (hne : ∀ n, (B n).Nonempty) :
    Function.Injective B := by
  classical
  intro i j hij; by_contra hne_ij
  have hinf : ({i, j}ᶜ : Set ℕ).Infinite :=
    (Set.infinite_univ.sdiff (Set.toFinite {i, j})).mono fun x hx ↦ by simpa using hx.2
  obtain ⟨K, hK_sub, hK_card⟩ := hinf.exists_subset_card_eq (Module.finrank ℝ E - 1)
  have hi_notMem : i ∉ K := fun hiK ↦ (hK_sub hiK) (by simp)
  have hj_notMem : j ∉ K := fun hjK ↦ (hK_sub hjK) (by simp)
  let I : Finset ℕ := insert i (insert j K)
  have hI_card : I.card = Module.finrank ℝ E + 1 := by
    have hi_not : i ∉ insert j K := by simp [hne_ij, hi_notMem]
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_notMem, hK_card]; omega
  let J : Finset ℕ := insert j K
  have hJ_card : J.card = Module.finrank ℝ E := by
    rw [Finset.card_insert_of_notMem hj_notMem, hK_card]; omega
  let e : Fin (Module.finrank ℝ E) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
  let pts : Fin (Module.finrank ℝ E) → E := fun t ↦ (hne (e t).val).choose
  obtain ⟨H, hH, hH_pts⟩ := AffineSubspace.exists_isAffineHyperplane_containing_fin_points hd pts
  apply (isKIndependentSeq_iff_hyperplane hd).mp hB I hI_card H hH
  intro m hmI; rcases Finset.mem_insert.mp hmI with rfl | hmJ
  · refine ⟨pts (e.symm ⟨j, Finset.mem_insert_self j K⟩), ?_, hH_pts _⟩
    rw [hij]; have heval : (e (e.symm ⟨j, Finset.mem_insert_self j K⟩)).val = j := by simp
    simpa [pts, heval] using (hne (e (e.symm ⟨j, Finset.mem_insert_self j K⟩)).val).choose_spec
  · refine ⟨pts (e.symm ⟨m, hmJ⟩), ?_, hH_pts _⟩
    have heval : (e (e.symm ⟨m, hmJ⟩)).val = m := by simp
    simpa [pts, heval] using (hne (e (e.symm ⟨m, hmJ⟩)).val).choose_spec

/-- The range of a `(Module.finrank ℝ E - 1)`-independent sequence of nonempty sets in a
positive-dimensional finite-dimensional real vector space is infinite. -/
theorem IsKIndependentSeq.infinite_range_of_nonempty [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) {B : ℕ → Set E}
    (hB : IsKIndependentSeq (Module.finrank ℝ E - 1) B) (hne : ∀ n, (B n).Nonempty) :
    (Set.range B).Infinite := Set.infinite_range_of_injective (hB.injective_of_nonempty hd hne)

/-- The range of a $k$-independent sequence of sets is a $k$-independent family. -/
theorem IsKIndependentSeq.isKIndependent_range {k : ℕ} {B : ℕ → Set E}
    (hB : IsKIndependentSeq k B) : IsKIndependent k (Set.range B) := by
  classical
  intro T hT_card hT_sub H hH hpierce
  let idx : T → ℕ := fun S ↦ (hT_sub S.property).choose
  have hidx_eq : ∀ S : T, B (idx S) = S.val := fun S ↦ (hT_sub S.property).choose_spec
  have hidx_inj : Function.Injective idx := fun S₁ S₂ h ↦
    Subtype.ext (by rw [← hidx_eq S₁, ← hidx_eq S₂, h])
  let I : Finset ℕ := Finset.univ.image idx
  have hI_card : I.card = k + 2 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe, hT_card]
  refine hB I hI_card H hH fun i hi ↦ ?_
  obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hi; rw [hidx_eq S]; exact hpierce S.val S.property

end FlatFamilies

section InfiniteFlats

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space `E`, for any `k < Module.finrank ℝ E`, the
family of affine $k$-flats is infinite. -/
theorem infinite_kFlats {k : ℕ} (hk : k < Module.finrank ℝ E) : (kFlats E k).Infinite := by
  let r : ℕ := Module.finrank ℝ E - k
  have hr_pos : 0 < r := by omega
  have hr_le : r ≤ Module.finrank ℝ E := Nat.sub_le _ _
  have hkr : Module.finrank ℝ E - r = k := by omega
  let b := stdOrthonormalBasis ℝ E
  let U : Fin r → E := fun i ↦ b ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩
  have hU : Orthonormal ℝ U :=
    ⟨fun i ↦ b.orthonormal.1 _,
      fun {i j} hij ↦ b.orthonormal.2 fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))⟩
  let f : ℝ → Set E := fun t ↦ (AffineSubspace.kFlatOfOrthonormal U (fun _ : Fin r ↦ t) : Set E)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    let x₁ : E := ∑ j : Fin r, t₁ • U j
    have hx₁ : x₁ ∈ f t₁ := by
      change x₁ ∈ (AffineSubspace.kFlatOfOrthonormal U (fun _ : Fin r ↦ t₁) : Set E)
      rw [AffineSubspace.coe_kFlatOfOrthonormal hU]; intro i
      simp only [x₁, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hU, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hx₂ : x₁ ∈ f t₂ := h ▸ hx₁
    change x₁ ∈ (AffineSubspace.kFlatOfOrthonormal U (fun _ : Fin r ↦ t₁) : Set E) at hx₁
    change x₁ ∈ (AffineSubspace.kFlatOfOrthonormal U (fun _ : Fin r ↦ t₂) : Set E) at hx₂
    rw [AffineSubspace.coe_kFlatOfOrthonormal hU] at hx₁ hx₂
    exact (hx₁ ⟨0, hr_pos⟩).symm.trans (hx₂ ⟨0, hr_pos⟩)
  have hf_sub : Set.range f ⊆ kFlats E k := by
    rintro _ ⟨t, rfl⟩
    exact ⟨AffineSubspace.kFlatOfOrthonormal U (fun _ ↦ t),
      by rw [← hkr]; exact AffineSubspace.isKFlat_kFlatOfOrthonormal hU _ hr_le, rfl⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hf_sub

end InfiniteFlats

/-! ### 3. Planar collection witnesses on `ℝ²` -/

section PlanarCollectionWitnesses

/-- The family of singletons `{{t • e₀} | t ∈ ℝ}` along the $x$-axis in `ℝ²` has a finite
hyperplane transversal (the $x$-axis itself), so it is not a hyperplane collection. -/
theorem not_isHyperplaneCollection_xAxis_singletons_r2 :
    ¬ IsHyperplaneCollection
      ({S : Set (EuclideanSpace ℝ (Fin 2)) | ∃ t : ℝ, S = {t • EuclideanSpace.single 0 1}}) := by
  rw [isHyperplaneCollection_def, not_not, hasFiniteHyperplaneTransversal_def]
  have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1
  let H := AffineSubspace.hyperplaneOfNormal (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
  refine ⟨{(H : Set (EuclideanSpace ℝ (Fin 2)))}, Set.finite_singleton _, ?_, ?_⟩
  · rw [Set.singleton_subset_iff, mem_hyperplanes_iff]
    exact ⟨H, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he1 0, rfl⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(H : Set (EuclideanSpace ℝ (Fin 2))), Set.mem_singleton _,
      t • EuclideanSpace.single 0 1, Set.mem_singleton _, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal he1, inner_smul_right,
      EuclideanSpace.inner_single_left]; simp

/-- The family of all singleton sets in `ℝ²` is a hyperplane collection (no finite union of lines
covers `ℝ²`). -/
theorem isHyperplaneCollection_all_singletons_r2 :
    IsHyperplaneCollection
      ({S : Set (EuclideanSpace ℝ (Fin 2)) | ∃ p : EuclideanSpace ℝ (Fin 2), S = {p}}) := by
  classical
  rintro ⟨𝒮, h𝒮_fin, h𝒮_sub, hpierce⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    t • EuclideanSpace.single 0 1 + (t ^ 2) • EuclideanSpace.single 1 1
  have hline_fin : ∀ S ∈ 𝒮, {t : ℝ | γ t ∈ S}.Finite := fun S hS ↦ by
    obtain ⟨H, hH, rfl⟩ := h𝒮_sub hS
    obtain ⟨u, c, hu, hHeq⟩ := AffineSubspace.isAffineHyperplane_iff_exists_normal.mp hH
    have hinner : ∀ t : ℝ, ⟪u, γ t⟫_ℝ = u 0 * t + u 1 * t ^ 2 := fun t ↦ by
      simp only [γ, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul]; ring
    have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hu; ext i; fin_cases i <;> [exact hboth.1; exact hboth.2]
    have hcard_le : ∀ t₁ t₂ t₃ : ℝ, ⟪u, γ t₁⟫_ℝ = c → ⟪u, γ t₂⟫_ℝ = c → ⟪u, γ t₃⟫_ℝ = c →
        t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
      intro t₁ t₂ t₃ h₁ h₂ h₃; rw [hinner] at h₁ h₂ h₃
      by_contra hne; push Not at hne; obtain ⟨h12, h13, h23⟩ := hne
      have hd12 : u 0 + u 1 * (t₁ + t₂) = 0 :=
        (mul_eq_zero.mp (by linarith : (t₁ - t₂) * (u 0 + u 1 * (t₁ + t₂)) = 0)).resolve_left
          (sub_ne_zero.mpr h12)
      have hd13 : u 0 + u 1 * (t₁ + t₃) = 0 :=
        (mul_eq_zero.mp (by linarith : (t₁ - t₃) * (u 0 + u 1 * (t₁ + t₃)) = 0)).resolve_left
          (sub_ne_zero.mpr h13)
      have hu1 : u 1 = 0 :=
        (mul_eq_zero.mp (by linarith : u 1 * (t₂ - t₃) = 0)).resolve_right (sub_ne_zero.mpr h23)
      have hu0 : u 0 = 0 := by rw [hu1, zero_mul, add_zero] at hd12; exact hd12
      exact hu_nz.elim (· hu0) (· hu1)
    by_cases h0 : {t : ℝ | γ t ∈ (H : Set _)} = ∅
    · rw [h0]; exact Set.finite_empty
    · obtain ⟨t₁, ht₁⟩ := Set.ne_empty_iff_nonempty.mp h0
      by_cases h1 : ({t : ℝ | γ t ∈ (H : Set _)} \ {t₁}) = ∅
      · exact (Set.finite_singleton t₁).subset fun t ht ↦ by
          by_contra hne; exact Set.not_nonempty_iff_eq_empty.mpr h1 ⟨t, ht, hne⟩
      · obtain ⟨t₂, ht₂, ht21⟩ := Set.ne_empty_iff_nonempty.mp h1
        refine ((Set.finite_singleton t₁).union (Set.finite_singleton t₂)).subset fun t ht ↦ ?_
        simp only [Set.mem_ofPred_eq, hHeq] at ht₁ ht₂ ht
        rcases hcard_le t₁ t₂ t ht₁ ht₂ ht with h | h | h
        · exact False.elim (ht21 h.symm)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  have huniv_sub : (Set.univ : Set ℝ) ⊆ ⋃ S ∈ 𝒮, {t : ℝ | γ t ∈ S} := fun t _ ↦ by
    obtain ⟨S, hS, x, hx1, hx2⟩ := hpierce {γ t} ⟨γ t, rfl⟩
    rw [Set.mem_singleton_iff] at hx1; subst hx1; exact Set.mem_biUnion hS hx2
  exact Set.infinite_univ ((h𝒮_fin.biUnion hline_fin).subset huniv_sub)

end PlanarCollectionWitnesses

end EuclideanGeometry
