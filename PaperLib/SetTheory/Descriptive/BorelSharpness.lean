module

public import PaperLib.SetTheory.Descriptive.Pi03Completeness
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.Topology.Dimension.InductiveDimension
public import TauCeti.Topology.Instances.CantorSpace

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Wadge Pointclass Hardness, Completeness, and Borel Sharpness

This module develops Wadge pointclass hardness, completeness, Borel non-collapse, canonical
complete sets at levels `1`, `2`, and `3`, and ambiguous $\boldsymbol{\Delta}^0_n$-sharpness
across zero-dimensional Polish spaces:

1. **Pointclass hardness, completeness, and Borel sharpness**: continuous preimage reducibility
   against subsets of zero-dimensional Polish spaces for $\boldsymbol{\Sigma}^0_n$,
   $\boldsymbol{\Pi}^0_n$, $\boldsymbol{\Delta}^0_n$, $\boldsymbol{\Sigma}^1_1$, and
   $\boldsymbol{\Pi}^1_1$, together with `Descriptive.IsBoldfaceDelta0Sharp`.
2. **Clopen bases, universe-lifting elimination, Wadge transfer, duality, and non-collapse**:
   countable clopen bases and cumulative Borel inclusions on second-countable zero-dimensional
   spaces, Cantor embeddings giving homeomorphisms `Y ≃ₜ Y₀` (`Y₀ : Type`) for zero-dimensional
   Polish spaces `Y` in arbitrary universes, Wadge transfer and complementation dualities, level-`1`
   clopen and sequential completeness criteria, universal $\boldsymbol{\Sigma}^0_n$ sets on
   `(ℕ → Bool) × (ℕ → Bool)`, and Cantor diagonalization proving Borel non-collapse (`1 ≤ n`).
3. **Canonical complete sets at levels `1`, `2`, and `3`**: `Descriptive.alwaysFalseCantor`,
   `Descriptive.existsTrueCantor`, `Descriptive.eventuallyFalseCantor` (via a finite-injury
   priority reduction), `Descriptive.frequentlyTrueCantor`, `Descriptive.eventuallyFalseProdCantor`,
   `PaperLib.Descriptive.eventuallyFalseMatrix`, `Descriptive.frequentlyFalseProdCantor`, and
   `Descriptive.frequentlyFalseMatrix`.
4. **Strict hierarchy placement and ambiguous $\boldsymbol{\Delta}^0_n$-sharpness**: exclusion of
   complete sets from dual and lower Borel classes, and `Descriptive.cantorJoin` producing
   $\boldsymbol{\Delta}^0_n$-sharp sets in `ℕ → Bool` for all `n ≥ 2` (instantiated at `n = 2, 3`).

## Main declarations

- `Descriptive.IsWadgeSigma0Hard`, `Descriptive.IsWadgePi0Hard`, `Descriptive.IsWadgeDelta0Hard`,
  `Descriptive.IsWadgeSigma0Complete`, `Descriptive.IsWadgePi0Complete`,
  `Descriptive.IsWadgeDelta0Complete`, `Descriptive.IsWadgeSigma11Hard`,
  `Descriptive.IsWadgePi11Hard`, `Descriptive.IsWadgeSigma11Complete`,
  `Descriptive.IsWadgePi11Complete`, `Descriptive.IsBoldfaceDelta0Sharp`.
- `Descriptive.exists_countable_isClopen_basis`, `Descriptive.isOpen_iff_exists_isClopen_iUnion`,
  `Descriptive.isClosed_iff_exists_isClopen_iInter`,
  `Descriptive.exists_homeomorph_type_zero_of_zeroDimensional_polish`,
  `Descriptive.IsWadgeSigma0Hard.wadgeReducible`, `Descriptive.isWadgeDelta0Complete_one_iff`,
  `IsClosed.isWadgePi0Complete_one_of_not_isOpen`,
  `IsOpen.isWadgeSigma0Complete_one_of_not_isClosed`,
  `Descriptive.universalBoldfaceSigma0Cantor`, `Descriptive.IsWadgeSigma0Hard.not_isBoldfacePi0`,
  `Descriptive.IsWadgePi0Hard.not_isBoldfaceSigma0`.
- `Descriptive.alwaysFalseCantor`, `Descriptive.existsTrueCantor`,
  `Descriptive.eventuallyFalseCantor`, `Descriptive.frequentlyTrueCantor`,
  `Descriptive.eventuallyFalseProdCantor`, `Descriptive.frequentlyFalseProdCantor`,
  `Descriptive.frequentlyFalseMatrix`, `Descriptive.cantorJoin`,
  `Descriptive.isBoldfaceDelta0Sharp_cantorJoin`.

## References

* Riccardo Camerlo, Francesco Dagnino, *The complexity of being monitorable*, arXiv:2601.04256
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Descriptive

open PaperLib.Descriptive PaperLib.TopologicalSpace

/-! ### 1. Pointclass hardness, completeness, and Borel sharpness -/

section Defs

/-- Wadge $\boldsymbol{\Sigma}^0_n$-hardness tested against all zero-dimensional Polish spaces. -/
def IsWadgeSigma0Hard (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] (B : Set Y),
    IsBoldfaceSigma0 n B → WadgeReducible B A

/-- Wadge $\boldsymbol{\Pi}^0_n$-hardness tested against all zero-dimensional Polish spaces. -/
def IsWadgePi0Hard (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] (B : Set Y),
    IsBoldfacePi0 n B → WadgeReducible B A

/-- Wadge $\boldsymbol{\Delta}^0_n$-hardness tested against all zero-dimensional Polish spaces. -/
def IsWadgeDelta0Hard (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] (B : Set Y),
    IsBoldfaceDelta0 n B → WadgeReducible B A

/-- Wadge $\boldsymbol{\Sigma}^0_n$-completeness in `Z`. -/
def IsWadgeSigma0Complete (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsBoldfaceSigma0 n A ∧ IsWadgeSigma0Hard n A

/-- Wadge $\boldsymbol{\Pi}^0_n$-completeness in `Z`. -/
def IsWadgePi0Complete (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsBoldfacePi0 n A ∧ IsWadgePi0Hard n A

/-- Wadge $\boldsymbol{\Delta}^0_n$-completeness in `Z`. -/
def IsWadgeDelta0Complete (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsBoldfaceDelta0 n A ∧ IsWadgeDelta0Hard n A

/-- Wadge $\boldsymbol{\Sigma}^1_1$-hardness tested against all zero-dimensional Polish spaces. -/
def IsWadgeSigma11Hard {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] (B : Set Y),
    IsProjectiveSigma 1 B → WadgeReducible B A

/-- Wadge $\boldsymbol{\Pi}^1_1$-hardness tested against all zero-dimensional Polish spaces. -/
def IsWadgePi11Hard {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] (B : Set Y),
    IsProjectivePi 1 B → WadgeReducible B A

/-- Wadge $\boldsymbol{\Sigma}^1_1$-completeness in `Z`. -/
def IsWadgeSigma11Complete {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsProjectiveSigma 1 A ∧ IsWadgeSigma11Hard A

/-- Wadge $\boldsymbol{\Pi}^1_1$-completeness in `Z`. -/
def IsWadgePi11Complete {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  IsProjectivePi 1 A ∧ IsWadgePi11Hard A

/-- Ambiguous $\boldsymbol{\Delta}^0_n$-sharpness (`2 ≤ n`) in `Z`. -/
def IsBoldfaceDelta0Sharp (n : ℕ) {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  2 ≤ n ∧ IsBoldfaceDelta0 n A ∧
    ∀ m : ℕ, 1 ≤ m → m < n → ¬ IsBoldfaceSigma0 m A ∧ ¬ IsBoldfacePi0 m A

variable {Z : Type*} [TopologicalSpace Z]

lemma isWadgeSigma0Hard_def (n : ℕ) (A : Set Z) :
    IsWadgeSigma0Hard n A = ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfaceSigma0 n B → WadgeReducible B A := rfl

@[simp, grind =] lemma isWadgeSigma0Hard_iff {n : ℕ} {A : Set Z} :
    IsWadgeSigma0Hard n A ↔ ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfaceSigma0 n B → WadgeReducible B A := Iff.rfl

lemma isWadgePi0Hard_def (n : ℕ) (A : Set Z) :
    IsWadgePi0Hard n A = ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfacePi0 n B → WadgeReducible B A := rfl

@[simp, grind =] lemma isWadgePi0Hard_iff {n : ℕ} {A : Set Z} :
    IsWadgePi0Hard n A ↔ ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfacePi0 n B → WadgeReducible B A := Iff.rfl

lemma isWadgeDelta0Hard_def (n : ℕ) (A : Set Z) :
    IsWadgeDelta0Hard n A = ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfaceDelta0 n B → WadgeReducible B A := rfl

@[simp, grind =] lemma isWadgeDelta0Hard_iff {n : ℕ} {A : Set Z} :
    IsWadgeDelta0Hard n A ↔ ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsBoldfaceDelta0 n B → WadgeReducible B A := Iff.rfl

lemma isWadgeSigma0Complete_def (n : ℕ) (A : Set Z) :
    IsWadgeSigma0Complete n A = (IsBoldfaceSigma0 n A ∧ IsWadgeSigma0Hard n A) := rfl

@[simp, grind =] lemma isWadgeSigma0Complete_iff {n : ℕ} {A : Set Z} :
    IsWadgeSigma0Complete n A ↔ IsBoldfaceSigma0 n A ∧ IsWadgeSigma0Hard n A := Iff.rfl

lemma IsWadgeSigma0Complete.isBoldfaceSigma0 {n : ℕ} {A : Set Z}
    (hA : IsWadgeSigma0Complete n A) : IsBoldfaceSigma0 n A := hA.1

lemma IsWadgeSigma0Complete.isWadgeSigma0Hard {n : ℕ} {A : Set Z}
    (hA : IsWadgeSigma0Complete n A) : IsWadgeSigma0Hard n A := hA.2

lemma isWadgePi0Complete_def (n : ℕ) (A : Set Z) :
    IsWadgePi0Complete n A = (IsBoldfacePi0 n A ∧ IsWadgePi0Hard n A) := rfl

@[simp, grind =] lemma isWadgePi0Complete_iff {n : ℕ} {A : Set Z} :
    IsWadgePi0Complete n A ↔ IsBoldfacePi0 n A ∧ IsWadgePi0Hard n A := Iff.rfl

lemma IsWadgePi0Complete.isBoldfacePi0 {n : ℕ} {A : Set Z}
    (hA : IsWadgePi0Complete n A) : IsBoldfacePi0 n A := hA.1

lemma IsWadgePi0Complete.isWadgePi0Hard {n : ℕ} {A : Set Z}
    (hA : IsWadgePi0Complete n A) : IsWadgePi0Hard n A := hA.2

lemma isWadgeDelta0Complete_def (n : ℕ) (A : Set Z) :
    IsWadgeDelta0Complete n A = (IsBoldfaceDelta0 n A ∧ IsWadgeDelta0Hard n A) := rfl

@[simp, grind =] lemma isWadgeDelta0Complete_iff {n : ℕ} {A : Set Z} :
    IsWadgeDelta0Complete n A ↔ IsBoldfaceDelta0 n A ∧ IsWadgeDelta0Hard n A := Iff.rfl

lemma IsWadgeDelta0Complete.isBoldfaceDelta0 {n : ℕ} {A : Set Z}
    (hA : IsWadgeDelta0Complete n A) : IsBoldfaceDelta0 n A := hA.1

lemma IsWadgeDelta0Complete.isWadgeDelta0Hard {n : ℕ} {A : Set Z}
    (hA : IsWadgeDelta0Complete n A) : IsWadgeDelta0Hard n A := hA.2

lemma isWadgeSigma11Hard_def (A : Set Z) :
    IsWadgeSigma11Hard A = ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsProjectiveSigma 1 B → WadgeReducible B A := rfl

@[simp, grind =] lemma isWadgeSigma11Hard_iff {A : Set Z} :
    IsWadgeSigma11Hard A ↔ ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsProjectiveSigma 1 B → WadgeReducible B A := Iff.rfl

lemma isWadgePi11Hard_def (A : Set Z) :
    IsWadgePi11Hard A = ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsProjectivePi 1 B → WadgeReducible B A := rfl

@[simp, grind =] lemma isWadgePi11Hard_iff {A : Set Z} :
    IsWadgePi11Hard A ↔ ∀ (Y : Type) [TopologicalSpace Y] [ZeroDimensionalSpace Y]
      [PolishSpace Y] (B : Set Y), IsProjectivePi 1 B → WadgeReducible B A := Iff.rfl

lemma isWadgeSigma11Complete_def (A : Set Z) :
    IsWadgeSigma11Complete A = (IsProjectiveSigma 1 A ∧ IsWadgeSigma11Hard A) := rfl

@[simp, grind =] lemma isWadgeSigma11Complete_iff {A : Set Z} :
    IsWadgeSigma11Complete A ↔ IsProjectiveSigma 1 A ∧ IsWadgeSigma11Hard A := Iff.rfl

lemma IsWadgeSigma11Complete.isProjectiveSigma {A : Set Z}
    (hA : IsWadgeSigma11Complete A) : IsProjectiveSigma 1 A := hA.1

lemma IsWadgeSigma11Complete.isWadgeSigma11Hard {A : Set Z}
    (hA : IsWadgeSigma11Complete A) : IsWadgeSigma11Hard A := hA.2

lemma isWadgePi11Complete_def (A : Set Z) :
    IsWadgePi11Complete A = (IsProjectivePi 1 A ∧ IsWadgePi11Hard A) := rfl

@[simp, grind =] lemma isWadgePi11Complete_iff {A : Set Z} :
    IsWadgePi11Complete A ↔ IsProjectivePi 1 A ∧ IsWadgePi11Hard A := Iff.rfl

lemma IsWadgePi11Complete.isProjectivePi {A : Set Z}
    (hA : IsWadgePi11Complete A) : IsProjectivePi 1 A := hA.1

lemma IsWadgePi11Complete.isWadgePi11Hard {A : Set Z}
    (hA : IsWadgePi11Complete A) : IsWadgePi11Hard A := hA.2

lemma isBoldfaceDelta0Sharp_def (n : ℕ) (A : Set Z) :
    IsBoldfaceDelta0Sharp n A = (2 ≤ n ∧ IsBoldfaceDelta0 n A ∧
      ∀ m : ℕ, 1 ≤ m → m < n → ¬ IsBoldfaceSigma0 m A ∧ ¬ IsBoldfacePi0 m A) := rfl

@[simp, grind =] lemma isBoldfaceDelta0Sharp_iff {n : ℕ} {A : Set Z} :
    IsBoldfaceDelta0Sharp n A ↔ 2 ≤ n ∧ IsBoldfaceDelta0 n A ∧
      ∀ m : ℕ, 1 ≤ m → m < n → ¬ IsBoldfaceSigma0 m A ∧ ¬ IsBoldfacePi0 m A := Iff.rfl

lemma IsBoldfaceDelta0Sharp.two_le {n : ℕ} {A : Set Z} (hA : IsBoldfaceDelta0Sharp n A) :
    2 ≤ n := hA.1

lemma IsBoldfaceDelta0Sharp.isBoldfaceDelta0 {n : ℕ} {A : Set Z}
    (hA : IsBoldfaceDelta0Sharp n A) : IsBoldfaceDelta0 n A := hA.2.1

lemma IsBoldfaceDelta0Sharp.not_isBoldfaceSigma0 {n m : ℕ} {A : Set Z}
    (hA : IsBoldfaceDelta0Sharp n A) (hm1 : 1 ≤ m) (hmn : m < n) : ¬ IsBoldfaceSigma0 m A :=
  (hA.2.2 m hm1 hmn).1

lemma IsBoldfaceDelta0Sharp.not_isBoldfacePi0 {n m : ℕ} {A : Set Z}
    (hA : IsBoldfaceDelta0Sharp n A) (hm1 : 1 ≤ m) (hmn : m < n) : ¬ IsBoldfacePi0 m A :=
  (hA.2.2 m hm1 hmn).2

end Defs

/-! ### 2. Clopen bases, universe-polymorphic elimination, transfer, duality, and non-collapse -/

section ClopenBasisAndUniverseLift

private lemma isClopen_biUnion_finset {Y : Type*} [TopologicalSpace Y] (s : Finset ℕ)
    (A : ℕ → Set Y) (hA : ∀ j ∈ s, IsClopen (A j)) : IsClopen (⋃ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClopen_empty]
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a t)).union
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

private lemma isClopen_biInter_finset {Y : Type*} [TopologicalSpace Y] (s : Finset ℕ)
    (A : ℕ → Set Y) (hA : ∀ j ∈ s, IsClopen (A j)) : IsClopen (⋂ j ∈ s, A j) := by
  rw [← isClopen_compl_iff, compl_iInter₂]
  exact isClopen_biUnion_finset s (fun j ↦ (A j)ᶜ) fun j hj ↦ (hA j hj).compl

private lemma continuous_bool_of_isClopen {Y : Type*} [TopologicalSpace Y] {C : Set Y}
    (hC : IsClopen C) (f : Y → Bool) (hf : ∀ y : Y, f y = true ↔ y ∈ C) : Continuous f := by
  rw [continuous_def]; intro s _
  by_cases ht : true ∈ s <;> by_cases hfl : false ∈ s
  · have heq : f ⁻¹' s = univ := eq_univ_of_forall fun y ↦ by
      rw [mem_preimage]; cases f y <;> assumption
    rw [heq]; exact isOpen_univ
  · have heq : f ⁻¹' s = C := by ext y; rw [mem_preimage, ← hf y]; cases f y <;> simp [ht, hfl]
    rw [heq]; exact hC.isOpen
  · have heq : f ⁻¹' s = Cᶜ := by
      ext y; rw [mem_preimage, mem_compl_iff, ← hf y]; cases f y <;> simp [ht, hfl]
    rw [heq]; exact hC.compl.isOpen
  · have heq : f ⁻¹' s = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
      rw [mem_preimage] at hy; cases hb : f y <;> rw [hb] at hy <;> contradiction
    rw [heq]; exact isOpen_empty

/-- Every second-countable zero-dimensional space admits a `ℕ`-indexed clopen basis. -/
theorem exists_countable_isClopen_basis (Y : Type*) [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] :
    ∃ C : ℕ → Set Y, (∀ k : ℕ, IsClopen (C k)) ∧ IsTopologicalBasis (range C) ∧
      ∀ U : Set Y, IsOpen U → U = ⋃ (k : ℕ) (_ : C k ⊆ U), C k := by
  obtain ⟨s, hs_sub, hs_count, hs_basis⟩ := isTopologicalBasis_isClopen (X := Y) |>.exists_countable
  let s' : Set (Set Y) := insert ∅ s
  have hs'_clopen : ∀ V ∈ s', IsClopen V := by
    rintro V (rfl | hV); exacts [isClopen_empty, hs_sub hV]
  have hs'_basis : IsTopologicalBasis s' :=
    isTopologicalBasis_of_isOpen_of_nhds (fun V hV ↦ (hs'_clopen V hV).isOpen) fun y U hyU hU ↦
      let ⟨V, hVs, hyV, hVU⟩ := hs_basis.exists_subset_of_mem_open hyU hU
      ⟨V, mem_insert_of_mem ∅ hVs, hyV, hVU⟩
  obtain ⟨C, hC_range⟩ := (hs_count.insert ∅).exists_eq_range (insert_nonempty ∅ s)
  have hC_basis : IsTopologicalBasis (range C) := hC_range ▸ hs'_basis
  refine ⟨C, fun k ↦ hs'_clopen (C k)
    (by change C k ∈ insert ∅ s; rw [hC_range]; exact mem_range_self k), hC_basis, fun U hU ↦ ?_⟩
  refine Subset.antisymm (fun y hyU ↦ ?_) (iUnion₂_subset fun _ hk ↦ hk)
  obtain ⟨V, ⟨k, rfl⟩, hyk, hkU⟩ := hC_basis.exists_subset_of_mem_open hyU hU
  exact mem_iUnion₂.mpr ⟨k, hkU, hyk⟩

/-- Open sets in a second-countable zero-dimensional space are countable unions of clopen sets. -/
theorem isOpen_iff_exists_isClopen_iUnion {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] {U : Set Y} :
    IsOpen U ↔ ∃ C : ℕ → Set Y, (∀ k : ℕ, IsClopen (C k)) ∧ U = ⋃ k : ℕ, C k := by
  refine ⟨fun hU ↦ ?_, fun ⟨C, hC, hU⟩ ↦ hU ▸ isOpen_iUnion fun k ↦ (hC k).isOpen⟩
  classical
  obtain ⟨B, hB_clopen, _, hB_union⟩ := exists_countable_isClopen_basis Y
  refine ⟨fun k ↦ if B k ⊆ U then B k else ∅, fun k ↦ ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hB_clopen k, isClopen_empty]
  · conv_lhs => rw [hB_union U hU]
    ext y; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨k, hkU, hy⟩ ↦ ⟨k, by simp only [hkU, ↓reduceIte]; exact hy⟩, fun ⟨k, hy⟩ ↦ ?_⟩
    by_cases hkU : B k ⊆ U <;> simp only [hkU, ↓reduceIte] at hy
    · exact ⟨k, hkU, hy⟩
    · exact False.elim hy

/-- Closed sets in a second-countable zero-dimensional space are countable intersections of clopen
sets. -/
theorem isClosed_iff_exists_isClopen_iInter {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] {F : Set Y} :
    IsClosed F ↔ ∃ C : ℕ → Set Y, (∀ k : ℕ, IsClopen (C k)) ∧ F = ⋂ k : ℕ, C k := by
  rw [← isOpen_compl_iff, isOpen_iff_exists_isClopen_iUnion]
  refine ⟨fun ⟨C, hC, hFc⟩ ↦ ⟨fun k ↦ (C k)ᶜ, fun k ↦ (hC k).compl, ?_⟩,
    fun ⟨C, hC, hF⟩ ↦ ⟨fun k ↦ (C k)ᶜ, fun k ↦ (hC k).compl, by rw [hF, compl_iInter]⟩⟩
  rw [← compl_compl F, hFc, compl_iUnion]

section ZeroDimensionalHierarchy

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [ZeroDimensionalSpace Y]

/-- Cumulative inclusion $\boldsymbol{\Sigma}^0_n \subseteq \boldsymbol{\Sigma}^0_{n + 1}$ on
second-countable zero-dimensional spaces. -/
theorem IsBoldfaceSigma0.succ_of_zeroDimensional {n : ℕ} {s : Set Y}
    (hs : IsBoldfaceSigma0 n s) : IsBoldfaceSigma0 (n + 1) s := by
  induction n generalizing s with
  | zero => exact isBoldfaceSigma0_of_isClopen (isBoldfaceSigma0_zero_iff.mp hs) 1
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨C, hC, hs_eq⟩ := isOpen_iff_exists_isClopen_iUnion.mp (isBoldfaceSigma0_one_iff.mp hs)
      exact isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨C, fun k ↦ (hC k).isClosed, hs_eq⟩
    | succ m =>
      rcases isBoldfaceSigma0_add_two_iff.mp hs with ⟨F, hF, rfl⟩
      exact isBoldfaceSigma0_add_two_iff.mpr ⟨F, fun k ↦ ih (hF k), rfl⟩

/-- Cumulative inclusion $\boldsymbol{\Pi}^0_n \subseteq \boldsymbol{\Pi}^0_{n + 1}$ on
second-countable zero-dimensional spaces. -/
theorem IsBoldfacePi0.succ_of_zeroDimensional {n : ℕ} {s : Set Y} (hs : IsBoldfacePi0 n s) :
    IsBoldfacePi0 (n + 1) s :=
  isBoldfacePi0_iff.mpr (IsBoldfaceSigma0.succ_of_zeroDimensional hs.isBoldfaceSigma0_compl)

/-- Inclusion $\boldsymbol{\Sigma}^0_n \subseteq \boldsymbol{\Delta}^0_{n + 1}$ on second-countable
zero-dimensional spaces. -/
theorem IsBoldfaceSigma0.isBoldfaceDelta0_succ_of_zeroDimensional {n : ℕ} {s : Set Y}
    (hs : IsBoldfaceSigma0 n s) : IsBoldfaceDelta0 (n + 1) s :=
  ⟨IsBoldfaceSigma0.succ_of_zeroDimensional hs, hs.isBoldfacePi0_succ⟩

/-- Inclusion $\boldsymbol{\Pi}^0_n \subseteq \boldsymbol{\Delta}^0_{n + 1}$ on second-countable
zero-dimensional spaces. -/
theorem IsBoldfacePi0.isBoldfaceDelta0_succ_of_zeroDimensional {n : ℕ} {s : Set Y}
    (hs : IsBoldfacePi0 n s) : IsBoldfaceDelta0 (n + 1) s :=
  ⟨hs.isBoldfaceSigma0_succ, IsBoldfacePi0.succ_of_zeroDimensional hs⟩

/-- Cumulative inclusion $\boldsymbol{\Delta}^0_n \subseteq \boldsymbol{\Delta}^0_{n + 1}$ on
second-countable zero-dimensional spaces. -/
theorem IsBoldfaceDelta0.succ_of_zeroDimensional {n : ℕ} {s : Set Y}
    (hs : IsBoldfaceDelta0 n s) : IsBoldfaceDelta0 (n + 1) s :=
  ⟨IsBoldfaceSigma0.succ_of_zeroDimensional hs.isBoldfaceSigma0,
    IsBoldfacePi0.succ_of_zeroDimensional hs.isBoldfacePi0⟩

/-- Monotonicity of $\boldsymbol{\Sigma}^0_n$ on second-countable zero-dimensional spaces. -/
theorem IsBoldfaceSigma0.of_le_of_zeroDimensional {m n : ℕ} {s : Set Y}
    (hs : IsBoldfaceSigma0 m s) (hmn : m ≤ n) : IsBoldfaceSigma0 n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact hs
  | succ _ ih => exact IsBoldfaceSigma0.succ_of_zeroDimensional ih

/-- Monotonicity of $\boldsymbol{\Pi}^0_n$ on second-countable zero-dimensional spaces. -/
theorem IsBoldfacePi0.of_le_of_zeroDimensional {m n : ℕ} {s : Set Y}
    (hs : IsBoldfacePi0 m s) (hmn : m ≤ n) : IsBoldfacePi0 n s :=
  isBoldfacePi0_iff.mpr (IsBoldfaceSigma0.of_le_of_zeroDimensional hs.isBoldfaceSigma0_compl hmn)

/-- Monotonicity of $\boldsymbol{\Delta}^0_n$ on second-countable zero-dimensional spaces. -/
theorem IsBoldfaceDelta0.of_le_of_zeroDimensional {m n : ℕ} {s : Set Y}
    (hs : IsBoldfaceDelta0 m s) (hmn : m ≤ n) : IsBoldfaceDelta0 n s :=
  ⟨IsBoldfaceSigma0.of_le_of_zeroDimensional hs.isBoldfaceSigma0 hmn,
    IsBoldfacePi0.of_le_of_zeroDimensional hs.isBoldfacePi0 hmn⟩

/-- Strict inclusion $\boldsymbol{\Sigma}^0_m \subseteq \boldsymbol{\Delta}^0_n$ (`m < n`) on
second-countable zero-dimensional spaces. -/
theorem IsBoldfaceSigma0.isBoldfaceDelta0_of_lt_of_zeroDimensional {m n : ℕ} {s : Set Y}
    (hs : IsBoldfaceSigma0 m s) (hmn : m < n) : IsBoldfaceDelta0 n s :=
  IsBoldfaceDelta0.of_le_of_zeroDimensional
    (IsBoldfaceSigma0.isBoldfaceDelta0_succ_of_zeroDimensional hs) (Nat.succ_le_of_lt hmn)

/-- Strict inclusion $\boldsymbol{\Pi}^0_m \subseteq \boldsymbol{\Delta}^0_n$ (`m < n`) on
second-countable zero-dimensional spaces. -/
theorem IsBoldfacePi0.isBoldfaceDelta0_of_lt_of_zeroDimensional {m n : ℕ} {s : Set Y}
    (hs : IsBoldfacePi0 m s) (hmn : m < n) : IsBoldfaceDelta0 n s :=
  IsBoldfaceDelta0.of_le_of_zeroDimensional
    (IsBoldfacePi0.isBoldfaceDelta0_succ_of_zeroDimensional hs) (Nat.succ_le_of_lt hmn)

end ZeroDimensionalHierarchy

/-- Every second-countable zero-dimensional $T_0$ space embeds into Cantor space `ℕ → Bool`. -/
theorem exists_isEmbedding_cantor_of_zeroDimensional (Y : Type*) [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] [T0Space Y] :
    ∃ e : Y → ℕ → Bool, IsEmbedding e := by
  classical
  obtain ⟨C, hC_clopen, _, hC_union⟩ := exists_countable_isClopen_basis Y
  let e : Y → ℕ → Bool := fun y k ↦ decide (y ∈ C k)
  have he_cont : Continuous e :=
    continuous_pi fun k ↦ continuous_bool_of_isClopen (hC_clopen k) (fun y ↦ decide (y ∈ C k))
      fun _ ↦ decide_eq_true_iff
  have he_ind : IsInducing e := by
    rw [isInducing_iff]
    refine le_antisymm (continuous_iff_le_induced.mp he_cont) fun U hU ↦ isOpen_induced_iff.mpr
      ⟨⋃ (k : ℕ) (_ : C k ⊆ U), Function.eval k ⁻¹' ({true} : Set Bool),
        isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
          (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply k), ?_⟩
    conv_rhs => rw [hC_union U hU]
    ext y; simp [e]
  have he_inj : Injective e := fun y₁ y₂ h12 ↦ by
    refine Inseparable.eq (inseparable_iff_forall_isOpen.mpr fun U hU ↦ ?_)
    have hmem : ∀ y, y ∈ U ↔ ∃ k, C k ⊆ U ∧ decide (y ∈ C k) = true := fun y ↦ by
      conv_lhs => rw [hC_union U hU]
      simp
    rw [hmem y₁, hmem y₂]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      change e y₁ k = true ↔ e y₂ k = true; rw [h12]
  exact ⟨e, he_ind, he_inj⟩

/-- Every zero-dimensional Polish space `Y` is homeomorphic to a zero-dimensional Polish space in
`Type 0`. -/
theorem exists_homeomorph_type_zero_of_zeroDimensional_polish (Y : Type*)
    [TopologicalSpace Y] [ZeroDimensionalSpace Y] [PolishSpace Y] :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : ZeroDimensionalSpace Y₀) (_ : PolishSpace Y₀),
      Nonempty (Y ≃ₜ Y₀) := by
  obtain ⟨e, he⟩ := exists_isEmbedding_cantor_of_zeroDimensional Y
  let φ : Y ≃ₜ range e := he.toHomeomorph
  exact ⟨range e, inferInstance, inferInstance, φ.symm.isClosedEmbedding.polishSpace, ⟨φ⟩⟩

private lemma wadgeReducible_preimage_symm {Y Y₀ : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y₀] (φ : Y ≃ₜ Y₀) (B : Set Y) : WadgeReducible B (φ.symm ⁻¹' B) :=
  ⟨φ, φ.continuous, by ext y; simp⟩

/-- Universe-polymorphic elimination for `IsWadgeSigma0Hard`. -/
theorem IsWadgeSigma0Hard.wadgeReducible {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma0Hard n A) {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    [PolishSpace Y] {B : Set Y} (hB : IsBoldfaceSigma0 n B) : WadgeReducible B A := by
  obtain ⟨Y₀, _, _, _, ⟨φ⟩⟩ := exists_homeomorph_type_zero_of_zeroDimensional_polish Y
  exact (wadgeReducible_preimage_symm φ B).trans (hA Y₀ _ (hB.preimage φ.symm.continuous))

/-- Universe-polymorphic elimination for `IsWadgePi0Hard`. -/
theorem IsWadgePi0Hard.wadgeReducible {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi0Hard n A) {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    [PolishSpace Y] {B : Set Y} (hB : IsBoldfacePi0 n B) : WadgeReducible B A := by
  obtain ⟨Y₀, _, _, _, ⟨φ⟩⟩ := exists_homeomorph_type_zero_of_zeroDimensional_polish Y
  exact (wadgeReducible_preimage_symm φ B).trans (hA Y₀ _ (hB.preimage φ.symm.continuous))

/-- Universe-polymorphic elimination for `IsWadgeDelta0Hard`. -/
theorem IsWadgeDelta0Hard.wadgeReducible {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeDelta0Hard n A) {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    [PolishSpace Y] {B : Set Y} (hB : IsBoldfaceDelta0 n B) : WadgeReducible B A := by
  obtain ⟨Y₀, _, _, _, ⟨φ⟩⟩ := exists_homeomorph_type_zero_of_zeroDimensional_polish Y
  exact (wadgeReducible_preimage_symm φ B).trans (hA Y₀ _ (hB.preimage φ.symm.continuous))

/-- Universe-polymorphic elimination for `IsWadgeSigma11Hard`. -/
theorem IsWadgeSigma11Hard.wadgeReducible {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma11Hard A) {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    [PolishSpace Y] {B : Set Y} (hB : IsProjectiveSigma 1 B) : WadgeReducible B A := by
  obtain ⟨Y₀, _, _, _, ⟨φ⟩⟩ := exists_homeomorph_type_zero_of_zeroDimensional_polish Y
  exact (wadgeReducible_preimage_symm φ B).trans (hA Y₀ _ (hB.preimage φ.symm.continuous))

/-- Universe-polymorphic elimination for `IsWadgePi11Hard`. -/
theorem IsWadgePi11Hard.wadgeReducible {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi11Hard A) {Y : Type*} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    [PolishSpace Y] {B : Set Y} (hB : IsProjectivePi 1 B) : WadgeReducible B A := by
  obtain ⟨Y₀, _, _, _, ⟨φ⟩⟩ := exists_homeomorph_type_zero_of_zeroDimensional_polish Y
  exact (wadgeReducible_preimage_symm φ B).trans (hA Y₀ _ (hB.preimage φ.symm.continuous))

end ClopenBasisAndUniverseLift

section TransferAndDuality

variable {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- Downward preservation of $\boldsymbol{\Sigma}^0_n$ along Wadge reducibility. -/
theorem IsBoldfaceSigma0.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsBoldfaceSigma0 n A) (hBA : WadgeReducible B A) : IsBoldfaceSigma0 n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Downward preservation of $\boldsymbol{\Pi}^0_n$ along Wadge reducibility. -/
theorem IsBoldfacePi0.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsBoldfacePi0 n A) (hBA : WadgeReducible B A) : IsBoldfacePi0 n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Downward preservation of $\boldsymbol{\Delta}^0_n$ along Wadge reducibility. -/
theorem IsBoldfaceDelta0.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsBoldfaceDelta0 n A) (hBA : WadgeReducible B A) : IsBoldfaceDelta0 n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Downward preservation of $\boldsymbol{\Sigma}^1_n$ along Wadge reducibility. -/
theorem IsProjectiveSigma.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsProjectiveSigma n A) (hBA : WadgeReducible B A) : IsProjectiveSigma n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Downward preservation of $\boldsymbol{\Pi}^1_n$ along Wadge reducibility. -/
theorem IsProjectivePi.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsProjectivePi n A) (hBA : WadgeReducible B A) : IsProjectivePi n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Downward preservation of $\boldsymbol{\Delta}^1_n$ along Wadge reducibility. -/
theorem IsProjectiveDelta.of_wadgeReducible {n : ℕ} {B : Set Y} {A : Set Z}
    (hA : IsProjectiveDelta n A) (hBA : WadgeReducible B A) : IsProjectiveDelta n B := by
  obtain ⟨f, hf, rfl⟩ := wadgeReducible_iff.mp hBA; exact hA.preimage hf

/-- Upward transfer of Wadge $\boldsymbol{\Sigma}^0_n$-hardness along `WadgeReducible A C`. -/
theorem IsWadgeSigma0Hard.of_wadgeReducible {n : ℕ} {A : Set Z} {C : Set W}
    (hA : IsWadgeSigma0Hard n A) (hAC : WadgeReducible A C) : IsWadgeSigma0Hard n C :=
  fun Y₀ _ _ _ B hB ↦ (hA Y₀ B hB).trans hAC

/-- Upward transfer of Wadge $\boldsymbol{\Pi}^0_n$-hardness along `WadgeReducible A C`. -/
theorem IsWadgePi0Hard.of_wadgeReducible {n : ℕ} {A : Set Z} {C : Set W}
    (hA : IsWadgePi0Hard n A) (hAC : WadgeReducible A C) : IsWadgePi0Hard n C :=
  fun Y₀ _ _ _ B hB ↦ (hA Y₀ B hB).trans hAC

/-- Upward transfer of Wadge $\boldsymbol{\Delta}^0_n$-hardness along `WadgeReducible A C`. -/
theorem IsWadgeDelta0Hard.of_wadgeReducible {n : ℕ} {A : Set Z} {C : Set W}
    (hA : IsWadgeDelta0Hard n A) (hAC : WadgeReducible A C) : IsWadgeDelta0Hard n C :=
  fun Y₀ _ _ _ B hB ↦ (hA Y₀ B hB).trans hAC

/-- Upward transfer of Wadge $\boldsymbol{\Sigma}^1_1$-hardness along `WadgeReducible A C`. -/
theorem IsWadgeSigma11Hard.of_wadgeReducible {A : Set Z} {C : Set W}
    (hA : IsWadgeSigma11Hard A) (hAC : WadgeReducible A C) : IsWadgeSigma11Hard C :=
  fun Y₀ _ _ _ B hB ↦ (hA Y₀ B hB).trans hAC

/-- Upward transfer of Wadge $\boldsymbol{\Pi}^1_1$-hardness along `WadgeReducible A C`. -/
theorem IsWadgePi11Hard.of_wadgeReducible {A : Set Z} {C : Set W}
    (hA : IsWadgePi11Hard A) (hAC : WadgeReducible A C) : IsWadgePi11Hard C :=
  fun Y₀ _ _ _ B hB ↦ (hA Y₀ B hB).trans hAC

/-- Complementation duality between `IsWadgePi0Hard` and `IsWadgeSigma0Hard`. -/
theorem isWadgePi0Hard_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgePi0Hard n Aᶜ ↔ IsWadgeSigma0Hard n A where
  mp h Y₀ _ _ _ B hB := wadgeReducible_compl_iff.mp (h Y₀ Bᶜ hB.isBoldfacePi0_compl)
  mpr h Y₀ _ _ _ B hB := by
    simpa only [compl_compl] using wadgeReducible_compl_iff.mpr (h Y₀ Bᶜ hB.isBoldfaceSigma0_compl)

/-- Complementation duality between `IsWadgeSigma0Hard` and `IsWadgePi0Hard`. -/
theorem isWadgeSigma0Hard_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgeSigma0Hard n Aᶜ ↔ IsWadgePi0Hard n A := by
  rw [← isWadgePi0Hard_compl_iff, compl_compl]

/-- Complementation invariance of `IsWadgeDelta0Hard`. -/
theorem isWadgeDelta0Hard_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgeDelta0Hard n Aᶜ ↔ IsWadgeDelta0Hard n A where
  mp h Y₀ _ _ _ B hB := wadgeReducible_compl_iff.mp (h Y₀ Bᶜ hB.compl)
  mpr h Y₀ _ _ _ B hB := by
    simpa only [compl_compl] using wadgeReducible_compl_iff.mpr (h Y₀ Bᶜ hB.compl)

/-- Complementation duality between `IsWadgePi0Complete` and `IsWadgeSigma0Complete`. -/
theorem isWadgePi0Complete_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgePi0Complete n Aᶜ ↔ IsWadgeSigma0Complete n A := by
  rw [isWadgePi0Complete_def, isWadgeSigma0Complete_def, isBoldfacePi0_compl_iff,
    isWadgePi0Hard_compl_iff]

/-- Complementation duality between `IsWadgeSigma0Complete` and `IsWadgePi0Complete`. -/
theorem isWadgeSigma0Complete_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgeSigma0Complete n Aᶜ ↔ IsWadgePi0Complete n A := by
  rw [← isWadgePi0Complete_compl_iff, compl_compl]

/-- Complementation invariance of `IsWadgeDelta0Complete`. -/
theorem isWadgeDelta0Complete_compl_iff {n : ℕ} {A : Set Z} :
    IsWadgeDelta0Complete n Aᶜ ↔ IsWadgeDelta0Complete n A := by
  rw [isWadgeDelta0Complete_def, isWadgeDelta0Complete_def, isBoldfaceDelta0_compl_iff,
    isWadgeDelta0Hard_compl_iff]

/-- Complementation duality between `IsWadgePi11Hard` and `IsWadgeSigma11Hard`. -/
theorem isWadgePi11Hard_compl_iff {A : Set Z} :
    IsWadgePi11Hard Aᶜ ↔ IsWadgeSigma11Hard A where
  mp h Y₀ _ _ _ B hB := wadgeReducible_compl_iff.mp (h Y₀ Bᶜ hB.isProjectivePi_compl)
  mpr h Y₀ _ _ _ B hB := by
    simpa only [compl_compl] using wadgeReducible_compl_iff.mpr (h Y₀ Bᶜ hB.isProjectiveSigma_compl)

/-- Complementation duality between `IsWadgeSigma11Hard` and `IsWadgePi11Hard`. -/
theorem isWadgeSigma11Hard_compl_iff {A : Set Z} :
    IsWadgeSigma11Hard Aᶜ ↔ IsWadgePi11Hard A := by
  rw [← isWadgePi11Hard_compl_iff, compl_compl]

/-- Complementation duality between `IsWadgePi11Complete` and `IsWadgeSigma11Complete`. -/
theorem isWadgePi11Complete_compl_iff {A : Set Z} :
    IsWadgePi11Complete Aᶜ ↔ IsWadgeSigma11Complete A := by
  rw [isWadgePi11Complete_def, isWadgeSigma11Complete_def, isProjectivePi_compl_iff,
    isWadgePi11Hard_compl_iff]

/-- Complementation duality between `IsWadgeSigma11Complete` and `IsWadgePi11Complete`. -/
theorem isWadgeSigma11Complete_compl_iff {A : Set Z} :
    IsWadgeSigma11Complete Aᶜ ↔ IsWadgePi11Complete A := by
  rw [← isWadgePi11Complete_compl_iff, compl_compl]

end TransferAndDuality

section LevelOneCriteria

/-- Every Wadge $\boldsymbol{\Delta}^0_n$-hard subset `A ⊆ Z` is both nonempty and proper. -/
theorem IsWadgeDelta0Hard.nonempty_and_ne_univ {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    {A : Set Z} (hA : IsWadgeDelta0Hard n A) : A.Nonempty ∧ A ≠ univ := by
  let α₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨f, _, hf⟩ := wadgeReducible_iff.mp (hA (ℕ → Bool) univ IsBoldfaceDelta0.univ)
  obtain ⟨g, _, hg⟩ := wadgeReducible_iff.mp (hA (ℕ → Bool) ∅ IsBoldfaceDelta0.empty)
  refine ⟨⟨f α₀, ?_⟩, fun hAu ↦ ?_⟩
  · have hmem : α₀ ∈ f ⁻¹' A := by rw [hf]; exact mem_univ α₀
    exact hmem
  · rw [hAu, preimage_univ] at hg; exact notMem_empty α₀ (hg ▸ mem_univ α₀)

/-- A subset `A ⊆ Z` is Wadge $\boldsymbol{\Delta}^0_1$-complete iff `A` is nonempty proper
clopen. -/
theorem isWadgeDelta0Complete_one_iff {Z : Type*} [TopologicalSpace Z] {A : Set Z} :
    IsWadgeDelta0Complete 1 A ↔ IsClopen A ∧ A.Nonempty ∧ A ≠ univ where
  mp hA := ⟨isBoldfaceDelta0_one_iff.mp hA.isBoldfaceDelta0,
    hA.isWadgeDelta0Hard.nonempty_and_ne_univ⟩
  mpr := by
    rintro ⟨hAcl, ⟨z₁, hz₁⟩, hAne⟩
    obtain ⟨z₀, hz₀⟩ := nonempty_compl.mpr hAne
    refine ⟨isBoldfaceDelta0_one_iff.mpr hAcl, fun Y _ _ _ B hB ↦ ?_⟩
    classical
    have hBcl : IsClopen B := isBoldfaceDelta0_one_iff.mp hB
    let f : Y → Z := (fun b : Bool ↦ cond b z₁ z₀) ∘ fun y ↦ decide (y ∈ B)
    have hf_cont : Continuous f :=
      continuous_of_discreteTopology.comp
        (continuous_bool_of_isClopen hBcl _ fun _ ↦ decide_eq_true_iff)
    refine ⟨f, hf_cont, ?_⟩
    ext y; simp only [mem_preimage, f, comp_apply]
    by_cases hy : y ∈ B
    · simp only [hy, decide_true, Bool.cond_true, hz₁]
    · simp only [hy, decide_false, Bool.cond_false, iff_false]; exact hz₀

end LevelOneCriteria

end Descriptive

section LevelOneTopPredicates

open Descriptive PaperLib.Descriptive PaperLib.TopologicalSpace

namespace IsClosed

/-- In a first-countable space `Z`, every non-open closed set `F` is Wadge
$\boldsymbol{\Pi}^0_1$-complete. -/
theorem isWadgePi0Complete_one_of_not_isOpen {Z : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] {F : Set Z} (hF : IsClosed F) (hno : ¬ IsOpen F) :
    IsWadgePi0Complete 1 F := by
  have hnot_sub : ¬ F ⊆ interior F := fun hsub ↦
    hno (interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hsub))
  obtain ⟨z_inf, hz_inf, hz_nint⟩ := not_subset.mp hnot_sub
  have hz_cl : z_inf ∈ closure Fᶜ := by rwa [closure_compl]
  obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hz_cl
  refine ⟨isBoldfacePi0_one_iff.mpr hF, fun Y _ _ _ C hC ↦ ?_⟩
  classical
  obtain ⟨B, hB_clopen, hCc⟩ :=
    isOpen_iff_exists_isClopen_iUnion.mp (isBoldfacePi0_one_iff.mp hC).isOpen_compl
  let f : Y → Z := fun y ↦ if hy : ∃ k : ℕ, y ∈ B k then z (Nat.find hy) else z_inf
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro y V hV; rw [mem_map]
    by_cases hy : ∃ k : ℕ, y ∈ B k
    · let k₀ := Nat.find hy
      let D : Set Y := B k₀ ∩ ⋂ j ∈ Finset.range k₀, (B j)ᶜ
      have hD_open : IsOpen D := (hB_clopen k₀).isOpen.inter
        (isClopen_biInter_finset (Finset.range k₀) (fun j ↦ (B j)ᶜ)
          fun j _ ↦ (hB_clopen j).compl).isOpen
      have hyD : y ∈ D :=
        ⟨Nat.find_spec hy, mem_iInter₂.mpr fun j hj ↦ Nat.find_min hy (Finset.mem_range.mp hj)⟩
      have hfy : f y = z k₀ := by simp only [f, hy, ↓reduceDIte, k₀]
      have hzV : z k₀ ∈ V := hfy ▸ mem_of_mem_nhds hV
      refine mem_of_superset (hD_open.mem_nhds hyD) fun y' hy' ↦ ?_
      have hy'_ex : ∃ k : ℕ, y' ∈ B k := ⟨k₀, hy'.1⟩
      have hfind_eq : Nat.find hy'_ex = k₀ := (Nat.find_eq_iff hy'_ex).mpr
        ⟨hy'.1, fun j hj ↦ mem_iInter₂.mp hy'.2 j (Finset.mem_range.mpr hj)⟩
      change f y' ∈ V; simp only [f, hy'_ex, ↓reduceDIte, hfind_eq]; exact hzV
    · have hfy : f y = z_inf := by simp only [f, hy, ↓reduceDIte]
      have hz_inf_V : z_inf ∈ V := hfy ▸ mem_of_mem_nhds hV
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hz_tend (hfy ▸ hV))
      let W : Set Y := ⋂ j ∈ Finset.range N, (B j)ᶜ
      have hW_open : IsOpen W := (isClopen_biInter_finset (Finset.range N) (fun j ↦ (B j)ᶜ)
        fun j _ ↦ (hB_clopen j).compl).isOpen
      have hyW : y ∈ W := mem_iInter₂.mpr fun j _ hjB ↦ hy ⟨j, hjB⟩
      refine mem_of_superset (hW_open.mem_nhds hyW) fun y' hy' ↦ ?_
      change f y' ∈ V
      by_cases hy'B : ∃ k : ℕ, y' ∈ B k
      · simp only [f, hy'B, ↓reduceDIte]
        refine hN (Nat.find hy'B) (le_of_not_gt fun hlt ↦ ?_)
        exact mem_iInter₂.mp hy' (Nat.find hy'B) (Finset.mem_range.mpr hlt) (Nat.find_spec hy'B)
      · simp only [f, hy'B, ↓reduceDIte]; exact hz_inf_V
  refine ⟨f, hf_cont, ?_⟩
  ext y
  have hy_iff : (∃ k : ℕ, y ∈ B k) ↔ y ∉ C := by rw [← mem_compl_iff, hCc, mem_iUnion]
  simp only [mem_preimage, f]; split_ifs with hy
  · exact iff_of_false (hz_mem (Nat.find hy)) (hy_iff.mp hy)
  · exact iff_of_true hz_inf (not_not.mp (hy_iff.not.mp hy))

end IsClosed

namespace IsOpen

/-- In a first-countable space `Z`, every non-closed open set `U` is Wadge
$\boldsymbol{\Sigma}^0_1$-complete. -/
theorem isWadgeSigma0Complete_one_of_not_isClosed {Z : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] {U : Set Z} (hU : IsOpen U) (hnc : ¬ IsClosed U) :
    IsWadgeSigma0Complete 1 U :=
  isWadgePi0Complete_compl_iff.mp <|
    hU.isClosed_compl.isWadgePi0Complete_one_of_not_isOpen fun ho ↦ hnc (isOpen_compl_iff.mp ho)

end IsOpen

end LevelOneTopPredicates

namespace Descriptive

open PaperLib.Descriptive PaperLib.TopologicalSpace

section UniversalAndNonCollapse

/-- Canonical universal $\boldsymbol{\Sigma}^0_n$ sets (`n ≥ 1`) in `(ℕ → Bool) × (ℕ → Bool)`. -/
def universalBoldfaceSigma0Cantor : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))
  | 0 => {p | p.1 0 = true}
  | 1 => {p | ∃ w : List Bool, p.1 (Encodable.encode w) = true ∧ p.2 ∈ PiNat.wordCylinder w}
  | n + 2 =>
    {p | ∃ k : ℕ, (fun m ↦ p.1 (Nat.pair k m), p.2) ∉ universalBoldfaceSigma0Cantor (n + 1)}

lemma universalBoldfaceSigma0Cantor_zero_def :
    universalBoldfaceSigma0Cantor 0 = {p | p.1 0 = true} := rfl

lemma universalBoldfaceSigma0Cantor_one_def :
    universalBoldfaceSigma0Cantor 1 =
      {p | ∃ w : List Bool, p.1 (Encodable.encode w) = true ∧ p.2 ∈ PiNat.wordCylinder w} := rfl

lemma universalBoldfaceSigma0Cantor_add_two_def (n : ℕ) :
    universalBoldfaceSigma0Cantor (n + 2) = {p | ∃ k : ℕ, (fun m ↦ p.1 (Nat.pair k m), p.2) ∉
      universalBoldfaceSigma0Cantor (n + 1)} := rfl

/-- `universalBoldfaceSigma0Cantor n` belongs to $\boldsymbol{\Sigma}^0_n$ on Cantor square. -/
theorem isBoldfaceSigma0_universalBoldfaceSigma0Cantor (n : ℕ) :
    IsBoldfaceSigma0 n (universalBoldfaceSigma0Cantor n) := by
  induction n with
  | zero =>
    exact isBoldfaceSigma0_zero_iff.mpr <|
      (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply 0).comp continuous_fst)
  | succ n ih =>
    cases n with
    | zero =>
      rw [isBoldfaceSigma0_one_iff]
      have heq : universalBoldfaceSigma0Cantor 1 = ⋃ w : List Bool,
          (Function.eval (Encodable.encode w) ⁻¹' ({true} : Set Bool)) ×ˢ PiNat.wordCylinder w := by
        ext ⟨α, x⟩; simp [universalBoldfaceSigma0Cantor]
      rw [heq]
      exact isOpen_iUnion fun w ↦
        ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply _)).prod
          (PiNat.isOpen_wordCylinder w)
    | succ m =>
      refine isBoldfaceSigma0_add_two_iff.mpr
        ⟨fun k ↦ ((fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (fun r ↦ p.1 (Nat.pair k r), p.2)) ⁻¹'
          universalBoldfaceSigma0Cantor (m + 1))ᶜ, fun k ↦ ?_, ?_⟩
      · rw [compl_compl]
        exact ih.preimage <|
          (continuous_pi fun r ↦ (continuous_apply (Nat.pair k r)).comp continuous_fst).prodMk
            continuous_snd
      · ext ⟨α, x⟩; simp [universalBoldfaceSigma0Cantor]

/-- Every `S ∈ Σ⁰_n(ℕ → Bool)` (`1 ≤ n`) is a vertical section of
`universalBoldfaceSigma0Cantor n`. -/
theorem exists_section_universalBoldfaceSigma0Cantor_eq {n : ℕ} (hn : 1 ≤ n)
    {S : Set (ℕ → Bool)} (hS : IsBoldfaceSigma0 n S) :
    ∃ α : ℕ → Bool, {x : ℕ → Bool | (α, x) ∈ universalBoldfaceSigma0Cantor n} = S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction d generalizing S with
  | zero =>
    classical
    have hSo : IsOpen S := isBoldfaceSigma0_one_iff.mp hS
    let α : ℕ → Bool := fun m ↦ match Encodable.decode (α := List Bool) m with
      | some w => decide (PiNat.wordCylinder w ⊆ S)
      | none => false
    refine ⟨α, ?_⟩; ext x
    simp only [mem_ofPred_eq, universalBoldfaceSigma0Cantor, α, Encodable.encodek,
      decide_eq_true_eq]
    refine ⟨fun ⟨w, hwS, hxw⟩ ↦ hwS hxw, fun hxS ↦ ?_⟩
    obtain ⟨V, ⟨y, r, rfl⟩, hxV, hVS⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Bool)).exists_subset_of_mem_open hxS hSo
    rw [← PiNat.wordCylinder_reverse_res] at hxV hVS
    exact ⟨(PiNat.res y r).reverse, hVS, hxV⟩
  | succ m ih =>
    rw [show 1 + (m + 1) = m + 2 by omega, isBoldfaceSigma0_add_two_iff] at hS
    rcases hS with ⟨B, hB, rfl⟩
    choose β hβ using fun k ↦ ih (Nat.add_comm 1 m ▸ hB k)
    refine ⟨fun t ↦ β (Nat.unpair t).1 (Nat.unpair t).2, ?_⟩; ext x
    simp only [mem_ofPred_eq, show (1 + (m + 1)) = m + 2 by omega,
      universalBoldfaceSigma0Cantor_add_two_def, Nat.unpair_pair, mem_iUnion]
    refine exists_congr fun k ↦ ?_
    have hsec : (β k, x) ∈ universalBoldfaceSigma0Cantor (m + 1) ↔ x ∈ (B k)ᶜ := by
      simpa [Nat.add_comm] using Set.ext_iff.mp (hβ k) x
    rw [hsec, mem_compl_iff, not_not]

/-- Borel non-collapse (`1 ≤ n`): no Wadge $\boldsymbol{\Sigma}^0_n$-hard set belongs to
$\boldsymbol{\Pi}^0_n(Z)$. -/
theorem IsWadgeSigma0Hard.not_isBoldfacePi0 {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma0Hard n A) (hn : 1 ≤ n) : ¬ IsBoldfacePi0 n A := by
  intro hPi
  let D : Set (ℕ → Bool) := (fun x : ℕ → Bool ↦ (x, x)) ⁻¹' universalBoldfaceSigma0Cantor n
  have hD_sigma : IsBoldfaceSigma0 n D :=
    (isBoldfaceSigma0_universalBoldfaceSigma0Cantor n).preimage
      (continuous_id.prodMk continuous_id)
  have hD_pi : IsBoldfacePi0 n D :=
    IsBoldfacePi0.of_wadgeReducible hPi (hA (ℕ → Bool) D hD_sigma)
  obtain ⟨α₀, hα₀⟩ :=
    exists_section_universalBoldfaceSigma0Cantor_eq hn hD_pi.isBoldfaceSigma0_compl
  have hcontra : α₀ ∈ D ↔ α₀ ∈ Dᶜ := Set.ext_iff.mp hα₀ α₀
  have hnD : α₀ ∉ D := fun h ↦ hcontra.mp h h
  exact hnD (hcontra.mpr hnD)

/-- Borel non-collapse (`1 ≤ n`): no Wadge $\boldsymbol{\Pi}^0_n$-hard set belongs to
$\boldsymbol{\Sigma}^0_n(Z)$. -/
theorem IsWadgePi0Hard.not_isBoldfaceSigma0 {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi0Hard n A) (hn : 1 ≤ n) : ¬ IsBoldfaceSigma0 n A := by
  rw [← isBoldfacePi0_compl_iff]
  exact (isWadgeSigma0Hard_compl_iff.mpr hA).not_isBoldfacePi0 hn

/-- For `1 ≤ n`, no Wadge $\boldsymbol{\Sigma}^0_n$-hard set belongs to
$\boldsymbol{\Delta}^0_n(Z)$. -/
theorem IsWadgeSigma0Hard.not_isBoldfaceDelta0 {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma0Hard n A) (hn : 1 ≤ n) : ¬ IsBoldfaceDelta0 n A :=
  fun hD ↦ hA.not_isBoldfacePi0 hn hD.isBoldfacePi0

/-- For `1 ≤ n`, no Wadge $\boldsymbol{\Pi}^0_n$-hard set belongs to
$\boldsymbol{\Delta}^0_n(Z)$. -/
theorem IsWadgePi0Hard.not_isBoldfaceDelta0 {n : ℕ} {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi0Hard n A) (hn : 1 ≤ n) : ¬ IsBoldfaceDelta0 n A :=
  fun hD ↦ hA.not_isBoldfaceSigma0 hn hD.isBoldfaceSigma0

end UniversalAndNonCollapse

/-! ### 3. Canonical complete sets at levels `1`, `2`, and `3` -/

section CanonicalCompleteSets

/-- The closed singleton `{α : ℕ → Bool | ∀ n, α n = false}` in Cantor space. -/
def alwaysFalseCantor : Set (ℕ → Bool) := {α | ∀ n : ℕ, α n = false}

lemma alwaysFalseCantor_def : alwaysFalseCantor = {α : ℕ → Bool | ∀ n : ℕ, α n = false} := rfl

@[simp, grind =] lemma mem_alwaysFalseCantor_iff {α : ℕ → Bool} :
    α ∈ alwaysFalseCantor ↔ ∀ n : ℕ, α n = false := Iff.rfl

/-- The open set `{α : ℕ → Bool | ∃ n, α n = true}` in Cantor space. -/
def existsTrueCantor : Set (ℕ → Bool) := {α | ∃ n : ℕ, α n = true}

lemma existsTrueCantor_def : existsTrueCantor = {α : ℕ → Bool | ∃ n : ℕ, α n = true} := rfl

@[simp, grind =] lemma mem_existsTrueCantor_iff {α : ℕ → Bool} :
    α ∈ existsTrueCantor ↔ ∃ n : ℕ, α n = true := Iff.rfl

@[simp, grind =] lemma compl_alwaysFalseCantor : alwaysFalseCantorᶜ = existsTrueCantor := by
  ext α; simp [Bool.not_eq_false]

@[simp, grind =] lemma compl_existsTrueCantor : existsTrueCantorᶜ = alwaysFalseCantor := by
  rw [← compl_alwaysFalseCantor, compl_compl]

/-- `alwaysFalseCantor` is Wadge $\boldsymbol{\Pi}^0_1$-complete in `ℕ → Bool`. -/
theorem isWadgePi0Complete_one_alwaysFalseCantor : IsWadgePi0Complete 1 alwaysFalseCantor := by
  have hcl : IsClosed alwaysFalseCantor := by
    have heq : alwaysFalseCantor = ⋂ n : ℕ, Function.eval n ⁻¹' ({false} : Set Bool) := by
      ext α; simp
    rw [heq]; exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage (continuous_apply n)
  refine ⟨isBoldfacePi0_one_iff.mpr hcl, fun Y _ _ _ F hF ↦ ?_⟩
  classical
  obtain ⟨C, hC_clopen, hFc⟩ :=
    isOpen_iff_exists_isClopen_iUnion.mp (isBoldfacePi0_one_iff.mp hF).isOpen_compl
  let f : Y → ℕ → Bool := fun y n ↦ decide (y ∈ C n)
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦ continuous_bool_of_isClopen (hC_clopen n) (fun y ↦ decide (y ∈ C n))
      fun _ ↦ decide_eq_true_iff
  refine ⟨f, hf_cont, ?_⟩; ext y
  have hyF : y ∈ F ↔ ∀ n : ℕ, y ∉ C n := by rw [← notMem_compl_iff, hFc, mem_iUnion, not_exists]
  simp [f, hyF]

/-- `existsTrueCantor` is Wadge $\boldsymbol{\Sigma}^0_1$-complete in `ℕ → Bool`. -/
theorem isWadgeSigma0Complete_one_existsTrueCantor : IsWadgeSigma0Complete 1 existsTrueCantor := by
  rw [← compl_alwaysFalseCantor, isWadgeSigma0Complete_compl_iff]
  exact isWadgePi0Complete_one_alwaysFalseCantor

/-- The $\boldsymbol{\Sigma}^0_2$ set `{α : ℕ → Bool | ∃ N, ∀ n ≥ N, α n = false}` in Cantor
space. -/
def eventuallyFalseCantor : Set (ℕ → Bool) := {α | ∃ N : ℕ, ∀ n ≥ N, α n = false}

lemma eventuallyFalseCantor_def :
    eventuallyFalseCantor = {α : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, α n = false} := rfl

@[simp, grind =] lemma mem_eventuallyFalseCantor_iff {α : ℕ → Bool} :
    α ∈ eventuallyFalseCantor ↔ ∃ N : ℕ, ∀ n ≥ N, α n = false := Iff.rfl

/-- The $\boldsymbol{\Pi}^0_2$ set `{α : ℕ → Bool | ∀ N, ∃ n ≥ N, α n = true}` in Cantor space. -/
def frequentlyTrueCantor : Set (ℕ → Bool) := {α | ∀ N : ℕ, ∃ n ≥ N, α n = true}

lemma frequentlyTrueCantor_def :
    frequentlyTrueCantor = {α : ℕ → Bool | ∀ N : ℕ, ∃ n ≥ N, α n = true} := rfl

@[simp, grind =] lemma mem_frequentlyTrueCantor_iff {α : ℕ → Bool} :
    α ∈ frequentlyTrueCantor ↔ ∀ N : ℕ, ∃ n ≥ N, α n = true := Iff.rfl

@[simp, grind =] lemma compl_eventuallyFalseCantor :
    eventuallyFalseCantorᶜ = frequentlyTrueCantor := by
  ext α; simp only [mem_compl_iff, mem_eventuallyFalseCantor_iff, mem_frequentlyTrueCantor_iff]
  push Not; simp [Bool.not_eq_false]

@[simp, grind =] lemma compl_frequentlyTrueCantor :
    frequentlyTrueCantorᶜ = eventuallyFalseCantor := by
  rw [← compl_eventuallyFalseCantor, compl_compl]

/-- `eventuallyFalseCantor` belongs to $\boldsymbol{\Sigma}^0_2(ℕ → \mathrm{Bool})$. -/
theorem isBoldfaceSigma0_two_eventuallyFalseCantor : IsBoldfaceSigma0 2 eventuallyFalseCantor := by
  rw [isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun N ↦ {α : ℕ → Bool | ∀ n ≥ N, α n = false}, fun N ↦ ?_, by ext α; simp⟩
  dsimp only
  have heq : {α : ℕ → Bool | ∀ n ≥ N, α n = false} =
      ⋂ (n : ℕ) (_ : N ≤ n), Function.eval n ⁻¹' ({false} : Set Bool) := by ext α; simp
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    (isClosed_discrete _).preimage (continuous_apply n)

/-- `eventuallyFalseCantor` is Wadge $\boldsymbol{\Sigma}^0_2$-complete in `ℕ → Bool`, proved via a
finite-injury priority reduction. -/
theorem isWadgeSigma0Complete_two_eventuallyFalseCantor :
    IsWadgeSigma0Complete 2 eventuallyFalseCantor := by
  refine ⟨isBoldfaceSigma0_two_eventuallyFalseCantor, fun Y _ _ _ A hA ↦ ?_⟩
  classical
  rcases isBoldfaceSigma0_two_iff_exists_isClosed.mp hA with ⟨F, hF_closed, rfl⟩
  choose C hC_clopen hFc using fun k ↦
    isOpen_iff_exists_isClopen_iUnion.mp (hF_closed k).isOpen_compl
  let U : ℕ → ℕ → Set Y := fun k n ↦ ⋃ j ∈ Finset.range (n + 1), C k j
  have hU_clopen : ∀ k n, IsClopen (U k n) := fun k n ↦
    isClopen_biUnion_finset (Finset.range (n + 1)) (C k) fun j _ ↦ hC_clopen k j
  have hU_mono : ∀ k {m n : ℕ}, m ≤ n → U k m ⊆ U k n := fun k {m n} hmn y hy ↦ by
    rcases mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hyj⟩
  have hU_iUnion : ∀ k, (⋃ n : ℕ, U k n) = (F k)ᶜ := fun k ↦ by
    rw [hFc k]; ext y; simp only [U, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨n, j, _, hyj⟩ ↦ ⟨j, hyj⟩, fun ⟨j, hyj⟩ ↦ ⟨j, j, Nat.lt_succ_self j, hyj⟩⟩
  have hex : ∀ (n : ℕ) (y : Y), ∃ k : ℕ, k = n + 1 ∨ y ∉ U k n := fun n _ ↦ ⟨n + 1, Or.inl rfl⟩
  let p : ℕ → Y → ℕ := fun n y ↦ Nat.find (hex n y)
  have hp_le : ∀ n y, p n y ≤ n + 1 := fun n y ↦ Nat.find_min' (hex n y) (Or.inl rfl)
  have hp_clopen : ∀ n r, IsClopen {y : Y | p n y = r} := fun n r ↦ by
    by_cases hr : r ≤ n + 1
    · have heq : {y : Y | p n y = r} =
          (if r = n + 1 then univ else (U r n)ᶜ) ∩ ⋂ k ∈ Finset.range r, U k n := by
        ext y
        simp only [mem_ofPred_eq, p, Nat.find_eq_iff, mem_inter_iff, mem_iInter, Finset.mem_range]
        split_ifs with hreq
        · subst hreq; simp only [true_or, mem_univ, true_and]
          exact ⟨fun hall k hk ↦ not_not.mp fun hyk ↦ hall k hk (Or.inr hyk),
            fun hall k hk hdisj ↦ hdisj.elim (by omega) fun hyk ↦ hyk (hall k hk)⟩
        · simp only [hreq, false_or, mem_compl_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ not_not.mp fun hyk ↦ h2 k hk (Or.inr hyk)⟩,
            fun ⟨hyr, hall⟩ ↦ ⟨hyr, fun k hk hdisj ↦
              hdisj.elim (by omega) fun hyk ↦ hyk (hall k hk)⟩⟩
      rw [heq]
      refine IsClopen.inter (by split_ifs; exacts [isClopen_univ, (hU_clopen r n).compl]) ?_
      exact isClopen_biInter_finset (Finset.range r) (fun k ↦ U k n) fun k _ ↦ hU_clopen k n
    · have heq : {y : Y | p n y = r} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ by have := hp_le n y; dsimp at hy; omega
      rw [heq]; exact isClopen_empty
  let f : Y → ℕ → Bool := fun y n ↦ decide (p (n + 1) y ≠ p n y)
  have hf_cont : Continuous f := by
    refine continuous_pi fun n ↦ ?_
    let S : Set Y :=
      ⋃ r ∈ Finset.range (n + 2), ({y : Y | p n y = r} ∩ {y : Y | p (n + 1) y = r})
    have hS_clopen : IsClopen S :=
      isClopen_biUnion_finset (Finset.range (n + 2))
        (fun r ↦ {y : Y | p n y = r} ∩ {y : Y | p (n + 1) y = r})
        fun r _ ↦ (hp_clopen n r).inter (hp_clopen (n + 1) r)
    refine continuous_bool_of_isClopen hS_clopen.compl (fun y ↦ f y n) fun y ↦ ?_
    simp only [f, decide_eq_true_iff, mem_compl_iff, S, mem_iUnion, Finset.mem_range, mem_inter_iff,
      mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun hne r _ hpr hp1r ↦ hne (hp1r.trans hpr.symm),
      fun hall hpeq ↦ hall (p n y) (Nat.lt_succ_of_le (hp_le n y)) rfl hpeq⟩
  refine ⟨f, hf_cont, ?_⟩; ext y
  simp only [mem_preimage, mem_eventuallyFalseCantor_iff, f, decide_eq_false_iff_not, not_ne_iff,
    mem_iUnion]
  constructor
  · rintro ⟨N, hN⟩
    let kStar := p N y
    have hconst : ∀ d : ℕ, p (N + d) y = kStar := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, hN (N + d) (Nat.le_add_right N d), ih]
    refine ⟨kStar, ?_⟩; by_contra hyF
    have hyU : y ∈ ⋃ m : ℕ, U kStar m := by rw [hU_iUnion kStar]; exact hyF
    rcases mem_iUnion.mp hyU with ⟨m, hym⟩
    let n := max N (max kStar m)
    have hnN : N ≤ n := le_max_left _ _
    have hnk : kStar ≤ n := (le_max_left kStar m).trans (le_max_right N _)
    have hnm : m ≤ n := (le_max_right kStar m).trans (le_max_right N _)
    have hpn : p n y = kStar := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnN; rw [hd]; exact hconst d
    have hspec : p n y = n + 1 ∨ y ∉ U (p n y) n := Nat.find_spec (hex n y)
    rw [hpn] at hspec
    rcases hspec with hkeq | hynot
    · omega
    · exact hynot (hU_mono kStar hnm hym)
  · intro hyA
    let k₀ := Nat.find hyA
    have hy_k₀ : y ∈ F k₀ := Nat.find_spec hyA
    have hy_not_U : ∀ n : ℕ, y ∉ U k₀ n := fun n hyn ↦ by
      have : y ∈ ⋃ m : ℕ, U k₀ m := mem_iUnion.mpr ⟨n, hyn⟩
      rw [hU_iUnion k₀] at this; exact this hy_k₀
    have hless : ∀ k < k₀, ∃ m : ℕ, y ∈ U k m := fun k hk ↦ by
      have hyFc : y ∈ (F k)ᶜ := Nat.find_min hyA hk
      rwa [← hU_iUnion k, mem_iUnion] at hyFc
    choose mWit hmWit using hless
    let bnd : ℕ → ℕ := fun k ↦ if hk : k < k₀ then mWit k hk else 0
    let M : ℕ := k₀ + (Finset.range k₀).sup bnd
    have hp_eq : ∀ n ≥ M, p n y = k₀ := fun n hn ↦ by
      refine (Nat.find_eq_iff (hex n y)).mpr ⟨Or.inr (hy_not_U n), fun k hk hdisj ↦ ?_⟩
      rcases hdisj with rfl | hyk
      · omega
      · have hbnd : mWit k hk ≤ (Finset.range k₀).sup bnd := by
          have h1 := Finset.le_sup (f := bnd) (Finset.mem_range.mpr hk)
          simpa [bnd, hk] using h1
        exact hyk (hU_mono k (by omega : mWit k hk ≤ n) (hmWit k hk))
    exact ⟨M, fun n hn ↦ (hp_eq (n + 1) (by omega)).trans (hp_eq n hn).symm⟩

/-- `frequentlyTrueCantor` is Wadge $\boldsymbol{\Pi}^0_2$-complete in `ℕ → Bool`. -/
theorem isWadgePi0Complete_two_frequentlyTrueCantor :
    IsWadgePi0Complete 2 frequentlyTrueCantor := by
  rw [← compl_eventuallyFalseCantor, isWadgePi0Complete_compl_iff]
  exact isWadgeSigma0Complete_two_eventuallyFalseCantor

/-- Double-array $\boldsymbol{\Pi}^0_3$ set `{α : ℕ × ℕ → Bool | ∀ m, ∃ N, ∀ n ≥ N, α (m, n) =
false}`. -/
def eventuallyFalseProdCantor : Set (ℕ × ℕ → Bool) :=
  {α | ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, α (m, n) = false}

lemma eventuallyFalseProdCantor_def :
    eventuallyFalseProdCantor =
      {α : ℕ × ℕ → Bool | ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, α (m, n) = false} := rfl

@[simp, grind =] lemma mem_eventuallyFalseProdCantor_iff {α : ℕ × ℕ → Bool} :
    α ∈ eventuallyFalseProdCantor ↔ ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, α (m, n) = false := Iff.rfl

/-- Double-array $\boldsymbol{\Sigma}^0_3$ set `{α : ℕ × ℕ → Bool | ∃ m, ∀ N, ∃ n ≥ N, α (m, n) =
false}`. -/
def frequentlyFalseProdCantor : Set (ℕ × ℕ → Bool) :=
  {α | ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, α (m, n) = false}

lemma frequentlyFalseProdCantor_def :
    frequentlyFalseProdCantor =
      {α : ℕ × ℕ → Bool | ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, α (m, n) = false} := rfl

@[simp, grind =] lemma mem_frequentlyFalseProdCantor_iff {α : ℕ × ℕ → Bool} :
    α ∈ frequentlyFalseProdCantor ↔ ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, α (m, n) = false := Iff.rfl

/-- Curried $\boldsymbol{\Sigma}^0_3$ matrix set `{x : ℕ → ℕ → Bool | ∃ m, ∀ N, ∃ n ≥ N, x m n =
false}`. -/
def frequentlyFalseMatrix : Set (ℕ → ℕ → Bool) :=
  {x | ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, x m n = false}

lemma frequentlyFalseMatrix_def :
    frequentlyFalseMatrix = {x : ℕ → ℕ → Bool | ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, x m n = false} := rfl

@[simp, grind =] lemma mem_frequentlyFalseMatrix_iff {x : ℕ → ℕ → Bool} :
    x ∈ frequentlyFalseMatrix ↔ ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, x m n = false := Iff.rfl

private def prodCantorHomeomorphMatrix : (ℕ × ℕ → Bool) ≃ₜ (ℕ → ℕ → Bool) where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv := Function.uncurry_curry
  right_inv := Function.curry_uncurry
  continuous_toFun := continuous_pi fun m ↦ continuous_pi fun n ↦ continuous_apply (m, n)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

/-- `eventuallyFalseMatrix` is Wadge $\boldsymbol{\Pi}^0_3$-complete in `ℕ → ℕ → Bool`. -/
theorem isWadgePi0Complete_three_eventuallyFalseMatrix :
    IsWadgePi0Complete 3 eventuallyFalseMatrix := by
  refine ⟨isBoldfacePi0_three_eventuallyFalseMatrix, fun Y _ _ _ B hB ↦ ?_⟩
  rcases isBoldfacePi0_add_two_iff.mp hB with ⟨A, hA, rfl⟩
  choose f hf_cont hf_pre using fun m ↦ wadgeReducible_iff.mp
    (isWadgeSigma0Complete_two_eventuallyFalseCantor.isWadgeSigma0Hard Y (A m) (hA m))
  refine ⟨fun y m ↦ f m y, continuous_pi hf_cont, ?_⟩; ext y
  simp only [mem_preimage, mem_eventuallyFalseMatrix_iff, mem_iInter]
  exact forall_congr' fun m ↦ by rw [← hf_pre m, mem_preimage, mem_eventuallyFalseCantor_iff]

/-- `eventuallyFalseProdCantor` is Wadge $\boldsymbol{\Pi}^0_3$-complete in `ℕ × ℕ → Bool`. -/
theorem isWadgePi0Complete_three_eventuallyFalseProdCantor :
    IsWadgePi0Complete 3 eventuallyFalseProdCantor := by
  have hpre : prodCantorHomeomorphMatrix ⁻¹' eventuallyFalseMatrix = eventuallyFalseProdCantor :=
    rfl
  have hsymm :
      prodCantorHomeomorphMatrix.symm ⁻¹' eventuallyFalseProdCantor = eventuallyFalseMatrix := rfl
  refine ⟨?_, isWadgePi0Complete_three_eventuallyFalseMatrix.isWadgePi0Hard.of_wadgeReducible
      ⟨prodCantorHomeomorphMatrix.symm, prodCantorHomeomorphMatrix.symm.continuous, hsymm⟩⟩
  rw [← hpre]
  exact isBoldfacePi0_three_eventuallyFalseMatrix.preimage prodCantorHomeomorphMatrix.continuous

/-- `eventuallyFalseProdCantorᶜ` is Wadge $\boldsymbol{\Sigma}^0_3$-complete in `ℕ × ℕ → Bool`. -/
theorem isWadgeSigma0Complete_three_compl_eventuallyFalseProdCantor :
    IsWadgeSigma0Complete 3 eventuallyFalseProdCantorᶜ :=
  isWadgeSigma0Complete_compl_iff.mpr isWadgePi0Complete_three_eventuallyFalseProdCantor

/-- `eventuallyFalseMatrixᶜ` is Wadge $\boldsymbol{\Sigma}^0_3$-complete in `ℕ → ℕ → Bool`. -/
theorem isWadgeSigma0Complete_three_compl_eventuallyFalseMatrix :
    IsWadgeSigma0Complete 3 eventuallyFalseMatrixᶜ :=
  isWadgeSigma0Complete_compl_iff.mpr isWadgePi0Complete_three_eventuallyFalseMatrix

/-- `frequentlyFalseProdCantor` is Wadge $\boldsymbol{\Sigma}^0_3$-complete in `ℕ × ℕ → Bool`. -/
theorem isWadgeSigma0Complete_three_frequentlyFalseProdCantor :
    IsWadgeSigma0Complete 3 frequentlyFalseProdCantor := by
  let flip : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := fun α p ↦ !α p
  have hflip_cont : Continuous flip :=
    continuous_pi fun p ↦ continuous_of_discreteTopology.comp (continuous_apply p)
  have hpre : flip ⁻¹' frequentlyFalseProdCantor = eventuallyFalseProdCantorᶜ := by
    ext α; simp only [mem_preimage, mem_frequentlyFalseProdCantor_iff, mem_compl_iff,
      mem_eventuallyFalseProdCantor_iff, flip, Bool.not_eq_false']
    push Not; simp [Bool.not_eq_false]
  have hpre' : flip ⁻¹' eventuallyFalseProdCantorᶜ = frequentlyFalseProdCantor := by
    rw [← hpre, ← preimage_comp]
    have hid : flip ∘ flip = id := by ext α p; simp [flip]
    rw [hid, preimage_id]
  refine ⟨?_, isWadgeSigma0Complete_three_compl_eventuallyFalseProdCantor.isWadgeSigma0Hard
      |>.of_wadgeReducible ⟨flip, hflip_cont, hpre⟩⟩
  rw [← hpre']
  exact isWadgeSigma0Complete_three_compl_eventuallyFalseProdCantor.isBoldfaceSigma0.preimage
    hflip_cont

/-- `frequentlyFalseMatrix` is Wadge $\boldsymbol{\Sigma}^0_3$-complete in `ℕ → ℕ → Bool`. -/
theorem isWadgeSigma0Complete_three_frequentlyFalseMatrix :
    IsWadgeSigma0Complete 3 frequentlyFalseMatrix := by
  have hpre :
      prodCantorHomeomorphMatrix.symm ⁻¹' frequentlyFalseProdCantor = frequentlyFalseMatrix := rfl
  have hpre' :
      prodCantorHomeomorphMatrix ⁻¹' frequentlyFalseMatrix = frequentlyFalseProdCantor := rfl
  refine ⟨?_, isWadgeSigma0Complete_three_frequentlyFalseProdCantor.isWadgeSigma0Hard
      |>.of_wadgeReducible ⟨prodCantorHomeomorphMatrix, prodCantorHomeomorphMatrix.continuous,
        hpre'⟩⟩
  rw [← hpre]
  exact isWadgeSigma0Complete_three_frequentlyFalseProdCantor.isBoldfaceSigma0.preimage
    prodCantorHomeomorphMatrix.symm.continuous

end CanonicalCompleteSets

/-! ### 4. Strict hierarchy placement and ambiguous $\boldsymbol{\Delta}^0_n$-sharpness -/

section StrictPlacementAndSharpness

/-- Strict hierarchy placement (`1 ≤ n`) for Wadge $\boldsymbol{\Sigma}^0_n$-complete sets in
second-countable zero-dimensional spaces. -/
theorem IsWadgeSigma0Complete.not_isBoldfacePi0_and_not_lower {n : ℕ} {Z : Type*}
    [TopologicalSpace Z] [SecondCountableTopology Z] [ZeroDimensionalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma0Complete n A) (hn : 1 ≤ n) :
    ¬ IsBoldfacePi0 n A ∧
      ∀ m : ℕ, 1 ≤ m → m < n → ¬ IsBoldfaceSigma0 m A ∧ ¬ IsBoldfacePi0 m A := by
  have hnot_pi : ¬ IsBoldfacePi0 n A := hA.isWadgeSigma0Hard.not_isBoldfacePi0 hn
  exact ⟨hnot_pi, fun m _ hmn ↦
    ⟨fun hmS ↦ hnot_pi
        (IsBoldfaceSigma0.isBoldfaceDelta0_of_lt_of_zeroDimensional hmS hmn).isBoldfacePi0,
      fun hmP ↦ hnot_pi (IsBoldfacePi0.of_le_of_zeroDimensional hmP hmn.le)⟩⟩

/-- Strict hierarchy placement (`1 ≤ n`) for Wadge $\boldsymbol{\Pi}^0_n$-complete sets in
second-countable zero-dimensional spaces. -/
theorem IsWadgePi0Complete.not_isBoldfaceSigma0_and_not_lower {n : ℕ} {Z : Type*}
    [TopologicalSpace Z] [SecondCountableTopology Z] [ZeroDimensionalSpace Z] {B : Set Z}
    (hB : IsWadgePi0Complete n B) (hn : 1 ≤ n) :
    ¬ IsBoldfaceSigma0 n B ∧
      ∀ m : ℕ, 1 ≤ m → m < n → ¬ IsBoldfaceSigma0 m B ∧ ¬ IsBoldfacePi0 m B := by
  have hnot_sigma : ¬ IsBoldfaceSigma0 n B := hB.isWadgePi0Hard.not_isBoldfaceSigma0 hn
  exact ⟨hnot_sigma, fun m _ hmn ↦
    ⟨fun hmS ↦ hnot_sigma (IsBoldfaceSigma0.of_le_of_zeroDimensional hmS hmn.le),
      fun hmP ↦ hnot_sigma
        (IsBoldfacePi0.isBoldfaceDelta0_of_lt_of_zeroDimensional hmP hmn).isBoldfaceSigma0⟩⟩

/-- Head-tail join `A_{S, P} ⊆ ℕ → Bool` prepending `false` to `S` and `true` to `P`. -/
def cantorJoin (S P : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  PiNat.prependWord [false] '' S ∪ PiNat.prependWord [true] '' P

lemma cantorJoin_def (S P : Set (ℕ → Bool)) :
    cantorJoin S P = PiNat.prependWord [false] '' S ∪ PiNat.prependWord [true] '' P := rfl

private lemma prependWord_singleton_zero (b : Bool) (α : ℕ → Bool) :
    PiNat.prependWord [b] α 0 = b := PiNat.prependWord_apply_of_lt (by simp)

private lemma prependWord_singleton_tail (b : Bool) (α : ℕ → Bool) :
    (fun k ↦ PiNat.prependWord [b] α (k + 1)) = α := by
  ext k; simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [b] α k

private lemma prependWord_singleton_of_head {b : Bool} {β : ℕ → Bool} (hb : β 0 = b) :
    PiNat.prependWord [b] (fun k ↦ β (k + 1)) = β := by
  have hrec : PiNat.prependWord [b] (fun k ↦ β ([b].length + k)) = β :=
    PiNat.prependWord_eq_self fun i hi ↦ by
      obtain rfl : i = 0 := by simp at hi; omega
      exact hb
  simpa [Nat.add_comm] using hrec

/-- Head-tail characterization of membership in `cantorJoin S P`. -/
@[simp, grind =] lemma mem_cantorJoin_iff {S P : Set (ℕ → Bool)} {β : ℕ → Bool} :
    β ∈ cantorJoin S P ↔
      (β 0 = false ∧ (fun k ↦ β (k + 1)) ∈ S) ∨ (β 0 = true ∧ (fun k ↦ β (k + 1)) ∈ P) where
  mp := by
    rintro (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · exact Or.inl ⟨prependWord_singleton_zero false α,
        (prependWord_singleton_tail false α).symm ▸ hα⟩
    · exact Or.inr ⟨prependWord_singleton_zero true α,
        (prependWord_singleton_tail true α).symm ▸ hα⟩
  mpr := by
    rintro (⟨hb0, htail⟩ | ⟨hb0, htail⟩)
    · exact Or.inl ⟨fun k ↦ β (k + 1), htail, prependWord_singleton_of_head hb0⟩
    · exact Or.inr ⟨fun k ↦ β (k + 1), htail, prependWord_singleton_of_head hb0⟩

@[simp, grind =] lemma preimage_prependWord_false_cantorJoin (S P : Set (ℕ → Bool)) :
    PiNat.prependWord [false] ⁻¹' cantorJoin S P = S := by
  ext α; simp [prependWord_singleton_zero, prependWord_singleton_tail]

@[simp, grind =] lemma preimage_prependWord_true_cantorJoin (S P : Set (ℕ → Bool)) :
    PiNat.prependWord [true] ⁻¹' cantorJoin S P = P := by
  ext α; simp [prependWord_singleton_zero, prependWord_singleton_tail]

/-- The left summand `S` is Wadge reducible to `cantorJoin S P`. -/
theorem wadgeReducible_left_cantorJoin (S P : Set (ℕ → Bool)) :
    WadgeReducible S (cantorJoin S P) :=
  ⟨PiNat.prependWord [false], PiNat.continuous_prependWord [false],
    preimage_prependWord_false_cantorJoin S P⟩

/-- The right summand `P` is Wadge reducible to `cantorJoin S P`. -/
theorem wadgeReducible_right_cantorJoin (S P : Set (ℕ → Bool)) :
    WadgeReducible P (cantorJoin S P) :=
  ⟨PiNat.prependWord [true], PiNat.continuous_prependWord [true],
    preimage_prependWord_true_cantorJoin S P⟩

/-- If `S` is Wadge $\boldsymbol{\Sigma}^0_m$-hard, then `cantorJoin S P` is Wadge
$\boldsymbol{\Sigma}^0_m$-hard. -/
theorem isWadgeSigma0Hard_cantorJoin {m : ℕ} {S : Set (ℕ → Bool)} (hS : IsWadgeSigma0Hard m S)
    (P : Set (ℕ → Bool)) : IsWadgeSigma0Hard m (cantorJoin S P) :=
  hS.of_wadgeReducible (wadgeReducible_left_cantorJoin S P)

/-- If `P` is Wadge $\boldsymbol{\Pi}^0_m$-hard, then `cantorJoin S P` is Wadge
$\boldsymbol{\Pi}^0_m$-hard. -/
theorem isWadgePi0Hard_cantorJoin {m : ℕ} (S : Set (ℕ → Bool)) {P : Set (ℕ → Bool)}
    (hP : IsWadgePi0Hard m P) : IsWadgePi0Hard m (cantorJoin S P) :=
  hP.of_wadgeReducible (wadgeReducible_right_cantorJoin S P)

/-- For `2 ≤ n`, `S ∈ Σ⁰_{n-1}` and `P ∈ Π⁰_{n-1}` imply `cantorJoin S P ∈ Δ⁰_n`. -/
theorem isBoldfaceDelta0_cantorJoin {n : ℕ} (hn : 2 ≤ n) {S P : Set (ℕ → Bool)}
    (hS : IsBoldfaceSigma0 (n - 1) S) (hP : IsBoldfacePi0 (n - 1) P) :
    IsBoldfaceDelta0 n (cantorJoin S P) := by
  let τ : (ℕ → Bool) → (ℕ → Bool) := fun β k ↦ β (k + 1)
  have hτ : Continuous τ := continuous_pi fun k ↦ continuous_apply (k + 1)
  let N₀ : Set (ℕ → Bool) := Function.eval 0 ⁻¹' ({false} : Set Bool)
  let N₁ : Set (ℕ → Bool) := Function.eval 0 ⁻¹' ({true} : Set Bool)
  have hN₀ : IsBoldfaceDelta0 n N₀ :=
    isBoldfaceDelta0_of_isClopen
      ((isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply 0)) n
  have hN₁ : IsBoldfaceDelta0 n N₁ :=
    isBoldfaceDelta0_of_isClopen
      ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)) n
  have hlt : n - 1 < n := by omega
  have hτS : IsBoldfaceDelta0 n (τ ⁻¹' S) :=
    IsBoldfaceSigma0.isBoldfaceDelta0_of_lt_of_zeroDimensional (hS.preimage hτ) hlt
  have hτP : IsBoldfaceDelta0 n (τ ⁻¹' P) :=
    IsBoldfacePi0.isBoldfaceDelta0_of_lt_of_zeroDimensional (hP.preimage hτ) hlt
  have heq : cantorJoin S P = (N₀ ∩ τ ⁻¹' S) ∪ (N₁ ∩ τ ⁻¹' P) := by ext β; simp [N₀, N₁, τ]
  rw [heq]; exact (hN₀.inter hτS).union (hN₁.inter hτP)

/-- For `2 ≤ n`, joining a $\boldsymbol{\Sigma}^0_{n-1}$-complete set `S` and a
$\boldsymbol{\Pi}^0_{n-1}$-complete set `P` yields a $\boldsymbol{\Delta}^0_n$-sharp set in
`ℕ → Bool`. -/
theorem isBoldfaceDelta0Sharp_cantorJoin {n : ℕ} (hn : 2 ≤ n) {S P : Set (ℕ → Bool)}
    (hS : IsWadgeSigma0Complete (n - 1) S) (hP : IsWadgePi0Complete (n - 1) P) :
    IsBoldfaceDelta0Sharp n (cantorJoin S P) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hnot_pi : ¬ IsBoldfacePi0 (n - 1) (cantorJoin S P) :=
    (isWadgeSigma0Hard_cantorJoin hS.isWadgeSigma0Hard P).not_isBoldfacePi0 hn1
  have hnot_sigma : ¬ IsBoldfaceSigma0 (n - 1) (cantorJoin S P) :=
    (isWadgePi0Hard_cantorJoin S hP.isWadgePi0Hard).not_isBoldfaceSigma0 hn1
  exact ⟨hn, isBoldfaceDelta0_cantorJoin hn hS.isBoldfaceSigma0 hP.isBoldfacePi0, fun m _ hmn ↦
    ⟨fun hmS ↦ hnot_sigma (IsBoldfaceSigma0.of_le_of_zeroDimensional hmS (by omega)),
      fun hmP ↦ hnot_pi (IsBoldfacePi0.of_le_of_zeroDimensional hmP (by omega))⟩⟩

/-- Concrete $\boldsymbol{\Delta}^0_2$-sharp witness in `ℕ → Bool`. -/
theorem isBoldfaceDelta0Sharp_two_cantorJoin :
    IsBoldfaceDelta0Sharp 2 (cantorJoin existsTrueCantor alwaysFalseCantor) :=
  isBoldfaceDelta0Sharp_cantorJoin (by decide) isWadgeSigma0Complete_one_existsTrueCantor
    isWadgePi0Complete_one_alwaysFalseCantor

/-- Concrete $\boldsymbol{\Delta}^0_3$-sharp witness in `ℕ → Bool`. -/
theorem isBoldfaceDelta0Sharp_three_cantorJoin :
    IsBoldfaceDelta0Sharp 3 (cantorJoin eventuallyFalseCantor frequentlyTrueCantor) :=
  isBoldfaceDelta0Sharp_cantorJoin (by decide) isWadgeSigma0Complete_two_eventuallyFalseCantor
    isWadgePi0Complete_two_frequentlyTrueCantor

/-- Existence of a $\boldsymbol{\Delta}^0_2$-sharp subset in Cantor space `ℕ → Bool`. -/
theorem exists_isBoldfaceDelta0Sharp_two_cantor :
    ∃ A : Set (ℕ → Bool), IsBoldfaceDelta0Sharp 2 A :=
  ⟨cantorJoin existsTrueCantor alwaysFalseCantor, isBoldfaceDelta0Sharp_two_cantorJoin⟩

/-- Existence of a $\boldsymbol{\Delta}^0_3$-sharp subset in Cantor space `ℕ → Bool`. -/
theorem exists_isBoldfaceDelta0Sharp_three_cantor :
    ∃ A : Set (ℕ → Bool), IsBoldfaceDelta0Sharp 3 A :=
  ⟨cantorJoin eventuallyFalseCantor frequentlyTrueCantor, isBoldfaceDelta0Sharp_three_cantorJoin⟩

end StrictPlacementAndSharpness

end Descriptive
