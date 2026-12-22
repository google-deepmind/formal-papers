/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Unavoidable Submatrix Configurations and Set-Family Traces

Given a simple `(0, 1)`-matrix `A` (a matrix with entries in `{0, 1}` and pairwise distinct rows),
how many rows force a large structured square configuration up to row and column permutations?
This module develops submatrix configuration containment `B.HasConfig A` (`B ≺ A`) alongside the
canonical `ℓ × ℓ` simple `(0, 1)`-matrices `1`, `Matrix.complOne ℓ` (`I_ℓ^c`),
`Matrix.lowerTriOne ℓ` (`T_ℓ`), and `Matrix.upperTriOne ℓ` (`T_ℓ'`), and gives a self-contained
combinatorial proof of the **Balogh–Bollobás unavoidable submatrix theorem** (*Combinatorica* 25,
2005): every simple `(0, 1)`-matrix with at least `(2 * ℓ) ^ (2 ^ ℓ)` rows (`1 ≤ ℓ`, `1 ≠ 0`)
contains `1`, `Matrix.complOne ℓ`, or `Matrix.lowerTriOne ℓ` as a configuration.

Combining the localized Sauer–Shelah–Perles trace bound from
`PaperLib.Combinatorics.SetFamily.Trace` on a minimal discriminating column subset with twin-row
extraction, a three-color trinomial Ramsey bound, and transitive-chain extraction in tournaments
yields both the matrix theorems (`Matrix.baloghBollobas_unavoidable`,
`Matrix.baloghBollobas_unavoidable_fintype`) and the set-family trace corollary
`Finset.exists_unavoidable_trace` over arbitrary ground types without `[Fintype α]`. We also prove
two-row sharpness at `ℓ = 2` (`Matrix.exists_simple_two_rows_avoiding_two`) and pairwise
configuration incomparability of `1`, `Matrix.complOne ℓ`, and `Matrix.lowerTriOne ℓ` for `3 ≤ ℓ`
(`Matrix.canonical_configs_pairwise_distinct`).

## Main declarations

* `Matrix.HasZeroOneEntries`, `Matrix.IsSimpleRows`: predicates asserting that all entries of a
  matrix lie in `{0, 1}` and that its rows are pairwise distinct (`Function.Injective A`).
* `Matrix.complOne`, `Matrix.lowerTriOne`, `Matrix.upperTriOne`: the `ℓ × ℓ` complemented identity
  matrix `I_ℓ^c`, lower-triangular ones matrix `T_ℓ`, and upper-triangular ones matrix `T_ℓ'`.
* `Matrix.HasConfig`: submatrix configuration containment `B ≺ A` (`∃ r c, A.submatrix r c = B`),
  with reflexivity, transitivity, reindexing invariance, set/bijection and order-submatrix/perm
  characterizations (`Matrix.hasConfig_iff_exists_set_equiv`,
  `Matrix.hasConfig_iff_exists_orderEmbedding_perm`), and upper/lower-triangular equivalence
  (`Matrix.hasConfig_upperTriOne_iff_lowerTriOne`).
* `Matrix.baloghBollobas_unavoidable`, `Matrix.baloghBollobas_unavoidable_fintype`: the
  Balogh–Bollobás unavoidable submatrix theorem on `Fin m × Fin n` and on any `[Fintype ι]` row
  index type with arbitrary column index type `κ`.
* `Finset.exists_unavoidable_trace`: set-family trace formulation producing an `ℓ`-element
  injection into `α` on which `𝒜` traces all singletons, all co-singletons, or all initial
  segments whenever `(2 * ℓ) ^ (2 ^ ℓ) ≤ #𝒜`.
* `Matrix.exists_simple_two_rows_avoiding_two`, `Matrix.canonical_configs_pairwise_distinct`:
  two-row threshold sharpness at `ℓ = 2` and pairwise configuration distinctness for `3 ≤ ℓ`.

## References

* Sean McGuinness, *Skew circuits and circumference in a binary matroid*, arXiv:2406.13861
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Matrix

/-! ### Simple `(0, 1)`-matrices, canonical square matrices, and configurations -/

section Configs

/-- A matrix `A` has zero-one entries if `A i j = 0` or `A i j = 1` for every row `i` and column
`j`. -/
def HasZeroOneEntries {m n α : Type*} [Zero α] [One α] (A : Matrix m n α) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional characterization of `Matrix.HasZeroOneEntries`. -/
theorem hasZeroOneEntries_def {m n α : Type*} [Zero α] [One α] (A : Matrix m n α) :
    A.HasZeroOneEntries ↔ ∀ i j, A i j = 0 ∨ A i j = 1 :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.HasZeroOneEntries`. -/
theorem hasZeroOneEntries_iff {m n α : Type*} [Zero α] [One α] {A : Matrix m n α} :
    A.HasZeroOneEntries ↔ ∀ i j, A i j = 0 ∨ A i j = 1 :=
  Iff.rfl

/-- Pulling back rows and columns preserves `Matrix.HasZeroOneEntries`. -/
theorem HasZeroOneEntries.submatrix {m₁ n₁ m₂ n₂ α : Type*} [Zero α] [One α]
    {A : Matrix m₂ n₂ α} (hA : A.HasZeroOneEntries) (r : m₁ → m₂) (c : n₁ → n₂) :
    (A.submatrix r c).HasZeroOneEntries := fun i j ↦
  hA (r i) (c j)

/-- Every identity matrix `1 : Matrix n n α` has zero-one entries. -/
theorem hasZeroOneEntries_one {n α : Type*} [DecidableEq n] [Zero α] [One α] :
    (1 : Matrix n n α).HasZeroOneEntries := fun i j ↦ by
  by_cases h : i = j
  · exact Or.inr (h ▸ Matrix.one_apply_eq i)
  · exact Or.inl (Matrix.one_apply_ne h)

/-- A matrix `A` has simple rows (no repeated rows) if the row-indexing map `i ↦ A i` is
injective. -/
def IsSimpleRows {m n α : Type*} (A : Matrix m n α) : Prop :=
  Function.Injective A

/-- Definitional characterization of `Matrix.IsSimpleRows`. -/
theorem isSimpleRows_def {m n α : Type*} (A : Matrix m n α) :
    A.IsSimpleRows ↔ Function.Injective A :=
  Iff.rfl

/-- Explicit row-injectivity characterization of `Matrix.IsSimpleRows`. -/
theorem isSimpleRows_iff {m n α : Type*} {A : Matrix m n α} :
    A.IsSimpleRows ↔ ∀ ⦃i₁ i₂⦄, A i₁ = A i₂ → i₁ = i₂ :=
  Iff.rfl

/-- Pulling back along an injective row map and a surjective column map preserves
`Matrix.IsSimpleRows`. -/
theorem IsSimpleRows.submatrix_of_surjective {m₁ m₂ n₁ n₂ α : Type*} {A : Matrix m₂ n₂ α}
    (hA : A.IsSimpleRows) {r : m₁ → m₂} (hr : Function.Injective r)
    {c : n₁ → n₂} (hc : Function.Surjective c) :
    (A.submatrix r c).IsSimpleRows := by
  intro i₁ i₂ hrow
  apply hr (hA ?_)
  funext y
  obtain ⟨j, rfl⟩ := hc y
  exact congrFun hrow j

/-- Whenever `(1 : α) ≠ 0`, the identity matrix `1 : Matrix n n α` has simple rows. -/
theorem isSimpleRows_one {n α : Type*} [DecidableEq n] [Zero α] [One α] [NeZero (1 : α)] :
    (1 : Matrix n n α).IsSimpleRows := by
  intro i₁ i₂ h
  have hval : (1 : Matrix n n α) i₁ i₁ = (1 : Matrix n n α) i₂ i₁ := congrFun h i₁
  by_contra hne
  rw [Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at hval
  exact NeZero.ne (1 : α) hval

/-- The `ℓ × ℓ` complemented identity matrix `I_ℓ^c` with `0` on the diagonal and `1` off the
diagonal. -/
def complOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] : Matrix (Fin ℓ) (Fin ℓ) α :=
  of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `Matrix.complOne`. -/
theorem complOne_def (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) = of fun i j ↦ if i = j then 0 else 1 := by
  rfl

/-- Entry evaluation of `Matrix.complOne`. -/
@[simp, grind =]
theorem complOne_apply {ℓ : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin ℓ) :
    (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i j = if i = j then 0 else 1 := by
  rfl

/-- The complemented identity matrix `Matrix.complOne ℓ` has zero-one entries. -/
theorem hasZeroOneEntries_complOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).HasZeroOneEntries := fun i j ↦ by
  by_cases h : i = j <;> simp [h]

/-- Whenever `(1 : α) ≠ 0`, `Matrix.complOne ℓ` has simple rows. -/
theorem isSimpleRows_complOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).IsSimpleRows := by
  intro i₁ i₂ h
  have hval : (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₁ i₁ =
      (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₂ i₁ := congrFun h i₁
  by_contra hne
  simp [Ne.symm hne] at hval

/-- The `ℓ × ℓ` lower-triangular ones matrix `T_ℓ` with entry `1` for `j ≤ i` and `0` otherwise. -/
def lowerTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] : Matrix (Fin ℓ) (Fin ℓ) α :=
  of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional unfolding of `Matrix.lowerTriOne`. -/
theorem lowerTriOne_def (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) = of fun i j ↦ if j ≤ i then 1 else 0 := by
  rfl

/-- Entry evaluation of `Matrix.lowerTriOne`. -/
@[simp, grind =]
theorem lowerTriOne_apply {ℓ : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin ℓ) :
    (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i j = if j ≤ i then 1 else 0 := by
  rfl

/-- The lower-triangular matrix `Matrix.lowerTriOne ℓ` has zero-one entries. -/
theorem hasZeroOneEntries_lowerTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).HasZeroOneEntries := fun i j ↦ by
  by_cases h : j ≤ i <;> simp [h]

/-- Whenever `(1 : α) ≠ 0`, `Matrix.lowerTriOne ℓ` has simple rows. -/
theorem isSimpleRows_lowerTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).IsSimpleRows := by
  intro i₁ i₂ h
  have h1 : (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₁ i₁ =
      (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₂ i₁ := congrFun h i₁
  have h2 : (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₁ i₂ =
      (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₂ i₂ := congrFun h i₂
  have hle1 : i₁ ≤ i₂ := by
    by_contra hnot
    simp [hnot] at h1
  have hle2 : i₂ ≤ i₁ := by
    by_contra hnot
    simp [hnot] at h2
  exact le_antisymm hle1 hle2

/-- The `ℓ × ℓ` upper-triangular ones matrix `T_ℓ'` with entry `1` for `i ≤ j` and `0`
otherwise. -/
def upperTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] : Matrix (Fin ℓ) (Fin ℓ) α :=
  of fun i j ↦ if i ≤ j then 1 else 0

/-- Definitional unfolding of `Matrix.upperTriOne`. -/
theorem upperTriOne_def (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) = of fun i j ↦ if i ≤ j then 1 else 0 := by
  rfl

/-- Entry evaluation of `Matrix.upperTriOne`. -/
@[simp, grind =]
theorem upperTriOne_apply {ℓ : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin ℓ) :
    (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i j = if i ≤ j then 1 else 0 := by
  rfl

/-- The upper-triangular matrix `Matrix.upperTriOne ℓ` has zero-one entries. -/
theorem hasZeroOneEntries_upperTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).HasZeroOneEntries := fun i j ↦ by
  by_cases h : i ≤ j <;> simp [h]

/-- Whenever `(1 : α) ≠ 0`, `Matrix.upperTriOne ℓ` has simple rows. -/
theorem isSimpleRows_upperTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).IsSimpleRows := by
  intro i₁ i₂ h
  have h1 : (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₁ i₁ =
      (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₂ i₁ := congrFun h i₁
  have h2 : (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₁ i₂ =
      (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) i₂ i₂ := congrFun h i₂
  have hle2 : i₂ ≤ i₁ := by
    by_contra hnot
    simp [hnot] at h1
  have hle1 : i₁ ≤ i₂ := by
    by_contra hnot
    simp [hnot] at h2
  exact le_antisymm hle1 hle2

/-- Submatrix configuration containment `B ≺ A`: `B` is obtained from `A` by selecting injective
row and column embeddings `r : m₁ ↪ m₂` and `c : n₁ ↪ n₂` with `A.submatrix r c = B`. -/
def HasConfig {m₁ n₁ m₂ n₂ α : Type*} (B : Matrix m₁ n₁ α) (A : Matrix m₂ n₂ α) : Prop :=
  ∃ (r : m₁ ↪ m₂) (c : n₁ ↪ n₂), A.submatrix r c = B

/-- Definitional characterization of `Matrix.HasConfig`. -/
theorem hasConfig_def {m₁ n₁ m₂ n₂ α : Type*} (B : Matrix m₁ n₁ α) (A : Matrix m₂ n₂ α) :
    B.HasConfig A ↔ ∃ (r : m₁ ↪ m₂) (c : n₁ ↪ n₂), A.submatrix r c = B :=
  Iff.rfl

/-- Explicit embedding characterization of `Matrix.HasConfig`. -/
theorem hasConfig_iff {m₁ n₁ m₂ n₂ α : Type*} {B : Matrix m₁ n₁ α} {A : Matrix m₂ n₂ α} :
    B.HasConfig A ↔ ∃ (r : m₁ ↪ m₂) (c : n₁ ↪ n₂), A.submatrix r c = B :=
  Iff.rfl

/-- Every matrix contains itself as a configuration. -/
@[refl]
protected theorem HasConfig.refl {m n α : Type*} (A : Matrix m n α) : A.HasConfig A :=
  ⟨Function.Embedding.refl m, Function.Embedding.refl n, A.submatrix_id_id⟩

/-- Configuration containment is transitive. -/
protected theorem HasConfig.trans {m₁ n₁ m₂ n₂ m₃ n₃ α : Type*}
    {C : Matrix m₁ n₁ α} {B : Matrix m₂ n₂ α} {A : Matrix m₃ n₃ α}
    (hCB : C.HasConfig B) (hBA : B.HasConfig A) : C.HasConfig A := by
  obtain ⟨r₁, c₁, rfl⟩ := hCB
  obtain ⟨r₂, c₂, rfl⟩ := hBA
  exact ⟨r₁.trans r₂, c₁.trans c₂, (A.submatrix_submatrix r₂ c₂ r₁ c₁).symm⟩

/-- Every embedded submatrix `A.submatrix r c` is a configuration in `A`. -/
theorem HasConfig.of_submatrix {m₁ n₁ m₂ n₂ α : Type*} (A : Matrix m₂ n₂ α)
    (r : m₁ ↪ m₂) (c : n₁ ↪ n₂) : HasConfig (A.submatrix r c) A :=
  ⟨r, c, rfl⟩

/-- Reindexing the rows and columns of `B` along equivalences preserves `HasConfig B A`. -/
theorem hasConfig_submatrix_equiv_left {m₁' n₁' m₁ n₁ m₂ n₂ α : Type*}
    (e₁ : m₁' ≃ m₁) (e₂ : n₁' ≃ n₁) {B : Matrix m₁ n₁ α} {A : Matrix m₂ n₂ α} :
    HasConfig (B.submatrix e₁ e₂) A ↔ HasConfig B A := by
  refine ⟨fun h ↦ ?_, fun h ↦ (HasConfig.of_submatrix B e₁.toEmbedding e₂.toEmbedding).trans h⟩
  have hB : B = (B.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j
    simp
  rw [hB]
  exact (HasConfig.of_submatrix _ e₁.symm.toEmbedding e₂.symm.toEmbedding).trans h

/-- Reindexing the rows and columns of `A` along equivalences preserves `HasConfig B A`. -/
theorem hasConfig_submatrix_equiv_right {m₁ n₁ m₂' n₂' m₂ n₂ α : Type*}
    (e₁ : m₂' ≃ m₂) (e₂ : n₂' ≃ n₂) {B : Matrix m₁ n₁ α} {A : Matrix m₂ n₂ α} :
    HasConfig B (A.submatrix e₁ e₂) ↔ HasConfig B A := by
  refine ⟨fun h ↦ h.trans (HasConfig.of_submatrix A e₁.toEmbedding e₂.toEmbedding), fun h ↦ ?_⟩
  have hA : A = (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j
    simp
  rw [hA] at h
  exact h.trans (HasConfig.of_submatrix _ e₁.symm.toEmbedding e₂.symm.toEmbedding)

/-- Characterization of `Matrix.HasConfig` via choosing row and column subsets together with
bijections onto them. -/
theorem hasConfig_iff_exists_set_equiv {m₁ n₁ m₂ n₂ α : Type*}
    {B : Matrix m₁ n₁ α} {A : Matrix m₂ n₂ α} :
    B.HasConfig A ↔
      ∃ (R : Set m₂) (C : Set n₂) (eR : m₁ ≃ R) (eC : n₁ ≃ C),
        A.submatrix (Subtype.val ∘ eR) (Subtype.val ∘ eC) = B := by
  refine ⟨fun ⟨r, c, hrc⟩ ↦ ?_, fun ⟨R, C, eR, eC, h⟩ ↦ ?_⟩
  · refine ⟨Set.range r, Set.range c, Equiv.ofInjective r r.injective,
      Equiv.ofInjective c c.injective, ?_⟩
    simpa [Function.comp_def] using hrc
  · refine ⟨eR.toEmbedding.trans (Function.Embedding.subtype _),
      eC.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    simpa [Function.comp_def] using h

private lemma exists_orderEmbedding_comp_perm {k m : ℕ} (r : Fin k ↪ Fin m) :
    ∃ (r₀ : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)), (r₀ ∘ σ) = r := by
  let S : Finset (Fin m) := Finset.univ.map r
  have hS : #S = k := by simp [S]
  let iso : Fin k ≃o S := S.orderIsoOfFin hS
  let embS : Fin k ≃ S :=
    { toFun := fun i ↦ ⟨r i, Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun x ↦ (Finset.mem_map.1 x.property).choose
      left_inv := fun i ↦ r.injective
        (Finset.mem_map.1 (Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_map.1 x.property).choose_spec.2 }
  refine ⟨S.orderEmbOfFin hS, embS.trans iso.toEquiv.symm, ?_⟩
  funext i
  change ((S.orderEmbOfFin hS) (iso.toEquiv.symm (embS i))) = r i
  rw [← Finset.coe_orderIsoOfFin_apply S hS]
  exact congrArg Subtype.val (iso.toEquiv.apply_symm_apply (embS i))

/-- On `Fin`-indexed matrices, `B ≺ A` holds if and only if `B` is obtained from an
order-preserving submatrix of `A` by permuting its rows and columns. -/
theorem hasConfig_iff_exists_orderEmbedding_perm {k l m n : ℕ} {α : Type*}
    {B : Matrix (Fin k) (Fin l) α} {A : Matrix (Fin m) (Fin n) α} :
    B.HasConfig A ↔
      ∃ (r : Fin k ↪o Fin m) (c : Fin l ↪o Fin n)
        (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)),
        (A.submatrix r c).submatrix σ τ = B := by
  refine ⟨fun ⟨r, c, hrc⟩ ↦ ?_, fun ⟨r, c, σ, τ, h⟩ ↦ ?_⟩
  · obtain ⟨r₀, σ, hr₀⟩ := exists_orderEmbedding_comp_perm r
    obtain ⟨c₀, τ, hc₀⟩ := exists_orderEmbedding_comp_perm c
    refine ⟨r₀, c₀, σ, τ, ?_⟩
    rw [submatrix_submatrix, hr₀, hc₀, hrc]
  · refine ⟨σ.toEmbedding.trans r.toEmbedding, τ.toEmbedding.trans c.toEmbedding, ?_⟩
    simpa [submatrix_submatrix] using h

private lemma submatrix_revPerm_lowerTriOne (ℓ : ℕ) {α : Type*} [Zero α] [One α] :
    (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α).submatrix Fin.revPerm Fin.revPerm =
      upperTriOne ℓ := by
  ext i j
  simp [Fin.revPerm_apply, Fin.rev_le_rev]

/-- Containing the upper-triangular configuration `T_ℓ'` is equivalent to containing the
lower-triangular configuration `T_ℓ` via simultaneous row and column reversal. -/
theorem hasConfig_upperTriOne_iff_lowerTriOne {ℓ : ℕ} {m n α : Type*} [Zero α] [One α]
    {A : Matrix m n α} :
    HasConfig (upperTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A ↔
      HasConfig (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A := by
  rw [← submatrix_revPerm_lowerTriOne ℓ, hasConfig_submatrix_equiv_left]

end Configs

/-! ### Elementary Ramsey, tournament, and binomial bounds -/

section BaloghBollobas

private lemma hasConfig_of_isSimpleRows {m₁ n₁ m₂ n₂ α : Type*}
    {B : Matrix m₁ n₁ α} {A : Matrix m₂ n₂ α} (hB : B.IsSimpleRows)
    (r : m₁ → m₂) (c : n₁ ↪ n₂) (hrc : ∀ i j, A (r i) (c j) = B i j) :
    B.HasConfig A := by
  have hr : Function.Injective r := fun i₁ i₂ h ↦ hB <| funext fun j ↦ by
    rw [← hrc i₁ j, ← hrc i₂ j, h]
  exact ⟨⟨r, hr⟩, c, Matrix.ext hrc⟩

private lemma choose_le_pow_self : ∀ (t k : ℕ), t.choose k ≤ t ^ k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | t + 1, k + 1 => by
      have hmul : (t + 1).choose (k + 1) * (k + 1) = (t + 1) * t.choose k := by
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq t k).symm
      calc
        (t + 1).choose (k + 1)
            ≤ (t + 1).choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        _ = (t + 1) * t.choose k := hmul
        _ ≤ (t + 1) * t ^ k := Nat.mul_le_mul_left (t + 1) (choose_le_pow_self t k)
        _ ≤ (t + 1) * (t + 1) ^ k :=
            Nat.mul_le_mul_left (t + 1) (Nat.pow_le_pow_left (Nat.le_succ t) k)
        _ = (t + 1) ^ (k + 1) := (pow_succ' (t + 1) k).symm

private lemma sum_choose_Iic_le_add_one_pow (t : ℕ) :
    ∀ d : ℕ, (∑ k ∈ Finset.Iic d, t.choose k) ≤ (t + 1) ^ d
  | 0 => by
      rw [← Nat.range_succ_eq_Iic]
      simp
  | d + 1 => by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.range_succ_eq_Iic]
      calc
        (∑ k ∈ Finset.Iic d, t.choose k) + t.choose (d + 1)
            ≤ (t + 1) ^ d + t ^ (d + 1) :=
              Nat.add_le_add (sum_choose_Iic_le_add_one_pow t d) (choose_le_pow_self t (d + 1))
        _ = (t + 1) ^ d + t * t ^ d := by rw [pow_succ']
        _ ≤ (t + 1) ^ d + t * (t + 1) ^ d :=
            Nat.add_le_add_left
              (Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.le_succ t) d)) _
        _ = (t + 1) ^ (d + 1) := by ring

private def trinom (a b c : ℕ) : ℕ :=
  (a + b + c).choose (a + b) * (a + b).choose a

private lemma trinom_pos (a b c : ℕ) : 1 ≤ trinom a b c :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma trinom_succ_succ_succ (a b c : ℕ) :
    trinom (a + 1) (b + 1) (c + 1) =
      trinom a (b + 1) (c + 1) + trinom (a + 1) b (c + 1) + trinom (a + 1) (b + 1) c := by
  unfold trinom
  have h1 : a + (b + 1) + (c + 1) = a + b + c + 2 := by omega
  have h2 : a + 1 + b + (c + 1) = a + b + c + 2 := by omega
  have h3 : a + 1 + (b + 1) + c = a + b + c + 2 := by omega
  have h4 : a + (b + 1) = a + b + 1 := by omega
  have h5 : a + 1 + b = a + b + 1 := by omega
  have h6 : a + 1 + (b + 1) = a + b + 2 := by omega
  have h7 : a + 1 + (b + 1) + (c + 1) = a + b + c + 3 := by omega
  rw [h7, h1, h2, h3, h4, h5, h6]
  have hp1 : (a + b + 1).choose a + (a + b + 1).choose (a + 1) =
      (a + b + 2).choose (a + 1) := Nat.choose_succ_succ (a + b + 1) a
  have hp2 : (a + b + c + 2).choose (a + b + 1) + (a + b + c + 2).choose (a + b + 2) =
      (a + b + c + 3).choose (a + b + 2) := Nat.choose_succ_succ (a + b + c + 2) (a + b + 1)
  calc
    (a + b + c + 3).choose (a + b + 2) * (a + b + 2).choose (a + 1)
        = ((a + b + c + 2).choose (a + b + 1) + (a + b + c + 2).choose (a + b + 2)) *
            (a + b + 2).choose (a + 1) := by rw [← hp2]
    _ = (a + b + c + 2).choose (a + b + 1) *
            ((a + b + 1).choose a + (a + b + 1).choose (a + 1)) +
          (a + b + c + 2).choose (a + b + 2) * (a + b + 2).choose (a + 1) := by
          rw [Nat.add_mul, ← hp1]
    _ = (a + b + c + 2).choose (a + b + 1) * (a + b + 1).choose a +
          (a + b + c + 2).choose (a + b + 1) * (a + b + 1).choose (a + 1) +
          (a + b + c + 2).choose (a + b + 2) * (a + b + 2).choose (a + 1) := by
          rw [Nat.mul_add]

private lemma insert_min_mono_fin3 {β : Type*} [LinearOrder β] {col : β → β → Fin 3}
    {V S : Finset β} {v₀ : β} {k : Fin 3} {d : ℕ}
    (hv₀ : v₀ ∈ V) (hmin : ∀ u ∈ V.erase v₀, v₀ < u)
    (hS : S ⊆ (V.erase v₀).filter fun u ↦ col v₀ u = k) (hSc : #S = d)
    (hSm : ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = k) :
    insert v₀ S ⊆ V ∧ #(insert v₀ S) = d + 1 ∧
      ∀ u ∈ insert v₀ S, ∀ v ∈ insert v₀ S, u < v → col u v = k := by
  have hS_er : S ⊆ V.erase v₀ := hS.trans (Finset.filter_subset _ _)
  refine ⟨Finset.insert_subset_iff.2 ⟨hv₀, hS_er.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun hm ↦ (Finset.ne_of_mem_erase (hS_er hm)) rfl), hSc]
  · intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with rfl | huS
    · rcases Finset.mem_insert.1 hv with rfl | hvS
      · exact (lt_irrefl v huv).elim
      · exact (Finset.mem_filter.1 (hS hvS)).2
    · rcases Finset.mem_insert.1 hv with rfl | hvS
      · exact (lt_asymm huv (hmin u (hS_er huS))).elim
      · exact hSm u huS v hvS huv

private lemma exists_mono_fin3 {β : Type*} [LinearOrder β] (col : β → β → Fin 3) :
    ∀ (s a b c : ℕ) {V : Finset β}, a + b + c = s → trinom a b c ≤ #V →
      (∃ S ⊆ V, #S = a + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = 0) ∨
        (∃ S ⊆ V, #S = b + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = 1) ∨
        (∃ S ⊆ V, #S = c + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → col u v = 2) := by
  intro s
  induction s with
  | zero =>
    intro a b c V hs hV
    have ha : a = 0 := by omega
    subst ha
    have hpos : 0 < #V := lt_of_lt_of_le (Nat.succ_pos 0) ((trinom_pos 0 b c).trans hV)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    refine Or.inl ⟨{v₀}, Finset.singleton_subset_iff.2 hv₀, by simp, fun u hu v hv huv ↦ ?_⟩
    rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
    exact (lt_irrefl v₀ huv).elim
  | succ s ih =>
    intro a b c V hs hV
    have hpos : 0 < #V := lt_of_lt_of_le (Nat.succ_pos 0) ((trinom_pos a b c).trans hV)
    have hne : V.Nonempty := Finset.card_pos.mp hpos
    let v₀ : β := V.min' hne
    have hv₀ : v₀ ∈ V := Finset.min'_mem V hne
    rcases a with _ | a
    · refine Or.inl ⟨{v₀}, Finset.singleton_subset_iff.2 hv₀, by simp, fun u hu v hv huv ↦ ?_⟩
      rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
      exact (lt_irrefl v₀ huv).elim
    rcases b with _ | b
    · refine Or.inr <| Or.inl
        ⟨{v₀}, Finset.singleton_subset_iff.2 hv₀, by simp, fun u hu v hv huv ↦ ?_⟩
      rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
      exact (lt_irrefl v₀ huv).elim
    rcases c with _ | c
    · refine Or.inr <| Or.inr
        ⟨{v₀}, Finset.singleton_subset_iff.2 hv₀, by simp, fun u hu v hv huv ↦ ?_⟩
      rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
      exact (lt_irrefl v₀ huv).elim
    let V' : Finset β := V.erase v₀
    let V₀ : Finset β := V'.filter fun u ↦ col v₀ u = 0
    let V₁ : Finset β := V'.filter fun u ↦ col v₀ u = 1
    let V₂ : Finset β := V'.filter fun u ↦ col v₀ u = 2
    have hcov : V' ⊆ V₀ ∪ V₁ ∪ V₂ := by
      intro u hu
      have hlt : (col v₀ u).val < 3 := (col v₀ u).isLt
      have hval : (col v₀ u).val = 0 ∨ (col v₀ u).val = 1 ∨ (col v₀ u).val = 2 := by omega
      rcases hval with h0 | h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hu, Fin.ext h0⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hu, Fin.ext h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, Fin.ext h2⟩)
    have hcardV' : #V' = #V - 1 := Finset.card_erase_of_mem hv₀
    have hsum_cards : #V' ≤ #V₀ + #V₁ + #V₂ :=
      (Finset.card_le_card hcov).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hrec := trinom_succ_succ_succ a b c
    have hp0 := trinom_pos a (b + 1) (c + 1)
    have hp1 := trinom_pos (a + 1) b (c + 1)
    have hp2 := trinom_pos (a + 1) (b + 1) c
    have hpig : trinom a (b + 1) (c + 1) ≤ #V₀ ∨
        trinom (a + 1) b (c + 1) ≤ #V₁ ∨
        trinom (a + 1) (b + 1) c ≤ #V₂ := by omega
    have hmin_lt : ∀ u ∈ V', v₀ < u := fun u hu ↦
      lt_of_le_of_ne (Finset.min'_le V u (Finset.mem_of_mem_erase hu))
        (Finset.ne_of_mem_erase hu).symm
    rcases hpig with h0 | h1 | h2
    · rcases ih a (b + 1) (c + 1) (by omega) h0 with ⟨S, hSV, hSc, hSm⟩ | ⟨S, hSV, hSc, hSm⟩ |
        ⟨S, hSV, hSc, hSm⟩
      · exact Or.inl ⟨insert v₀ S, insert_min_mono_fin3 hv₀ hmin_lt hSV hSc hSm⟩
      · exact Or.inr <| Or.inl
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
      · exact Or.inr <| Or.inr
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
    · rcases ih (a + 1) b (c + 1) (by omega) h1 with ⟨S, hSV, hSc, hSm⟩ | ⟨S, hSV, hSc, hSm⟩ |
        ⟨S, hSV, hSc, hSm⟩
      · exact Or.inl
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
      · exact Or.inr <| Or.inl ⟨insert v₀ S, insert_min_mono_fin3 hv₀ hmin_lt hSV hSc hSm⟩
      · exact Or.inr <| Or.inr
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
    · rcases ih (a + 1) (b + 1) c (by omega) h2 with ⟨S, hSV, hSc, hSm⟩ | ⟨S, hSV, hSc, hSm⟩ |
        ⟨S, hSV, hSc, hSm⟩
      · exact Or.inl
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
      · exact Or.inr <| Or.inl
          ⟨S, hSV.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hSc, hSm⟩
      · exact Or.inr <| Or.inr ⟨insert v₀ S, insert_min_mono_fin3 hv₀ hmin_lt hSV hSc hSm⟩

private lemma exists_transitive_chain {β : Type*} (adj : β → β → Prop) :
    ∀ (k : ℕ) {S : Finset β}, 1 ≤ k → 2 ^ (k - 1) ≤ #S →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (adj u v ∧ ¬ adj v u) ∨ (adj v u ∧ ¬ adj u v)) →
      ∃ f : Fin k ↪ β, (∀ i, f i ∈ S) ∧
        ∀ ⦃i j : Fin k⦄, j < i → adj (f i) (f j) ∧ ¬ adj (f j) (f i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ hk
    omega
  | succ k ih =>
    intro S _ hS hT
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · have hpos : 0 < #S := by simpa using hS
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
      refine ⟨⟨fun _ ↦ v₀, fun a b _ ↦ Fin.ext (by omega)⟩, fun _ ↦ hv₀, fun i j hij ↦ ?_⟩
      omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hSk : 2 ^ (k' + 1) ≤ #S := by simpa using hS
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos (k' + 1)) hSk)
      let S' : Finset β := S.erase v₀
      let InN : Finset β := S'.filter fun u ↦ adj v₀ u
      let OutN : Finset β := S'.filter fun u ↦ adj u v₀
      have hcov : S' ⊆ InN ∪ OutN := by
        intro u hu
        rcases hT v₀ hv₀ u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm with
          ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h2⟩)
      have hsum : #S ≤ #InN + #OutN + 1 := by
        have her : #S' + 1 = #S := Finset.card_erase_add_one hv₀
        have hle : #S' ≤ #InN + #OutN :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      rw [pow_succ 2 k'] at hSk
      have hbranch : 2 ^ k' ≤ #InN ∨ 2 ^ k' ≤ #OutN := by omega
      rcases hbranch with hIn | hOut
      · obtain ⟨f, hfIn, hfChain⟩ := ih (Nat.succ_pos k') (by simpa using hIn) fun u hu v hv huv ↦
          hT u (Finset.mem_of_mem_erase (Finset.filter_subset _ _ hu))
            v (Finset.mem_of_mem_erase (Finset.filter_subset _ _ hv)) huv
        let g : Fin (k' + 1 + 1) → β := fun i ↦ if hi : i.val < k' + 1 then f ⟨i.val, hi⟩ else v₀
        have hg_inj : Function.Injective g := by
          intro i₁ i₂ heq
          by_cases h1 : i₁.val < k' + 1 <;> by_cases h2 : i₂.val < k' + 1 <;>
            simp only [g, h1, h2, ↓reduceDIte] at heq
          · have hfin : (⟨i₁.val, h1⟩ : Fin (k' + 1)) = ⟨i₂.val, h2⟩ := f.injective heq
            exact Fin.ext (congrArg (Fin.val (n := k' + 1)) hfin)
          · exact ((Finset.ne_of_mem_erase
              (Finset.filter_subset _ _ (hfIn ⟨i₁.val, h1⟩))) heq).elim
          · exact ((Finset.ne_of_mem_erase
              (Finset.filter_subset _ _ (hfIn ⟨i₂.val, h2⟩))) heq.symm).elim
          · exact Fin.ext (by omega)
        refine ⟨⟨g, hg_inj⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · change g i ∈ S
          by_cases hi : i.val < k' + 1 <;> simp only [g, hi, ↓reduceDIte]
          · exact Finset.mem_of_mem_erase (Finset.filter_subset _ _ (hfIn ⟨i.val, hi⟩))
          · exact hv₀
        · change adj (g i) (g j) ∧ ¬ adj (g j) (g i)
          have hj_lt : j.val < k' + 1 := by omega
          by_cases hi_lt : i.val < k' + 1 <;> simp only [g, hj_lt, hi_lt, ↓reduceDIte]
          · exact hfChain (show (⟨j.val, hj_lt⟩ : Fin (k' + 1)) < ⟨i.val, hi_lt⟩ from hij)
          · have hmem := hfIn ⟨j.val, hj_lt⟩
            have hadj : adj v₀ (f ⟨j.val, hj_lt⟩) := (Finset.mem_filter.1 hmem).2
            have hne_fj : v₀ ≠ f ⟨j.val, hj_lt⟩ :=
              (Finset.ne_of_mem_erase (Finset.filter_subset _ _ hmem)).symm
            have hfjS : f ⟨j.val, hj_lt⟩ ∈ S :=
              Finset.mem_of_mem_erase (Finset.filter_subset _ _ hmem)
            rcases hT v₀ hv₀ _ hfjS hne_fj with ⟨_, hnot⟩ | ⟨_, hnot⟩
            · exact ⟨hadj, hnot⟩
            · exact (hnot hadj).elim
      · obtain ⟨f, hfOut, hfChain⟩ := ih (Nat.succ_pos k') (by simpa using hOut)
          fun u hu v hv huv ↦
            hT u (Finset.mem_of_mem_erase (Finset.filter_subset _ _ hu))
              v (Finset.mem_of_mem_erase (Finset.filter_subset _ _ hv)) huv
        let g : Fin (k' + 1 + 1) → β := fun i ↦
          if hi : i.val = 0 then v₀ else f ⟨i.val - 1, by omega⟩
        have hg_inj : Function.Injective g := by
          intro i₁ i₂ heq
          by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0 <;>
            simp only [g, h1, h2, ↓reduceDIte] at heq
          · exact Fin.ext (by omega)
          · exact ((Finset.ne_of_mem_erase
              (Finset.filter_subset _ _ (hfOut ⟨i₂.val - 1, by omega⟩))) heq.symm).elim
          · exact ((Finset.ne_of_mem_erase
              (Finset.filter_subset _ _ (hfOut ⟨i₁.val - 1, by omega⟩))) heq).elim
          · have hfin := f.injective heq
            have hval : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val hfin
            exact Fin.ext (by omega)
        refine ⟨⟨g, hg_inj⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · change g i ∈ S
          by_cases hi : i.val = 0 <;> simp only [g, hi, ↓reduceDIte]
          · exact hv₀
          · exact Finset.mem_of_mem_erase (Finset.filter_subset _ _ (hfOut ⟨i.val - 1, by omega⟩))
        · change adj (g i) (g j) ∧ ¬ adj (g j) (g i)
          have hi_ne : i.val ≠ 0 := by omega
          by_cases hj_eq : j.val = 0 <;> simp only [g, hi_ne, hj_eq, ↓reduceDIte]
          · have hmem := hfOut ⟨i.val - 1, by omega⟩
            have hadj : adj (f ⟨i.val - 1, by omega⟩) v₀ := (Finset.mem_filter.1 hmem).2
            have hne_fi : f ⟨i.val - 1, by omega⟩ ≠ v₀ :=
              Finset.ne_of_mem_erase (Finset.filter_subset _ _ hmem)
            have hfiS : f ⟨i.val - 1, by omega⟩ ∈ S :=
              Finset.mem_of_mem_erase (Finset.filter_subset _ _ hmem)
            rcases hT _ hfiS v₀ hv₀ hne_fi with ⟨_, hnot⟩ | ⟨_, hnot⟩
            · exact ⟨hadj, hnot⟩
            · exact (hnot hadj).elim
          · exact hfChain (show (⟨j.val - 1, by omega⟩ : Fin (k' + 1)) < ⟨i.val - 1, by omega⟩ by
              change j.val - 1 < i.val - 1; omega)

private lemma two_mul_add_thirteen_le_two_pow : ∀ k : ℕ, 2 * k + 13 ≤ 2 ^ (k + 7)
  | 0 => by decide
  | k + 1 => by
      have ih := two_mul_add_thirteen_le_two_pow k
      have hpos : 2 ^ 1 ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 2 ^ (k + 1 + 7) = 2 ^ (k + 7) * 2 := by
        rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]
      omega

private lemma poly_lt_four_mul_two_pow_shift :
    ∀ k : ℕ, (k + 9) * (2 * k + 14) * (k + 7) < 4 * 2 ^ (k + 8)
  | 0 => by decide
  | k + 1 => by
      have ih := poly_lt_four_mul_two_pow_shift k
      have hpoly : 2 * ((k + 9) * (2 * k + 14) * (k + 7)) =
          (k + 10) * (2 * k + 16) * (k + 8) + (2 * k ^ 3 + 40 * k ^ 2 + 252 * k + 484) := by
        ring
      have hpow : 4 * 2 ^ (k + 1 + 8) = 2 * (4 * 2 ^ (k + 8)) := by
        rw [show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ]
        ring
      have h1 : k + 1 + 9 = k + 10 := by omega
      have h2 : 2 * (k + 1) + 14 = 2 * k + 16 := by omega
      have h3 : k + 1 + 7 = k + 8 := by omega
      rw [h1, h2, h3, hpow]
      omega

private lemma trinom_pow_lt_two_mul_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (trinom (ℓ - 1) (ℓ - 1) (2 ^ (ℓ - 1) - 1)) ^ (ℓ - 1) < (2 * ℓ) ^ (2 ^ ℓ) := by
  by_cases hsmall : ℓ ≤ 7
  · interval_cases ℓ <;> decide
  · push Not at hsmall
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 8 := ⟨ℓ - 8, by omega⟩
    have hpow_ge : 1 ≤ 2 ^ (k + 7) := Nat.one_le_two_pow
    have hexp_sub : k + 8 - 1 = k + 7 := by omega
    have hsum_arg : (k + 7) + (k + 7) + (2 ^ (k + 7) - 1) =
        2 ^ (k + 7) + 2 * k + 13 := by omega
    have hpair_arg : (k + 7) + (k + 7) = 2 * k + 14 := by omega
    have hbase_le : 2 ^ (k + 7) + 2 * k + 13 ≤ 2 ^ (k + 8) := by
      have hlin := two_mul_add_thirteen_le_two_pow k
      have h2 : 2 ^ (k + 8) = 2 ^ (k + 7) * 2 := pow_succ 2 (k + 7)
      omega
    have htrinom_le : trinom (k + 7) (k + 7) (2 ^ (k + 7) - 1) ≤
        2 ^ ((k + 9) * (2 * k + 14)) := by
      unfold trinom
      rw [hsum_arg, hpair_arg]
      calc
        (2 ^ (k + 7) + 2 * k + 13).choose (2 * k + 14) * (2 * k + 14).choose (k + 7)
            ≤ (2 ^ (k + 7) + 2 * k + 13) ^ (2 * k + 14) * 2 ^ (2 * k + 14) :=
              Nat.mul_le_mul (choose_le_pow_self _ _) (Nat.choose_le_two_pow _ _)
        _ ≤ (2 ^ (k + 8)) ^ (2 * k + 14) * 2 ^ (2 * k + 14) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le _)
        _ = 2 ^ ((k + 8) * (2 * k + 14)) * 2 ^ (2 * k + 14) := by rw [← pow_mul]
        _ = 2 ^ ((k + 8) * (2 * k + 14) + (2 * k + 14)) := (pow_add 2 _ _).symm
        _ = 2 ^ ((k + 9) * (2 * k + 14)) := by
            congr 1
            ring
    rw [hexp_sub]
    calc
      (trinom (k + 7) (k + 7) (2 ^ (k + 7) - 1)) ^ (k + 7)
          ≤ (2 ^ ((k + 9) * (2 * k + 14))) ^ (k + 7) := Nat.pow_le_pow_left htrinom_le (k + 7)
      _ = 2 ^ ((k + 9) * (2 * k + 14) * (k + 7)) := (pow_mul 2 _ _).symm
      _ < 2 ^ (4 * 2 ^ (k + 8)) :=
          Nat.pow_lt_pow_right (by omega) (poly_lt_four_mul_two_pow_shift k)
      _ = (2 ^ 4) ^ (2 ^ (k + 8)) := pow_mul 2 4 (2 ^ (k + 8))
      _ ≤ (2 * (k + 8)) ^ (2 ^ (k + 8)) := Nat.pow_le_pow_left (by omega) _

private lemma exists_twin_rows_of_not_hasConfig_one {m n ℓ : ℕ} {α : Type*}
    [Zero α] [One α] [NeZero (1 : α)] {A : Matrix (Fin m) (Fin n) α}
    (h01 : A.HasZeroOneEntries) (hsimple : A.IsSimpleRows)
    (hnoI : ¬ HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) A) :
    ∃ (t : ℕ) (eY : Fin t ↪ Fin n) (r₀ r₁ : Fin t → Fin m),
      m ≤ (t + 1) ^ (ℓ - 1) ∧
      (∀ p : Fin t, A (r₀ p) (eY p) = 0) ∧
      (∀ p : Fin t, A (r₁ p) (eY p) = 1) ∧
      (∀ p q : Fin t, q ≠ p → A (r₀ p) (eY q) = A (r₁ p) (eY q)) := by
  classical
  have h10 : (1 : α) ≠ 0 := NeZero.ne (1 : α)
  let rowSupp : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ A i j = 1
  have hmem_supp : ∀ i j, j ∈ rowSupp i ↔ A i j = 1 := fun i j ↦ by simp [rowSupp]
  have hnot_supp : ∀ i j, j ∉ rowSupp i ↔ A i j = 0 := fun i j ↦ by
    rw [hmem_supp]
    rcases h01 i j with h0 | h1
    · simp [h0, h10.symm]
    · simp [h1, h10]
  have hsupp_inj : Function.Injective rowSupp := by
    intro i₁ i₂ heq
    apply hsimple
    funext j
    rcases h01 i₁ j with h0 | h1
    · exact h0.trans ((hnot_supp i₂ j).1 (heq ▸ (hnot_supp i₁ j).2 h0)).symm
    · exact h1.trans ((hmem_supp i₂ j).1 (heq ▸ (hmem_supp i₁ j).2 h1)).symm
  let 𝒜 : Finset (Finset (Fin n)) := Finset.univ.image rowSupp
  have hcard𝒜 : #𝒜 = m := by
    rw [Finset.card_image_of_injective _ hsupp_inj, Finset.card_univ, Fintype.card_fin]
  have hvc : 𝒜.vcDim ≤ ℓ - 1 := by
    rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    by_contra hgt
    push Not at hgt
    obtain ⟨X, hXS, hXcard⟩ := Finset.exists_subset_card_eq (show ℓ ≤ #S by omega)
    have hshatX : 𝒜.Shatters X := (Finset.mem_shatterer.1 hS).mono_right hXS
    let c : Fin ℓ ↪ Fin n := (X.orderEmbOfFin hXcard).toEmbedding
    have hcX : ∀ j : Fin ℓ, c j ∈ X := fun j ↦ X.orderEmbOfFin_mem hXcard j
    have hex_row : ∀ i : Fin ℓ, ∃ r : Fin m, ∀ j : Fin ℓ,
        A r (c j) = (1 : Matrix (Fin ℓ) (Fin ℓ) α) i j := by
      intro i
      obtain ⟨F, hF, hXF⟩ := hshatX (Finset.singleton_subset_iff.2 (hcX i))
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hF
      refine ⟨r, fun j ↦ ?_⟩
      have hmem_iff : c j ∈ rowSupp r ↔ j = i := by
        have h1 : c j ∈ X ∩ rowSupp r ↔ c j ∈ ({c i} : Finset (Fin n)) := by rw [hXF]
        simpa [Finset.mem_inter, hcX j, Finset.mem_singleton, c.injective.eq_iff] using h1
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        exact (hmem_supp r (c i)).1 (hmem_iff.2 rfl)
      · rw [Matrix.one_apply_ne hij]
        exact (hnot_supp r (c j)).1 (fun hm ↦ hij (hmem_iff.1 hm).symm)
    choose r hr using hex_row
    exact hnoI (hasConfig_of_isSimpleRows isSimpleRows_one r c hr)
  have hex_disc : ∃ k : ℕ, ∃ Y : Finset (Fin n), #Y = k ∧ #(𝒜.trace Y) = m :=
    ⟨n, Finset.univ, by simp, by rw [Finset.trace_univ, hcard𝒜]⟩
  let t : ℕ := Nat.find hex_disc
  obtain ⟨Y, hYt, htraceY⟩ := Nat.find_spec hex_disc
  have hm_le_pow : m ≤ (t + 1) ^ (ℓ - 1) := by
    calc
      m = #(𝒜.trace Y) := htraceY.symm
      _ ≤ ∑ k ∈ Finset.Iic (ℓ - 1), (#Y).choose k := Finset.card_trace_le_sum_of_vcDim_le hvc Y
      _ = ∑ k ∈ Finset.Iic (ℓ - 1), t.choose k := by rw [hYt]
      _ ≤ (t + 1) ^ (ℓ - 1) := sum_choose_Iic_le_add_one_pow t (ℓ - 1)
  let eY : Fin t ↪ Fin n := (Y.orderEmbOfFin hYt).toEmbedding
  have heY_mem : ∀ p : Fin t, eY p ∈ Y := fun p ↦ Y.orderEmbOfFin_mem hYt p
  have hex_twins : ∀ p : Fin t, ∃ r₀ r₁ : Fin m,
      A r₀ (eY p) = 0 ∧ A r₁ (eY p) = 1 ∧
      ∀ q : Fin t, q ≠ p → A r₀ (eY q) = A r₁ (eY q) := by
    intro p
    let Y' : Finset (Fin n) := Y.erase (eY p)
    have hY'_card : #Y' < t := by
      rw [Finset.card_erase_of_mem (heY_mem p), hYt]
      exact Nat.sub_lt (Fin.pos p) (by omega)
    have hne_m : #(𝒜.trace Y') ≠ m := fun heq ↦ Nat.find_min hex_disc hY'_card ⟨Y', rfl, heq⟩
    have hlt_m : #(𝒜.trace Y') < #(𝒜.trace Y) := by
      have hle : #(𝒜.trace Y') ≤ m := hcard𝒜 ▸ Finset.card_trace_le_card 𝒜 Y'
      rw [htraceY]; omega
    have htr_eq : (𝒜.trace Y).trace Y' = 𝒜.trace Y' := by
      rw [Finset.trace_trace, Finset.inter_eq_left.2 (Finset.erase_subset _ _)]
    rw [← htr_eq, Finset.trace_def] at hlt_m
    have hnot_inj : ¬ Set.InjOn (fun B : Finset (Fin n) ↦ Y' ∩ B) (𝒜.trace Y) :=
      fun hinj ↦ hlt_m.ne (Finset.card_image_of_injOn hinj)
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    obtain ⟨B₁, hB₁, B₂, hB₂, hcap, hBne⟩ := hnot_inj
    have hB₁Y : B₁ ⊆ Y := Finset.mem_powerset.1 (Finset.trace_subset_powerset 𝒜 Y hB₁)
    have hB₂Y : B₂ ⊆ Y := Finset.mem_powerset.1 (Finset.trace_subset_powerset 𝒜 Y hB₂)
    have hdiff_p : ¬ (eY p ∈ B₁ ↔ eY p ∈ B₂) := by
      intro hiff
      apply hBne
      ext z
      by_cases hzp : z = eY p
      · subst hzp; exact hiff
      · by_cases hzY : z ∈ Y
        · have hzY' : z ∈ Y' := Finset.mem_erase.2 ⟨hzp, hzY⟩
          have h1 : z ∈ Y' ∩ B₁ ↔ z ∈ Y' ∩ B₂ := by rw [hcap]
          simpa [Finset.mem_inter, hzY'] using h1
        · exact ⟨fun hz ↦ (hzY (hB₁Y hz)).elim, fun hz ↦ (hzY (hB₂Y hz)).elim⟩
    have hex_C : ∃ C₀ ∈ 𝒜.trace Y, ∃ C₁ ∈ 𝒜.trace Y,
        eY p ∉ C₀ ∧ eY p ∈ C₁ ∧ Y' ∩ C₀ = Y' ∩ C₁ := by
      by_cases hp1 : eY p ∈ B₁
      · exact ⟨B₂, hB₂, B₁, hB₁, fun hp2 ↦ hdiff_p ⟨fun _ ↦ hp2, fun _ ↦ hp1⟩, hp1, hcap.symm⟩
      · have hp2 : eY p ∈ B₂ := by
          by_contra hp2
          exact hdiff_p ⟨fun h ↦ (hp1 h).elim, fun h ↦ (hp2 h).elim⟩
        exact ⟨B₁, hB₁, B₂, hB₂, hp1, hp2, hcap⟩
    obtain ⟨C₀, hC₀, C₁, hC₁, hp0, hp1, hcapC⟩ := hex_C
    obtain ⟨F₀, hF₀, hYF₀⟩ := Finset.mem_trace.1 hC₀
    obtain ⟨F₁, hF₁, hYF₁⟩ := Finset.mem_trace.1 hC₁
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.1 hF₀
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hF₁
    refine ⟨r₀, r₁, ?_, ?_, ?_⟩
    · refine (hnot_supp r₀ (eY p)).1 (fun hm ↦ hp0 ?_)
      rw [← hYF₀]; exact Finset.mem_inter.2 ⟨heY_mem p, hm⟩
    · exact (hmem_supp r₁ (eY p)).1 (Finset.mem_inter.1 (hYF₁ ▸ hp1)).2
    · intro q hqp
      have hqY' : eY q ∈ Y' := Finset.mem_erase.2 ⟨eY.injective.ne hqp, heY_mem q⟩
      have hiff_q : eY q ∈ rowSupp r₀ ↔ eY q ∈ rowSupp r₁ := by
        have h1 : eY q ∈ Y' ∩ C₀ ↔ eY q ∈ Y' ∩ C₁ := by rw [hcapC]
        rw [← hYF₀, ← hYF₁] at h1
        simpa [Finset.mem_inter, hqY', heY_mem q] using h1
      rcases h01 r₀ (eY q) with h0 | h1
      · exact h0.trans ((hnot_supp r₁ (eY q)).1
          (fun hm ↦ (hnot_supp r₀ (eY q)).2 h0 (hiff_q.2 hm))).symm
      · exact h1.trans ((hmem_supp r₁ (eY q)).1 (hiff_q.1 ((hmem_supp r₀ (eY q)).2 h1))).symm
  choose r₀ r₁ hr₀_diag hr₁_diag hr_off using hex_twins
  exact ⟨t, eY, r₀, r₁, hm_le_pow, hr₀_diag, hr₁_diag, hr_off⟩

private lemma lt_trinom_of_twin_rows {m n ℓ t : ℕ} {α : Type*}
    [Zero α] [One α] [NeZero (1 : α)] {A : Matrix (Fin m) (Fin n) α}
    (h01 : A.HasZeroOneEntries) (hℓ2 : 1 < ℓ)
    (hnoI : ¬ HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) A)
    (hnoIc : ¬ HasConfig (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A)
    (hnoT : ¬ HasConfig (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A)
    (eY : Fin t ↪ Fin n) (r₀ r₁ : Fin t → Fin m)
    (hr₀_diag : ∀ p : Fin t, A (r₀ p) (eY p) = 0)
    (hr₁_diag : ∀ p : Fin t, A (r₁ p) (eY p) = 1)
    (hr_off : ∀ p q : Fin t, q ≠ p → A (r₀ p) (eY q) = A (r₁ p) (eY q)) :
    t < trinom (ℓ - 1) (ℓ - 1) (2 ^ (ℓ - 1) - 1) := by
  classical
  have h10 : (1 : α) ≠ 0 := NeZero.ne (1 : α)
  let col : Fin t → Fin t → Fin 3 := fun p q ↦
    if A (r₀ p) (eY q) = 0 ∧ A (r₀ q) (eY p) = 0 then 0
    else if A (r₀ p) (eY q) = 1 ∧ A (r₀ q) (eY p) = 1 then 1
    else 2
  by_contra hge
  push Not at hge
  have hcard_univ : trinom (ℓ - 1) (ℓ - 1) (2 ^ (ℓ - 1) - 1) ≤
      #(Finset.univ : Finset (Fin t)) := by simpa using hge
  have hram := exists_mono_fin3 col
    ((ℓ - 1) + (ℓ - 1) + (2 ^ (ℓ - 1) - 1)) (ℓ - 1) (ℓ - 1) (2 ^ (ℓ - 1) - 1) rfl hcard_univ
  have hℓ_sub : (ℓ - 1) + 1 = ℓ := by omega
  have hpow_pos : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
  have hpow_sub : (2 ^ (ℓ - 1) - 1) + 1 = 2 ^ (ℓ - 1) := by omega
  rcases hram with ⟨S, _, hSc, hSm⟩ | ⟨S, _, hSc, hSm⟩ | ⟨S, _, hSc, hSm⟩
  · rw [hℓ_sub] at hSc
    let emb : Fin ℓ ↪o Fin t := S.orderEmbOfFin hSc
    have hembS : ∀ i : Fin ℓ, emb i ∈ S := fun i ↦ S.orderEmbOfFin_mem hSc i
    have hcol0 : ∀ {u v : Fin t}, u ∈ S → v ∈ S → u < v →
        A (r₀ u) (eY v) = 0 ∧ A (r₀ v) (eY u) = 0 := by
      intro u v hu hv huv
      have hc := hSm u hu v hv huv
      dsimp only [col] at hc
      split_ifs at hc with h00 h11
      · exact h00
      · exact (by decide : (1 : Fin 3) ≠ 0) hc |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 0) hc |>.elim
    apply hnoI (hasConfig_of_isSimpleRows isSimpleRows_one (fun i ↦ r₁ (emb i))
      (emb.toEmbedding.trans eY) fun i j ↦ ?_)
    change A (r₁ (emb i)) (eY (emb j)) = (1 : Matrix (Fin ℓ) (Fin ℓ) α) i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Matrix.one_apply_ne hij.ne, ← hr_off (emb i) (emb j) (emb.injective.ne hij.ne.symm)]
      exact (hcol0 (hembS i) (hembS j) (emb.strictMono hij)).1
    · rw [Matrix.one_apply_eq]; exact hr₁_diag (emb i)
    · rw [Matrix.one_apply_ne hji.ne', ← hr_off (emb i) (emb j) (emb.injective.ne hji.ne)]
      exact (hcol0 (hembS j) (hembS i) (emb.strictMono hji)).2
  · rw [hℓ_sub] at hSc
    let emb : Fin ℓ ↪o Fin t := S.orderEmbOfFin hSc
    have hembS : ∀ i : Fin ℓ, emb i ∈ S := fun i ↦ S.orderEmbOfFin_mem hSc i
    have hcol1 : ∀ {u v : Fin t}, u ∈ S → v ∈ S → u < v →
        A (r₀ u) (eY v) = 1 ∧ A (r₀ v) (eY u) = 1 := by
      intro u v hu hv huv
      have hc := hSm u hu v hv huv
      dsimp only [col] at hc
      split_ifs at hc with h00 h11
      · exact (by decide : (0 : Fin 3) ≠ 1) hc |>.elim
      · exact h11
      · exact (by decide : (2 : Fin 3) ≠ 1) hc |>.elim
    apply hnoIc (hasConfig_of_isSimpleRows (isSimpleRows_complOne ℓ) (fun i ↦ r₀ (emb i))
      (emb.toEmbedding.trans eY) fun i j ↦ ?_)
    change A (r₀ (emb i)) (eY (emb j)) = complOne ℓ i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [complOne_apply, hij.ne, ↓reduceIte]
      exact (hcol1 (hembS i) (hembS j) (emb.strictMono hij)).1
    · simp only [complOne_apply, ↓reduceIte]; exact hr₀_diag (emb i)
    · simp only [complOne_apply, hji.ne', ↓reduceIte]
      exact (hcol1 (hembS j) (hembS i) (emb.strictMono hji)).2
  · rw [hpow_sub] at hSc
    let adj : Fin t → Fin t → Prop := fun u v ↦ A (r₀ u) (eY v) = 1
    have hcol2 : ∀ {u v : Fin t}, u ∈ S → v ∈ S → u < v →
        (adj u v ∧ ¬ adj v u) ∨ (adj v u ∧ ¬ adj u v) := by
      intro u v hu hv huv
      have hc := hSm u hu v hv huv
      dsimp only [col] at hc
      split_ifs at hc with h00 h11
      · exact (by decide : (0 : Fin 3) ≠ 2) hc |>.elim
      · exact (by decide : (1 : Fin 3) ≠ 2) hc |>.elim
      · rcases h01 (r₀ u) (eY v) with huv0 | huv1 <;>
          rcases h01 (r₀ v) (eY u) with hvu0 | hvu1
        · exact (h00 ⟨huv0, hvu0⟩).elim
        · exact Or.inr ⟨hvu1, fun h : A (r₀ u) (eY v) = 1 ↦ h10 (h.symm.trans huv0)⟩
        · exact Or.inl ⟨huv1, fun h : A (r₀ v) (eY u) = 1 ↦ h10 (h.symm.trans hvu0)⟩
        · exact (h11 ⟨huv1, hvu1⟩).elim
    have htourn : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        (adj u v ∧ ¬ adj v u) ∨ (adj v u ∧ ¬ adj u v) := by
      intro u hu v hv huv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hcol2 hu hv hlt
      · exact (hcol2 hv hu hgt).symm
    obtain ⟨f, _, hfChain⟩ := exists_transitive_chain adj ℓ (by omega) hSc.ge htourn
    apply hnoT (hasConfig_of_isSimpleRows (isSimpleRows_lowerTriOne ℓ) (fun i ↦ r₁ (f i))
      (f.trans eY) fun i j ↦ ?_)
    change A (r₁ (f i)) (eY (f j)) = lowerTriOne ℓ i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [lowerTriOne_apply, hji.le, ↓reduceIte]
      rw [← hr_off (f i) (f j) (f.injective.ne hji.ne)]
      exact (hfChain hji).1
    · simp only [lowerTriOne_apply, le_refl, ↓reduceIte]; exact hr₁_diag (f j)
    · simp only [lowerTriOne_apply, not_le.2 hij, ↓reduceIte]
      rw [← hr_off (f i) (f j) (f.injective.ne hij.ne')]
      exact (h01 (r₀ (f i)) (eY (f j))).resolve_right (hfChain hij).2

/-- **Balogh–Bollobás unavoidable submatrix theorem** (Balogh–Bollobás, *Combinatorica* 25, 2005):
every simple `(0, 1)`-matrix `A : Matrix (Fin m) (Fin n) α` (`(1 : α) ≠ 0`) with `1 ≤ ℓ` and at
least `(2 * ℓ) ^ (2 ^ ℓ)` rows contains `1`, `Matrix.complOne ℓ`, or `Matrix.lowerTriOne ℓ` as a
configuration. -/
theorem baloghBollobas_unavoidable {m n ℓ : ℕ} {α : Type*} [Zero α] [One α] [NeZero (1 : α)]
    {A : Matrix (Fin m) (Fin n) α} (h01 : A.HasZeroOneEntries) (hsimple : A.IsSimpleRows)
    (hℓ : 1 ≤ ℓ) (hm : (2 * ℓ) ^ (2 ^ ℓ) ≤ m) :
    Matrix.HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) A ∨
      Matrix.HasConfig (Matrix.complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A ∨
      Matrix.HasConfig (Matrix.lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have hm4 : 4 ≤ m := by simpa using hm
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun h : A i₀ = A i₁ ↦ hi_ne (hsimple h))
    have hex1 : ∃ i : Fin m, A i j₀ = 1 := by
      rcases h01 i₀ j₀ with h0 | h1
      · rcases h01 i₁ j₀ with h0' | h1'
        · exact (hj₀ (h0.trans h0'.symm)).elim
        · exact ⟨i₁, h1'⟩
      · exact ⟨i₀, h1⟩
    obtain ⟨i', hi'⟩ := hex1
    refine Or.inl (hasConfig_of_isSimpleRows isSimpleRows_one (fun _ ↦ i')
      ⟨fun _ ↦ j₀, fun a b _ ↦ Subsingleton.elim a b⟩ fun a b ↦ ?_)
    obtain rfl : a = b := Subsingleton.elim a b
    change A i' j₀ = (1 : Matrix (Fin 1) (Fin 1) α) a a
    rw [Matrix.one_apply_eq]
    exact hi'
  · by_contra havoid
    push Not at havoid
    rcases havoid with ⟨hnoI, hnoIc, hnoT⟩
    obtain ⟨t, eY, r₀, r₁, hm_le_pow, hr₀_diag, hr₁_diag, hr_off⟩ :=
      exists_twin_rows_of_not_hasConfig_one h01 hsimple hnoI
    have ht_lt := lt_trinom_of_twin_rows h01 hℓ2 hnoI hnoIc hnoT eY r₀ r₁
      hr₀_diag hr₁_diag hr_off
    have hpow_lt : (t + 1) ^ (ℓ - 1) < (2 * ℓ) ^ (2 ^ ℓ) :=
      (Nat.pow_le_pow_left ht_lt (ℓ - 1)).trans_lt (trinom_pow_lt_two_mul_pow hℓ2)
    omega

/-- Generalization of `Matrix.baloghBollobas_unavoidable` to any finite row index type
`[Fintype ι]` with `(2 * ℓ) ^ (2 ^ ℓ) ≤ Fintype.card ι` and an arbitrary column index type `κ`. -/
theorem baloghBollobas_unavoidable_fintype {ι κ α : Type*} [Fintype ι]
    [Zero α] [One α] [NeZero (1 : α)] {ℓ : ℕ} {A : Matrix ι κ α}
    (h01 : A.HasZeroOneEntries) (hsimple : A.IsSimpleRows) (hℓ : 1 ≤ ℓ)
    (hm : (2 * ℓ) ^ (2 ^ ℓ) ≤ Fintype.card ι) :
    Matrix.HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) A ∨
      Matrix.HasConfig (Matrix.complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A ∨
      Matrix.HasConfig (Matrix.lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) A := by
  classical
  let e₁ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pairs : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hex_col : ∀ p : pairs, ∃ k : κ, A p.val.1 k ≠ A p.val.2 k := fun p ↦
    Function.ne_iff.mp fun h ↦ (Finset.mem_filter.1 p.property).2 (hsimple h)
  choose colOf hcolOf using hex_col
  let K : Finset κ := Finset.univ.image colOf
  let e₂ : Fin #K ≃ K := (finCongr (Fintype.card_coe K).symm).trans (Fintype.equivFin K).symm
  let cEmb : Fin #K ↪ κ := e₂.toEmbedding.trans (Function.Embedding.subtype _)
  have h01' : (A.submatrix e₁ cEmb).HasZeroOneEntries := h01.submatrix e₁ cEmb
  have hsimple' : (A.submatrix e₁ cEmb).IsSimpleRows := by
    intro i₁ i₂ hrow
    by_contra hne
    have hp : (e₁ i₁, e₁ i₂) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e₁.injective.ne hne⟩
    have hkK : colOf ⟨(e₁ i₁, e₁ i₂), hp⟩ ∈ K :=
      Finset.mem_image.2 ⟨⟨(e₁ i₁, e₁ i₂), hp⟩, Finset.mem_univ _, rfl⟩
    let j : Fin #K := e₂.symm ⟨_, hkK⟩
    have hj : cEmb j = colOf ⟨(e₁ i₁, e₁ i₂), hp⟩ :=
      congrArg Subtype.val (e₂.apply_symm_apply ⟨_, hkK⟩)
    have heq : A (e₁ i₁) (cEmb j) = A (e₁ i₂) (cEmb j) := congrFun hrow j
    rw [hj] at heq
    exact hcolOf ⟨(e₁ i₁, e₁ i₂), hp⟩ heq
  rcases baloghBollobas_unavoidable h01' hsimple' hℓ hm with hI | hIc | hT
  · exact Or.inl (hI.trans (HasConfig.of_submatrix A e₁.toEmbedding cEmb))
  · exact Or.inr <| Or.inl (hIc.trans (HasConfig.of_submatrix A e₁.toEmbedding cEmb))
  · exact Or.inr <| Or.inr (hT.trans (HasConfig.of_submatrix A e₁.toEmbedding cEmb))

/-! ### Threshold sharpness and pairwise distinctness of canonical configurations -/

/-- Two-row sharpness at `ℓ = 2`: there exists a `2 × 2` simple `(0, 1)`-matrix over `ℕ` (with rows
`(0, 0)` and `(1, 1)`) avoiding `1`, `Matrix.complOne 2`, and `Matrix.lowerTriOne 2`. -/
theorem exists_simple_two_rows_avoiding_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      A.HasZeroOneEntries ∧ A.IsSimpleRows ∧
        ¬ HasConfig (1 : Matrix (Fin 2) (Fin 2) ℕ) A ∧
        ¬ HasConfig (complOne 2 : Matrix (Fin 2) (Fin 2) ℕ) A ∧
        ¬ HasConfig (lowerTriOne 2 : Matrix (Fin 2) (Fin 2) ℕ) A := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := of fun i _ ↦ if i = 0 then 0 else 1
  have hconst : ∀ {B : Matrix (Fin 2) (Fin 2) ℕ}, HasConfig B A → B 0 0 = B 0 1 := by
    rintro B ⟨r, c, rfl⟩
    rfl
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0 <;> simp [A, hi]
  · intro i₁ i₂ h
    have h0 : A i₁ 0 = A i₂ 0 := congrFun h 0
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · exact h1.trans h2.symm
    · simp [A, h1, h2] at h0
    · simp [A, h1, h2] at h0
    · omega
  · intro h
    have heq := hconst h
    simp at heq
  · intro h
    have heq := hconst h
    simp at heq
  · intro h
    have heq := hconst h
    simp at heq

/-- For `3 ≤ ℓ` and `(1 : α) ≠ 0`, no two of `(1 : Matrix (Fin ℓ) (Fin ℓ) α)`,
`Matrix.complOne ℓ`, and `Matrix.lowerTriOne ℓ` contain each other as configurations. -/
theorem canonical_configs_pairwise_distinct {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    ¬ HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) (complOne ℓ) ∧
      ¬ HasConfig (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (1 : Matrix (Fin ℓ) (Fin ℓ) α) ∧
      ¬ HasConfig (1 : Matrix (Fin ℓ) (Fin ℓ) α) (lowerTriOne ℓ) ∧
      ¬ HasConfig (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (1 : Matrix (Fin ℓ) (Fin ℓ) α) ∧
      ¬ HasConfig (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (lowerTriOne ℓ) ∧
      ¬ HasConfig (lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (complOne ℓ) := by
  have h10 : (1 : α) ≠ 0 := NeZero.ne (1 : α)
  let p₀ : Fin ℓ := ⟨0, by omega⟩
  let p₁ : Fin ℓ := ⟨1, by omega⟩
  let p₂ : Fin ℓ := ⟨2, by omega⟩
  let plast : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hp01 : p₀ ≠ p₁ := Fin.ne_of_val_ne (by simp [p₀, p₁])
  have hp02 : p₀ ≠ p₂ := Fin.ne_of_val_ne (by simp [p₀, p₂])
  have hp12 : p₁ ≠ p₂ := Fin.ne_of_val_ne (by simp [p₁, p₂])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, c, h⟩
    have h1 : (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₁) = 0 := by
      simpa [Matrix.one_apply, hp01] using congrFun (congrFun h p₀) p₁
    have h2 : (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₂) = 0 := by
      simpa [Matrix.one_apply, hp02] using congrFun (congrFun h p₀) p₂
    have hc1 : r p₀ = c p₁ := by by_contra hne; simp [hne] at h1
    have hc2 : r p₀ = c p₂ := by by_contra hne; simp [hne] at h2
    exact hp12 (c.injective (hc1.symm.trans hc2))
  · rintro ⟨r, c, h⟩
    have h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₁) = 1 := by
      simpa [complOne_apply, hp01] using congrFun (congrFun h p₀) p₁
    have h2 : (1 : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₂) = 1 := by
      simpa [complOne_apply, hp02] using congrFun (congrFun h p₀) p₂
    have hc1 : r p₀ = c p₁ := by
      by_contra hne; rw [Matrix.one_apply_ne hne] at h1; exact h10 h1.symm
    have hc2 : r p₀ = c p₂ := by
      by_contra hne; rw [Matrix.one_apply_ne hne] at h2; exact h10 h2.symm
    exact hp12 (c.injective (hc1.symm.trans hc2))
  · rintro ⟨r, c, h⟩
    obtain ⟨i', hi'⟩ := Finite.surjective_of_injective r.injective plast
    let j' : Fin ℓ := if i' = p₀ then p₁ else p₀
    have hij : i' ≠ j' := by
      dsimp only [j']
      split_ifs with heq
      · exact heq ▸ hp01
      · exact heq
    have hval := congrFun (congrFun h i') j'
    have hle : c j' ≤ r i' := by
      rw [hi']
      change (c j').val ≤ ℓ - 1
      omega
    simp [hle, Matrix.one_apply_ne hij] at hval
  · rintro ⟨r, c, h⟩
    have h1 : (1 : Matrix (Fin ℓ) (Fin ℓ) α) (r p₂) (c p₀) = 1 := by
      have hle : p₀ ≤ p₂ := by change 0 ≤ 2; omega
      simpa [lowerTriOne_apply, hle] using congrFun (congrFun h p₂) p₀
    have h2 : (1 : Matrix (Fin ℓ) (Fin ℓ) α) (r p₂) (c p₁) = 1 := by
      have hle : p₁ ≤ p₂ := by change 1 ≤ 2; omega
      simpa [lowerTriOne_apply, hle] using congrFun (congrFun h p₂) p₁
    have hc1 : r p₂ = c p₀ := by
      by_contra hne; rw [Matrix.one_apply_ne hne] at h1; exact h10 h1.symm
    have hc2 : r p₂ = c p₁ := by
      by_contra hne; rw [Matrix.one_apply_ne hne] at h2; exact h10 h2.symm
    exact hp01 (c.injective (hc1.symm.trans hc2))
  · rintro ⟨r, c, h⟩
    obtain ⟨i', hi'⟩ := Finite.surjective_of_injective r.injective plast
    have hval := congrFun (congrFun h i') i'
    have hle : c i' ≤ r i' := by
      rw [hi']
      change (c i').val ≤ ℓ - 1
      omega
    simp [hle] at hval
  · rintro ⟨r, c, h⟩
    have h1 : (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₁) = 0 := by
      have hnle : ¬ p₁ ≤ p₀ := by change ¬ (1 ≤ 0); omega
      simpa [lowerTriOne_apply, hnle] using congrFun (congrFun h p₀) p₁
    have h2 : (complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) α) (r p₀) (c p₂) = 0 := by
      have hnle : ¬ p₂ ≤ p₀ := by change ¬ (2 ≤ 0); omega
      simpa [lowerTriOne_apply, hnle] using congrFun (congrFun h p₀) p₂
    have hc1 : r p₀ = c p₁ := by by_contra hne; simp [hne] at h1
    have hc2 : r p₀ = c p₂ := by by_contra hne; simp [hne] at h2
    exact hp12 (c.injective (hc1.symm.trans hc2))

end BaloghBollobas

end Matrix

namespace Finset

/-- **Unavoidable set-family trace theorem**: for any ground type `α` and finite family
`𝒜 : Finset (Finset α)` with `1 ≤ ℓ` and `(2 * ℓ) ^ (2 ^ ℓ) ≤ #𝒜`, there exists an injection
`c : Fin ℓ ↪ α` on whose image `𝒜` realizes all singletons, all co-singletons, or all initial
segments `{c j | j ≤ i}`. -/
theorem exists_unavoidable_trace {α : Type*} {𝒜 : Finset (Finset α)} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hcard : (2 * ℓ) ^ (2 ^ ℓ) ≤ #𝒜) :
    ∃ (c : Fin ℓ ↪ α),
      (∀ i : Fin ℓ, ∃ F ∈ 𝒜, ∀ j : Fin ℓ, c j ∈ F ↔ i = j) ∨
        (∀ i : Fin ℓ, ∃ F ∈ 𝒜, ∀ j : Fin ℓ, c j ∈ F ↔ i ≠ j) ∨
        (∀ i : Fin ℓ, ∃ F ∈ 𝒜, ∀ j : Fin ℓ, c j ∈ F ↔ j ≤ i) := by
  classical
  let U : Finset α := 𝒜.biUnion id
  let eR : Fin #𝒜 ≃ 𝒜 := (finCongr (Fintype.card_coe 𝒜).symm).trans (Fintype.equivFin 𝒜).symm
  let eC : Fin #U ≃ U := (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
  let A : Matrix (Fin #𝒜) (Fin #U) ℕ :=
    Matrix.of fun p q ↦ if (eC q : α) ∈ (eR p : Finset α) then 1 else 0
  have h01 : A.HasZeroOneEntries := fun p q ↦ by
    by_cases h : (eC q : α) ∈ (eR p : Finset α) <;> simp [A, h]
  have hsimple : A.IsSimpleRows := by
    intro p₁ p₂ hrow
    apply eR.injective
    apply Subtype.ext
    ext x
    by_cases hxU : x ∈ U
    · let q : Fin #U := eC.symm ⟨x, hxU⟩
      have hxq : (eC q : α) = x := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxU⟩)
      have hval : A p₁ q = A p₂ q := congrFun hrow q
      dsimp only [A, Matrix.of_apply] at hval
      rw [hxq] at hval
      by_cases h1 : x ∈ (eR p₁ : Finset α) <;> by_cases h2 : x ∈ (eR p₂ : Finset α) <;>
        simp_all
    · have hnot1 : x ∉ (eR p₁ : Finset α) := fun hm ↦
        hxU (mem_biUnion.2 ⟨(eR p₁).val, (eR p₁).property, hm⟩)
      have hnot2 : x ∉ (eR p₂ : Finset α) := fun hm ↦
        hxU (mem_biUnion.2 ⟨(eR p₂).val, (eR p₂).property, hm⟩)
      simp [hnot1, hnot2]
  rcases Matrix.baloghBollobas_unavoidable h01 hsimple hℓ hcard with
    ⟨r, c₀, hI⟩ | ⟨r, c₀, hIc⟩ | ⟨r, c₀, hT⟩
  · refine ⟨c₀.trans (eC.toEmbedding.trans (Function.Embedding.subtype _)), Or.inl fun i ↦ ?_⟩
    refine ⟨(eR (r i)).val, (eR (r i)).property, fun j ↦ ?_⟩
    have hval : A (r i) (c₀ j) = (1 : Matrix (Fin ℓ) (Fin ℓ) ℕ) i j :=
      congrFun (congrFun hI i) j
    dsimp only [A, Matrix.of_apply, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding] at hval ⊢
    by_cases hij : i = j <;> simp_all [Matrix.one_apply]
  · refine ⟨c₀.trans (eC.toEmbedding.trans (Function.Embedding.subtype _)),
      Or.inr <| Or.inl fun i ↦ ?_⟩
    refine ⟨(eR (r i)).val, (eR (r i)).property, fun j ↦ ?_⟩
    have hval : A (r i) (c₀ j) = (Matrix.complOne ℓ : Matrix (Fin ℓ) (Fin ℓ) ℕ) i j :=
      congrFun (congrFun hIc i) j
    dsimp only [A, Matrix.of_apply, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding] at hval ⊢
    by_cases hij : i = j <;> simp_all [Matrix.complOne_apply]
  · refine ⟨c₀.trans (eC.toEmbedding.trans (Function.Embedding.subtype _)),
      Or.inr <| Or.inr fun i ↦ ?_⟩
    refine ⟨(eR (r i)).val, (eR (r i)).property, fun j ↦ ?_⟩
    have hval : A (r i) (c₀ j) = (Matrix.lowerTriOne ℓ : Matrix (Fin ℓ) (Fin ℓ) ℕ) i j :=
      congrFun (congrFun hT i) j
    dsimp only [A, Matrix.of_apply, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding] at hval ⊢
    by_cases hij : j ≤ i <;> simp_all [Matrix.lowerTriOne_apply]

end Finset
