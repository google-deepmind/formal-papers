/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.FerrersUniqueness
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Lonesum Matrices, Ryser's Theorem, and Brewbaker's Enumeration Formula

This module develops the theory of *lonesum matrices* — `{0, 1}`-valued matrices uniquely
determined among `{0, 1}`-valued matrices by their row and column sums — and proves Ryser's 1957
characterization in terms of forbidden alternating `2 × 2` submatrices and conjugate line-sum
reindexing, followed by Brewbaker's bijective Stirling-number enumeration formula:

1. **Lonesum matrices and alternating `2 × 2` submatrices (`Matrix.IsLonesum`,
   `Matrix.HasAlternatingTwoByTwo`)**:
   - `Matrix.IsLonesum`: genuine line-sum uniqueness predicate on `Matrix α β ℕ` for arbitrary
     finite index types `[Fintype α] [Fintype β]`, together with `∃!` characterization.
   - `Matrix.HasAlternatingTwoByTwo`: existence of a `2 × 2` submatrix equal to
     `Matrix.of ![![1, 0], ![0, 1]]` or `Matrix.of ![![0, 1], ![1, 0]]`, with equivalent diagonal
     (`hasAlternatingTwoByTwo_iff_diag`) and `Fin 2`-embedding
     (`hasAlternatingTwoByTwo_iff_embedding`) formulations.
2. **Permanence, symmetries, and Ferrers matrices**:
   - Invariance under transposition (`isLonesum_transpose_iff`,
     `hasAlternatingTwoByTwo_transpose_iff`) and row/column equivalences
     (`isLonesum_submatrix_equiv_iff`, `hasAlternatingTwoByTwo_submatrix_equiv_iff`), together with
     bundled subtype equivalences `lonesumTransposeEquiv` and `lonesumSubmatrixEquiv`.
   - `not_hasAlternatingTwoByTwo_ferrersMatrix` and `isLonesum_ferrersMatrix`.
3. **Ryser's forbidden-submatrix theorem (1957)**:
   - `eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo`: any `{0, 1}`-valued `m × n`
     matrix with antitone row sums and no alternating `2 × 2` submatrix equals
     `ferrersMatrix m A.colSum`.
   - `isLonesum_iff_not_hasAlternatingTwoByTwo` and `IsZeroOneValued.isLonesum_iff`: a matrix is
     lonesum iff it is `{0, 1}`-valued and has no alternating `2 × 2` submatrix.
   - `isLonesum_iff_exists_reindex_conjugateTuple`: equivalence with conjugate line sums after row
     and column reindexing.
   - `IsLonesum.submatrix`: hereditary closure of lonesum matrices under arbitrary submatrices.
4. **Decidability, finite enumeration, and `2 × 2` classification**:
   - `Decidable` instances for `HasAlternatingTwoByTwo` and `IsLonesum` (without `DecidableEq` on
     the index types), `Fintype` and `Finite` instances on `{A : Matrix α β ℕ // A.IsLonesum}`,
     explicit classification on `Fin 2 × Fin 2`, concrete examples, and the exact count
     `Fintype.card {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsLonesum} = 14`.
5. **Brewbaker's lonesum enumeration formula**:
   - `card_isLonesum` and `lonesumCount_eq_sum_stirlingSecond`: exact enumeration of lonesum
     matrices via pairs of pointed surjections and Stirling numbers of the second kind, together
     with symmetry, boundary formulas, and small-dimension evaluations.

## Main declarations

* `Matrix.IsLonesum`, `Matrix.isLonesum_def`, `Matrix.isLonesum_iff`,
  `Matrix.IsLonesum.isZeroOneValued`, `Matrix.IsLonesum.eq_of_rowSum_colSum`,
  `Matrix.isLonesum_iff_isZeroOneValued_and_existsUnique`
* `Matrix.HasAlternatingTwoByTwo`, `Matrix.hasAlternatingTwoByTwo_def`,
  `Matrix.hasAlternatingTwoByTwo_iff_diag`, `Matrix.hasAlternatingTwoByTwo_iff_embedding`
* `Matrix.isLonesum_transpose_iff`, `Matrix.hasAlternatingTwoByTwo_transpose_iff`,
  `Matrix.isLonesum_submatrix_equiv_iff`, `Matrix.hasAlternatingTwoByTwo_submatrix_equiv_iff`,
  `Matrix.lonesumTransposeEquiv`, `Matrix.lonesumSubmatrixEquiv`,
  `Matrix.not_hasAlternatingTwoByTwo_ferrersMatrix`, `Matrix.isLonesum_ferrersMatrix`
* `Matrix.eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo`,
  `Matrix.isLonesum_iff_not_hasAlternatingTwoByTwo`, `Matrix.IsZeroOneValued.isLonesum_iff`,
  `Matrix.isLonesum_iff_exists_reindex_conjugateTuple`, `Matrix.IsLonesum.submatrix`
* `Matrix.zeroOneMatrixEquivBool`, `Matrix.lonesumToZeroOneEmb`,
  `Matrix.lonesumEquivZeroOneSubtype`, `Matrix.card_isZeroOneValued`, `Matrix.card_isLonesum_le`,
  `Matrix.isLonesum_fin2_iff`, `Matrix.isLonesum_staircase_fin2`,
  `Matrix.isZeroOneValued_and_not_isLonesum_id_fin2`,
  `Matrix.isZeroOneValued_and_not_isLonesum_antiDiag_fin2`, `Matrix.card_isLonesum_fin2`
* `Matrix.card_isLonesum`, `Matrix.lonesumCount`, `Matrix.lonesumCount_def`,
  `Matrix.lonesumCount_eq_sum_stirlingSecond`, `Matrix.lonesumCount_comm`,
  `Matrix.lonesumCount_zero_left`, `Matrix.lonesumCount_zero_right`,
  `Matrix.lonesumCount_one_left`, `Matrix.lonesumCount_two_two`,
  `Matrix.lonesumCount_three_three`

## References

* Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, R. U. Schumacher, *Acyclic orientations and
  poly-Bernoulli numbers*, arXiv:1412.3685 (2014) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-! ### 1. Lonesum matrices and alternating `2 × 2` submatrices -/

section Definitions

variable {α β : Type*}

/-- A matrix `A : Matrix α β ℕ` on finite index types is *lonesum* if it is `{0, 1}`-valued and is
uniquely determined among `{0, 1}`-valued matrices by its row-sum and column-sum vectors. -/
@[expose]
def IsLonesum [Fintype α] [Fintype β] (A : Matrix α β ℕ) : Prop :=
  A.IsZeroOneValued ∧
    ∀ B : Matrix α β ℕ, B.IsZeroOneValued → B.rowSum = A.rowSum → B.colSum = A.colSum → B = A

lemma isLonesum_def [Fintype α] [Fintype β] (A : Matrix α β ℕ) :
    A.IsLonesum ↔
      A.IsZeroOneValued ∧
        ∀ B : Matrix α β ℕ,
          B.IsZeroOneValued → B.rowSum = A.rowSum → B.colSum = A.colSum → B = A :=
  Iff.rfl

lemma isLonesum_iff [Fintype α] [Fintype β] {A : Matrix α β ℕ} :
    A.IsLonesum ↔
      A.IsZeroOneValued ∧
        ∀ B : Matrix α β ℕ,
          B.IsZeroOneValued → B.rowSum = A.rowSum → B.colSum = A.colSum → B = A :=
  Iff.rfl

/-- Every lonesum matrix is `{0, 1}`-valued. -/
theorem IsLonesum.isZeroOneValued [Fintype α] [Fintype β] {A : Matrix α β ℕ}
    (hA : A.IsLonesum) : A.IsZeroOneValued :=
  hA.1

/-- Any `{0, 1}`-valued matrix sharing the row and column sums of a lonesum matrix `A`
equals `A`. -/
theorem IsLonesum.eq_of_rowSum_colSum [Fintype α] [Fintype β] {A B : Matrix α β ℕ}
    (hA : A.IsLonesum) (hB : B.IsZeroOneValued)
    (hrow : B.rowSum = A.rowSum) (hcol : B.colSum = A.colSum) : B = A :=
  hA.2 B hB hrow hcol

/-- Existence-and-uniqueness characterization of `Matrix.IsLonesum`. -/
theorem isLonesum_iff_isZeroOneValued_and_existsUnique [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} :
    A.IsLonesum ↔
      A.IsZeroOneValued ∧
        ∃! B : Matrix α β ℕ,
          B.IsZeroOneValued ∧ B.rowSum = A.rowSum ∧ B.colSum = A.colSum := by
  refine ⟨fun hA ↦ ⟨hA.1, A, ⟨hA.1, rfl, rfl⟩, fun B ⟨hB, hr, hc⟩ ↦ hA.2 B hB hr hc⟩, ?_⟩
  rintro ⟨hA, B₀, hB₀, huniq⟩
  refine ⟨hA, fun B hB hr hc ↦ ?_⟩
  exact (huniq B ⟨hB, hr, hc⟩).trans (huniq A ⟨hA, rfl, rfl⟩).symm

/-- A matrix `A : Matrix α β ℕ` contains an *alternating `2 × 2` submatrix* if there exist distinct
rows `i₁ ≠ i₂` and distinct columns `j₁ ≠ j₂` on which `A` restricts to one of the two `2 × 2`
permutation matrices `![![1, 0], ![0, 1]]` or `![![0, 1], ![1, 0]]`. -/
@[expose]
def HasAlternatingTwoByTwo (A : Matrix α β ℕ) : Prop :=
  ∃ (i₁ i₂ : α) (j₁ j₂ : β), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    ((A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1) ∨
      (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0))

lemma hasAlternatingTwoByTwo_def (A : Matrix α β ℕ) :
    A.HasAlternatingTwoByTwo ↔
      ∃ (i₁ i₂ : α) (j₁ j₂ : β), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        ((A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1) ∨
          (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0)) :=
  Iff.rfl

/-- `A` contains an alternating `2 × 2` submatrix if and only if there exist rows `i₁, i₂` and
columns `j₁, j₂` with diagonal `1`s and off-diagonal `0`s (`i₁ ≠ i₂` and `j₁ ≠ j₂` are forced
automatically, and swapping `j₁, j₂` absorbs the anti-diagonal case). -/
theorem hasAlternatingTwoByTwo_iff_diag {A : Matrix α β ℕ} :
    A.HasAlternatingTwoByTwo ↔
      ∃ (i₁ i₂ : α) (j₁ j₂ : β),
        A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1 := by
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, _, _, ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩⟩
    · exact ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩
    · exact ⟨i₁, i₂, j₂, j₁, h12, h11, h22, h21⟩
  · rintro ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩
    have hi : i₁ ≠ i₂ := fun h ↦ by subst h; omega
    have hj : j₁ ≠ j₂ := fun h ↦ by subst h; omega
    exact ⟨i₁, i₂, j₁, j₂, hi, hj, Or.inl ⟨h11, h12, h21, h22⟩⟩

private lemma finTwoEmb_injective {γ : Type*} {x₁ x₂ : γ} (hne : x₁ ≠ x₂) :
    Function.Injective ![x₁, x₂] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab hne
  · exact absurd hab.symm hne
  · rfl

/-- `A` contains an alternating `2 × 2` submatrix if and only if some `2 × 2` submatrix along row
and column embeddings `Fin 2 ↪ α`, `Fin 2 ↪ β` equals `Matrix.of ![![1, 0], ![0, 1]]` or
`Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem hasAlternatingTwoByTwo_iff_embedding {A : Matrix α β ℕ} :
    A.HasAlternatingTwoByTwo ↔
      ∃ (e₁ : Fin 2 ↪ α) (e₂ : Fin 2 ↪ β),
        A.submatrix e₁ e₂ = Matrix.of ![![1, 0], ![0, 1]] ∨
          A.submatrix e₁ e₂ = Matrix.of ![![0, 1], ![1, 0]] := by
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, hi, hj, ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩⟩
    · exact ⟨⟨![i₁, i₂], finTwoEmb_injective hi⟩, ⟨![j₁, j₂], finTwoEmb_injective hj⟩,
        Or.inl (by ext u v; fin_cases u <;> fin_cases v <;> simp [h11, h12, h21, h22])⟩
    · exact ⟨⟨![i₁, i₂], finTwoEmb_injective hi⟩, ⟨![j₁, j₂], finTwoEmb_injective hj⟩,
        Or.inr (by ext u v; fin_cases u <;> fin_cases v <;> simp [h11, h12, h21, h22])⟩
  · rintro ⟨e₁, e₂, hsub | hsub⟩
    · exact ⟨e₁ 0, e₁ 1, e₂ 0, e₂ 1, e₁.injective.ne (by decide), e₂.injective.ne (by decide),
        Or.inl ⟨by simpa using congr_fun (congr_fun hsub 0) 0,
          by simpa using congr_fun (congr_fun hsub 0) 1,
          by simpa using congr_fun (congr_fun hsub 1) 0,
          by simpa using congr_fun (congr_fun hsub 1) 1⟩⟩
    · exact ⟨e₁ 0, e₁ 1, e₂ 0, e₂ 1, e₁.injective.ne (by decide), e₂.injective.ne (by decide),
        Or.inr ⟨by simpa using congr_fun (congr_fun hsub 0) 0,
          by simpa using congr_fun (congr_fun hsub 0) 1,
          by simpa using congr_fun (congr_fun hsub 1) 0,
          by simpa using congr_fun (congr_fun hsub 1) 1⟩⟩

end Definitions

/-! ### 2. Permanence, symmetries, and Ferrers matrices -/

section Permanence

variable {α β α' β' : Type*}

/-- Transposing a matrix preserves the existence of an alternating `2 × 2` submatrix. -/
theorem HasAlternatingTwoByTwo.transpose {A : Matrix α β ℕ}
    (h : A.HasAlternatingTwoByTwo) : Aᵀ.HasAlternatingTwoByTwo := by
  rw [hasAlternatingTwoByTwo_iff_diag] at h ⊢
  obtain ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩ := h
  exact ⟨j₁, j₂, i₁, i₂, h11, h21, h12, h22⟩

/-- `Aᵀ` contains an alternating `2 × 2` submatrix if and only if `A` does. -/
@[simp, grind =]
theorem hasAlternatingTwoByTwo_transpose_iff {A : Matrix α β ℕ} :
    Aᵀ.HasAlternatingTwoByTwo ↔ A.HasAlternatingTwoByTwo :=
  ⟨HasAlternatingTwoByTwo.transpose, HasAlternatingTwoByTwo.transpose⟩

/-- If `A.submatrix f g` contains an alternating `2 × 2` submatrix along arbitrary index maps
`f : α' → α` and `g : β' → β`, then so does `A`. -/
theorem HasAlternatingTwoByTwo.of_submatrix {A : Matrix α β ℕ} {f : α' → α} {g : β' → β}
    (h : (A.submatrix f g).HasAlternatingTwoByTwo) : A.HasAlternatingTwoByTwo := by
  rw [hasAlternatingTwoByTwo_iff_diag] at h ⊢
  obtain ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩ := h
  exact ⟨f i₁, f i₂, g j₁, g j₂, h11, h12, h21, h22⟩

/-- Reindexing rows and columns by equivalences preserves and reflects alternating `2 × 2`
submatrices. -/
theorem hasAlternatingTwoByTwo_submatrix_equiv_iff {A : Matrix α β ℕ}
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).HasAlternatingTwoByTwo ↔ A.HasAlternatingTwoByTwo :=
  ⟨HasAlternatingTwoByTwo.of_submatrix, fun h ↦ by
    have h' : ((A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm).HasAlternatingTwoByTwo := by
      simpa [submatrix_submatrix] using h
    exact h'.of_submatrix⟩

/-- `Matrix.reindex` preserves and reflects alternating `2 × 2` submatrices. -/
theorem hasAlternatingTwoByTwo_reindex_iff {A : Matrix α β ℕ}
    (e₁ : α ≃ α') (e₂ : β ≃ β') :
    (reindex e₁ e₂ A).HasAlternatingTwoByTwo ↔ A.HasAlternatingTwoByTwo :=
  hasAlternatingTwoByTwo_submatrix_equiv_iff e₁.symm e₂.symm

/-- The transpose of a lonesum matrix is lonesum. -/
theorem IsLonesum.transpose [Fintype α] [Fintype β] {A : Matrix α β ℕ}
    (hA : A.IsLonesum) : Aᵀ.IsLonesum := by
  refine ⟨fun i j ↦ hA.1 j i, fun B hB hrow hcol ↦ ?_⟩
  have hBT : Bᵀ.IsZeroOneValued := fun i j ↦ hB j i
  have hBT_eq : Bᵀ = A := hA.2 Bᵀ hBT
    (by simpa only [rowSum_transpose, colSum_transpose] using hcol)
    (by simpa only [rowSum_transpose, colSum_transpose] using hrow)
  simpa only [transpose_transpose] using congrArg Matrix.transpose hBT_eq

/-- `Aᵀ` is lonesum if and only if `A` is lonesum. -/
@[simp, grind =]
theorem isLonesum_transpose_iff [Fintype α] [Fintype β] {A : Matrix α β ℕ} :
    Aᵀ.IsLonesum ↔ A.IsLonesum :=
  ⟨IsLonesum.transpose, IsLonesum.transpose⟩

private theorem isLonesum_submatrix_equiv_of_isLonesum [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] {A : Matrix α β ℕ} (e₁ : α' ≃ α) (e₂ : β' ≃ β)
    (hA : A.IsLonesum) : (A.submatrix e₁ e₂).IsLonesum := by
  refine ⟨hA.1.submatrix e₁ e₂, fun B hB hrow hcol ↦ ?_⟩
  set B' : Matrix α β ℕ := B.submatrix e₁.symm e₂.symm
  have hB' : B'.IsZeroOneValued := hB.submatrix e₁.symm e₂.symm
  have hrow' : B'.rowSum = A.rowSum := by
    ext i
    have hi := congr_fun hrow (e₁.symm i)
    simpa [B', rowSum_submatrix_equiv] using hi
  have hcol' : B'.colSum = A.colSum := by
    ext j
    have hj := congr_fun hcol (e₂.symm j)
    simpa [B', colSum_submatrix_equiv] using hj
  have hBA : B' = A := hA.2 B' hB' hrow' hcol'
  ext i' j'
  simpa [B', submatrix_apply] using congr_fun (congr_fun hBA (e₁ i')) (e₂ j')

/-- Reindexing rows and columns by equivalences preserves and reflects the lonesum property. -/
theorem isLonesum_submatrix_equiv_iff [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {A : Matrix α β ℕ} (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).IsLonesum ↔ A.IsLonesum := by
  refine ⟨fun h ↦ ?_, isLonesum_submatrix_equiv_of_isLonesum e₁ e₂⟩
  simpa [submatrix_submatrix] using isLonesum_submatrix_equiv_of_isLonesum e₁.symm e₂.symm h

/-- `Matrix.reindex` preserves and reflects the lonesum property. -/
theorem isLonesum_reindex_iff [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {A : Matrix α β ℕ} (e₁ : α ≃ α') (e₂ : β ≃ β') :
    (reindex e₁ e₂ A).IsLonesum ↔ A.IsLonesum :=
  isLonesum_submatrix_equiv_iff e₁.symm e₂.symm

/-- Canonical bijection on subtypes of lonesum matrices induced by matrix transposition. -/
@[expose]
def lonesumTransposeEquiv [Fintype α] [Fintype β] :
    {A : Matrix α β ℕ // A.IsLonesum} ≃ {A : Matrix β α ℕ // A.IsLonesum} where
  toFun A := ⟨A.valᵀ, A.property.transpose⟩
  invFun A := ⟨A.valᵀ, A.property.transpose⟩
  left_inv A := Subtype.ext (transpose_transpose A.val)
  right_inv A := Subtype.ext (transpose_transpose A.val)

@[simp, grind =]
lemma coe_lonesumTransposeEquiv [Fintype α] [Fintype β]
    (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    (lonesumTransposeEquiv A : Matrix β α ℕ) = A.valᵀ := rfl

@[simp, grind =]
lemma coe_lonesumTransposeEquiv_symm [Fintype α] [Fintype β]
    (A : {A : Matrix β α ℕ // A.IsLonesum}) :
    (lonesumTransposeEquiv.symm A : Matrix α β ℕ) = A.valᵀ := rfl

/-- Canonical bijection on subtypes of lonesum matrices induced by row and column equivalences. -/
@[expose]
def lonesumSubmatrixEquiv [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    {A : Matrix α β ℕ // A.IsLonesum} ≃ {A : Matrix α' β' ℕ // A.IsLonesum} where
  toFun A := ⟨A.val.submatrix e₁ e₂, (isLonesum_submatrix_equiv_iff e₁ e₂).mpr A.property⟩
  invFun A := ⟨A.val.submatrix e₁.symm e₂.symm,
    (isLonesum_submatrix_equiv_iff e₁.symm e₂.symm).mpr A.property⟩
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp

@[simp, grind =]
lemma coe_lonesumSubmatrixEquiv [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    (lonesumSubmatrixEquiv e₁ e₂ A : Matrix α' β' ℕ) = A.val.submatrix e₁ e₂ := rfl

@[simp, grind =]
lemma coe_lonesumSubmatrixEquiv_symm [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : {A : Matrix α' β' ℕ // A.IsLonesum}) :
    ((lonesumSubmatrixEquiv e₁ e₂).symm A : Matrix α β ℕ) = A.val.submatrix e₁.symm e₂.symm := rfl

/-- No Ferrers matrix contains an alternating `2 × 2` submatrix. -/
theorem not_hasAlternatingTwoByTwo_ferrersMatrix (m : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    ¬ (ferrersMatrix m c).HasAlternatingTwoByTwo := by
  rw [hasAlternatingTwoByTwo_iff_diag]
  rintro ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩
  simp only [ferrersMatrix_apply, ite_eq_left_iff, not_lt, zero_ne_one, imp_false, not_le,
    ite_eq_right_iff, one_ne_zero] at h11 h12 h21 h22
  omega

/-- Every Ferrers matrix `ferrersMatrix m c` with `∀ j, c j ≤ m` is lonesum. -/
theorem isLonesum_ferrersMatrix (m : ℕ) {n : ℕ} (c : Fin n → ℕ) (hc : ∀ j, c j ≤ m) :
    (ferrersMatrix m c).IsLonesum := by
  refine ⟨isZeroOneValued_ferrersMatrix m c, fun B hB hrow hcol ↦ ?_⟩
  rw [rowSum_ferrersMatrix] at hrow
  rw [colSum_ferrersMatrix hc] at hcol
  exact eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple hB hrow hcol

end Permanence

/-! ### 3. Ryser's forbidden-submatrix theorem (1957) -/

section RyserTheorem

private lemma sum_univ_pair_erase {γ : Type*} [Fintype γ] [DecidableEq γ]
    {x₁ x₂ : γ} (hne : x₁ ≠ x₂) (f : γ → ℕ) :
    ∑ x : γ, f x = (∑ x ∈ (univ.erase x₁).erase x₂, f x) + f x₂ + f x₁ := by
  have h1 : ∑ x : γ, f x = (∑ x ∈ univ.erase x₁, f x) + f x₁ :=
    (sum_erase_add univ f (mem_univ x₁)).symm
  have h2 : ∑ x ∈ univ.erase x₁, f x = (∑ x ∈ (univ.erase x₁).erase x₂, f x) + f x₂ :=
    (sum_erase_add (univ.erase x₁) f (mem_erase.mpr ⟨hne.symm, mem_univ x₂⟩)).symm
  rw [h1, h2, add_assoc]

/-- Switching obstruction: no lonesum matrix contains an alternating `2 × 2` submatrix. -/
theorem IsLonesum.not_hasAlternatingTwoByTwo {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} (hA : A.IsLonesum) : ¬ A.HasAlternatingTwoByTwo := by
  classical
  rw [hasAlternatingTwoByTwo_iff_diag]
  rintro ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩
  have hi : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  have hj : j₁ ≠ j₂ := fun h ↦ by subst h; omega
  let B : Matrix α β ℕ := Matrix.of fun i j ↦
    if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 - A i j else A i j
  have hB01 : B.IsZeroOneValued := fun i j ↦ by
    simp only [B, of_apply]; split_ifs
    · rcases hA.1 i j with h | h <;> simp [h]
    · exact hA.1 i j
  have hBrow : B.rowSum = A.rowSum := by
    ext i; rw [rowSum_apply, rowSum_apply]
    by_cases hi' : i = i₁ ∨ i = i₂
    · rw [sum_univ_pair_erase hj (B i), sum_univ_pair_erase hj (A i)]
      have hr : ∑ j ∈ (univ.erase j₁).erase j₂, B i j = ∑ j ∈ (univ.erase j₁).erase j₂, A i j :=
        sum_congr rfl fun j hjm ↦ by
          simp [B, (mem_erase.mp (mem_erase.mp hjm).2).1, (mem_erase.mp hjm).1]
      rw [hr]; rcases hi' with rfl | rfl <;> simp [B, h11, h12, h21, h22]
    · exact sum_congr rfl fun j _ ↦ by simp [B, hi']
  have hBcol : B.colSum = A.colSum := by
    ext j; rw [colSum_apply, colSum_apply]
    by_cases hj' : j = j₁ ∨ j = j₂
    · rw [sum_univ_pair_erase hi (fun i ↦ B i j), sum_univ_pair_erase hi (fun i ↦ A i j)]
      have hr : ∑ i ∈ (univ.erase i₁).erase i₂, B i j = ∑ i ∈ (univ.erase i₁).erase i₂, A i j :=
        sum_congr rfl fun i him ↦ by
          simp [B, (mem_erase.mp (mem_erase.mp him).2).1, (mem_erase.mp him).1]
      rw [hr]; rcases hj' with rfl | rfl <;> simp [B, h11, h12, h21, h22]
    · exact sum_congr rfl fun i _ ↦ by simp [B, hj']
  have hcontra := congr_fun (congr_fun (hA.eq_of_rowSum_colSum hB01 hBrow hBcol) i₁) j₁
  simp [B, h11] at hcontra

private lemma card_filter_fin_lt_of_le {m k : ℕ} (hk : k ≤ m) :
    (univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  have hbij : (univ.filter fun i : Fin m ↦ i.val < k) = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

/-- **Ferrers normal form for alternating-free `{0, 1}`-matrices**: if
`A : Matrix (Fin m) (Fin n) ℕ` is `{0, 1}`-valued, has antitone (nonincreasing) row sums, and
contains no alternating `2 × 2` submatrix, then `A = ferrersMatrix m A.colSum`. -/
theorem eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (hrow : Antitone A.rowSum)
    (hno : ¬ A.HasAlternatingTwoByTwo) : A = ferrersMatrix m A.colSum := by
  have hcol_anti : ∀ j : Fin n, Antitone (fun i : Fin m ↦ A i j) := by
    intro j i₁ i₂ hle; by_contra hlt; push Not at hlt
    have hle1_1 : A i₁ j ≤ 1 := (isZeroOneValued_nat_iff_le_one A).mp hA i₁ j
    have hle1_2 : A i₂ j ≤ 1 := (isZeroOneValued_nat_iff_le_one A).mp hA i₂ j
    by_cases hex : ∃ k : Fin n, A i₂ k < A i₁ k
    · obtain ⟨k, hk⟩ := hex
      have hk1 : A i₁ k ≤ 1 := (isZeroOneValued_nat_iff_le_one A).mp hA i₁ k
      exact hno (hasAlternatingTwoByTwo_iff_diag.mpr ⟨i₁, i₂, k, j, by omega, by omega,
        by omega, by omega⟩)
    · push Not at hex
      have hlt' : A.rowSum i₁ < A.rowSum i₂ := sum_lt_sum (fun k _ ↦ hex k) ⟨j, mem_univ j, hlt⟩
      have hge' : A.rowSum i₂ ≤ A.rowSum i₁ := hrow hle
      omega
  ext i j; rw [ferrersMatrix_apply]
  rcases hA i j with hij0 | hij1
  · rw [hij0]; symm; rw [ite_eq_right_iff]; intro hlt
    have hle : A.colSum j ≤ i.val := (sum_le_sum (s := univ) (g := fun t : Fin m ↦
      if t.val < i.val then 1 else 0) fun t _ ↦ by
        split_ifs with hti
        · exact (isZeroOneValued_nat_iff_le_one A).mp hA t j
        · have h0 : A t j ≤ A i j := hcol_anti j (Fin.le_def.mpr (Nat.le_of_not_lt hti)); omega
      ).trans_eq ((sum_boole (s := univ) (p := fun t : Fin m ↦ t.val < i.val)).trans
        (card_filter_fin_lt_of_le (Nat.le_of_lt i.isLt)))
    omega
  · rw [hij1]; symm; rw [ite_eq_left_iff]; intro hge
    have hgt : i.val + 1 ≤ A.colSum j := ((card_filter_fin_lt_of_le i.isLt).symm.trans
      (sum_boole (s := univ) (p := fun t : Fin m ↦ t.val < i.val + 1)).symm).trans_le
      (sum_le_sum fun t _ ↦ by
        split_ifs with hti
        · have h1 : A i j ≤ A t j := hcol_anti j (Fin.le_def.mpr (Nat.le_of_lt_succ hti)); omega
        · exact Nat.zero_le _)
    omega

private lemma exists_reindex_conjugateTuple_of_not_hasAlternatingTwoByTwo
    {α β : Type*} [Finite α] [Finite β] {A : Matrix α β ℕ}
    (hA : A.IsZeroOneValued) (hno : ¬ A.HasAlternatingTwoByTwo) :
    ∃ (m n : ℕ) (eα : Fin m ≃ α) (eβ : Fin n ≃ β),
      (A.submatrix eα eβ).rowSum = conjugateTuple m (A.submatrix eα eβ).colSum := by
  cases nonempty_fintype α; cases nonempty_fintype β
  let eα₀ := (Fintype.equivFin α).symm; let eβ₀ := (Fintype.equivFin β).symm
  let A₀ := A.submatrix eα₀ eβ₀
  let eα := A₀.monotonePermRows.trans eα₀; let eβ := A₀.monotonePermCols.trans eβ₀
  refine ⟨Fintype.card α, Fintype.card β, eα, eβ, ?_⟩
  have hfer : A.submatrix eα eβ = ferrersMatrix (Fintype.card α) (A.submatrix eα eβ).colSum :=
    eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo (hA.submatrix eα eβ)
      A₀.isMonotoneLineSum_monotoneSubmatrix.1
      (fun h ↦ hno ((hasAlternatingTwoByTwo_submatrix_equiv_iff eα eβ).mp h))
  exact (congrArg Matrix.rowSum hfer).trans (rowSum_ferrersMatrix _ _)

/-- **Ryser's theorem (1957)**: a matrix `A : Matrix α β ℕ` on finite index types is lonesum if and
only if it is `{0, 1}`-valued and contains no alternating `2 × 2` submatrix. -/
theorem isLonesum_iff_not_hasAlternatingTwoByTwo {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} :
    A.IsLonesum ↔ A.IsZeroOneValued ∧ ¬ A.HasAlternatingTwoByTwo := by
  refine ⟨fun hA ↦ ⟨hA.isZeroOneValued, hA.not_hasAlternatingTwoByTwo⟩, ?_⟩
  rintro ⟨hA, hno⟩
  have hconj := exists_reindex_conjugateTuple_of_not_hasAlternatingTwoByTwo hA hno
  exact ⟨hA, fun B hB hrow hcol ↦
    (eq_of_isZeroOneValued_rowSum_colSum_conjugate hA hB hrow.symm hcol.symm hconj).symm⟩

/-- For a `{0, 1}`-valued matrix `A` on finite index types, `A` is lonesum if and only if `A`
contains no alternating `2 × 2` submatrix. -/
theorem IsZeroOneValued.isLonesum_iff {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} (hA : A.IsZeroOneValued) :
    A.IsLonesum ↔ ¬ A.HasAlternatingTwoByTwo := by
  rw [isLonesum_iff_not_hasAlternatingTwoByTwo, and_iff_right hA]

/-- **Conjugate-line-sum characterization of lonesum matrices**: `A : Matrix α β ℕ` is lonesum if
and only if `A` is `{0, 1}`-valued and admits row and column reindexings `Fin m ≃ α`, `Fin n ≃ β`
under which its row sums equal the conjugate tuple of its column sums. -/
theorem isLonesum_iff_exists_reindex_conjugateTuple {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℕ} :
    A.IsLonesum ↔
      A.IsZeroOneValued ∧
        ∃ (m n : ℕ) (eα : Fin m ≃ α) (eβ : Fin n ≃ β),
          (A.submatrix eα eβ).rowSum = conjugateTuple m (A.submatrix eα eβ).colSum := by
  refine ⟨fun hA ↦ ⟨hA.isZeroOneValued,
      exists_reindex_conjugateTuple_of_not_hasAlternatingTwoByTwo
        hA.isZeroOneValued hA.not_hasAlternatingTwoByTwo⟩, ?_⟩
  rintro ⟨hA, hconj⟩
  exact ⟨hA, fun B hB hrow hcol ↦
    (eq_of_isZeroOneValued_rowSum_colSum_conjugate hA hB hrow.symm hcol.symm hconj).symm⟩

/-- Hereditary closure: any submatrix `A.submatrix f g` of a lonesum matrix `A` along arbitrary
maps `f : α' → α`, `g : β' → β` between finite index types is again lonesum. -/
theorem IsLonesum.submatrix {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    {A : Matrix α β ℕ} (hA : A.IsLonesum) (f : α' → α) (g : β' → β) :
    (A.submatrix f g).IsLonesum := by
  rw [isLonesum_iff_not_hasAlternatingTwoByTwo] at hA ⊢
  exact ⟨hA.1.submatrix f g, fun h ↦ hA.2 h.of_submatrix⟩

end RyserTheorem

/-! ### 4. Decidability, finite subtype enumeration, and `2 × 2` classification -/

section EnumerationAndExamples

variable {α β : Type*}

/-- `Matrix.HasAlternatingTwoByTwo` is decidable on finite index types (with no `DecidableEq`
assumption on `α` or `β`). -/
instance decidableHasAlternatingTwoByTwo [Fintype α] [Fintype β] (A : Matrix α β ℕ) :
    Decidable A.HasAlternatingTwoByTwo :=
  @decidable_of_iff _ _ hasAlternatingTwoByTwo_iff_diag.symm <|
    @Fintype.decidableExistsFintype α _ (fun _ ↦ @Fintype.decidableExistsFintype α _
      (fun _ ↦ @Fintype.decidableExistsFintype β _
        (fun _ ↦ @Fintype.decidableExistsFintype β _ (fun _ ↦ inferInstance) _) _) _) _

/-- `Matrix.IsLonesum` is decidable on finite index types via Ryser's forbidden-submatrix
characterization (with no `DecidableEq` assumption on `α` or `β`). -/
instance decidableIsLonesum [Fintype α] [Fintype β] (A : Matrix α β ℕ) :
    Decidable A.IsLonesum :=
  decidable_of_iff (A.IsZeroOneValued ∧ ¬ A.HasAlternatingTwoByTwo)
    isLonesum_iff_not_hasAlternatingTwoByTwo.symm

/-- Canonical bijection between `{0, 1}`-valued `ℕ`-matrices and `Bool`-valued matrices. -/
@[expose]
def zeroOneMatrixEquivBool : {A : Matrix α β ℕ // A.IsZeroOneValued} ≃ Matrix α β Bool where
  toFun A := Matrix.of fun i j ↦ decide (A.val i j = 1)
  invFun B := ⟨Matrix.of fun i j ↦ if B i j then 1 else 0,
    fun i j ↦ by simp only [of_apply]; by_cases h : B i j <;> simp [h]⟩
  left_inv A := by
    ext i j
    rcases A.property i j with h | h <;> simp [h]
  right_inv B := by
    ext i j
    by_cases h : B i j <;> simp [h]

@[simp, grind =]
lemma zeroOneMatrixEquivBool_apply (A : {A : Matrix α β ℕ // A.IsZeroOneValued}) (i : α) (j : β) :
    zeroOneMatrixEquivBool A i j = decide (A.val i j = 1) := rfl

@[simp, grind =]
lemma coe_zeroOneMatrixEquivBool_symm (B : Matrix α β Bool) (i : α) (j : β) :
    (zeroOneMatrixEquivBool.symm B : Matrix α β ℕ) i j = if B i j then 1 else 0 := rfl

/-- The subtype of `{0, 1}`-valued matrices on finite index types is finite. -/
instance instFiniteSubtypeIsZeroOneValued [Finite α] [Finite β] :
    Finite {A : Matrix α β ℕ // A.IsZeroOneValued} :=
  Finite.of_equiv (Matrix α β Bool) zeroOneMatrixEquivBool.symm

/-- Noncomputable `Fintype` structure on `{0, 1}`-valued `ℕ`-matrices over finite index types. -/
noncomputable instance instFintypeSubtypeIsZeroOneValued [Fintype α] [Fintype β] :
    Fintype {A : Matrix α β ℕ // A.IsZeroOneValued} := by
  classical
  exact Fintype.ofEquiv (Matrix α β Bool) zeroOneMatrixEquivBool.symm

/-- There are `2 ^ (|α| * |β|)` `{0, 1}`-valued `ℕ`-matrices on `α × β`. -/
theorem card_isZeroOneValued [Fintype α] [Fintype β] :
    Fintype.card {A : Matrix α β ℕ // A.IsZeroOneValued} =
      2 ^ (Fintype.card α * Fintype.card β) := by
  classical
  rw [Fintype.card_congr zeroOneMatrixEquivBool]
  change Fintype.card (α → β → Bool) = 2 ^ (Fintype.card α * Fintype.card β)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ← pow_mul, mul_comm]

/-- Canonical embedding of lonesum matrices into `{0, 1}`-valued matrices. -/
@[expose]
def lonesumToZeroOneEmb [Fintype α] [Fintype β] :
    {A : Matrix α β ℕ // A.IsLonesum} ↪ {A : Matrix α β ℕ // A.IsZeroOneValued} where
  toFun A := ⟨A.val, A.property.isZeroOneValued⟩
  inj' _ _ h := Subtype.ext (by simpa using congrArg Subtype.val h)

@[simp, grind =]
lemma coe_lonesumToZeroOneEmb [Fintype α] [Fintype β]
    (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    (lonesumToZeroOneEmb A : Matrix α β ℕ) = A.val := rfl

/-- Canonical bijection between lonesum matrices and alternating-free `{0, 1}`-valued matrices. -/
@[expose]
def lonesumEquivZeroOneSubtype [Fintype α] [Fintype β] :
    {A : Matrix α β ℕ // A.IsLonesum} ≃
      {A : {A : Matrix α β ℕ // A.IsZeroOneValued} // ¬ A.val.HasAlternatingTwoByTwo} where
  toFun A := ⟨⟨A.val, A.property.isZeroOneValued⟩, A.property.not_hasAlternatingTwoByTwo⟩
  invFun A := ⟨A.val.val, A.val.property.isLonesum_iff.mpr A.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma coe_lonesumEquivZeroOneSubtype [Fintype α] [Fintype β]
    (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    ((lonesumEquivZeroOneSubtype A).val : Matrix α β ℕ) = A.val := rfl

@[simp, grind =]
lemma coe_lonesumEquivZeroOneSubtype_symm [Fintype α] [Fintype β]
    (A : {A : {A : Matrix α β ℕ // A.IsZeroOneValued} // ¬ A.val.HasAlternatingTwoByTwo}) :
    (lonesumEquivZeroOneSubtype.symm A : Matrix α β ℕ) = A.val.val := rfl

/-- Noncomputable `Fintype` structure on the subtype of lonesum matrices over `[Fintype α]` and
`[Fintype β]`. -/
noncomputable instance instFintypeSubtypeIsLonesum [Fintype α] [Fintype β] :
    Fintype {A : Matrix α β ℕ // A.IsLonesum} := by
  classical
  exact Fintype.ofEquiv
    {A : {A : Matrix α β ℕ // A.IsZeroOneValued} // ¬ A.val.HasAlternatingTwoByTwo}
    lonesumEquivZeroOneSubtype.symm

/-- The subtype of lonesum matrices on finite index types is finite. -/
instance instFiniteSubtypeIsLonesum [Fintype α] [Fintype β] :
    Finite {A : Matrix α β ℕ // A.IsLonesum} :=
  Finite.of_injective lonesumToZeroOneEmb lonesumToZeroOneEmb.injective

/-- The number of lonesum matrices on `α × β` is at most `2 ^ (|α| * |β|)`. -/
theorem card_isLonesum_le [Fintype α] [Fintype β] :
    Fintype.card {A : Matrix α β ℕ // A.IsLonesum} ≤
      2 ^ (Fintype.card α * Fintype.card β) := by
  rw [← card_isZeroOneValued]
  exact Fintype.card_le_of_embedding lonesumToZeroOneEmb

/-- Explicit `2 × 2` classification: a matrix `A : Matrix (Fin 2) (Fin 2) ℕ` is lonesum if and only
if it is `{0, 1}`-valued and is neither `Matrix.of ![![1, 0], ![0, 1]]` nor
`Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem isLonesum_fin2_iff {A : Matrix (Fin 2) (Fin 2) ℕ} :
    A.IsLonesum ↔
      A.IsZeroOneValued ∧
        A ≠ Matrix.of ![![1, 0], ![0, 1]] ∧
        A ≠ Matrix.of ![![0, 1], ![1, 0]] := by
  rw [isLonesum_iff_not_hasAlternatingTwoByTwo]
  refine and_congr_right fun _ ↦ ?_
  have halt : A.HasAlternatingTwoByTwo ↔
      A = Matrix.of ![![1, 0], ![0, 1]] ∨ A = Matrix.of ![![0, 1], ![1, 0]] := by
    rw [hasAlternatingTwoByTwo_iff_diag]
    constructor
    · rintro ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩
      have hi : i₁ ≠ i₂ := fun h ↦ by subst h; omega
      have hj : j₁ ≠ j₂ := fun h ↦ by subst h; omega
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals try contradiction
      · left; ext u v; fin_cases u <;> fin_cases v <;> simp_all
      · right; ext u v; fin_cases u <;> fin_cases v <;> simp_all
      · right; ext u v; fin_cases u <;> fin_cases v <;> simp_all
      · left; ext u v; fin_cases u <;> fin_cases v <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, 1, 0, 1, rfl, rfl, rfl, rfl⟩
      · exact ⟨0, 1, 1, 0, rfl, rfl, rfl, rfl⟩
  rw [halt, not_or]

/-- On `Fin 2 × Fin 2`, the staircase matrix `Matrix.of ![![1, 1], ![1, 0]]` is lonesum. -/
theorem isLonesum_staircase_fin2 :
    (Matrix.of ![![1, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℕ).IsLonesum := by
  rw [isLonesum_fin2_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_, ?_⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp at h01
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00

/-- On `Fin 2 × Fin 2`, the `2 × 2` identity matrix `Matrix.of ![![1, 0], ![0, 1]]` is
`{0, 1}`-valued and not lonesum. -/
theorem isZeroOneValued_and_not_isLonesum_id_fin2 :
    (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ).IsZeroOneValued ∧
      ¬ (Matrix.of ![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ).IsLonesum := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  rw [isLonesum_fin2_iff]
  rintro ⟨_, hne, _⟩
  exact hne rfl

/-- On `Fin 2 × Fin 2`, the `2 × 2` anti-diagonal permutation matrix
`Matrix.of ![![0, 1], ![1, 0]]` is `{0, 1}`-valued and not lonesum. -/
theorem isZeroOneValued_and_not_isLonesum_antiDiag_fin2 :
    (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℕ).IsZeroOneValued ∧
      ¬ (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℕ).IsLonesum := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  rw [isLonesum_fin2_iff]
  rintro ⟨_, _, hne⟩
  exact hne rfl

/-- Exact enumeration on `Fin 2 × Fin 2`: there are `2 ^ 4 - 2 = 14` lonesum matrices of
size `2 × 2`. -/
theorem card_isLonesum_fin2 :
    Fintype.card {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsLonesum} = 14 := by
  classical
  let u₁ : {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsZeroOneValued} :=
    ⟨Matrix.of ![![1, 0], ![0, 1]], isZeroOneValued_and_not_isLonesum_id_fin2.1⟩
  let u₂ : {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsZeroOneValued} :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], isZeroOneValued_and_not_isLonesum_antiDiag_fin2.1⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ by
    simpa [u₁, u₂] using congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
  have heq : {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsLonesum} ≃
      {u : {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsZeroOneValued} // u ≠ u₁ ∧ u ≠ u₂} :=
    ⟨fun A ↦ ⟨⟨A.val, A.property.1⟩, fun h ↦ (isLonesum_fin2_iff.mp A.property).2.1
        (congrArg Subtype.val h),
        fun h ↦ (isLonesum_fin2_iff.mp A.property).2.2 (congrArg Subtype.val h)⟩,
      fun u ↦ ⟨u.val.val, isLonesum_fin2_iff.mpr ⟨u.val.property, fun h ↦ u.property.1
          (Subtype.ext h),
        fun h ↦ u.property.2 (Subtype.ext h)⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_subtype,
    show (univ.filter fun u : {A : Matrix (Fin 2) (Fin 2) ℕ // A.IsZeroOneValued} ↦
      u ≠ u₁ ∧ u ≠ u₂) = univ \ {u₁, u₂} by ext; simp [not_or],
    card_sdiff_of_subset (subset_univ _), card_univ, card_isZeroOneValued, Fintype.card_fin,
    card_pair hu_ne]
  rfl

end EnumerationAndExamples

/-! ### 5. Brewbaker's lonesum matrix enumeration formula -/

section BrewbakerEnumeration

private abbrev PointedSurj (γ : Type*) (j : ℕ) : Type _ :=
  {f : Option γ → Fin (j + 1) // Function.Surjective f ∧ f none = 0}

private def pointedSurjEquiv (γ : Type*) (j : ℕ) :
    Fin (j + 1) × PointedSurj γ j ≃ {h : Option γ → Fin (j + 1) // Function.Surjective h} where
  toFun p := ⟨Equiv.swap 0 p.1 ∘ p.2.val, (Equiv.swap 0 p.1).surjective.comp p.2.property.1⟩
  invFun h := ⟨h.val none, ⟨Equiv.swap 0 (h.val none) ∘ h.val,
    (Equiv.swap 0 (h.val none)).surjective.comp h.property, by simp⟩⟩
  left_inv p := by
    have hc : Equiv.swap 0 p.1 (p.2.val none) = p.1 := by simp [p.2.property.2]
    exact Prod.ext hc (Subtype.ext (funext fun x ↦ by simp [Function.comp_apply, hc]))
  right_inv h := Subtype.ext (funext fun x ↦ by simp)

private lemma card_pointedSurj (γ : Type*) [Fintype γ] (j : ℕ) [Fintype (PointedSurj γ j)] :
    Fintype.card (PointedSurj γ j) =
      j.factorial * (Fintype.card γ + 1).stirlingSecond (j + 1) := by
  classical
  have h := Fintype.card_congr (pointedSurjEquiv γ j)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_surjective, Fintype.card_option,
    Fintype.card_fin, Nat.factorial_succ, mul_assoc] at h
  exact Nat.mul_left_cancel (Nat.succ_pos j) h

private def staircaseMatrix {α β : Type*} (j : ℕ)
    (f : Option α → Fin (j + 1)) (g : Option β → Fin (j + 1)) : Matrix α β ℕ :=
  Matrix.of fun a b ↦ if j + 1 ≤ (f (some a)).val + (g (some b)).val then 1 else 0

private lemma isLonesum_staircaseMatrix {α β : Type*} [Fintype α] [Fintype β] (j : ℕ)
    (f : Option α → Fin (j + 1)) (g : Option β → Fin (j + 1)) :
    (staircaseMatrix j f g).IsLonesum := by
  rw [isLonesum_iff_not_hasAlternatingTwoByTwo]
  refine ⟨fun a b ↦ by simp only [staircaseMatrix, of_apply]; split_ifs <;> simp, ?_⟩
  rw [hasAlternatingTwoByTwo_iff_diag]; rintro ⟨a₁, a₂, b₁, b₂, h11, h12, h21, h22⟩
  simp only [staircaseMatrix, of_apply, ite_eq_left_iff, not_le, zero_ne_one, imp_false, not_lt,
    ite_eq_right_iff, one_ne_zero] at h11 h12 h21 h22; omega

private lemma staircase_le_iff {α β : Type*} {j : ℕ} {f : Option α → Fin (j + 1)}
    {g : Option β → Fin (j + 1)} (hf0 : f none = 0) (hg : Function.Surjective g)
    (hg0 : g none = 0) (x₁ x₂ : Option α) :
    f x₁ ≤ f x₂ ↔ ∀ b : β,
      x₁.elim 0 (staircaseMatrix j f g · b) ≤ x₂.elim 0 (staircaseMatrix j f g · b) := by
  have hext (x : Option α) (b : β) : x.elim 0 (staircaseMatrix j f g · b) =
      if j + 1 ≤ (f x).val + (g (some b)).val then 1 else 0 := by
    cases x with | none => have := (g (some b)).isLt; simp [hf0]; omega | some a => rfl
  simp_rw [hext, Fin.le_def]; refine ⟨fun h b ↦ by split_ifs <;> omega, fun h ↦ ?_⟩
  by_contra hlt; obtain ⟨y, hy⟩ := hg ⟨j + 1 - (f x₁).val, by have := (f x₂).isLt; omega⟩
  have hyval : (g y).val = j + 1 - (f x₁).val := congrArg Fin.val hy
  have hx1 := (f x₁).isLt
  cases y with
  | none => simp [hg0] at hyval; omega
  | some b => have hspec := h b; split_ifs at hspec <;> omega

private lemma eq_of_surjective_fin_le_iff {X : Type*} {m₁ m₂ : ℕ} {f₁ : X → Fin m₁}
    {f₂ : X → Fin m₂} (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂)
    (hle : ∀ x y, f₁ x ≤ f₁ y ↔ f₂ x ≤ f₂ y) : m₁ = m₂ ∧ ∀ x, (f₁ x).val = (f₂ x).val := by
  let s₁ := Function.surjInv hf₁; let s₂ := Function.surjInv hf₂
  have hs₁ (u : Fin m₁) : f₁ (s₁ u) = u := Function.surjInv_eq hf₁ u
  have hs₂ (v : Fin m₂) : f₂ (s₂ v) = v := Function.surjInv_eq hf₂ v
  have heq (x y : X) : f₁ x = f₁ y ↔ f₂ x = f₂ y := by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  let e : Fin m₁ ≃o Fin m₂ :=
    { toFun := fun u ↦ f₂ (s₁ u), invFun := fun v ↦ f₁ (s₂ v)
      left_inv := fun u ↦ ((heq _ _).mpr (hs₂ (f₂ (s₁ u)))).trans (hs₁ u)
      right_inv := fun v ↦ ((heq _ _).mp (hs₁ (f₁ (s₂ v)))).trans (hs₂ v)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change f₂ (s₁ u₁) ≤ f₂ (s₁ u₂) ↔ u₁ ≤ u₂; rw [← hle, hs₁, hs₁] }
  refine ⟨by simpa using Fintype.card_congr e.toEquiv, fun x ↦ ?_⟩
  have hx : f₂ x = e (f₁ x) := (heq x (s₁ (f₁ x))).mp (hs₁ (f₁ x)).symm
  exact (congrArg Fin.val hx).trans (Fin.coe_orderIso_apply e (f₁ x)) |>.symm

private lemma exists_staircase_of_isLonesum {α β : Type*} [Fintype α] [Fintype β]
    (A : {A : Matrix α β ℕ // A.IsLonesum}) :
    ∃ p : Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
        PointedSurj α j.val × PointedSurj β j.val,
      staircaseMatrix p.1.val p.2.1.val p.2.2.val = A.val := by
  classical
  obtain ⟨hA01, hno⟩ := isLonesum_iff_not_hasAlternatingTwoByTwo.mp A.property
  let rowOpt : Option α → Finset β := fun x ↦ x.elim ∅ fun a ↦ univ.filter fun b ↦ A.val a b = 1
  let R₀ : Finset (Finset β) := univ.image rowOpt
  have hmem (x : Option α) : rowOpt x ∈ R₀ := mem_image_of_mem _ (mem_univ x)
  have hchain {S₁ S₂ : Finset β} (h₁ : S₁ ∈ R₀) (h₂ : S₂ ∈ R₀) : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
    obtain ⟨x₁, -, rfl⟩ := mem_image.mp h₁; obtain ⟨x₂, -, rfl⟩ := mem_image.mp h₂
    cases x₁ with
    | none => exact Or.inl (empty_subset _)
    | some a₁ => cases x₂ with
      | none => exact Or.inr (empty_subset _)
      | some a₂ =>
        by_contra h; push Not at h
        obtain ⟨b₁, hb₁, hb₁'⟩ := not_subset.mp h.1; obtain ⟨b₂, hb₂, hb₂'⟩ := not_subset.mp h.2
        simp only [rowOpt, Option.elim_some, mem_filter, mem_univ, true_and] at hb₁ hb₁' hb₂ hb₂'
        exact hno (hasAlternatingTwoByTwo_iff_diag.mpr ⟨a₁, a₂, b₁, b₂, hb₁,
          (hA01 a₁ b₂).resolve_right hb₂', (hA01 a₂ b₁).resolve_right hb₁', hb₂⟩)
  let j₀ : ℕ := #R₀ - 1
  have hR₀_card : #R₀ = j₀ + 1 :=
    (Nat.sub_add_cancel (card_pos.mpr ⟨rowOpt none, hmem none⟩)).symm
  let rk (S : Finset β) : ℕ := #(R₀.filter fun T ↦ T ⊂ S)
  have hrk_add {S : Finset β} (hS : S ∈ R₀) : rk S + #(R₀.filter fun T ↦ S ⊆ T) = j₀ + 1 := by
    have hcomp : R₀.filter (fun T ↦ ¬ T ⊂ S) = R₀.filter (fun T ↦ S ⊆ T) := by
      ext T; simp only [mem_filter]; refine ⟨fun ⟨hT, hn⟩ ↦ ⟨hT, ?_⟩,
        fun ⟨hT, hST⟩ ↦ ⟨hT, not_ssubset_of_subset hST⟩⟩
      rcases hchain hT hS with hTS | hST
      · exact if hEq : T = S then hEq ▸ Subset.rfl else absurd (ssubset_of_subset_of_ne hTS hEq) hn
      · exact hST
    simpa [rk, hcomp, hR₀_card] using card_filter_add_card_filter_not (s := R₀) (fun T ↦ T ⊂ S)
  have hrk_lt_succ {S : Finset β} (hS : S ∈ R₀) : rk S < j₀ + 1 := by
    have hpos : 0 < #(R₀.filter fun T ↦ S ⊆ T) :=
      card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, Subset.refl S⟩⟩
    have := hrk_add hS; omega
  have hrk_ssub {S₁ S₂ : Finset β} (h₁ : S₁ ∈ R₀) (hss : S₁ ⊂ S₂) : rk S₁ < rk S₂ :=
    card_lt_card (ssubset_iff_of_subset (fun T hT ↦ mem_filter.mpr
      ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.trans hss⟩) |>.mpr
      ⟨S₁, mem_filter.mpr ⟨h₁, hss⟩, fun h ↦ ssubset_irrefl S₁ (mem_filter.mp h).2⟩)
  have hrk_le {S₁ S₂ : Finset β} (h₁ : S₁ ∈ R₀) (h₂ : S₂ ∈ R₀) : S₁ ⊆ S₂ ↔ rk S₁ ≤ rk S₂ :=
    ⟨fun h ↦ if hEq : S₁ = S₂ then hEq ▸ le_rfl
      else (hrk_ssub h₁ (ssubset_of_subset_of_ne h hEq)).le, fun h ↦ by
        rcases hchain h₁ h₂ with h12 | h21
        · exact h12
        · exact if hEq : S₂ = S₁ then hEq ▸ Subset.rfl
            else absurd (hrk_ssub h₂ (ssubset_of_subset_of_ne h21 hEq)) (not_lt_of_ge h)⟩
  have hrk_img : R₀.image rk = range (j₀ + 1) := eq_of_subset_of_card_le
    (fun _ hk ↦ by obtain ⟨S, hS, rfl⟩ := mem_image.mp hk; exact mem_range.mpr (hrk_lt_succ hS))
    (by rw [card_range, card_image_of_injOn fun S₁ h₁ S₂ h₂ he ↦
          Subset.antisymm ((hrk_le h₁ h₂).mpr he.le) ((hrk_le h₂ h₁).mpr he.ge), hR₀_card])
  let f : Option α → Fin (j₀ + 1) := fun x ↦ ⟨rk (rowOpt x), hrk_lt_succ (hmem x)⟩
  have hf0 : f none = 0 :=
    Fin.ext (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ ↦ not_ssubset_empty _))
  have hf : Function.Surjective f := fun w ↦ by
    obtain ⟨S, hS, hSw⟩ := mem_image.mp (hrk_img ▸ mem_range.mpr w.isLt)
    obtain ⟨x, -, rfl⟩ := mem_image.mp hS; exact ⟨x, Fin.ext hSw⟩
  have hv_lt (b : β) : #(R₀.filter fun T ↦ b ∈ T) < j₀ + 1 := by
    have h1 := card_le_card (s := R₀.filter fun T ↦ b ∈ T) (t := R₀.erase (rowOpt none))
      fun T hT ↦ mem_erase.mpr
        ⟨fun h0 ↦ by have hb := (mem_filter.mp hT).2; rw [h0] at hb; exact notMem_empty b hb,
          (mem_filter.mp hT).1⟩
    have h2 := (card_erase_add_one (hmem none)).trans hR₀_card; omega
  let g : Option β → Fin (j₀ + 1) := fun y ↦ y.elim 0 fun b ↦ ⟨#(R₀.filter fun T ↦ b ∈ T), hv_lt b⟩
  have hg : Function.Surjective g := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨none, rfl⟩
    · have hw1 : 1 ≤ w.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)
      obtain ⟨Sk, hSk, hrk_k⟩ := mem_image.mp
        (hrk_img ▸ mem_range.mpr (by omega : j₀ + 1 - w.val < j₀ + 1))
      obtain ⟨S', hS', hrk'⟩ := mem_image.mp
        (hrk_img ▸ mem_range.mpr (by omega : j₀ - w.val < j₀ + 1))
      obtain ⟨b, hbk, hbk'⟩ := not_subset.mp fun h ↦ by have := (hrk_le hSk hS').mp h; omega
      have hfilt : R₀.filter (fun T ↦ b ∈ T) = R₀.filter (fun T ↦ Sk ⊆ T) := by
        ext T; simp only [mem_filter]
        exact ⟨fun ⟨hT, hbT⟩ ↦ ⟨hT, (hrk_le hSk hT).mpr (by
          by_contra hlt; exact hbk' (((hrk_le hT hS').mpr (by omega)) hbT))⟩,
          fun ⟨hT, hsub⟩ ↦ ⟨hT, hsub hbk⟩⟩
      refine ⟨some b, Fin.ext ?_⟩
      simp only [g, Option.elim_some, hfilt]; have := hrk_add hSk; have := w.isLt; omega
  have hj₀ : j₀ < min (Fintype.card α) (Fintype.card β) + 1 := by
    have hα := Fintype.card_le_of_surjective f hf; have hβ := Fintype.card_le_of_surjective g hg
    simp only [Fintype.card_fin, Fintype.card_option] at hα hβ; omega
  have hg0 : g none = 0 := rfl
  refine ⟨⟨⟨j₀, hj₀⟩, ⟨f, hf, hf0⟩, ⟨g, hg, hg0⟩⟩, ?_⟩
  ext a b
  change (if j₀ + 1 ≤ rk (rowOpt (some a)) + #(R₀.filter fun T ↦ b ∈ T) then 1 else 0) = A.val a b
  have hSa : rowOpt (some a) ∈ R₀ := hmem (some a)
  have hadd := hrk_add hSa
  rcases hA01 a b with hab0 | hab1
  · have hnot : b ∉ rowOpt (some a) := by simp [rowOpt, hab0]
    have h1 := card_le_card (s := R₀.filter fun T ↦ b ∈ T)
      (t := (R₀.filter fun T ↦ rowOpt (some a) ⊆ T).erase (rowOpt (some a))) fun T hT ↦
        mem_erase.mpr ⟨fun e ↦ hnot (e ▸ (mem_filter.mp hT).2), mem_filter.mpr
          ⟨(mem_filter.mp hT).1, (hchain hSa (mem_filter.mp hT).1).resolve_right
            fun hTS ↦ hnot (hTS (mem_filter.mp hT).2)⟩⟩
    have h2 : #((R₀.filter fun T ↦ rowOpt (some a) ⊆ T).erase (rowOpt (some a))) + 1 =
        #(R₀.filter fun T ↦ rowOpt (some a) ⊆ T) :=
      card_erase_add_one (mem_filter.mpr ⟨hSa, Subset.refl _⟩)
    rw [hab0]; split_ifs <;> omega
  · have hin : b ∈ rowOpt (some a) := by simp [rowOpt, hab1]
    have hge := card_le_card (s := R₀.filter fun T ↦ rowOpt (some a) ⊆ T)
      (t := R₀.filter fun T ↦ b ∈ T) fun T hT ↦
        mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2 hin⟩
    rw [hab1]; split_ifs <;> omega

/-- **Brewbaker's theorem**: the number of lonesum matrices in `Matrix α β ℕ` on finite index types
`α` and `β` equals
`∑ j ∈ range (min |α| |β| + 1), (j!) ^ 2 * S(|α| + 1, j + 1) * S(|β| + 1, j + 1)`, where `S`
denotes the Stirling numbers of the second kind. -/
theorem card_isLonesum {α β : Type*} [Fintype α] [Fintype β] :
    Fintype.card {A : Matrix α β ℕ // A.IsLonesum} =
      ∑ j ∈ range (min (Fintype.card α) (Fintype.card β) + 1),
        j.factorial ^ 2 * (Fintype.card α + 1).stirlingSecond (j + 1) *
          (Fintype.card β + 1).stirlingSecond (j + 1) := by
  classical
  let Φ : (Σ j : Fin (min (Fintype.card α) (Fintype.card β) + 1),
      PointedSurj α j.val × PointedSurj β j.val) → {A : Matrix α β ℕ // A.IsLonesum} :=
    fun ⟨j, f, g⟩ ↦ ⟨staircaseMatrix j.val f.val g.val, isLonesum_staircaseMatrix j.val f.val g.val⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨j₁, f₁, g₁⟩ ⟨j₂, f₂, g₂⟩ hEq
    have hM : staircaseMatrix j₁.val f₁.val g₁.val = staircaseMatrix j₂.val f₂.val g₂.val :=
      congrArg Subtype.val hEq
    have hMT : staircaseMatrix j₁.val g₁.val f₁.val = staircaseMatrix j₂.val g₂.val f₂.val := by
      ext b a; simpa [staircaseMatrix, add_comm] using congr_fun (congr_fun hM a) b
    obtain ⟨hm, hf_eq⟩ := eq_of_surjective_fin_le_iff f₁.property.1 f₂.property.1 fun x y ↦ by
      rw [staircase_le_iff f₁.property.2 g₁.property.1 g₁.property.2, staircase_le_iff
          f₂.property.2 g₂.property.1 g₂.property.2, hM]
    obtain ⟨_, hg_eq⟩ := eq_of_surjective_fin_le_iff g₁.property.1 g₂.property.1 fun x y ↦ by
      rw [staircase_le_iff g₁.property.2 f₁.property.1 f₁.property.2, staircase_le_iff
          g₂.property.2 f₂.property.1 f₂.property.2, hMT]
    cases Fin.ext (by omega : j₁.val = j₂.val)
    exact congrArg (Sigma.mk j₁) (Prod.ext (Subtype.ext (funext fun x ↦ Fin.ext (hf_eq x)))
      (Subtype.ext (funext fun y ↦ Fin.ext (hg_eq y))))
  have hsurj : Function.Surjective Φ := fun A ↦
    let ⟨p, hp⟩ := exists_staircase_of_isLonesum A; ⟨p, Subtype.ext hp⟩
  rw [← Fintype.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_pointedSurj]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    j.factorial * (Fintype.card α + 1).stirlingSecond (j + 1) *
      (j.factorial * (Fintype.card β + 1).stirlingSecond (j + 1)))]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The number of `k × n` lonesum matrices on `Fin k × Fin n`. -/
@[expose]
noncomputable def lonesumCount (k n : ℕ) : ℕ :=
  Fintype.card {A : Matrix (Fin k) (Fin n) ℕ // A.IsLonesum}

/-- Definitional unfolding of `Matrix.lonesumCount`. -/
lemma lonesumCount_def (k n : ℕ) :
    lonesumCount k n = Fintype.card {A : Matrix (Fin k) (Fin n) ℕ // A.IsLonesum} := rfl

/-- **Brewbaker's formula on `Fin k × Fin n`**: `lonesumCount k n` equals
`∑ j ∈ range (min k n + 1), (j!) ^ 2 * S(k + 1, j + 1) * S(n + 1, j + 1)`. -/
theorem lonesumCount_eq_sum_stirlingSecond (k n : ℕ) :
    lonesumCount k n =
      ∑ j ∈ range (min k n + 1),
        j.factorial ^ 2 * (k + 1).stirlingSecond (j + 1) * (n + 1).stirlingSecond (j + 1) := by
  simp [lonesumCount_def, card_isLonesum]

/-- Symmetry of `Matrix.lonesumCount` under exchanging row and column dimensions. -/
theorem lonesumCount_comm (k n : ℕ) : lonesumCount k n = lonesumCount n k :=
  Fintype.card_congr lonesumTransposeEquiv

/-- There is a unique `0 × n` lonesum matrix (the empty matrix). -/
@[simp, grind =]
theorem lonesumCount_zero_left (n : ℕ) : lonesumCount 0 n = 1 := by
  simp [lonesumCount_eq_sum_stirlingSecond, Nat.stirlingSecond_one_right]

/-- There is a unique `k × 0` lonesum matrix (the empty matrix). -/
@[simp, grind =]
theorem lonesumCount_zero_right (k : ℕ) : lonesumCount k 0 = 1 := by
  rw [lonesumCount_comm, lonesumCount_zero_left]

/-- Every `{0, 1}`-valued `1 × n` matrix is lonesum, giving `2 ^ n` lonesum matrices of size
`1 × n`. -/
theorem lonesumCount_one_left (n : ℕ) : lonesumCount 1 n = 2 ^ n := by
  have heq : {A : Matrix (Fin 1) (Fin n) ℕ // A.IsLonesum} ≃
      {A : Matrix (Fin 1) (Fin n) ℕ // A.IsZeroOneValued} :=
    ⟨fun A ↦ ⟨A.val, A.property.1⟩, fun A ↦ ⟨A.val, A.property.isLonesum_iff.mpr fun ⟨i₁, i₂, _,
        _, hi, _⟩ ↦
      hi (Subsingleton.elim i₁ i₂)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa [lonesumCount_def, card_isZeroOneValued] using Fintype.card_congr heq

/-- There are `14` lonesum matrices of size `2 × 2`. -/
theorem lonesumCount_two_two : lonesumCount 2 2 = 14 := by
  rw [lonesumCount_eq_sum_stirlingSecond]; decide

/-- There are `230` lonesum matrices of size `3 × 3`. -/
theorem lonesumCount_three_three : lonesumCount 3 3 = 230 := by
  rw [lonesumCount_eq_sum_stirlingSecond]; decide

end BrewbakerEnumeration

end Matrix
