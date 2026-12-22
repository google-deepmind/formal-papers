module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Combinatorics.StructuralDecomposition.SudokuCount
import PaperLib.Combinatorics.StructuralDecomposition.SudokuPartitions
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sudoku Matrix Enumeration and the Felgenhauer--Jarvis Theorem

This module develops (under standard Lean axioms) structural enumeration theory for $n^2 \times n^2$
Sudoku matrices
over canonical `Matrix` carriers with symbols in `Fin (n ^ 2)`, proves exact (Lean with standard
axioms) counts for
$n = 0, 1, 2$ together with sharpness witnesses, and proves the canonical Felgenhauer--Jarvis
$9 \times 9$ Sudoku enumeration theorem along with its exact symmetry-factored and normalized
consequences.

## Main declarations

* `Matrix.sudokuBlockEquiv`, `Matrix.IsSudokuMatrix`, `Matrix.IsSudokuMatrixFinSq`,
  `Matrix.sudokuMatrixFinset`, `Matrix.sudokuMatrixFinSqFinset`,
  `Matrix.sudokuFinSqToProdEquiv`,
  `Matrix.card_sudokuMatrixFinSqFinset_eq_card_sudokuMatrixFinset`
* `Matrix.IsTopLeftNormalizedSudokuFinSq`, `Matrix.topLeftNormalizedSudokuFinSqFinset`,
  `Matrix.sudokuSymbolRelabel`, `Matrix.topLeftBlockPerm`, `Matrix.sudokuTopLeftNormEquiv`,
  `Matrix.card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized`,
  `Matrix.factorial_sq_dvd_card_sudokuMatrixFinSqFinset`,
  `Matrix.card_topLeftNormalizedSudokuFinSqFinset_eq_div`
* `Matrix.cyclicSudokuMatrix`, `Matrix.isSudokuMatrix_cyclicSudokuMatrix`,
  `Matrix.topLeftNormalizedSudokuFinSqFinset_nonempty`,
  `Matrix.factorial_sq_le_card_sudokuMatrixFinSqFinset`,
  `Matrix.le_card_sudokuMatrixFinSqFinset_three`,
  `Matrix.card_sudokuMatrixFinSqFinset_le_pow_factorial`
* `Matrix.card_sudokuMatrixFinSqFinset_zero`, `Matrix.card_sudokuMatrixFinSqFinset_one`,
  `Matrix.card_topLeftNormalizedSudokuFinSqFinset_two`,
  `Matrix.card_sudokuMatrixFinSqFinset_two`,
  `Matrix.exists_isTopLeftNormalizedSudokuFinSq_two`,
  `Matrix.exists_isSudokuMatrixFinSq_not_isTopLeftNormalized_two`,
  `Matrix.factorial_four_lt_card_sudokuMatrixFinSqFinset_two`,
  `Matrix.exists_row_col_injective_not_isSudokuMatrixFinSq_two`
* `Matrix.card_sudokuMatrixFinSqFinset_three`,
  `Matrix.card_sudokuMatrixFinSqFinset_three_factored`,
  `Matrix.card_sudokuMatrixFinset_three`,
  `Matrix.card_topLeftNormalizedSudokuFinSqFinset_three`,
  `Matrix.card_topLeftNormalizedSudokuFinSqFinset_three_factored`,
  `Matrix.card_sudokuMatrixFinSqFinset_three_div_factorial_nine`
-/

@[expose] public section

namespace Matrix

section SudokuMatrices

/-- Canonical contiguous block bijection $\phi_n : \mathrm{Fin}\,n \times \mathrm{Fin}\,n \simeq
\mathrm{Fin}(n^2)$ sending $(k, i)$ to $i + n \cdot k$. -/
def sudokuBlockEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq n).symm)

/-- Unfolded definition of `Matrix.sudokuBlockEquiv`. -/
lemma sudokuBlockEquiv_def (n : ℕ) :
    sudokuBlockEquiv n = finProdFinEquiv.trans (finCongr (sq n).symm) :=
  rfl

@[simp, grind =]
lemma sudokuBlockEquiv_apply_val (n : ℕ) (p : Fin n × Fin n) :
    (sudokuBlockEquiv n p).val = p.2.val + n * p.1.val := by
  simp [sudokuBlockEquiv]

/-- A product-indexed $n^2 \times n^2$ matrix over `Fin (n ^ 2)` is a Sudoku matrix if every row,
every column, and every $n \times n$ sub-block $(k, l)$ is injective. -/
def IsSudokuMatrix {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) : Prop :=
  (∀ r, Function.Injective (M r)) ∧
    (∀ c, Function.Injective fun r ↦ M r c) ∧
    (∀ k l : Fin n, Function.Injective fun p : Fin n × Fin n ↦ M (k, p.1) (l, p.2))

/-- Definitional characterization of `Matrix.IsSudokuMatrix`. -/
lemma isSudokuMatrix_iff {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} :
    M.IsSudokuMatrix ↔
      (∀ r, Function.Injective (M r)) ∧
        (∀ c, Function.Injective fun r ↦ M r c) ∧
        (∀ k l : Fin n, Function.Injective fun p : Fin n × Fin n ↦ M (k, p.1) (l, p.2)) :=
  Iff.rfl

/-- Every row of a product-indexed Sudoku matrix is injective. -/
lemma IsSudokuMatrix.row_injective {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} (hM : M.IsSudokuMatrix)
    (r : Fin n × Fin n) : Function.Injective (M r) :=
  hM.1 r

/-- Every column of a product-indexed Sudoku matrix is injective. -/
lemma IsSudokuMatrix.col_injective {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} (hM : M.IsSudokuMatrix)
    (c : Fin n × Fin n) : Function.Injective (fun r ↦ M r c) :=
  hM.2.1 c

/-- Every $n \times n$ sub-block of a product-indexed Sudoku matrix is injective. -/
lemma IsSudokuMatrix.subblock_injective {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} (hM : M.IsSudokuMatrix)
    (k l : Fin n) : Function.Injective (fun p : Fin n × Fin n ↦ M (k, p.1) (l, p.2)) :=
  hM.2.2 k l

/-- `Matrix.IsSudokuMatrix` is decidable for every block order $n$. -/
instance decidableIsSudokuMatrix {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) :
    Decidable M.IsSudokuMatrix :=
  decidable_of_iff
    ((∀ r c₁ c₂, M r c₁ = M r c₂ → c₁ = c₂) ∧
      (∀ c r₁ r₂, M r₁ c = M r₂ c → r₁ = r₂) ∧
      (∀ k l (p₁ p₂ : Fin n × Fin n),
        M (k, p₁.1) (l, p₁.2) = M (k, p₂.1) (l, p₂.2) → p₁ = p₂))
    isSudokuMatrix_iff.symm

/-- A flat $n^2 \times n^2$ matrix over `Fin (n ^ 2)` is a Sudoku matrix if its pullback along
`Matrix.sudokuBlockEquiv` satisfies `Matrix.IsSudokuMatrix`. -/
def IsSudokuMatrixFinSq {n : ℕ}
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) : Prop :=
  (M.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSudokuMatrix

/-- Definitional characterization of `Matrix.IsSudokuMatrixFinSq` via pullback along
`Matrix.sudokuBlockEquiv`. -/
lemma isSudokuMatrixFinSq_def {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M.IsSudokuMatrixFinSq ↔
      (M.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSudokuMatrix :=
  Iff.rfl

@[simp, grind =]
lemma isSudokuMatrix_submatrix_sudokuBlockEquiv_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    (M.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n)).IsSudokuMatrix ↔
      M.IsSudokuMatrixFinSq :=
  Iff.rfl

/-- Reindexing a product-indexed matrix along `Matrix.sudokuBlockEquiv` preserves the Sudoku
property. -/
lemma isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} :
    (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) M).IsSudokuMatrixFinSq ↔
      M.IsSudokuMatrix := by
  rw [isSudokuMatrixFinSq_def]
  have hsub : (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) M).submatrix
      (sudokuBlockEquiv n) (sudokuBlockEquiv n) = M := by
    ext r c
    simp
  rw [hsub]

/-- Direct row, column, and contiguous $n \times n$ sub-block injectivity characterization of
`Matrix.IsSudokuMatrixFinSq`. -/
lemma isSudokuMatrixFinSq_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M.IsSudokuMatrixFinSq ↔
      (∀ r, Function.Injective (M r)) ∧
        (∀ c, Function.Injective fun r ↦ M r c) ∧
        (∀ k l : Fin n, Function.Injective fun p : Fin n × Fin n ↦
          M (sudokuBlockEquiv n (k, p.1)) (sudokuBlockEquiv n (l, p.2))) := by
  rw [isSudokuMatrixFinSq_def, isSudokuMatrix_iff]
  constructor
  · rintro ⟨hr, hc, hblk⟩
    refine ⟨fun r c₁ c₂ h ↦ ?_, fun c r₁ r₂ h ↦ ?_, hblk⟩
    · obtain ⟨p, rfl⟩ := (sudokuBlockEquiv n).surjective r
      obtain ⟨q₁, rfl⟩ := (sudokuBlockEquiv n).surjective c₁
      obtain ⟨q₂, rfl⟩ := (sudokuBlockEquiv n).surjective c₂
      exact congrArg (sudokuBlockEquiv n) (hr p h)
    · obtain ⟨q, rfl⟩ := (sudokuBlockEquiv n).surjective c
      obtain ⟨p₁, rfl⟩ := (sudokuBlockEquiv n).surjective r₁
      obtain ⟨p₂, rfl⟩ := (sudokuBlockEquiv n).surjective r₂
      exact congrArg (sudokuBlockEquiv n) (hc q h)
  · rintro ⟨hr, hc, hblk⟩
    refine ⟨fun p q₁ q₂ h ↦ (sudokuBlockEquiv n).injective (hr _ h),
      fun q p₁ p₂ h ↦ (sudokuBlockEquiv n).injective (hc _ h), hblk⟩

/-- Every row of a flat Sudoku matrix is injective. -/
lemma IsSudokuMatrixFinSq.row_injective {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq)
    (r : Fin (n ^ 2)) : Function.Injective (M r) :=
  (isSudokuMatrixFinSq_iff.mp hM).1 r

/-- Every column of a flat Sudoku matrix is injective. -/
lemma IsSudokuMatrixFinSq.col_injective {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq)
    (c : Fin (n ^ 2)) : Function.Injective (fun r ↦ M r c) :=
  (isSudokuMatrixFinSq_iff.mp hM).2.1 c

/-- Every contiguous $n \times n$ sub-block of a flat Sudoku matrix is injective. -/
lemma IsSudokuMatrixFinSq.subblock_injective {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq)
    (k l : Fin n) :
    Function.Injective fun p : Fin n × Fin n ↦
      M (sudokuBlockEquiv n (k, p.1)) (sudokuBlockEquiv n (l, p.2)) :=
  (isSudokuMatrixFinSq_iff.mp hM).2.2 k l

/-- `Matrix.IsSudokuMatrixFinSq` is decidable for every block order $n$. -/
instance decidableIsSudokuMatrixFinSq {n : ℕ}
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    Decidable M.IsSudokuMatrixFinSq :=
  decidable_of_iff _ isSudokuMatrixFinSq_def.symm

/-- Finite set of all product-indexed $n^2 \times n^2$ Sudoku matrices over `Fin (n ^ 2)`. -/
@[irreducible]
def sudokuMatrixFinset (n : ℕ) :
    Finset (Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) :=
  Finset.univ.filter IsSudokuMatrix

@[simp, grind =]
lemma mem_sudokuMatrixFinset_iff {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))} :
    M ∈ sudokuMatrixFinset n ↔ M.IsSudokuMatrix := by
  unfold sudokuMatrixFinset
  simp

/-- Finite set of all flat $n^2 \times n^2$ Sudoku matrices over `Fin (n ^ 2)`. -/
@[irreducible]
def sudokuMatrixFinSqFinset (n : ℕ) :
    Finset (Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :=
  Finset.univ.filter IsSudokuMatrixFinSq

@[simp, grind =]
lemma mem_sudokuMatrixFinSqFinset_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M ∈ sudokuMatrixFinSqFinset n ↔ M.IsSudokuMatrixFinSq := by
  unfold sudokuMatrixFinSqFinset
  simp

/-- Canonical bijection reindexing flat $n^2 \times n^2$ Sudoku matrices to product-indexed
Sudoku matrices along `Matrix.sudokuBlockEquiv`. -/
def sudokuFinSqToProdEquiv (n : ℕ) :
    {M // M ∈ sudokuMatrixFinSqFinset n} ≃ {M // M ∈ sudokuMatrixFinset n} where
  toFun M :=
    ⟨M.val.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n),
      mem_sudokuMatrixFinset_iff.mpr
        (isSudokuMatrix_submatrix_sudokuBlockEquiv_iff.mpr
          (mem_sudokuMatrixFinSqFinset_iff.mp M.property))⟩
  invFun M :=
    ⟨reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) M.val,
      mem_sudokuMatrixFinSqFinset_iff.mpr
        (isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr
          (mem_sudokuMatrixFinset_iff.mp M.property))⟩
  left_inv M := Subtype.ext (by ext r c; simp)
  right_inv M := Subtype.ext (by ext r c; simp)

@[simp, grind =]
lemma sudokuFinSqToProdEquiv_apply_coe {n : ℕ} (M : {M // M ∈ sudokuMatrixFinSqFinset n}) :
    ((sudokuFinSqToProdEquiv n M : {M // M ∈ sudokuMatrixFinset n}) :
      Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2))) =
      M.val.submatrix (sudokuBlockEquiv n) (sudokuBlockEquiv n) :=
  rfl

@[simp, grind =]
lemma sudokuFinSqToProdEquiv_symm_apply_coe {n : ℕ} (M : {M // M ∈ sudokuMatrixFinset n}) :
    (((sudokuFinSqToProdEquiv n).symm M : {M // M ∈ sudokuMatrixFinSqFinset n}) :
      Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) =
      reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) M.val :=
  rfl

/-- For every block order $n \in \mathbb{N}$, the number of flat $n^2 \times n^2$ Sudoku matrices
equals the number of product-indexed Sudoku matrices of block order $n$. -/
theorem card_sudokuMatrixFinSqFinset_eq_card_sudokuMatrixFinset (n : ℕ) :
    (sudokuMatrixFinSqFinset n).card = (sudokuMatrixFinset n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (sudokuFinSqToProdEquiv n)

end SudokuMatrices

section TopLeftNormalization

/-- A flat $n^2 \times n^2$ matrix $M$ over `Fin (n ^ 2)` is a top-left-normalized Sudoku matrix
if it satisfies `Matrix.IsSudokuMatrixFinSq` and, whenever $0 < n$, its top-left $n \times n$
sub-block $(0, 0)$ enumerates `Fin (n ^ 2)` in canonical `Matrix.sudokuBlockEquiv` order. -/
def IsTopLeftNormalizedSudokuFinSq {n : ℕ}
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) : Prop :=
  M.IsSudokuMatrixFinSq ∧
    ∀ (hn : 0 < n) (i j : Fin n),
      M (sudokuBlockEquiv n (⟨0, hn⟩, i)) (sudokuBlockEquiv n (⟨0, hn⟩, j)) =
        sudokuBlockEquiv n (i, j)

/-- Definitional characterization of `Matrix.IsTopLeftNormalizedSudokuFinSq`. -/
lemma isTopLeftNormalizedSudokuFinSq_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M.IsTopLeftNormalizedSudokuFinSq ↔
      M.IsSudokuMatrixFinSq ∧
        ∀ (hn : 0 < n) (i j : Fin n),
          M (sudokuBlockEquiv n (⟨0, hn⟩, i)) (sudokuBlockEquiv n (⟨0, hn⟩, j)) =
            sudokuBlockEquiv n (i, j) :=
  Iff.rfl

/-- Every top-left-normalized flat Sudoku matrix is a flat Sudoku matrix. -/
lemma IsTopLeftNormalizedSudokuFinSq.isSudokuMatrixFinSq {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))}
    (hM : M.IsTopLeftNormalizedSudokuFinSq) : M.IsSudokuMatrixFinSq :=
  hM.1

/-- For positive block order `[NeZero n]`, `Matrix.IsTopLeftNormalizedSudokuFinSq` expresses the
top-left normalization clause directly at `0 : Fin n`. -/
theorem isTopLeftNormalizedSudokuFinSq_iff_zero {n : ℕ} [NeZero n]
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M.IsTopLeftNormalizedSudokuFinSq ↔
      M.IsSudokuMatrixFinSq ∧
        ∀ i j : Fin n,
          M (sudokuBlockEquiv n (0, i)) (sudokuBlockEquiv n (0, j)) =
            sudokuBlockEquiv n (i, j) :=
  ⟨fun ⟨hM, hnorm⟩ ↦ ⟨hM, hnorm (NeZero.pos n)⟩,
    fun ⟨hM, hnorm⟩ ↦ ⟨hM, fun _ ↦ hnorm⟩⟩

/-- `Matrix.IsTopLeftNormalizedSudokuFinSq` is decidable for every block order $n$. -/
instance decidableIsTopLeftNormalizedSudokuFinSq {n : ℕ}
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    Decidable M.IsTopLeftNormalizedSudokuFinSq :=
  if hn : 0 < n then
    decidable_of_iff
      (M.IsSudokuMatrixFinSq ∧
        ∀ i j : Fin n,
          M (sudokuBlockEquiv n (⟨0, hn⟩, i)) (sudokuBlockEquiv n (⟨0, hn⟩, j)) =
            sudokuBlockEquiv n (i, j))
      ⟨fun ⟨hM, h⟩ ↦ ⟨hM, fun _ i j ↦ h i j⟩, fun ⟨hM, h⟩ ↦ ⟨hM, h hn⟩⟩
  else
    decidable_of_iff M.IsSudokuMatrixFinSq
      ⟨fun hM ↦ ⟨hM, fun hn' ↦ absurd hn' hn⟩, fun h ↦ h.1⟩

/-- Finite set of all top-left-normalized flat $n^2 \times n^2$ Sudoku matrices. -/
@[irreducible]
def topLeftNormalizedSudokuFinSqFinset (n : ℕ) :
    Finset (Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :=
  (sudokuMatrixFinSqFinset n).filter IsTopLeftNormalizedSudokuFinSq

@[simp, grind =]
lemma mem_topLeftNormalizedSudokuFinSqFinset_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    M ∈ topLeftNormalizedSudokuFinSqFinset n ↔ M.IsTopLeftNormalizedSudokuFinSq := by
  unfold topLeftNormalizedSudokuFinSqFinset
  rw [Finset.mem_filter, mem_sudokuMatrixFinSqFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Symbol relabeling of a flat $n^2 \times n^2$ matrix over `Fin (n ^ 2)` by a symbol
permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n^2))$. -/
def sudokuSymbolRelabel {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2)) :=
  M.map σ

/-- Definitional identity for `Matrix.sudokuSymbolRelabel`. -/
lemma sudokuSymbolRelabel_def {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    sudokuSymbolRelabel σ M = M.map σ :=
  rfl

@[simp, grind =]
lemma sudokuSymbolRelabel_apply {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) (r c : Fin (n ^ 2)) :
    sudokuSymbolRelabel σ M r c = σ (M r c) :=
  rfl

@[simp, grind =]
lemma sudokuSymbolRelabel_one {n : ℕ}
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    sudokuSymbolRelabel (1 : Equiv.Perm (Fin (n ^ 2))) M = M := by
  ext r c
  simp

/-- Symbol relabeling defines a left multiplicative action of $\mathrm{Perm}(\mathrm{Fin}(n^2))$
on flat $n^2 \times n^2$ matrices. -/
lemma sudokuSymbolRelabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    sudokuSymbolRelabel (σ * τ) M = sudokuSymbolRelabel σ (sudokuSymbolRelabel τ M) := by
  ext r c
  simp

@[simp, grind =]
lemma sudokuSymbolRelabel_self_inv {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    sudokuSymbolRelabel σ (sudokuSymbolRelabel σ⁻¹ M) = M := by
  rw [← sudokuSymbolRelabel_mul, mul_inv_cancel, sudokuSymbolRelabel_one]

@[simp, grind =]
lemma sudokuSymbolRelabel_inv_self {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) :
    sudokuSymbolRelabel σ⁻¹ (sudokuSymbolRelabel σ M) = M := by
  rw [← sudokuSymbolRelabel_mul, inv_mul_cancel, sudokuSymbolRelabel_one]

/-- Permuting the symbols of a flat Sudoku matrix $M$ along any $\sigma \in
\mathrm{Perm}(\mathrm{Fin}(n^2))$ preserves the Sudoku property. -/
theorem IsSudokuMatrixFinSq.sudokuSymbolRelabel {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq)
    (σ : Equiv.Perm (Fin (n ^ 2))) :
    (Matrix.sudokuSymbolRelabel σ M).IsSudokuMatrixFinSq := by
  rw [isSudokuMatrixFinSq_iff] at hM ⊢
  rcases hM with ⟨hr, hc, hblk⟩
  exact ⟨fun r c₁ c₂ h ↦ hr r (σ.injective h),
    fun c r₁ r₂ h ↦ hc c (σ.injective h),
    fun k l p₁ p₂ h ↦ hblk k l (σ.injective h)⟩

@[simp, grind =]
theorem isSudokuMatrixFinSq_sudokuSymbolRelabel_iff {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} :
    (sudokuSymbolRelabel σ M).IsSudokuMatrixFinSq ↔ M.IsSudokuMatrixFinSq :=
  ⟨fun h ↦ by
    have h' := h.sudokuSymbolRelabel σ⁻¹
    rwa [sudokuSymbolRelabel_inv_self] at h',
    fun h ↦ h.sudokuSymbolRelabel σ⟩

/-- Canonical symbol permutation $\sigma_M \in \mathrm{Perm}(\mathrm{Fin}(n^2))$ induced by the
top-left $n \times n$ sub-block of a flat Sudoku matrix $M$ (and $1$ when $n = 0$). -/
noncomputable def topLeftBlockPerm {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq) :
    Equiv.Perm (Fin (n ^ 2)) :=
  if hn : 0 < n then
    Equiv.ofBijective
      (fun s : Fin (n ^ 2) ↦
        let p := (sudokuBlockEquiv n).symm s
        M (sudokuBlockEquiv n (⟨0, hn⟩, p.1)) (sudokuBlockEquiv n (⟨0, hn⟩, p.2)))
      (Finite.injective_iff_bijective.mp fun _ _ heq ↦
        (sudokuBlockEquiv n).symm.injective (hM.subblock_injective ⟨0, hn⟩ ⟨0, hn⟩ heq))
  else
    1

/-- For $0 < n$, `Matrix.topLeftBlockPerm` maps `sudokuBlockEquiv n (i, j)` to the $(i, j)$-entry
of the top-left $n \times n$ sub-block of $M$. -/
lemma topLeftBlockPerm_apply {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq)
    (hn : 0 < n) (i j : Fin n) :
    topLeftBlockPerm hM (sudokuBlockEquiv n (i, j)) =
      M (sudokuBlockEquiv n (⟨0, hn⟩, i)) (sudokuBlockEquiv n (⟨0, hn⟩, j)) := by
  simp [topLeftBlockPerm, hn]

/-- Symbol-relabeling $M$ by $\sigma$ left-multiplies `Matrix.topLeftBlockPerm` by $\sigma$. -/
lemma topLeftBlockPerm_sudokuSymbolRelabel_eq_mul {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq) :
    topLeftBlockPerm (hM.sudokuSymbolRelabel σ) = σ * topLeftBlockPerm hM := by
  ext s
  by_cases hn : 0 < n
  · obtain ⟨⟨i, j⟩, rfl⟩ := (sudokuBlockEquiv n).surjective s
    rw [topLeftBlockPerm_apply (hM.sudokuSymbolRelabel σ) hn i j,
      Equiv.Perm.mul_apply, topLeftBlockPerm_apply hM hn i j, sudokuSymbolRelabel_apply]
  · have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 s

/-- The top-left block permutation of a flat Sudoku matrix $M$ is $1$ if and only if $M$ is
top-left-normalized. -/
theorem topLeftBlockPerm_eq_one_iff {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq) :
    topLeftBlockPerm hM = 1 ↔ M.IsTopLeftNormalizedSudokuFinSq := by
  rw [isTopLeftNormalizedSudokuFinSq_iff]
  refine ⟨fun h1 ↦ ⟨hM, fun hn i j ↦ ?_⟩, fun ⟨_, hnorm⟩ ↦ ?_⟩
  · have h := topLeftBlockPerm_apply hM hn i j
    rw [h1, Equiv.Perm.one_apply] at h
    exact h.symm
  · ext s
    by_cases hn : 0 < n
    · obtain ⟨⟨i, j⟩, rfl⟩ := (sudokuBlockEquiv n).surjective s
      rw [topLeftBlockPerm_apply hM hn i j, hnorm hn i j, Equiv.Perm.one_apply]
    · simp [topLeftBlockPerm, hn]

/-- Symbol-relabeling any flat Sudoku matrix $M$ by `(Matrix.topLeftBlockPerm hM)⁻¹` produces a
top-left-normalized flat Sudoku matrix. -/
lemma isTopLeftNormalized_sudokuSymbolRelabel_inv_topLeftBlockPerm {n : ℕ}
    {M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))} (hM : M.IsSudokuMatrixFinSq) :
    (sudokuSymbolRelabel (topLeftBlockPerm hM)⁻¹ M).IsTopLeftNormalizedSudokuFinSq := by
  rw [← topLeftBlockPerm_eq_one_iff (hM.sudokuSymbolRelabel _),
    topLeftBlockPerm_sudokuSymbolRelabel_eq_mul _ hM, inv_mul_cancel]

/-- Recovering the symbol permutation from a relabeled top-left-normalized Sudoku matrix. -/
lemma topLeftBlockPerm_sudokuSymbolRelabel {n : ℕ} (σ : Equiv.Perm (Fin (n ^ 2)))
    {N : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))}
    (hN : N.IsTopLeftNormalizedSudokuFinSq) :
    topLeftBlockPerm (hN.isSudokuMatrixFinSq.sudokuSymbolRelabel σ) = σ := by
  rw [topLeftBlockPerm_sudokuSymbolRelabel_eq_mul σ hN.isSudokuMatrixFinSq,
    (topLeftBlockPerm_eq_one_iff hN.isSudokuMatrixFinSq).mpr hN, mul_one]

/-- Explicit symbol-relabeling bijection between pairs $(\sigma, N)$—consisting of a symbol
permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n^2))$ and a top-left-normalized flat Sudoku
matrix $N$—and all flat $n^2 \times n^2$ Sudoku matrices. -/
noncomputable def sudokuTopLeftNormEquiv (n : ℕ) :
    Equiv.Perm (Fin (n ^ 2)) × {M // M ∈ topLeftNormalizedSudokuFinSqFinset n} ≃
      {M // M ∈ sudokuMatrixFinSqFinset n} where
  toFun p :=
    ⟨sudokuSymbolRelabel p.1 p.2.val,
      mem_sudokuMatrixFinSqFinset_iff.mpr
        ((mem_topLeftNormalizedSudokuFinSqFinset_iff.mp
          p.2.property).isSudokuMatrixFinSq.sudokuSymbolRelabel p.1)⟩
  invFun M :=
    let hM := mem_sudokuMatrixFinSqFinset_iff.mp M.property
    (topLeftBlockPerm hM,
      ⟨sudokuSymbolRelabel (topLeftBlockPerm hM)⁻¹ M.val,
        mem_topLeftNormalizedSudokuFinSqFinset_iff.mpr
          (isTopLeftNormalized_sudokuSymbolRelabel_inv_topLeftBlockPerm hM)⟩)
  left_inv p := by
    rcases p with ⟨σ, ⟨N, hNmem⟩⟩
    have hperm := topLeftBlockPerm_sudokuSymbolRelabel σ
      (mem_topLeftNormalizedSudokuFinSqFinset_iff.mp hNmem)
    refine Prod.ext hperm (Subtype.ext ?_)
    dsimp only
    rw [hperm, sudokuSymbolRelabel_inv_self]
  right_inv M := Subtype.ext (sudokuSymbolRelabel_self_inv _ M.val)

@[simp, grind =]
lemma sudokuTopLeftNormEquiv_apply_coe {n : ℕ}
    (p : Equiv.Perm (Fin (n ^ 2)) × {M // M ∈ topLeftNormalizedSudokuFinSqFinset n}) :
    ((sudokuTopLeftNormEquiv n p : {M // M ∈ sudokuMatrixFinSqFinset n}) :
      Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) =
      sudokuSymbolRelabel p.1 p.2.val :=
  rfl

@[simp, grind =]
lemma sudokuTopLeftNormEquiv_symm_apply_fst {n : ℕ}
    (M : {M // M ∈ sudokuMatrixFinSqFinset n}) :
    ((sudokuTopLeftNormEquiv n).symm M).1 =
      topLeftBlockPerm (mem_sudokuMatrixFinSqFinset_iff.mp M.property) :=
  rfl

@[simp, grind =]
lemma sudokuTopLeftNormEquiv_symm_apply_snd_coe {n : ℕ}
    (M : {M // M ∈ sudokuMatrixFinSqFinset n}) :
    (((sudokuTopLeftNormEquiv n).symm M).2 :
      Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))) =
      sudokuSymbolRelabel (topLeftBlockPerm
          (mem_sudokuMatrixFinSqFinset_iff.mp M.property))⁻¹ M.val :=
  rfl

/-- Unconditional factorization of the total Sudoku matrix count for every $n \in \mathbb{N}$:
the number of flat $n^2 \times n^2$ Sudoku matrices equals $(n^2)!$ times the number of
top-left-normalized flat $n^2 \times n^2$ Sudoku matrices. -/
theorem card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized (n : ℕ) :
    (sudokuMatrixFinSqFinset n).card =
      (n ^ 2).factorial * (topLeftNormalizedSudokuFinSqFinset n).card := by
  have h := Fintype.card_congr (sudokuTopLeftNormEquiv n)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe] at h
  exact h.symm

/-- For every block order $n \in \mathbb{N}$, $(n^2)!$ divides the number of flat $n^2 \times n^2$
Sudoku matrices. -/
theorem factorial_sq_dvd_card_sudokuMatrixFinSqFinset (n : ℕ) :
    (n ^ 2).factorial ∣ (sudokuMatrixFinSqFinset n).card :=
  ⟨(topLeftNormalizedSudokuFinSqFinset n).card,
    card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized n⟩

/-- For every block order $n \in \mathbb{N}$, the number of top-left-normalized flat
$n^2 \times n^2$ Sudoku matrices equals `(sudokuMatrixFinSqFinset n).card / (n ^ 2).factorial`. -/
theorem card_topLeftNormalizedSudokuFinSqFinset_eq_div (n : ℕ) :
    (topLeftNormalizedSudokuFinSqFinset n).card =
      (sudokuMatrixFinSqFinset n).card / (n ^ 2).factorial := by
  rw [card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized,
    Nat.mul_div_right _ (Nat.factorial_pos (n ^ 2))]

end TopLeftNormalization

section CyclicSudokuAndBounds

private lemma mod_add_left_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hmod : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := fun x hx ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod b hb, hmod c hc] at h
  split_ifs at h <;> omega

private lemma mod_add_right_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact mod_add_left_cancel hc ha hb h

/-- Canonical cyclic product-indexed $n^2 \times n^2$ Sudoku matrix with $((k, i), (l, j))$-entry
$\phi_n((i + l) \bmod n, (k + j) \bmod n)$. -/
def cyclicSudokuMatrix (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (Fin (n ^ 2)) :=
  Matrix.of fun r c ↦
    let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt
    sudokuBlockEquiv n
      (⟨(r.2.val + c.1.val) % n, Nat.mod_lt _ hn⟩,
       ⟨(r.1.val + c.2.val) % n, Nat.mod_lt _ hn⟩)

@[simp, grind =]
lemma cyclicSudokuMatrix_apply (n : ℕ) (r c : Fin n × Fin n) :
    cyclicSudokuMatrix n r c =
      sudokuBlockEquiv n
        (⟨(r.2.val + c.1.val) % n,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt)⟩,
         ⟨(r.1.val + c.2.val) % n,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt)⟩) :=
  rfl

/-- For every block order $n \in \mathbb{N}$, `Matrix.cyclicSudokuMatrix` $n$ is a valid
product-indexed Sudoku matrix. -/
theorem isSudokuMatrix_cyclicSudokuMatrix (n : ℕ) :
    (cyclicSudokuMatrix n).IsSudokuMatrix := by
  rw [isSudokuMatrix_iff]
  refine ⟨fun ⟨k, i⟩ ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ h ↦ ?_,
    fun ⟨l, j⟩ ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h ↦ ?_,
    fun k l ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ ?_⟩
  · have hp := (sudokuBlockEquiv n).injective h
    exact Prod.ext
      (Fin.ext (mod_add_left_cancel i.isLt l₁.isLt l₂.isLt (congrArg (fun p ↦ p.1.val) hp)))
      (Fin.ext (mod_add_left_cancel k.isLt j₁.isLt j₂.isLt (congrArg (fun p ↦ p.2.val) hp)))
  · have hp := (sudokuBlockEquiv n).injective h
    exact Prod.ext
      (Fin.ext (mod_add_right_cancel k₁.isLt k₂.isLt j.isLt (congrArg (fun p ↦ p.2.val) hp)))
      (Fin.ext (mod_add_right_cancel i₁.isLt i₂.isLt l.isLt (congrArg (fun p ↦ p.1.val) hp)))
  · have hp := (sudokuBlockEquiv n).injective h
    exact Prod.ext
      (Fin.ext (mod_add_right_cancel i₁.isLt i₂.isLt l.isLt (congrArg (fun p ↦ p.1.val) hp)))
      (Fin.ext (mod_add_left_cancel k.isLt j₁.isLt j₂.isLt (congrArg (fun p ↦ p.2.val) hp)))

/-- Reindexing `Matrix.cyclicSudokuMatrix` $n$ along `Matrix.sudokuBlockEquiv` $n$ produces a
top-left-normalized flat Sudoku matrix. -/
theorem isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix (n : ℕ) :
    (reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n)
      (cyclicSudokuMatrix n)).IsTopLeftNormalizedSudokuFinSq := by
  rw [isTopLeftNormalizedSudokuFinSq_iff]
  refine ⟨isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff.mpr
    (isSudokuMatrix_cyclicSudokuMatrix n), fun hn i j ↦ ?_⟩
  simp [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]

/-- For every block order $n \in \mathbb{N}$, `Matrix.topLeftNormalizedSudokuFinSqFinset` $n$ is
nonempty. -/
theorem topLeftNormalizedSudokuFinSqFinset_nonempty (n : ℕ) :
    (topLeftNormalizedSudokuFinSqFinset n).Nonempty :=
  ⟨reindex (sudokuBlockEquiv n) (sudokuBlockEquiv n) (cyclicSudokuMatrix n),
    mem_topLeftNormalizedSudokuFinSqFinset_iff.mpr
      (isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix n)⟩

/-- Unconditional factorial lower bound: for every block order $n \in \mathbb{N}$, there are at
least $(n^2)!$ flat $n^2 \times n^2$ Sudoku matrices. -/
theorem factorial_sq_le_card_sudokuMatrixFinSqFinset (n : ℕ) :
    (n ^ 2).factorial ≤ (sudokuMatrixFinSqFinset n).card := by
  rw [card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized]
  exact Nat.le_mul_of_pos_right _ (topLeftNormalizedSudokuFinSqFinset_nonempty n).card_pos

/-- Unconditional lower bound at $n = 3$: there are at least $9! = 362\,880$ flat $9 \times 9$
Sudoku matrices. -/
theorem le_card_sudokuMatrixFinSqFinset_three :
    362880 ≤ (sudokuMatrixFinSqFinset 3).card := by
  have h9 : 362880 = (3 ^ 2).factorial := by decide
  exact h9 ▸ factorial_sq_le_card_sudokuMatrixFinSqFinset 3

/-- Unconditional row-permutation upper bound: for every block order $n \in \mathbb{N}$, there are
at most $((n^2)!)^{n^2}$ flat $n^2 \times n^2$ Sudoku matrices. -/
theorem card_sudokuMatrixFinSqFinset_le_pow_factorial (n : ℕ) :
    (sudokuMatrixFinSqFinset n).card ≤ ((n ^ 2).factorial) ^ (n ^ 2) := by
  classical
  let f : {M // M ∈ sudokuMatrixFinSqFinset n} →
      (Fin (n ^ 2) → Equiv.Perm (Fin (n ^ 2))) :=
    fun M r ↦
      Equiv.ofBijective (M.val r)
        (Finite.injective_iff_bijective.mp
          ((mem_sudokuMatrixFinSqFinset_iff.mp M.property).row_injective r))
  have hinj : Function.Injective f := fun M₁ M₂ h ↦
    Subtype.ext (Matrix.ext fun r c ↦ congrArg (fun g ↦ g r c) h)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

end CyclicSudokuAndBounds

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms) $n = 0$: there is exactly $1$ empty $0 \times 0$ Sudoku
matrix. -/
theorem card_sudokuMatrixFinSqFinset_zero :
    (sudokuMatrixFinSqFinset 0).card = 1 := by
  have huniv : sudokuMatrixFinSqFinset 0 = Finset.univ := by
    ext M
    simp only [mem_sudokuMatrixFinSqFinset_iff, Finset.mem_univ, iff_true,
      isSudokuMatrixFinSq_iff]
    exact ⟨fun r ↦ Fin.elim0 r, fun c ↦ Fin.elim0 c, fun k ↦ Fin.elim0 k⟩
  rw [huniv, Finset.card_univ]
  change Fintype.card (Fin 0 → Fin 0 → Fin 0) = 1
  simp

/-- Base case (under standard Lean axioms) $n = 1$: there is exactly $1$ flat $1 \times 1$ Sudoku
matrix. -/
theorem card_sudokuMatrixFinSqFinset_one :
    (sudokuMatrixFinSqFinset 1).card = 1 := by
  have huniv : sudokuMatrixFinSqFinset 1 = Finset.univ := by
    ext M
    simp only [mem_sudokuMatrixFinSqFinset_iff, Finset.mem_univ, iff_true,
      isSudokuMatrixFinSq_iff]
    exact ⟨fun _ a b _ ↦ Fin.ext (by omega), fun _ a b _ ↦ Fin.ext (by omega),
      fun _ _ a b _ ↦ Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  rw [huniv, Finset.card_univ]
  change Fintype.card (Fin 1 → Fin 1 → Fin 1) = 1
  simp

private abbrev SudokuTwoBits := Bool × Bool × Bool × Bool × Bool × Bool

private def sudokuTwoGrid (t : SudokuTwoBits) :
    Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2)) :=
  let (b0, b1, b2, b3, b4, b5) := t
  let a : Fin 4 := if b0 then 2 else 3
  let b : Fin 4 := if b0 then 3 else 2
  let c : Fin 4 := if b1 then 0 else 1
  let d : Fin 4 := if b1 then 1 else 0
  let e : Fin 4 := if b2 then 1 else 3
  let g : Fin 4 := if b2 then 3 else 1
  let f : Fin 4 := if b3 then 0 else 2
  let h : Fin 4 := if b3 then 2 else 0
  let x : Fin 4 := if b4 then g else h
  let y : Fin 4 := if b4 then h else g
  let z : Fin 4 := if b5 then e else f
  let w : Fin 4 := if b5 then f else e
  Matrix.of fun r col ↦
    match r.val, col.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => a | 0, 3 => b
    | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => c | 1, 3 => d
    | 2, 0 => e | 2, 1 => f | 2, 2 => x | 2, 3 => y
    | 3, 0 => g | 3, 1 => h | 3, 2 => z | _, _ => w

private def sudokuTwoValid (t : SudokuTwoBits) : Bool :=
  let M := sudokuTwoGrid t
  decide (M 2 2 ≠ M 0 2 ∧ M 2 2 ≠ M 1 2 ∧ M 3 2 ≠ M 0 2 ∧ M 3 2 ≠ M 1 2)

private def sudokuTwoEncode (M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2))) :
    SudokuTwoBits :=
  (decide (M 0 2 = 2), decide (M 1 2 = 0), decide (M 2 0 = 1),
   decide (M 2 1 = 0), decide (M 2 2 = M 3 0), decide (M 3 2 = M 2 0))

private lemma sudokuTwoEncode_sudokuTwoGrid (t : SudokuTwoBits) :
    sudokuTwoEncode (sudokuTwoGrid t) = t := by
  rcases t with ⟨b0, b1, b2, b3, b4, b5⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private lemma isTopLeftNormalized_sudokuTwoGrid_of_valid (t : SudokuTwoBits)
    (ht : sudokuTwoValid t = true) :
    (sudokuTwoGrid t).IsTopLeftNormalizedSudokuFinSq := by
  revert t ht
  decide

private lemma fin4_pair_eq_of_injective {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    {u v : Fin 4} (h0u : f 0 ≠ u) (h0v : f 0 ≠ v) (h1u : f 1 ≠ u) (h1v : f 1 ≠ v)
    (huv : u ≠ v) :
    (f 2 = u ∧ f 3 = v) ∨ (f 2 = v ∧ f 3 = u) := by
  have hne : ∀ {i j : Fin 4}, i ≠ j → (f i).val ≠ (f j).val :=
    fun hij h ↦ hij (hf (Fin.ext h))
  have := hne (by decide : (0 : Fin 4) ≠ 1)
  have := hne (by decide : (2 : Fin 4) ≠ 0)
  have := hne (by decide : (2 : Fin 4) ≠ 1)
  have := hne (by decide : (3 : Fin 4) ≠ 0)
  have := hne (by decide : (3 : Fin 4) ≠ 1)
  have := hne (by decide : (3 : Fin 4) ≠ 2)
  have : (f 0).val ≠ u.val := fun h ↦ h0u (Fin.ext h)
  have : (f 0).val ≠ v.val := fun h ↦ h0v (Fin.ext h)
  have : (f 1).val ≠ u.val := fun h ↦ h1u (Fin.ext h)
  have : (f 1).val ≠ v.val := fun h ↦ h1v (Fin.ext h)
  have : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hdisj : ((f 2).val = u.val ∧ (f 3).val = v.val) ∨
      ((f 2).val = v.val ∧ (f 3).val = u.val) := by
    omega
  exact hdisj.imp (fun ⟨h2, h3⟩ ↦ ⟨Fin.ext h2, Fin.ext h3⟩)
    (fun ⟨h2, h3⟩ ↦ ⟨Fin.ext h2, Fin.ext h3⟩)

private lemma pair_ite_eq {x y : Fin 4} (u v : Fin 4) (huv : u ≠ v)
    (h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    (if x = u then u else v) = x ∧ (if x = u then v else u) = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv.symm]

private lemma sudokuTwoGrid_sudokuTwoEncode
    {M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2))}
    (hM : M.IsTopLeftNormalizedSudokuFinSq) :
    sudokuTwoGrid (sudokuTwoEncode M) = M := by
  have htl := hM.2 (by decide : 0 < 2)
  have h00 : M 0 0 = 0 := htl 0 0
  have h01 : M 0 1 = 1 := htl 0 1
  have h10 : M 1 0 = 2 := htl 1 0
  have h11 : M 1 1 = 3 := htl 1 1
  have hr0 := pair_ite_eq 2 3 (by decide) (fin4_pair_eq_of_injective (hM.1.row_injective 0)
    (by rw [h00]; decide) (by rw [h00]; decide)
    (by rw [h01]; decide) (by rw [h01]; decide) (by decide))
  have hr1 := pair_ite_eq 0 1 (by decide) (fin4_pair_eq_of_injective (hM.1.row_injective 1)
    (by rw [h10]; decide) (by rw [h10]; decide)
    (by rw [h11]; decide) (by rw [h11]; decide) (by decide))
  have hc0' : (M 2 0 = 1 ∧ M 3 0 = 3) ∨ (M 2 0 = 3 ∧ M 3 0 = 1) :=
    fin4_pair_eq_of_injective (hM.1.col_injective 0)
      (by rw [h00]; decide) (by rw [h00]; decide)
      (by rw [h10]; decide) (by rw [h10]; decide) (by decide)
  have hc1' : (M 2 1 = 0 ∧ M 3 1 = 2) ∨ (M 2 1 = 2 ∧ M 3 1 = 0) :=
    fin4_pair_eq_of_injective (hM.1.col_injective 1)
      (by rw [h01]; decide) (by rw [h01]; decide)
      (by rw [h11]; decide) (by rw [h11]; decide) (by decide)
  have hc0 := pair_ite_eq 1 3 (by decide) hc0'
  have hc1 := pair_ite_eq 0 2 (by decide) hc1'
  have h23 : M 2 0 ≠ M 3 0 ∧ M 2 0 ≠ M 3 1 ∧ M 2 1 ≠ M 3 0 ∧ M 2 1 ≠ M 3 1 ∧
      M 3 0 ≠ M 3 1 ∧ M 2 0 ≠ M 2 1 := by
    rcases hc0' with ⟨h20, h30⟩ | ⟨h20, h30⟩ <;>
      rcases hc1' with ⟨h21, h31⟩ | ⟨h21, h31⟩ <;>
      rw [h20, h30, h21, h31] <;> decide
  have hr2 := pair_ite_eq (M 3 0) (M 3 1) h23.2.2.2.2.1
    (fin4_pair_eq_of_injective (hM.1.row_injective 2)
      h23.1 h23.2.1 h23.2.2.1 h23.2.2.2.1 h23.2.2.2.2.1)
  have hr3 := pair_ite_eq (M 2 0) (M 2 1) h23.2.2.2.2.2
    (fin4_pair_eq_of_injective (hM.1.row_injective 3)
      h23.1.symm h23.2.2.1.symm h23.2.1.symm h23.2.2.2.1.symm h23.2.2.2.2.2)
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp [sudokuTwoGrid, sudokuTwoEncode, h00, h01, h10, h11, hr0.1, hr0.2, hr1.1, hr1.2,
      hc0.1, hc0.2, hc1.1, hc1.2, hr2.1, hr2.2, hr3.1, hr3.2]

private lemma sudokuTwoValid_sudokuTwoEncode
    {M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2))}
    (hM : M.IsTopLeftNormalizedSudokuFinSq) :
    sudokuTwoValid (sudokuTwoEncode M) = true := by
  have heq := sudokuTwoGrid_sudokuTwoEncode hM
  have hc2 := hM.1.col_injective 2
  simpa [sudokuTwoValid, heq] using
    ⟨fun h ↦ absurd (hc2 h) (by decide), fun h ↦ absurd (hc2 h) (by decide),
     fun h ↦ absurd (hc2 h) (by decide), fun h ↦ absurd (hc2 h) (by decide)⟩

private def sudokuTwoParamEquiv :
    {t : SudokuTwoBits // t ∈ Finset.univ.filter fun t ↦ sudokuTwoValid t = true} ≃
      {M // M ∈ topLeftNormalizedSudokuFinSqFinset 2} where
  toFun t :=
    ⟨sudokuTwoGrid t.val,
      mem_topLeftNormalizedSudokuFinSqFinset_iff.mpr
        (isTopLeftNormalized_sudokuTwoGrid_of_valid t.val (Finset.mem_filter.mp t.property).2)⟩
  invFun M :=
    ⟨sudokuTwoEncode M.val,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          sudokuTwoValid_sudokuTwoEncode
            (mem_topLeftNormalizedSudokuFinSqFinset_iff.mp M.property)⟩⟩
  left_inv t := Subtype.ext (sudokuTwoEncode_sudokuTwoGrid t.val)
  right_inv M :=
    Subtype.ext
      (sudokuTwoGrid_sudokuTwoEncode
        (mem_topLeftNormalizedSudokuFinSqFinset_iff.mp M.property))

/-- Exact (under standard Lean axioms) $4 \times 4$ normalized enumeration: there are exactly $12$
top-left-normalized
flat $4 \times 4$ Sudoku matrices. -/
theorem card_topLeftNormalizedSudokuFinSqFinset_two :
    (topLeftNormalizedSudokuFinSqFinset 2).card = 12 := by
  have hcard :
      (Finset.univ.filter fun t : SudokuTwoBits ↦ sudokuTwoValid t = true).card = 12 := by
    decide
  have hcongr := Fintype.card_congr sudokuTwoParamEquiv
  rw [Fintype.card_coe, Fintype.card_coe, hcard] at hcongr
  exact hcongr.symm

/-- Exact (under standard Lean axioms) $4 \times 4$ enumeration: there are exactly $288$ flat $4
\times 4$ Sudoku
matrices. -/
theorem card_sudokuMatrixFinSqFinset_two :
    (sudokuMatrixFinSqFinset 2).card = 288 := by
  rw [card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized,
    card_topLeftNormalizedSudokuFinSqFinset_two]
  decide

/-- Non-vacuity witness at $n = 2$: there exists a top-left-normalized flat $4 \times 4$ Sudoku
matrix. -/
theorem exists_isTopLeftNormalizedSudokuFinSq_two :
    ∃ N : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2)),
      N.IsTopLeftNormalizedSudokuFinSq :=
  ⟨reindex (sudokuBlockEquiv 2) (sudokuBlockEquiv 2) (cyclicSudokuMatrix 2),
    isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix 2⟩

/-- Non-tautology witness at $n = 2$: there exists a flat $4 \times 4$ Sudoku matrix that is not
top-left-normalized. -/
theorem exists_isSudokuMatrixFinSq_not_isTopLeftNormalized_two :
    ∃ M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2)),
      M.IsSudokuMatrixFinSq ∧ ¬ M.IsTopLeftNormalizedSudokuFinSq := by
  obtain ⟨N, hN⟩ := exists_isTopLeftNormalizedSudokuFinSq_two
  let σ : Equiv.Perm (Fin (2 ^ 2)) := Equiv.swap 0 1
  refine ⟨sudokuSymbolRelabel σ N, hN.isSudokuMatrixFinSq.sudokuSymbolRelabel σ,
    fun hnorm ↦ ?_⟩
  have h1 : σ = 1 :=
    (topLeftBlockPerm_sudokuSymbolRelabel σ hN).symm.trans
      ((topLeftBlockPerm_eq_one_iff hnorm.isSudokuMatrixFinSq).mpr hnorm)
  exact absurd (congrArg (· 0) h1) (by decide)

/-- Strictness of the factorial lower bound at $n = 2$: $(2^2)! = 24 < 288 = |\mathcal{S}_2|$. -/
theorem factorial_four_lt_card_sudokuMatrixFinSqFinset_two :
    Nat.factorial 4 < (sudokuMatrixFinSqFinset 2).card := by
  rw [card_sudokuMatrixFinSqFinset_two]
  decide

/-- Sharpness counterexample at $n = 2$: the cyclic $4 \times 4$ Latin square $(r, c) \mapsto r + c$
on `Fin 4` is row-injective and column-injective yet fails $2 \times 2$ sub-block injectivity,
hence is not a Sudoku matrix. -/
theorem exists_row_col_injective_not_isSudokuMatrixFinSq_two :
    ∃ M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) (Fin (2 ^ 2)),
      (∀ r, Function.Injective (M r)) ∧
        (∀ c, Function.Injective fun r ↦ M r c) ∧
        ¬ M.IsSudokuMatrixFinSq := by
  refine ⟨Matrix.of fun r c ↦ r + c, ?_, ?_, fun hM ↦ ?_⟩
  · intro r c₁ c₂ h
    revert r c₁ c₂ h
    decide
  · intro c r₁ r₂ h
    revert c r₁ r₂ h
    decide
  · have hblk := hM.subblock_injective 0 0
    have heq : (Matrix.of fun r c : Fin (2 ^ 2) ↦ r + c)
        (sudokuBlockEquiv 2 (0, 0)) (sudokuBlockEquiv 2 (0, 1)) =
        (Matrix.of fun r c : Fin (2 ^ 2) ↦ r + c)
          (sudokuBlockEquiv 2 (0, 1)) (sudokuBlockEquiv 2 (0, 0)) := by
      decide
    have hpair : ((0 : Fin 2), (1 : Fin 2)) = ((1 : Fin 2), (0 : Fin 2)) := hblk heq
    exact absurd hpair (by decide)

end BaseCasesAndSharpness

section FelgenhauerJarvisEnumeration

private noncomputable def sudokuMatrix3ToBlockPairEquiv :
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (Fin (3 ^ 2)) // M.IsSudokuMatrix} ≃
      {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
        IsSudokuBlockPair p.1 p.2} := by
  classical
  have hbijBlk : ∀ (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (Fin 9)), M.IsSudokuMatrix →
      ∀ k l : Fin 3, Function.Bijective (fun q : Fin 3 × Fin 3 ↦ M (k, q.1) (l, q.2)) :=
    fun M hM k l ↦
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hM.subblock_injective k l, rfl⟩
  have hbijRC : ∀ (R C : Fin 3 → Fin 3 → Fin 9 → Fin 3), IsSudokuBlockPair R C →
      ∀ k l : Fin 3, Function.Bijective (fun s : Fin 9 ↦ (R k l s, C k l s)) :=
    fun R C hRC k l ↦
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨((isSudokuBlockPair_iff R C).mp hRC).1 k l, rfl⟩
  let toF : {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (Fin (3 ^ 2)) // M.IsSudokuMatrix} →
      {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
        IsSudokuBlockPair p.1 p.2} := fun ⟨M, hM⟩ ↦
    let inv (k l : Fin 3) : Fin 9 ≃ Fin 3 × Fin 3 :=
      (Equiv.ofBijective _ (hbijBlk M hM k l)).symm
    ⟨(fun k l s ↦ (inv k l s).1, fun k l s ↦ (inv k l s).2), by
      rw [isSudokuBlockPair_iff]
      refine ⟨fun k l s₁ s₂ h ↦ ?_, fun k s l₁ l₂ h ↦ ?_, fun l s k₁ k₂ h ↦ ?_⟩
      · exact (inv k l).injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      · have h1 := (Equiv.ofBijective _ (hbijBlk M hM k l₁)).apply_symm_apply s
        have h2 := (Equiv.ofBijective _ (hbijBlk M hM k l₂)).apply_symm_apply s
        simp only [Equiv.ofBijective_apply] at h1 h2
        change ((Equiv.ofBijective _ (hbijBlk M hM k l₁)).symm s).1 =
          ((Equiv.ofBijective _ (hbijBlk M hM k l₂)).symm s).1 at h
        rw [h] at h1
        exact congrArg Prod.fst (hM.row_injective (k, _) (h1.trans h2.symm))
      · have h1 := (Equiv.ofBijective _ (hbijBlk M hM k₁ l)).apply_symm_apply s
        have h2 := (Equiv.ofBijective _ (hbijBlk M hM k₂ l)).apply_symm_apply s
        simp only [Equiv.ofBijective_apply] at h1 h2
        change ((Equiv.ofBijective _ (hbijBlk M hM k₁ l)).symm s).2 =
          ((Equiv.ofBijective _ (hbijBlk M hM k₂ l)).symm s).2 at h
        rw [h] at h1
        exact congrArg Prod.fst (hM.col_injective (l, _) (h1.trans h2.symm))⟩
  let invF : {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
        IsSudokuBlockPair p.1 p.2} →
      {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (Fin (3 ^ 2)) // M.IsSudokuMatrix} :=
    fun ⟨⟨R, C⟩, hRC⟩ ↦
      let inv (k l : Fin 3) : Fin 3 × Fin 3 ≃ Fin 9 :=
        (Equiv.ofBijective _ (hbijRC R C hRC k l)).symm
      ⟨Matrix.of fun r c ↦ inv r.1 c.1 (r.2, c.2), by
        rw [isSudokuMatrix_iff]
        have hRC' := (isSudokuBlockPair_iff R C).mp hRC
        refine ⟨fun ⟨k, r⟩ ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ h ↦ ?_, fun ⟨l, c⟩ ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h ↦ ?_,
          fun k l q₁ q₂ h ↦ ?_⟩
        · dsimp only [Matrix.of_apply, inv] at h
          have h1 := (Equiv.ofBijective _ (hbijRC R C hRC k l₁)).apply_symm_apply (r, c₁)
          have h2 := (Equiv.ofBijective _ (hbijRC R C hRC k l₂)).apply_symm_apply (r, c₂)
          simp only [Equiv.ofBijective_apply] at h1 h2
          rw [h] at h1
          have hl : l₁ = l₂ :=
            hRC'.2.1 k _ ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
          subst hl
          have hc : c₁ = c₂ := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
          exact Prod.ext rfl hc
        · dsimp only [Matrix.of_apply, inv] at h
          have h1 := (Equiv.ofBijective _ (hbijRC R C hRC k₁ l)).apply_symm_apply (r₁, c)
          have h2 := (Equiv.ofBijective _ (hbijRC R C hRC k₂ l)).apply_symm_apply (r₂, c)
          simp only [Equiv.ofBijective_apply] at h1 h2
          rw [h] at h1
          have hk : k₁ = k₂ :=
            hRC'.2.2 l _ ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
          subst hk
          have hr : r₁ = r₂ := (congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2)
          exact Prod.ext rfl hr
        · dsimp only [Matrix.of_apply, inv] at h
          exact (Equiv.ofBijective _ (hbijRC R C hRC k l)).symm.injective h⟩
  refine ⟨toF, invF, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    apply Subtype.ext
    refine Matrix.ext fun ⟨k, r⟩ ⟨l, c⟩ ↦ ?_
    have h1 := (Equiv.ofBijective _
      (hbijRC (toF ⟨M, hM⟩).val.1 (toF ⟨M, hM⟩).val.2
          (toF ⟨M, hM⟩).property k l)).apply_symm_apply (r, c)
    simp only [Equiv.ofBijective_apply] at h1
    have h2 : (Equiv.ofBijective _ (hbijBlk M hM k l)).symm
        ((invF (toF ⟨M, hM⟩)).val (k, r) (l, c)) = (r, c) := by
      simpa [toF, invF, Matrix.of_apply, Prod.mk.eta] using h1
    have h3 := (Equiv.ofBijective _ (hbijBlk M hM k l)).symm_apply_apply (r, c)
    simp only [Equiv.ofBijective_apply] at h3
    exact (Equiv.ofBijective _ (hbijBlk M hM k l)).symm.injective (h2.trans h3.symm)
  · rintro ⟨⟨R, C⟩, hRC⟩
    apply Subtype.ext
    have hpair : ∀ k l s,
        ((toF (invF ⟨(R, C), hRC⟩)).val.1 k l s, (toF (invF ⟨(R, C), hRC⟩)).val.2 k l s) =
          (R k l s, C k l s) := fun k l s ↦ by
      have h1 := (Equiv.ofBijective _
        (hbijBlk (invF ⟨(R, C), hRC⟩).val (invF ⟨(R, C), hRC⟩).property k l)).apply_symm_apply s
      simp only [Equiv.ofBijective_apply] at h1
      have h2 : (Equiv.ofBijective _ (hbijRC R C hRC k l)).symm
          ((toF (invF ⟨(R, C), hRC⟩)).val.1 k l s, (toF (invF ⟨(R, C), hRC⟩)).val.2 k l s) = s := by
        simpa [toF, invF, Matrix.of_apply] using h1
      have h3 := (Equiv.ofBijective _ (hbijRC R C hRC k l)).symm_apply_apply s
      simp only [Equiv.ofBijective_apply] at h3
      exact (Equiv.ofBijective _ (hbijRC R C hRC k l)).symm.injective (h2.trans h3.symm)
    exact Prod.ext
      (funext fun k ↦ funext fun l ↦ funext fun s ↦ congrArg Prod.fst (hpair k l s))
      (funext fun k ↦ funext fun l ↦ funext fun s ↦ congrArg Prod.snd (hpair k l s))

/-- **Felgenhauer--Jarvis $9 \times 9$ Sudoku Enumeration Theorem** (Felgenhauer--Jarvis 2005;
Russell--Jarvis 2006): there are exactly $6\,670\,903\,752\,021\,072\,936\,960$ flat $9 \times 9$
Sudoku matrices. -/
theorem card_sudokuMatrixFinSqFinset_three :
    (sudokuMatrixFinSqFinset 3).card = 6670903752021072936960 := by
  rw [card_sudokuMatrixFinSqFinset_eq_card_sudokuMatrixFinset, sudokuMatrixFinset,
    ← Fintype.card_subtype, Fintype.card_congr sudokuMatrix3ToBlockPairEquiv,
    card_sudokuBlockPair_eq]

/-- Symmetry-factored form of the Felgenhauer--Jarvis $9 \times 9$ Sudoku count:
$|\mathcal{S}_3| = 9! \cdot 72^2 \cdot 2^7 \cdot 27\,704\,267\,971$. -/
theorem card_sudokuMatrixFinSqFinset_three_factored :
    (sudokuMatrixFinSqFinset 3).card = Nat.factorial 9 * 72 ^ 2 * 2 ^ 7 * 27704267971 := by
  have h9 : Nat.factorial 9 = 362880 := by decide
  rw [card_sudokuMatrixFinSqFinset_three, h9]
  norm_num

/-- Product-indexed form of the Felgenhauer--Jarvis $9 \times 9$ Sudoku count:
$|\mathcal{S}_3^{\mathrm{prod}}| = 6\,670\,903\,752\,021\,072\,936\,960$. -/
theorem card_sudokuMatrixFinset_three :
    (sudokuMatrixFinset 3).card = 6670903752021072936960 := by
  rw [← card_sudokuMatrixFinSqFinset_eq_card_sudokuMatrixFinset,
    card_sudokuMatrixFinSqFinset_three]

/-- Top-left-normalized $9 \times 9$ Sudoku count: there are
$18\,383\,222\,420\,692\,992$ top-left-normalized flat $9 \times 9$ Sudoku matrices. -/
theorem card_topLeftNormalizedSudokuFinSqFinset_three :
    (topLeftNormalizedSudokuFinSqFinset 3).card = 18383222420692992 := by
  have h := card_sudokuMatrixFinSqFinset_eq_factorial_mul_card_topLeftNormalized 3
  rw [card_sudokuMatrixFinSqFinset_three] at h
  have h3 : (3 ^ 2).factorial = 362880 := by decide
  rw [h3] at h
  omega

/-- Symmetry-factored top-left-normalized $9 \times 9$ Sudoku count:
$|\mathcal{N}_3| = 72^2 \cdot 2^7 \cdot 27\,704\,267\,971$. -/
theorem card_topLeftNormalizedSudokuFinSqFinset_three_factored :
    (topLeftNormalizedSudokuFinSqFinset 3).card = 72 ^ 2 * 2 ^ 7 * 27704267971 := by
  rw [card_topLeftNormalizedSudokuFinSqFinset_three]
  norm_num

/-- Exact quotient of the $9 \times 9$ Sudoku count by $9!$:
$|\mathcal{S}_3| / 9! = 18\,383\,222\,420\,692\,992$. -/
theorem card_sudokuMatrixFinSqFinset_three_div_factorial_nine :
    (sudokuMatrixFinSqFinset 3).card / Nat.factorial 9 = 18383222420692992 := by
  have h3 : Nat.factorial 9 = (3 ^ 2).factorial := rfl
  rw [h3, ← card_topLeftNormalizedSudokuFinSqFinset_eq_div 3,
    card_topLeftNormalizedSudokuFinSqFinset_three]

end FelgenhauerJarvisEnumeration

end Matrix
