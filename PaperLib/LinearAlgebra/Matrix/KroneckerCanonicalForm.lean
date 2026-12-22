module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Kronecker Blocks and Weierstrass Canonical Form for Matrix Pencils

This module develops elementary Kronecker blocks, flattened rectangular block-diagonal constructors,
regularity and strict equivalence of matrix pencils, and the Weierstrass canonical form for square
regular matrix pencils over an algebraically closed field `K` (F. R. Gantmacher, *The Theory of
Matrices*, Vol. 2, Ch. XII). The full Kronecker canonical form for arbitrary rectangular singular
pencils is built on top of this module in
`PaperLib.LinearAlgebra.Matrix.KroneckerPencilReduction`.

## Main definitions

- `Matrix.kroneckerEpsBlockE`, `Matrix.kroneckerEpsBlockA`: elementary right-singular (`ε`)
  Kronecker blocks of size `k × (k + 1)`.
- `Matrix.kroneckerEtaBlockE`, `Matrix.kroneckerEtaBlockA`: elementary left-singular (`η`)
  Kronecker blocks of size `(k + 1) × k`, defined as transposes of the `ε`-blocks.
- `Matrix.sigmaRectBlockDiag`, `Matrix.blockDiag2`, `Matrix.blockDiag4`, `Matrix.horizCat`:
  flattened rectangular block-diagonal and horizontal concatenation constructors on `Fin` indices.
- `Matrix.kroneckerEpsPencilE`, `Matrix.kroneckerEpsPencilA`, `Matrix.kroneckerEtaPencilE`,
  `Matrix.kroneckerEtaPencilA`: direct sums of elementary `ε`- and `η`-blocks.
- `Matrix.kroneckerEpsSplitRight`: right `m × p` factor arising when splitting the columns of an
  `ε`-pencil into `[I_m, 0]` and `[J_0, B_ε]`.
- `Matrix.IsRegularSquarePencil`, `Matrix.IsRegularRectPencil`, `Matrix.IsStrictlyEquivPencil`:
  regularity and strict equivalence of matrix pencils.

## Main results

- `Matrix.jordanNormalMatrix_zero_pow_eq_zero`: nilpotency of a zero-eigenvalue Jordan normal
  matrix.
- `Matrix.exists_unit_kroneckerEpsPencil_split`: column permutation splitting an `ε`-pencil into
  `([I_m, 0], [J_0, B_ε])` with nilpotent `J_0`.
- `Matrix.rank_kroneckerEpsPencilE`, `Matrix.rank_kroneckerEtaPencilE`: exact ranks of the
  `E`-parts of `ε`- and `η`-pencils.
- `Matrix.exists_weierstrassCanonicalForm`: Weierstrass canonical form for square regular pencils
  over an algebraically closed field.

## Implementation notes

All proofs use standard Lean axioms.
-/

public section

namespace Matrix

open scoped Polynomial

/-! ### 1. Elementary Kronecker blocks -/

section ElementaryBlocks

variable {R : Type*} [Zero R] [One R]

/-- The `k × (k + 1)` matrix `[I_k, 0_{k × 1}]` forming the `E`-part of an elementary
right-singular (`ε`) Kronecker block of index `k`. -/
def kroneckerEpsBlockE (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional expansion of `Matrix.kroneckerEpsBlockE`. -/
theorem kroneckerEpsBlockE_def (k : ℕ) :
    kroneckerEpsBlockE (R := R) k =
      Matrix.of fun (i : Fin k) (j : Fin (k + 1)) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.kroneckerEpsBlockE`. -/
@[simp]
theorem kroneckerEpsBlockE_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    kroneckerEpsBlockE (R := R) k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- The `k × (k + 1)` matrix `[0_{k × 1}, I_k]` forming the `A`-part of an elementary
right-singular (`ε`) Kronecker block of index `k`. -/
def kroneckerEpsBlockA (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Definitional expansion of `Matrix.kroneckerEpsBlockA`. -/
theorem kroneckerEpsBlockA_def (k : ℕ) :
    kroneckerEpsBlockA (R := R) k =
      Matrix.of fun (i : Fin k) (j : Fin (k + 1)) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.kroneckerEpsBlockA`. -/
@[simp]
theorem kroneckerEpsBlockA_apply (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    kroneckerEpsBlockA (R := R) k i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

/-- The `(k + 1) × k` matrix `[I_k; 0_{1 × k}]` forming the `E`-part of an elementary
left-singular (`η`) Kronecker block of index `k`. -/
def kroneckerEtaBlockE (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) R := (kroneckerEpsBlockE k)ᵀ

/-- Definitional expansion of `Matrix.kroneckerEtaBlockE`. -/
theorem kroneckerEtaBlockE_def (k : ℕ) :
    kroneckerEtaBlockE (R := R) k = (kroneckerEpsBlockE k)ᵀ := by rfl

/-- Entrywise evaluation of `Matrix.kroneckerEtaBlockE`. -/
@[simp]
theorem kroneckerEtaBlockE_apply (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    kroneckerEtaBlockE (R := R) k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp only [kroneckerEtaBlockE_def, transpose_apply, kroneckerEpsBlockE_apply, eq_comm]

/-- The `(k + 1) × k` matrix `[0_{1 × k}; I_k]` forming the `A`-part of an elementary
left-singular (`η`) Kronecker block of index `k`. -/
def kroneckerEtaBlockA (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) R := (kroneckerEpsBlockA k)ᵀ

/-- Definitional expansion of `Matrix.kroneckerEtaBlockA`. -/
theorem kroneckerEtaBlockA_def (k : ℕ) :
    kroneckerEtaBlockA (R := R) k = (kroneckerEpsBlockA k)ᵀ := by rfl

/-- Entrywise evaluation of `Matrix.kroneckerEtaBlockA`. -/
@[simp]
theorem kroneckerEtaBlockA_apply (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    kroneckerEtaBlockA (R := R) k i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by rfl

/-- The transpose of `kroneckerEpsBlockE k` is `kroneckerEtaBlockE k`. -/
@[simp]
theorem transpose_kroneckerEpsBlockE (k : ℕ) :
    (kroneckerEpsBlockE (R := R) k)ᵀ = kroneckerEtaBlockE k := by rfl

/-- The transpose of `kroneckerEtaBlockE k` is `kroneckerEpsBlockE k`. -/
@[simp]
theorem transpose_kroneckerEtaBlockE (k : ℕ) :
    (kroneckerEtaBlockE (R := R) k)ᵀ = kroneckerEpsBlockE k := by
  rw [kroneckerEtaBlockE_def, transpose_transpose]

/-- The transpose of `kroneckerEpsBlockA k` is `kroneckerEtaBlockA k`. -/
@[simp]
theorem transpose_kroneckerEpsBlockA (k : ℕ) :
    (kroneckerEpsBlockA (R := R) k)ᵀ = kroneckerEtaBlockA k := by rfl

/-- The transpose of `kroneckerEtaBlockA k` is `kroneckerEpsBlockA k`. -/
@[simp]
theorem transpose_kroneckerEtaBlockA (k : ℕ) :
    (kroneckerEtaBlockA (R := R) k)ᵀ = kroneckerEpsBlockA k := by
  rw [kroneckerEtaBlockA_def, transpose_transpose]

end ElementaryBlocks

/-! ### 2. Rectangular block-diagonal constructors and Kronecker pencils -/

section RectBlocks

section Zero

variable {R : Type*} [Zero R]

/-- Flattened rectangular block-diagonal matrix obtained by placing
`B i : Matrix (Fin (rm i)) (Fin (rn i)) R` along the diagonal and reindexing along
`finSigmaFinEquiv.trans (finCongr _)`. -/
def sigmaRectBlockDiag {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.reindex (finSigmaFinEquiv.trans (finCongr hm)) (finSigmaFinEquiv.trans (finCongr hn))
    (Matrix.blockDiagonal' B)

/-- Definitional expansion of `Matrix.sigmaRectBlockDiag`. -/
theorem sigmaRectBlockDiag_def {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R) :
    sigmaRectBlockDiag rm rn hm hn B =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr hm))
        (finSigmaFinEquiv.trans (finCongr hn)) (Matrix.blockDiagonal' B) := by rfl

/-- Evaluating `Matrix.sigmaRectBlockDiag` at indices in the same block `k` recovers `B k i j`. -/
@[simp]
theorem sigmaRectBlockDiag_apply_same {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R) (k : Fin p)
    (i : Fin (rm k)) (j : Fin (rn k)) :
    sigmaRectBlockDiag rm rn hm hn B (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hn (finSigmaFinEquiv ⟨k, j⟩)) = B k i j := by
  rw [sigmaRectBlockDiag_def, reindex_apply, submatrix_apply]
  change blockDiagonal' B ((finSigmaFinEquiv.trans (finCongr hm)).symm
      ((finSigmaFinEquiv.trans (finCongr hm)) ⟨k, i⟩))
    ((finSigmaFinEquiv.trans (finCongr hn)).symm
      ((finSigmaFinEquiv.trans (finCongr hn)) ⟨k, j⟩)) = B k i j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagonal'_apply_eq]

/-- Evaluating `Matrix.sigmaRectBlockDiag` at indices in distinct blocks `k₁ ≠ k₂` gives `0`. -/
@[simp]
theorem sigmaRectBlockDiag_apply_ne {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂)
    (i : Fin (rm k₁)) (j : Fin (rn k₂)) :
    sigmaRectBlockDiag rm rn hm hn B (Fin.cast hm (finSigmaFinEquiv ⟨k₁, i⟩))
        (Fin.cast hn (finSigmaFinEquiv ⟨k₂, j⟩)) = 0 := by
  rw [sigmaRectBlockDiag_def, reindex_apply, submatrix_apply]
  change blockDiagonal' B ((finSigmaFinEquiv.trans (finCongr hm)).symm
      ((finSigmaFinEquiv.trans (finCongr hm)) ⟨k₁, i⟩))
    ((finSigmaFinEquiv.trans (finCongr hn)).symm
      ((finSigmaFinEquiv.trans (finCongr hn)) ⟨k₂, j⟩)) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagonal'_apply_ne _ _ _ hk]

/-- Transposing a `sigmaRectBlockDiag` transposes every diagonal block. -/
@[simp]
theorem transpose_sigmaRectBlockDiag {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R) :
    (sigmaRectBlockDiag rm rn hm hn B)ᵀ =
      sigmaRectBlockDiag rn rm hn hm (fun i ↦ (B i)ᵀ) := by
  rw [sigmaRectBlockDiag_def, sigmaRectBlockDiag_def, transpose_reindex, blockDiagonal'_transpose]

/-- For square blocks, `sigmaRectBlockDiag` agrees with `sigmaBlockDiag`. -/
theorem sigmaRectBlockDiag_eq_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    sigmaRectBlockDiag r r hsum hsum B = sigmaBlockDiag r hsum B := by rfl

/-- Flattened two-block rectangular diagonal matrix on `Fin` indices. -/
def blockDiag2 {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr hm)) (finSumFinEquiv.trans (finCongr hn))
    (Matrix.fromBlocks A 0 0 B)

/-- Definitional expansion of `Matrix.blockDiag2`. -/
theorem blockDiag2_def {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiag2 hm hn A B =
      Matrix.reindex (finSumFinEquiv.trans (finCongr hm))
        (finSumFinEquiv.trans (finCongr hn)) (Matrix.fromBlocks A 0 0 B) := by rfl

/-- Top-left block evaluation of `Matrix.blockDiag2`. -/
@[simp]
theorem blockDiag2_apply_castAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₁) (j : Fin n₁) :
    blockDiag2 hm hn A B (Fin.cast hm (Fin.castAdd m₂ i)) (Fin.cast hn (Fin.castAdd n₂ j)) =
      A i j := by
  rw [blockDiag2_def, reindex_apply, submatrix_apply]
  have h1 : (finSumFinEquiv.trans (finCongr hm)).symm (Fin.cast hm (Fin.castAdd m₂ i)) =
      Sum.inl i := by simp
  have h2 : (finSumFinEquiv.trans (finCongr hn)).symm (Fin.cast hn (Fin.castAdd n₂ j)) =
      Sum.inl j := by simp
  rw [h1, h2, fromBlocks_apply₁₁]

/-- Bottom-right block evaluation of `Matrix.blockDiag2`. -/
@[simp]
theorem blockDiag2_apply_natAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₂) (j : Fin n₂) :
    blockDiag2 hm hn A B (Fin.cast hm (Fin.natAdd m₁ i)) (Fin.cast hn (Fin.natAdd n₁ j)) =
      B i j := by
  rw [blockDiag2_def, reindex_apply, submatrix_apply]
  have h1 : (finSumFinEquiv.trans (finCongr hm)).symm (Fin.cast hm (Fin.natAdd m₁ i)) =
      Sum.inr i := by simp
  have h2 : (finSumFinEquiv.trans (finCongr hn)).symm (Fin.cast hn (Fin.natAdd n₁ j)) =
      Sum.inr j := by simp
  rw [h1, h2, fromBlocks_apply₂₂]

/-- Transposing `Matrix.blockDiag2` transposes both diagonal blocks. -/
@[simp]
theorem transpose_blockDiag2 {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (blockDiag2 hm hn A B)ᵀ = blockDiag2 hn hm Aᵀ Bᵀ := by
  simp only [blockDiag2_def, transpose_reindex, fromBlocks_transpose, transpose_zero]

/-- Flattened four-block rectangular diagonal matrix on `Fin` indices, matching the four-part
Kronecker canonical structure (`ε`, finite Jordan, infinite Jordan, `η`). -/
def blockDiag4 {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ m n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (A₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ : Matrix (Fin m₂) (Fin n₂) R)
    (A₃ : Matrix (Fin m₃) (Fin n₃) R) (A₄ : Matrix (Fin m₄) (Fin n₄) R) :
    Matrix (Fin m) (Fin n) R :=
  blockDiag2 hm hn (blockDiag2 rfl rfl (blockDiag2 rfl rfl A₁ A₂) A₃) A₄

/-- Definitional expansion of `Matrix.blockDiag4`. -/
theorem blockDiag4_def {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ m n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (A₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ : Matrix (Fin m₂) (Fin n₂) R)
    (A₃ : Matrix (Fin m₃) (Fin n₃) R) (A₄ : Matrix (Fin m₄) (Fin n₄) R) :
    blockDiag4 hm hn A₁ A₂ A₃ A₄ =
      blockDiag2 hm hn (blockDiag2 rfl rfl (blockDiag2 rfl rfl A₁ A₂) A₃) A₄ := by rfl

/-- Transposing `Matrix.blockDiag4` transposes all four diagonal blocks. -/
@[simp]
theorem transpose_blockDiag4 {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ m n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (A₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ : Matrix (Fin m₂) (Fin n₂) R)
    (A₃ : Matrix (Fin m₃) (Fin n₃) R) (A₄ : Matrix (Fin m₄) (Fin n₄) R) :
    (blockDiag4 hm hn A₁ A₂ A₃ A₄)ᵀ = blockDiag4 hn hm A₁ᵀ A₂ᵀ A₃ᵀ A₄ᵀ := by
  simp only [blockDiag4_def, transpose_blockDiag2]

end Zero

section HorizCat

variable {R : Type*}

/-- Horizontal concatenation `[A, B]` of two matrices on `Fin` indices. -/
def horizCat {m n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.reindex (Equiv.refl _) (finSumFinEquiv.trans (finCongr hn)) (Matrix.fromCols A B)

/-- Definitional expansion of `Matrix.horizCat`. -/
theorem horizCat_def {m n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    horizCat hn A B =
      Matrix.reindex (Equiv.refl _) (finSumFinEquiv.trans (finCongr hn)) (Matrix.fromCols A B) := by
  rfl

/-- Left-block evaluation of `Matrix.horizCat`. -/
@[simp]
theorem horizCat_apply_castAdd {m n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) (i : Fin m) (j : Fin n₁) :
    horizCat hn A B i (Fin.cast hn (Fin.castAdd n₂ j)) = A i j := by
  rw [horizCat_def, reindex_apply, submatrix_apply]
  have h : (finSumFinEquiv.trans (finCongr hn)).symm (Fin.cast hn (Fin.castAdd n₂ j)) =
      Sum.inl j := by simp
  rw [h]; rfl

/-- Right-block evaluation of `Matrix.horizCat`. -/
@[simp]
theorem horizCat_apply_natAdd {m n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) (i : Fin m) (j : Fin n₂) :
    horizCat hn A B i (Fin.cast hn (Fin.natAdd n₁ j)) = B i j := by
  rw [horizCat_def, reindex_apply, submatrix_apply]
  have h : (finSumFinEquiv.trans (finCongr hn)).symm (Fin.cast hn (Fin.natAdd n₁ j)) =
      Sum.inr j := by simp
  rw [h]; rfl

end HorizCat

section Semiring

variable {R : Type*} [Semiring R]

/-- Multiplication of conformable two-block diagonal matrices is blockwise. -/
theorem blockDiag2_mul {m₁ m₂ k₁ k₂ n₁ n₂ m k n : ℕ}
    (hm : m₁ + m₂ = m) (hk : k₁ + k₂ = k) (hn : n₁ + n₂ = n)
    (A₁ : Matrix (Fin m₁) (Fin k₁) R) (A₂ : Matrix (Fin m₂) (Fin k₂) R)
    (B₁ : Matrix (Fin k₁) (Fin n₁) R) (B₂ : Matrix (Fin k₂) (Fin n₂) R) :
    blockDiag2 hm hk A₁ A₂ * blockDiag2 hk hn B₁ B₂ =
      blockDiag2 hm hn (A₁ * B₁) (A₂ * B₂) := by
  rw [blockDiag2_def, blockDiag2_def, blockDiag2_def, reindex_apply, reindex_apply, reindex_apply,
    Matrix.submatrix_mul_equiv]
  simp [fromBlocks_multiply]

/-- Multiplication of conformable four-block diagonal matrices is blockwise. -/
theorem blockDiag4_mul {m₁ m₂ m₃ m₄ k₁ k₂ k₃ k₄ n₁ n₂ n₃ n₄ m k n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hk : k₁ + k₂ + k₃ + k₄ = k) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (A₁ : Matrix (Fin m₁) (Fin k₁) R) (A₂ : Matrix (Fin m₂) (Fin k₂) R)
    (A₃ : Matrix (Fin m₃) (Fin k₃) R) (A₄ : Matrix (Fin m₄) (Fin k₄) R)
    (B₁ : Matrix (Fin k₁) (Fin n₁) R) (B₂ : Matrix (Fin k₂) (Fin n₂) R)
    (B₃ : Matrix (Fin k₃) (Fin n₃) R) (B₄ : Matrix (Fin k₄) (Fin n₄) R) :
    blockDiag4 hm hk A₁ A₂ A₃ A₄ * blockDiag4 hk hn B₁ B₂ B₃ B₄ =
      blockDiag4 hm hn (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) (A₄ * B₄) := by
  simp only [blockDiag4_def, blockDiag2_mul]

/-- The two-block diagonal matrix of identities is the identity matrix. -/
@[simp]
theorem blockDiag2_one {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n) :
    blockDiag2 hn hn (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  ext i j
  simp [blockDiag2_def, reindex_apply, fromBlocks_one, Matrix.one_apply]

/-- The four-block diagonal matrix of identities is the identity matrix. -/
@[simp]
theorem blockDiag4_one {n₁ n₂ n₃ n₄ n : ℕ} (hn : n₁ + n₂ + n₃ + n₄ = n) :
    blockDiag4 hn hn (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R)
      (1 : Matrix (Fin n₃) (Fin n₃) R) (1 : Matrix (Fin n₄) (Fin n₄) R) = 1 := by
  simp only [blockDiag4_def, blockDiag2_one]

/-- A two-block diagonal matrix of units is a unit. -/
theorem isUnit_blockDiag2 {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {A : Matrix (Fin n₁) (Fin n₁) R} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (blockDiag2 hn hn A B) := by
  rcases hA with ⟨uA, rfl⟩; rcases hB with ⟨uB, rfl⟩
  exact ⟨⟨blockDiag2 hn hn uA.val uB.val, blockDiag2 hn hn uA.inv uB.inv,
    by rw [blockDiag2_mul, uA.val_inv, uB.val_inv, blockDiag2_one],
    by rw [blockDiag2_mul, uA.inv_val, uB.inv_val, blockDiag2_one]⟩, rfl⟩

/-- A four-block diagonal matrix of units is a unit. -/
theorem isUnit_blockDiag4 {n₁ n₂ n₃ n₄ n : ℕ} (hn : n₁ + n₂ + n₃ + n₄ = n)
    {A₁ : Matrix (Fin n₁) (Fin n₁) R} {A₂ : Matrix (Fin n₂) (Fin n₂) R}
    {A₃ : Matrix (Fin n₃) (Fin n₃) R} {A₄ : Matrix (Fin n₄) (Fin n₄) R}
    (h₁ : IsUnit A₁) (h₂ : IsUnit A₂) (h₃ : IsUnit A₃) (h₄ : IsUnit A₄) :
    IsUnit (blockDiag4 hn hn A₁ A₂ A₃ A₄) :=
  isUnit_blockDiag2 hn (isUnit_blockDiag2 rfl (isUnit_blockDiag2 rfl h₁ h₂) h₃) h₄

/-- Scalar multiplication distributes into `Matrix.blockDiag2`. -/
theorem blockDiag2_smul {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • blockDiag2 hm hn A B = blockDiag2 hm hn (c • A) (c • B) := by
  ext i j
  simp only [blockDiag2_def, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply]
  cases h₁ : finSumFinEquiv.symm (Fin.cast hm.symm i) <;>
    cases h₂ : finSumFinEquiv.symm (Fin.cast hn.symm j) <;> simp [h₁, h₂]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Subtraction distributes into `Matrix.blockDiag2` over a ring. -/
theorem blockDiag2_sub {m₁ m₂ n₁ n₂ m n : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A₁ A₂ : Matrix (Fin m₁) (Fin n₁) R) (B₁ B₂ : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiag2 hm hn A₁ B₁ - blockDiag2 hm hn A₂ B₂ =
      blockDiag2 hm hn (A₁ - A₂) (B₁ - B₂) := by
  ext i j
  simp only [blockDiag2_def, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply]
  cases h₁ : finSumFinEquiv.symm (Fin.cast hm.symm i) <;>
    cases h₂ : finSumFinEquiv.symm (Fin.cast hn.symm j) <;> simp [h₁, h₂]

end Ring

section ZeroOne

variable {R : Type*} [Zero R] [One R]

/-- Direct sum of `ε`-block `E`-matrices `kroneckerEpsBlockE (ε i)`. -/
def kroneckerEpsPencilE {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) : Matrix (Fin m) (Fin n) R :=
  sigmaRectBlockDiag ε (fun i ↦ ε i + 1) hm hn (fun i ↦ kroneckerEpsBlockE (ε i))

/-- Definitional expansion of `Matrix.kroneckerEpsPencilE`. -/
theorem kroneckerEpsPencilE_def {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) :
    kroneckerEpsPencilE (R := R) ε hm hn =
      sigmaRectBlockDiag ε (fun i ↦ ε i + 1) hm hn (fun i ↦ kroneckerEpsBlockE (ε i)) := by rfl

/-- Direct sum of `ε`-block `A`-matrices `kroneckerEpsBlockA (ε i)`. -/
def kroneckerEpsPencilA {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) : Matrix (Fin m) (Fin n) R :=
  sigmaRectBlockDiag ε (fun i ↦ ε i + 1) hm hn (fun i ↦ kroneckerEpsBlockA (ε i))

/-- Definitional expansion of `Matrix.kroneckerEpsPencilA`. -/
theorem kroneckerEpsPencilA_def {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) :
    kroneckerEpsPencilA (R := R) ε hm hn =
      sigmaRectBlockDiag ε (fun i ↦ ε i + 1) hm hn (fun i ↦ kroneckerEpsBlockA (ε i)) := by rfl

/-- Direct sum of `η`-block `E`-matrices `kroneckerEtaBlockE (η i)`. -/
def kroneckerEtaPencilE {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) : Matrix (Fin m) (Fin n) R :=
  sigmaRectBlockDiag (fun i ↦ η i + 1) η hm hn (fun i ↦ kroneckerEtaBlockE (η i))

/-- Definitional expansion of `Matrix.kroneckerEtaPencilE`. -/
theorem kroneckerEtaPencilE_def {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    kroneckerEtaPencilE (R := R) η hm hn =
      sigmaRectBlockDiag (fun i ↦ η i + 1) η hm hn (fun i ↦ kroneckerEtaBlockE (η i)) := by rfl

/-- Direct sum of `η`-block `A`-matrices `kroneckerEtaBlockA (η i)`. -/
def kroneckerEtaPencilA {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) : Matrix (Fin m) (Fin n) R :=
  sigmaRectBlockDiag (fun i ↦ η i + 1) η hm hn (fun i ↦ kroneckerEtaBlockA (η i))

/-- Definitional expansion of `Matrix.kroneckerEtaPencilA`. -/
theorem kroneckerEtaPencilA_def {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    kroneckerEtaPencilA (R := R) η hm hn =
      sigmaRectBlockDiag (fun i ↦ η i + 1) η hm hn (fun i ↦ kroneckerEtaBlockA (η i)) := by rfl

/-- The transpose of `kroneckerEpsPencilE` is `kroneckerEtaPencilE`. -/
@[simp]
theorem transpose_kroneckerEpsPencilE {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) :
    (kroneckerEpsPencilE (R := R) ε hm hn)ᵀ = kroneckerEtaPencilE ε hn hm := by
  rw [kroneckerEpsPencilE_def, kroneckerEtaPencilE_def, transpose_sigmaRectBlockDiag]; rfl

/-- The transpose of `kroneckerEtaPencilE` is `kroneckerEpsPencilE`. -/
@[simp]
theorem transpose_kroneckerEtaPencilE {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    (kroneckerEtaPencilE (R := R) η hm hn)ᵀ = kroneckerEpsPencilE η hn hm := by
  rw [← transpose_kroneckerEpsPencilE, transpose_transpose]

/-- The transpose of `kroneckerEpsPencilA` is `kroneckerEtaPencilA`. -/
@[simp]
theorem transpose_kroneckerEpsPencilA {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) :
    (kroneckerEpsPencilA (R := R) ε hm hn)ᵀ = kroneckerEtaPencilA ε hn hm := by
  rw [kroneckerEpsPencilA_def, kroneckerEtaPencilA_def, transpose_sigmaRectBlockDiag]; rfl

/-- The transpose of `kroneckerEtaPencilA` is `kroneckerEpsPencilA`. -/
@[simp]
theorem transpose_kroneckerEtaPencilA {p m n : ℕ} (η : Fin p → ℕ)
    (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    (kroneckerEtaPencilA (R := R) η hm hn)ᵀ = kroneckerEpsPencilA η hn hm := by
  rw [← transpose_kroneckerEpsPencilA, transpose_transpose]

/-- The right `m × p` block arising when permuting the columns of `kroneckerEpsPencilA` into
`[jordanNormalMatrix ε 0 hm, kroneckerEpsSplitRight ε hm]`: its `l`-th column has `1` in the
last row of block `l` (when `ε l > 0`) and `0` elsewhere. -/
def kroneckerEpsSplitRight {p m : ℕ} (ε : Fin p → ℕ) (hm : ∑ i, ε i = m) :
    Matrix (Fin m) (Fin p) R :=
  Matrix.of fun a l ↦
    let idx := (finSigmaFinEquiv.trans (finCongr hm)).symm a
    if idx.1 = l ∧ (idx.2 : ℕ) + 1 = ε idx.1 then 1 else 0

/-- Definitional expansion of `Matrix.kroneckerEpsSplitRight`. -/
theorem kroneckerEpsSplitRight_def {p m : ℕ} (ε : Fin p → ℕ) (hm : ∑ i, ε i = m) :
    kroneckerEpsSplitRight (R := R) ε hm =
      Matrix.of fun a l ↦
        let idx := (finSigmaFinEquiv.trans (finCongr hm)).symm a
        if idx.1 = l ∧ (idx.2 : ℕ) + 1 = ε idx.1 then 1 else 0 := by rfl

/-- Block-coordinate evaluation of `Matrix.kroneckerEpsSplitRight`. -/
@[simp]
theorem kroneckerEpsSplitRight_apply_block {p m : ℕ} (ε : Fin p → ℕ) (hm : ∑ i, ε i = m)
    (k l : Fin p) (i : Fin (ε k)) :
    kroneckerEpsSplitRight (R := R) ε hm (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) l =
      if k = l ∧ (i : ℕ) + 1 = ε k then 1 else 0 := by
  rw [kroneckerEpsSplitRight_def, of_apply]
  dsimp only
  have h : (finSigmaFinEquiv.trans (finCongr hm)).symm
      (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) = ⟨k, i⟩ :=
    (finSigmaFinEquiv.trans (finCongr hm)).symm_apply_apply ⟨k, i⟩
  rw [h]

end ZeroOne

end RectBlocks

/-! ### 3. Nilpotency, split `ε`-block form, and ranks -/

section Structural

/-- Every zero-eigenvalue Jordan normal matrix of size `n × n` is nilpotent of index at most `n`. -/
theorem jordanNormalMatrix_zero_pow_eq_zero {p n : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    (jordanNormalMatrix r (fun _ ↦ (0 : R)) hsum) ^ n = 0 := by
  rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow, ← sigmaBlockDiag_zero r hsum]
  congr 1; funext i; ext a b
  simp only [upperJordanBlock_pow_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs with hab
  · have hri : r i ≤ n :=
      hsum ▸ Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [zero_pow (by omega), mul_zero]
  · rfl

private def kroneckerEpsColEquiv {p m n : ℕ} (ε : Fin p → ℕ)
    (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) (hmp : m + p = n) : Fin n ≃ Fin n :=
  let e_m := finSigmaFinEquiv.trans (finCongr hm)
  let e_n := finSigmaFinEquiv.trans (finCongr hn)
  let e_sum := finSumFinEquiv.trans (finCongr hmp)
  let e_split : (Σ i : Fin p, Fin (ε i)) ⊕ Fin p ≃ Σ i : Fin p, Fin (ε i + 1) :=
    { toFun := fun x ↦ match x with
        | Sum.inl ⟨k, j⟩ => ⟨k, j.castSucc⟩ | Sum.inr k => ⟨k, Fin.last (ε k)⟩
      invFun := fun ⟨k, j⟩ ↦ if h : (j : ℕ) < ε k then Sum.inl ⟨k, ⟨j.val, h⟩⟩ else Sum.inr k
      left_inv := by rintro (⟨k, j⟩ | k) <;> simp
      right_inv := by
        rintro ⟨k, j⟩
        by_cases h : (j : ℕ) < ε k
        · simp [h]
        · have hj : j = Fin.last (ε k) := Fin.ext (by simp; omega)
          simp [hj] }
  (e_sum.symm.trans (Equiv.sumCongr e_m.symm (Equiv.refl _))).trans (e_split.trans e_n)

private theorem permMatrix_isUnit {n : ℕ} {R : Type*} [Semiring R] (e : Fin n ≃ Fin n) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix id e) := by
  refine ⟨⟨(1 : Matrix (Fin n) (Fin n) R).submatrix id e,
    (1 : Matrix (Fin n) (Fin n) R).submatrix id e.symm, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; rw [Matrix.mul_apply]; simp [Matrix.one_apply]

private theorem permMatrix_left_isUnit {n : ℕ} {R : Type*} [Semiring R] (e : Fin n ≃ Fin n) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix e id) := by
  refine ⟨⟨(1 : Matrix (Fin n) (Fin n) R).submatrix e id,
    (1 : Matrix (Fin n) (Fin n) R).submatrix e.symm id, ?_, ?_⟩, rfl⟩
  · ext i j; rw [Matrix.mul_apply]
    simp [Matrix.one_apply, Equiv.symm_apply_eq]
  · ext i j; rw [Matrix.mul_apply]
    simp [Matrix.one_apply, ← Equiv.eq_symm_apply]

private theorem mul_permMatrix_right {m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin m) (Fin n) R) (e : Fin n ≃ Fin n) :
    M * (1 : Matrix (Fin n) (Fin n) R).submatrix id e = M.submatrix id e := by
  ext i j; rw [Matrix.mul_apply]; simp [Matrix.one_apply]

private theorem permMatrix_left_mul {m n : ℕ} {R : Type*} [Semiring R]
    (e : Fin m ≃ Fin m) (M : Matrix (Fin m) (Fin n) R) :
    (1 : Matrix (Fin m) (Fin m) R).submatrix e id * M = M.submatrix e id := by
  ext i j; rw [Matrix.mul_apply]; simp [Matrix.one_apply]

/-- Right multiplication by an explicit column permutation matrix splits an `ε`-pencil into
`([I_m, 0], [J_0, B_ε])` where `J_0 = jordanNormalMatrix ε 0 hm` is nilpotent. -/
theorem exists_unit_kroneckerEpsPencil_split {p m n : ℕ} {R : Type*} [Semiring R]
    (ε : Fin p → ℕ) (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) (hmp : m + p = n) :
    ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q ∧
      kroneckerEpsPencilE (R := R) ε hm hn * Q =
        horizCat hmp (1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin p) R) ∧
      kroneckerEpsPencilA (R := R) ε hm hn * Q =
        horizCat hmp (jordanNormalMatrix ε (fun _ ↦ 0) hm) (kroneckerEpsSplitRight ε hm) := by
  let σ := kroneckerEpsColEquiv ε hm hn hmp
  let e_m : (Σ i : Fin p, Fin (ε i)) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hm)
  let e_sum : Fin m ⊕ Fin p ≃ Fin n := finSumFinEquiv.trans (finCongr hmp)
  refine ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix id σ, permMatrix_isUnit σ, ?_, ?_⟩
  · rw [mul_permMatrix_right]
    ext a b
    obtain ⟨⟨k, i⟩, rfl⟩ := e_m.surjective a
    obtain ⟨c, rfl⟩ := e_sum.surjective b
    cases c with
    | inl b' =>
      obtain ⟨⟨l, j⟩, rfl⟩ := e_m.surjective b'
      have hσ : σ (e_sum (Sum.inl (e_m ⟨l, j⟩))) =
          Fin.cast hn (finSigmaFinEquiv ⟨l, j.castSucc⟩) := by
        simp [σ, kroneckerEpsColEquiv, e_m, e_sum]
      have hcol : e_sum (Sum.inl (e_m ⟨l, j⟩)) = Fin.cast hmp (Fin.castAdd p (e_m ⟨l, j⟩)) := by
        simp [e_sum, finSumFinEquiv_apply_left]
      rw [submatrix_apply, id_eq, hσ, hcol, horizCat_apply_castAdd, kroneckerEpsPencilE_def]
      change sigmaRectBlockDiag _ _ _ _ _ (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) _ = _
      by_cases hkl : k = l
      · subst hkl
        rw [sigmaRectBlockDiag_apply_same, kroneckerEpsBlockE_apply, Matrix.one_apply]
        have hiff : (i : ℕ) = (j : ℕ) ↔ e_m ⟨k, i⟩ = e_m ⟨k, j⟩ := by
          simp [e_m.apply_eq_iff_eq, Fin.ext_iff]
        simp [hiff]
      · rw [sigmaRectBlockDiag_apply_ne _ _ _ _ _ hkl, Matrix.one_apply]
        have hne : e_m ⟨k, i⟩ ≠ e_m ⟨l, j⟩ := fun h ↦ hkl (congrArg Sigma.fst (e_m.injective h))
        simp [hne]
    | inr l =>
      have hσ : σ (e_sum (Sum.inr l)) = Fin.cast hn (finSigmaFinEquiv ⟨l, Fin.last (ε l)⟩) := by
        simp [σ, kroneckerEpsColEquiv, e_sum]
      have hcol : e_sum (Sum.inr l) = Fin.cast hmp (Fin.natAdd m l) := by
        simp [e_sum, finSumFinEquiv_apply_right]
      rw [submatrix_apply, id_eq, hσ, hcol, horizCat_apply_natAdd, Matrix.zero_apply,
        kroneckerEpsPencilE_def]
      change sigmaRectBlockDiag _ _ _ _ _ (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) _ = 0
      by_cases hkl : k = l
      · subst hkl
        rw [sigmaRectBlockDiag_apply_same, kroneckerEpsBlockE_apply]
        simp [Nat.ne_of_lt i.isLt]
      · rw [sigmaRectBlockDiag_apply_ne _ _ _ _ _ hkl]
  · rw [mul_permMatrix_right]
    ext a b
    obtain ⟨⟨k, i⟩, rfl⟩ := e_m.surjective a
    obtain ⟨c, rfl⟩ := e_sum.surjective b
    cases c with
    | inl b' =>
      obtain ⟨⟨l, j⟩, rfl⟩ := e_m.surjective b'
      have hσ : σ (e_sum (Sum.inl (e_m ⟨l, j⟩))) =
          Fin.cast hn (finSigmaFinEquiv ⟨l, j.castSucc⟩) := by
        simp [σ, kroneckerEpsColEquiv, e_m, e_sum]
      have hcol : e_sum (Sum.inl (e_m ⟨l, j⟩)) = Fin.cast hmp (Fin.castAdd p (e_m ⟨l, j⟩)) := by
        simp [e_sum, finSumFinEquiv_apply_left]
      rw [submatrix_apply, id_eq, hσ, hcol, horizCat_apply_castAdd, kroneckerEpsPencilA_def]
      change sigmaRectBlockDiag _ _ _ _ _ (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) _ =
        jordanNormalMatrix ε (fun _ ↦ 0) hm (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩))
          (Fin.cast hm (finSigmaFinEquiv ⟨l, j⟩))
      by_cases hkl : k = l
      · subst hkl
        rw [sigmaRectBlockDiag_apply_same, kroneckerEpsBlockA_apply,
          jordanNormalMatrix_apply_same, upperJordanBlock_apply]
        simp only [Fin.val_castSucc]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, eq_comm]
      · rw [sigmaRectBlockDiag_apply_ne _ _ _ _ _ hkl, jordanNormalMatrix_apply_ne _ _ _ hkl]
    | inr l =>
      have hσ : σ (e_sum (Sum.inr l)) = Fin.cast hn (finSigmaFinEquiv ⟨l, Fin.last (ε l)⟩) := by
        simp [σ, kroneckerEpsColEquiv, e_sum]
      have hcol : e_sum (Sum.inr l) = Fin.cast hmp (Fin.natAdd m l) := by
        simp [e_sum, finSumFinEquiv_apply_right]
      rw [submatrix_apply, id_eq, hσ, hcol, horizCat_apply_natAdd, kroneckerEpsPencilA_def]
      change sigmaRectBlockDiag _ _ _ _ _ (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) _ =
        kroneckerEpsSplitRight ε hm (Fin.cast hm (finSigmaFinEquiv ⟨k, i⟩)) l
      rw [kroneckerEpsSplitRight_apply_block]
      by_cases hkl : k = l
      · subst hkl; rw [sigmaRectBlockDiag_apply_same, kroneckerEpsBlockA_apply]; simp
      · rw [sigmaRectBlockDiag_apply_ne _ _ _ _ _ hkl]; simp [hkl]

/-- The `E`-part of a right-singular (`ε`) Kronecker pencil has full row rank `m = ∑ i, ε i`. -/
theorem rank_kroneckerEpsPencilE {p m n : ℕ} {K : Type*} [Field K]
    (ε : Fin p → ℕ) (hm : ∑ i, ε i = m) (hn : ∑ i, (ε i + 1) = n) :
    (kroneckerEpsPencilE (R := K) ε hm hn).rank = m := by
  have hmp : m + p = n := by
    rw [← hm, ← hn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  obtain ⟨Q, ⟨uQ, rfl⟩, hEQ, _⟩ := exists_unit_kroneckerEpsPencil_split (R := K) ε hm hn hmp
  have hrank_eq : (kroneckerEpsPencilE (R := K) ε hm hn).rank =
      (kroneckerEpsPencilE (R := K) ε hm hn * uQ.val).rank :=
    le_antisymm
      (by simpa [Matrix.mul_assoc] using
        Matrix.rank_mul_le_left (kroneckerEpsPencilE (R := K) ε hm hn * uQ.val) uQ.inv)
      (Matrix.rank_mul_le_left _ _)
  rw [hrank_eq, hEQ, ← Matrix.finrank_range_mulVecLin]
  have hsurj : Function.Surjective
      (horizCat hmp (1 : Matrix (Fin m) (Fin m) K) (0 : Matrix (Fin m) (Fin p) K)).mulVecLin := by
    intro y
    refine ⟨fun j ↦ match (finSumFinEquiv.trans (finCongr hmp)).symm j with
      | Sum.inl i => y i | Sum.inr _ => 0, ?_⟩
    ext i
    simp only [mulVecLin_apply, mulVec, dotProduct]
    rw [← (finSumFinEquiv.trans (finCongr hmp)).sum_comp, Fintype.sum_sum_type]
    have h1 : ∀ a : Fin m, horizCat hmp (1 : Matrix (Fin m) (Fin m) K)
        (0 : Matrix (Fin m) (Fin p) K) i ((finSumFinEquiv.trans (finCongr hmp)) (Sum.inl a)) =
        (1 : Matrix (Fin m) (Fin m) K) i a := fun a ↦ by
      simp [finSumFinEquiv_apply_left]
    have h2 : ∀ b : Fin p, horizCat hmp (1 : Matrix (Fin m) (Fin m) K)
        (0 : Matrix (Fin m) (Fin p) K) i ((finSumFinEquiv.trans (finCongr hmp)) (Sum.inr b)) =
        0 := fun b ↦ by
      simp [finSumFinEquiv_apply_right]
    simp only [Equiv.symm_apply_apply, h1, h2, zero_mul, Finset.sum_const_zero, add_zero]
    simp [Matrix.one_apply]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

/-- The `E`-part of a left-singular (`η`) Kronecker pencil has full column rank `n = ∑ i, η i`. -/
theorem rank_kroneckerEtaPencilE {p m n : ℕ} {K : Type*} [Field K]
    (η : Fin p → ℕ) (hm : ∑ i, (η i + 1) = m) (hn : ∑ i, η i = n) :
    (kroneckerEtaPencilE (R := K) η hm hn).rank = n := by
  rw [← transpose_kroneckerEpsPencilE (R := K) η hn hm, rank_transpose]
  exact rank_kroneckerEpsPencilE η hn hm

end Structural

/-! ### 4. Regular pencils, strict equivalence, and Weierstrass canonical form -/

section PencilsAndWeierstrass

/-- A square matrix pencil `(E, A)` over a commutative ring is *regular* if the polynomial
determinant `det(X • E - A)` is nonzero. -/
def IsRegularSquarePencil {n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin n) (Fin n) K) : Prop :=
  ((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C).det ≠ 0

/-- Characterization of `Matrix.IsRegularSquarePencil`. -/
theorem isRegularSquarePencil_iff {n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin n) (Fin n) K) :
    IsRegularSquarePencil E A ↔
      ((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C).det ≠ 0 := by rfl

/-- A rectangular matrix pencil `(E, A)` of size `m × n` is *regular* if `m = n` and the
associated square pencil is regular. -/
def IsRegularRectPencil {m n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ h : m = n,
    IsRegularSquarePencil (E.submatrix id (Fin.cast h)) (A.submatrix id (Fin.cast h))

/-- Characterization of `Matrix.IsRegularRectPencil`. -/
theorem isRegularRectPencil_iff {m n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) :
    IsRegularRectPencil E A ↔
      ∃ h : m = n,
        IsRegularSquarePencil (E.submatrix id (Fin.cast h)) (A.submatrix id (Fin.cast h)) := by rfl

/-- For square pencils, `IsRegularRectPencil` reduces to `IsRegularSquarePencil`. -/
@[simp]
theorem isRegularRectPencil_square_iff {n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin n) (Fin n) K) :
    IsRegularRectPencil E A ↔ IsRegularSquarePencil E A := by
  rw [isRegularRectPencil_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨rfl, by simpa using h⟩⟩

/-- Strict equivalence of two `m × n` matrix pencils `(E, A)` and `(E', A')`: there exist
invertible matrices `P` (`m × m`) and `Q` (`n × n`) with `P E Q = E'` and `P A Q = A'`. -/
def IsStrictlyEquivPencil {m n : ℕ} {R : Type*} [Semiring R]
    (E A E' A' : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R),
    IsUnit P ∧ IsUnit Q ∧ P * E * Q = E' ∧ P * A * Q = A'

/-- Characterization of `Matrix.IsStrictlyEquivPencil`. -/
theorem isStrictlyEquivPencil_iff {m n : ℕ} {R : Type*} [Semiring R]
    (E A E' A' : Matrix (Fin m) (Fin n) R) :
    IsStrictlyEquivPencil E A E' A' ↔
      ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R),
        IsUnit P ∧ IsUnit Q ∧ P * E * Q = E' ∧ P * A * Q = A' := by rfl

/-- Strict equivalence of matrix pencils is reflexive. -/
theorem IsStrictlyEquivPencil.refl {m n : ℕ} {R : Type*} [Semiring R]
    (E A : Matrix (Fin m) (Fin n) R) : IsStrictlyEquivPencil E A E A :=
  ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp⟩

/-- Strict equivalence of matrix pencils is symmetric. -/
theorem IsStrictlyEquivPencil.symm {m n : ℕ} {R : Type*} [Semiring R]
    {E A E' A' : Matrix (Fin m) (Fin n) R} (h : IsStrictlyEquivPencil E A E' A') :
    IsStrictlyEquivPencil E' A' E A := by
  rcases h with ⟨_, _, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hE, hA⟩
  exact ⟨uP.inv, uQ.inv, uP⁻¹.isUnit, uQ⁻¹.isUnit,
    by rw [← hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, uP.inv_val, Matrix.one_mul,
      Matrix.mul_assoc, uQ.val_inv, Matrix.mul_one],
    by rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, uP.inv_val, Matrix.one_mul,
      Matrix.mul_assoc, uQ.val_inv, Matrix.mul_one]⟩

/-- Strict equivalence of matrix pencils is transitive. -/
theorem IsStrictlyEquivPencil.trans {m n : ℕ} {R : Type*} [Semiring R]
    {E₁ A₁ E₂ A₂ E₃ A₃ : Matrix (Fin m) (Fin n) R}
    (h₁ : IsStrictlyEquivPencil E₁ A₁ E₂ A₂) (h₂ : IsStrictlyEquivPencil E₂ A₂ E₃ A₃) :
    IsStrictlyEquivPencil E₁ A₁ E₃ A₃ := by
  rcases h₁ with ⟨P₁, Q₁, hP₁, hQ₁, hE₁, hA₁⟩
  rcases h₂ with ⟨P₂, Q₂, hP₂, hQ₂, hE₂, hA₂⟩
  exact ⟨P₂ * P₁, Q₁ * Q₂, hP₂.mul hP₁, hQ₁.mul hQ₂,
    by calc (P₂ * P₁) * E₁ * (Q₁ * Q₂) = P₂ * (P₁ * E₁ * Q₁) * Q₂ := by simp only [Matrix.mul_assoc]
        _ = E₃ := by rw [hE₁, hE₂],
    by calc (P₂ * P₁) * A₁ * (Q₁ * Q₂) = P₂ * (P₁ * A₁ * Q₁) * Q₂ := by simp only [Matrix.mul_assoc]
        _ = A₃ := by rw [hA₁, hA₂]⟩

/-- Strict equivalence is preserved under transposition over a commutative semiring. -/
theorem IsStrictlyEquivPencil.transpose {m n : ℕ} {R : Type*} [CommSemiring R]
    {E A E' A' : Matrix (Fin m) (Fin n) R} (h : IsStrictlyEquivPencil E A E' A') :
    IsStrictlyEquivPencil Eᵀ Aᵀ E'ᵀ A'ᵀ := by
  rcases h with ⟨_, _, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hE, hA⟩
  exact ⟨uQ.valᵀ, uP.valᵀ,
    ⟨⟨uQ.valᵀ, uQ.invᵀ, by rw [← transpose_mul, uQ.inv_val, transpose_one],
      by rw [← transpose_mul, uQ.val_inv, transpose_one]⟩, rfl⟩,
    ⟨⟨uP.valᵀ, uP.invᵀ, by rw [← transpose_mul, uP.inv_val, transpose_one],
      by rw [← transpose_mul, uP.val_inv, transpose_one]⟩, rfl⟩,
    by rw [← hE, transpose_mul, transpose_mul, Matrix.mul_assoc],
    by rw [← hA, transpose_mul, transpose_mul, Matrix.mul_assoc]⟩

/-- Strict equivalence is preserved under forming two-block diagonal sums. -/
theorem IsStrictlyEquivPencil.blockDiag2 {m₁ m₂ n₁ n₂ m n : ℕ} {R : Type*} [Semiring R]
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    {E₁ A₁ E₁' A₁' : Matrix (Fin m₁) (Fin n₁) R}
    {E₂ A₂ E₂' A₂' : Matrix (Fin m₂) (Fin n₂) R}
    (h₁ : IsStrictlyEquivPencil E₁ A₁ E₁' A₁') (h₂ : IsStrictlyEquivPencil E₂ A₂ E₂' A₂') :
    IsStrictlyEquivPencil (Matrix.blockDiag2 hm hn E₁ E₂) (Matrix.blockDiag2 hm hn A₁ A₂)
      (Matrix.blockDiag2 hm hn E₁' E₂') (Matrix.blockDiag2 hm hn A₁' A₂') := by
  rcases h₁ with ⟨P₁, Q₁, hP₁, hQ₁, hE₁, hA₁⟩
  rcases h₂ with ⟨P₂, Q₂, hP₂, hQ₂, hE₂, hA₂⟩
  exact ⟨Matrix.blockDiag2 hm hm P₁ P₂, Matrix.blockDiag2 hn hn Q₁ Q₂,
    isUnit_blockDiag2 hm hP₁ hP₂, isUnit_blockDiag2 hn hQ₁ hQ₂,
    by rw [blockDiag2_mul, blockDiag2_mul, hE₁, hE₂],
    by rw [blockDiag2_mul, blockDiag2_mul, hA₁, hA₂]⟩

/-- Simultaneous row and column reindexing is a strict equivalence of matrix pencils. -/
theorem IsStrictlyEquivPencil.reindex {m n : ℕ} {R : Type*} [Semiring R]
    (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) (E A : Matrix (Fin m) (Fin n) R) :
    IsStrictlyEquivPencil E A (E.reindex e₁ e₂) (A.reindex e₁ e₂) :=
  ⟨(1 : Matrix (Fin m) (Fin m) R).submatrix e₁.symm id,
    (1 : Matrix (Fin n) (Fin n) R).submatrix id e₂.symm,
    permMatrix_left_isUnit e₁.symm, permMatrix_isUnit e₂.symm,
    by rw [permMatrix_left_mul, mul_permMatrix_right]; rfl,
    by rw [permMatrix_left_mul, mul_permMatrix_right]; rfl⟩

private theorem isUnit_sub_one_of_pow_eq_zero {n k : ℕ} {R : Type*} [Ring R]
    {N : Matrix (Fin n) (Fin n) R} (hN : N ^ k = 0) :
    ∃ u : (Matrix (Fin n) (Fin n) R)ˣ,
      u.val = N - 1 ∧ u.inv = -(∑ j ∈ Finset.range k, N ^ j) := by
  let S : Matrix (Fin n) (Fin n) R := ∑ j ∈ Finset.range k, N ^ j
  have hgs_r : S * (N - 1) = N ^ k - 1 := by simpa [S] using geom_sum_mul N k
  have hgs_l : (N - 1) * S = N ^ k - 1 := by simpa [S] using mul_geom_sum N k
  exact ⟨⟨N - 1, -S, by rw [mul_neg, hgs_l, hN, zero_sub, neg_neg],
    by rw [neg_mul, hgs_r, hN, zero_sub, neg_neg]⟩, rfl, rfl⟩

private def blockDiag2SigmaCore {q₁ q₂ : ℕ} (f₁ : Fin q₁ → ℕ) (f₂ : Fin q₂ → ℕ)
    (f : Fin (q₁ + q₂) → ℕ) (hf : ∀ k, f k = Sum.elim f₁ f₂ (finSumFinEquiv.symm k)) :
    (Σ i, Fin (f₁ i)) ⊕ (Σ j, Fin (f₂ j)) ≃ Σ k, Fin (f k) :=
  (Equiv.sumSigmaDistrib (fun x : Fin q₁ ⊕ Fin q₂ ↦ Fin (Sum.elim f₁ f₂ x))).symm.trans
    (Equiv.sigmaCongr finSumFinEquiv fun x ↦ finCongr (by rw [hf, Equiv.symm_apply_apply]))

private def blockDiag2SigmaEquiv {q₁ q₂ s₁ s₂ s : ℕ}
    (f₁ : Fin q₁ → ℕ) (f₂ : Fin q₂ → ℕ)
    (hs₁ : ∑ i, f₁ i = s₁) (hs₂ : ∑ i, f₂ i = s₂) (hs : s₁ + s₂ = s)
    (f : Fin (q₁ + q₂) → ℕ) (hf : ∀ k, f k = Sum.elim f₁ f₂ (finSumFinEquiv.symm k))
    (hs' : ∑ k, f k = s) : Fin s ≃ Fin s :=
  (finSumFinEquiv.trans (finCongr hs)).symm.trans
    ((Equiv.sumCongr (finSigmaFinEquiv.trans (finCongr hs₁)).symm
      (finSigmaFinEquiv.trans (finCongr hs₂)).symm).trans
      ((blockDiag2SigmaCore f₁ f₂ f hf).trans (finSigmaFinEquiv.trans (finCongr hs'))))

private theorem reindex_blockDiag2_sigmaRectBlockDiag
    {p₁ p₂ m₁ m₂ n₁ n₂ m n : ℕ} {R : Type*} [Zero R]
    (rm₁ rn₁ : Fin p₁ → ℕ) (rm₂ rn₂ : Fin p₂ → ℕ)
    (hm₁ : ∑ i, rm₁ i = m₁) (hn₁ : ∑ i, rn₁ i = n₁)
    (hm₂ : ∑ i, rm₂ i = m₂) (hn₂ : ∑ i, rn₂ i = n₂)
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (rm rn : Fin (p₁ + p₂) → ℕ)
    (hrm : ∀ i, rm i = Sum.elim rm₁ rm₂ (finSumFinEquiv.symm i))
    (hrn : ∀ i, rn i = Sum.elim rn₁ rn₂ (finSumFinEquiv.symm i))
    (hm' : ∑ i, rm i = m) (hn' : ∑ i, rn i = n)
    (B₁ : ∀ i, Matrix (Fin (rm₁ i)) (Fin (rn₁ i)) R)
    (B₂ : ∀ j, Matrix (Fin (rm₂ j)) (Fin (rn₂ j)) R)
    (B : ∀ k, Matrix (Fin (rm k)) (Fin (rn k)) R)
    (hB₁ : ∀ i a b, B (finSumFinEquiv (Sum.inl i)) (Fin.cast (by simp [hrm]) a)
      (Fin.cast (by simp [hrn]) b) = B₁ i a b)
    (hB₂ : ∀ j a b, B (finSumFinEquiv (Sum.inr j)) (Fin.cast (by simp [hrm]) a)
      (Fin.cast (by simp [hrn]) b) = B₂ j a b) :
    (blockDiag2 hm hn (sigmaRectBlockDiag rm₁ rn₁ hm₁ hn₁ B₁)
      (sigmaRectBlockDiag rm₂ rn₂ hm₂ hn₂ B₂)).reindex
        (blockDiag2SigmaEquiv rm₁ rm₂ hm₁ hm₂ hm rm hrm hm')
        (blockDiag2SigmaEquiv rn₁ rn₂ hn₁ hn₂ hn rn hrn hn') =
      sigmaRectBlockDiag rm rn hm' hn' B := by
  let eL₁ := finSigmaFinEquiv.trans (finCongr hm₁)
  let eL₂ := finSigmaFinEquiv.trans (finCongr hm₂)
  let eR₁ := finSigmaFinEquiv.trans (finCongr hn₁)
  let eR₂ := finSigmaFinEquiv.trans (finCongr hn₂)
  let eCoreM := blockDiag2SigmaCore rm₁ rm₂ rm hrm
  let eCoreN := blockDiag2SigmaCore rn₁ rn₂ rn hrn
  have hcore : (fromBlocks (blockDiagonal' B₁) 0 0 (blockDiagonal' B₂)).reindex eCoreM eCoreN =
      blockDiagonal' B := by
    ext x y
    obtain ⟨u, rfl⟩ := eCoreM.surjective x
    obtain ⟨v, rfl⟩ := eCoreN.surjective y
    rw [reindex_apply, submatrix_apply, eCoreM.symm_apply_apply, eCoreN.symm_apply_apply]
    rcases u with ⟨p, a⟩ | ⟨p, a⟩ <;> rcases v with ⟨q, b⟩ | ⟨q, b⟩
    · by_cases hpq : p = q
      · subst hpq
        change blockDiagonal' B₁ ⟨p, a⟩ ⟨p, b⟩ =
          blockDiagonal' B ⟨finSumFinEquiv (Sum.inl p), Fin.cast (by simp [hrm]) a⟩
            ⟨finSumFinEquiv (Sum.inl p), Fin.cast (by simp [hrn]) b⟩
        rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hB₁]
      · have hne : (finSumFinEquiv (Sum.inl p) : Fin (p₁ + p₂)) ≠
            finSumFinEquiv (Sum.inl q) := fun h ↦ hpq (Sum.inl.inj (finSumFinEquiv.injective h))
        change blockDiagonal' B₁ ⟨p, a⟩ ⟨q, b⟩ =
          blockDiagonal' B ⟨finSumFinEquiv (Sum.inl p), Fin.cast (by simp [hrm]) a⟩
            ⟨finSumFinEquiv (Sum.inl q), Fin.cast (by simp [hrn]) b⟩
        rw [blockDiagonal'_apply_ne _ _ _ hpq, blockDiagonal'_apply_ne _ _ _ hne]
    · have hne : (finSumFinEquiv (Sum.inl p) : Fin (p₁ + p₂)) ≠
          finSumFinEquiv (Sum.inr q) := fun h ↦ by cases finSumFinEquiv.injective h
      change (0 : R) = blockDiagonal' B ⟨finSumFinEquiv (Sum.inl p), Fin.cast (by simp [hrm]) a⟩
        ⟨finSumFinEquiv (Sum.inr q), Fin.cast (by simp [hrn]) b⟩
      rw [blockDiagonal'_apply_ne _ _ _ hne]
    · have hne : (finSumFinEquiv (Sum.inr p) : Fin (p₁ + p₂)) ≠
          finSumFinEquiv (Sum.inl q) := fun h ↦ by cases finSumFinEquiv.injective h
      change (0 : R) = blockDiagonal' B ⟨finSumFinEquiv (Sum.inr p), Fin.cast (by simp [hrm]) a⟩
        ⟨finSumFinEquiv (Sum.inl q), Fin.cast (by simp [hrn]) b⟩
      rw [blockDiagonal'_apply_ne _ _ _ hne]
    · by_cases hpq : p = q
      · subst hpq
        change blockDiagonal' B₂ ⟨p, a⟩ ⟨p, b⟩ =
          blockDiagonal' B ⟨finSumFinEquiv (Sum.inr p), Fin.cast (by simp [hrm]) a⟩
            ⟨finSumFinEquiv (Sum.inr p), Fin.cast (by simp [hrn]) b⟩
        rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hB₂]
      · have hne : (finSumFinEquiv (Sum.inr p) : Fin (p₁ + p₂)) ≠
            finSumFinEquiv (Sum.inr q) := fun h ↦ hpq (Sum.inr.inj (finSumFinEquiv.injective h))
        change blockDiagonal' B₂ ⟨p, a⟩ ⟨q, b⟩ =
          blockDiagonal' B ⟨finSumFinEquiv (Sum.inr p), Fin.cast (by simp [hrm]) a⟩
            ⟨finSumFinEquiv (Sum.inr q), Fin.cast (by simp [hrn]) b⟩
        rw [blockDiagonal'_apply_ne _ _ _ hpq, blockDiagonal'_apply_ne _ _ _ hne]
  let eM := blockDiag2SigmaEquiv rm₁ rm₂ hm₁ hm₂ hm rm hrm hm'
  let eN := blockDiag2SigmaEquiv rn₁ rn₂ hn₁ hn₂ hn rn hrn hn'
  have hfb : fromBlocks (sigmaRectBlockDiag rm₁ rn₁ hm₁ hn₁ B₁) 0 0
      (sigmaRectBlockDiag rm₂ rn₂ hm₂ hn₂ B₂) =
      (fromBlocks (blockDiagonal' B₁) 0 0 (blockDiagonal' B₂)).reindex
        (eL₁.sumCongr eL₂) (eR₁.sumCongr eR₂) := by
    ext (i | j) (k | l) <;> rfl
  rw [blockDiag2_def, hfb, sigmaRectBlockDiag_def, ← hcore]
  ext i j
  obtain ⟨u, rfl⟩ := (eCoreM.trans (finSigmaFinEquiv.trans (finCongr hm'))).surjective i
  obtain ⟨v, rfl⟩ := (eCoreN.trans (finSigmaFinEquiv.trans (finCongr hn'))).surjective j
  have hiu : eM.symm ((eCoreM.trans (finSigmaFinEquiv.trans (finCongr hm'))) u) =
      (finSumFinEquiv.trans (finCongr hm)) ((eL₁.sumCongr eL₂) u) := by
    apply eM.injective
    rw [eM.apply_symm_apply]
    simp only [eM, blockDiag2SigmaEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, eL₁, eL₂, eCoreM]
    cases u <;> simp [Equiv.symm_apply_apply]
  have hjv : eN.symm ((eCoreN.trans (finSigmaFinEquiv.trans (finCongr hn'))) v) =
      (finSumFinEquiv.trans (finCongr hn)) ((eR₁.sumCongr eR₂) v) := by
    apply eN.injective
    rw [eN.apply_symm_apply]
    simp only [eN, blockDiag2SigmaEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, eR₁, eR₂, eCoreN]
    cases v <;> simp [Equiv.symm_apply_apply]
  let fM := finSigmaFinEquiv.trans (finCongr hm')
  let fN := finSigmaFinEquiv.trans (finCongr hn')
  let gM := finSumFinEquiv.trans (finCongr hm)
  let gN := finSumFinEquiv.trans (finCongr hn)
  change (fromBlocks (blockDiagonal' B₁) 0 0 (blockDiagonal' B₂))
      ((eL₁.sumCongr eL₂).symm (gM.symm (eM.symm (fM (eCoreM u)))))
      ((eR₁.sumCongr eR₂).symm (gN.symm (eN.symm (fN (eCoreN v))))) =
    (fromBlocks (blockDiagonal' B₁) 0 0 (blockDiagonal' B₂))
      (eCoreM.symm (fM.symm (fM (eCoreM u))))
      (eCoreN.symm (fN.symm (fN (eCoreN v))))
  change eM.symm (fM (eCoreM u)) = gM ((eL₁.sumCongr eL₂) u) at hiu
  change eN.symm (fN (eCoreN v)) = gN ((eR₁.sumCongr eR₂) v) at hjv
  rw [hiu, hjv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem exists_isSimilar_jordanNormalMatrix_partition {p n : ℕ} {K : Type*} [Field K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    ∃ (nf nσ pf pσ : ℕ) (rf : Fin pf → ℕ) (μf : Fin pf → K) (rσ : Fin pσ → ℕ)
      (hsum_f : ∑ i, rf i = nf) (hsum_σ : ∑ i, rσ i = nσ) (hdim : nf + nσ = n),
      (∀ i, 0 < rf i) ∧ (∀ i, μf i ≠ 0) ∧ (∀ i, 0 < rσ i) ∧
      IsSimilar (jordanNormalMatrix r μ hsum)
        (blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
          (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)) := by
  classical
  let e_f := Fintype.equivFin {i : Fin p // μ i ≠ 0}
  let e_σ := Fintype.equivFin {i : Fin p // ¬(μ i ≠ 0)}
  let pf := Fintype.card {i : Fin p // μ i ≠ 0}
  let pσ := Fintype.card {i : Fin p // ¬(μ i ≠ 0)}
  let rf : Fin pf → ℕ := fun i ↦ r (e_f.symm i).val
  let μf : Fin pf → K := fun i ↦ μ (e_f.symm i).val
  let rσ : Fin pσ → ℕ := fun j ↦ r (e_σ.symm j).val
  let nf := ∑ i, rf i
  let nσ := ∑ j, rσ j
  let e_part : Fin p ≃ Fin (pf + pσ) :=
    ((Equiv.sumCompl (fun i : Fin p ↦ μ i ≠ 0)).symm.trans
      (Equiv.sumCongr e_f e_σ)).trans finSumFinEquiv
  let r' : Fin (pf + pσ) → ℕ := fun k ↦ Sum.elim rf rσ (finSumFinEquiv.symm k)
  let μ' : Fin (pf + pσ) → K := fun k ↦ Sum.elim μf (fun _ ↦ 0) (finSumFinEquiv.symm k)
  have hr_eq : ∀ i, r' (e_part i) = r i := by
    intro i; dsimp only [r', e_part, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    by_cases h : μ i ≠ 0
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin p ↦ μ i ≠ 0) h]; simp [rf]
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin p ↦ μ i ≠ 0) h]; simp [rσ]
  have hμ_eq : ∀ i, μ' (e_part i) = μ i := by
    intro i; dsimp only [μ', e_part, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    by_cases h : μ i ≠ 0
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin p ↦ μ i ≠ 0) h]; simp [μf]
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin p ↦ μ i ≠ 0) h]; simp [not_not.mp h]
  have hsum' : ∑ k, r' k = n := by
    rw [← hsum]
    exact Fintype.sum_equiv e_part.symm _ _ (fun k ↦ by simpa using hr_eq (e_part.symm k))
  have hdim : nf + nσ = n := by
    rw [← hsum']
    change (∑ i, Sum.elim rf rσ (Sum.inl i)) + (∑ j, Sum.elim rf rσ (Sum.inr j)) = ∑ k, r' k
    rw [← Fintype.sum_sum_type]
    exact Fintype.sum_equiv finSumFinEquiv _ _ (fun x ↦ by simp [r'])
  refine ⟨nf, nσ, pf, pσ, rf, μf, rσ, rfl, rfl, hdim,
    fun i ↦ hr _, fun i ↦ (e_f.symm i).property, fun j ↦ hr _, ?_⟩
  have hsim1 : IsSimilar (jordanNormalMatrix r μ hsum) (jordanNormalMatrix r' μ' hsum') :=
    isSimilar_jordanNormalMatrix_equiv hsum hsum' e_part hr_eq hμ_eq
  let e := blockDiag2SigmaEquiv rf rσ rfl rfl hdim r' (fun _ ↦ rfl) hsum'
  have hre' : (blockDiag2 hdim hdim (jordanNormalMatrix rf μf rfl)
      (jordanNormalMatrix rσ (fun _ ↦ 0) rfl)).reindex e e =
      jordanNormalMatrix r' μ' hsum' := by
    rw [jordanNormalMatrix_def, jordanNormalMatrix_def, jordanNormalMatrix_def,
      ← sigmaRectBlockDiag_eq_sigmaBlockDiag, ← sigmaRectBlockDiag_eq_sigmaBlockDiag,
      ← sigmaRectBlockDiag_eq_sigmaBlockDiag]
    exact reindex_blockDiag2_sigmaRectBlockDiag rf rf rσ rσ rfl rfl rfl rfl hdim hdim r' r'
      (fun _ ↦ rfl) (fun _ ↦ rfl) hsum' hsum'
      (fun i ↦ upperJordanBlock (rf i) (μf i)) (fun j ↦ upperJordanBlock (rσ j) 0)
      (fun k ↦ upperJordanBlock (r' k) (μ' k))
      (fun i a b ↦ by simp only [r', μ', upperJordanBlock_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Fin.val_cast, Fin.ext_iff])
      (fun j a b ↦ by simp only [r', μ', upperJordanBlock_apply, Equiv.symm_apply_apply,
        Sum.elim_inr, Fin.val_cast, Fin.ext_iff])
  exact hsim1.trans (by rw [← hre']; exact (IsSimilar.reindex e _).symm)

/-- **Weierstrass Canonical Form**: every square regular matrix pencil `(E, A)` over an
algebraically closed field `K` is strictly equivalent to a two-block diagonal pencil
`(diag(I_{nf}, J_σ), diag(J_f, I_{nσ}))`, where `J_f` is a Jordan normal matrix and `J_σ` is a
nilpotent Jordan normal matrix (all eigenvalues `0`). -/
theorem exists_weierstrassCanonicalForm {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (E A : Matrix (Fin n) (Fin n) K) (hreg : IsRegularSquarePencil E A) :
    ∃ (nf nσ pf pσ : ℕ) (rf : Fin pf → ℕ) (μf : Fin pf → K) (rσ : Fin pσ → ℕ)
      (hsum_f : ∑ i, rf i = nf) (hsum_σ : ∑ i, rσ i = nσ) (hdim : nf + nσ = n)
      (P Q : Matrix (Fin n) (Fin n) K),
      (∀ i, 0 < rf i) ∧ (∀ i, 0 < rσ i) ∧ IsUnit P ∧ IsUnit Q ∧
      P * E * Q = blockDiag2 hdim hdim (1 : Matrix (Fin nf) (Fin nf) K)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) ∧
      P * A * Q = blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) K) := by
  classical
  have hpoly : ((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C).det ≠ 0 :=
    (isRegularSquarePencil_iff E A).mp hreg
  obtain ⟨lam, hlam_notMem⟩ := Infinite.exists_notMem_finset
    (((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C).det).roots.toFinset
  have hlam : (((Polynomial.X : K[X]) • E.map Polynomial.C -
      A.map Polynomial.C).det).eval lam ≠ 0 := fun h0 ↦
    hlam_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly).mpr h0))
  have hdetM : (lam • E - A).det ≠ 0 := by
    have hmap : (Polynomial.evalRingHom lam).mapMatrix
        ((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C) = lam • E - A := by
      ext i j; simp; ring
    have hev := RingHom.map_det (Polynomial.evalRingHom lam)
      ((Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C)
    rw [hmap] at hev; exact hev ▸ hlam
  obtain ⟨uM, huM⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetM)
  let E' : Matrix (Fin n) (Fin n) K := uM.inv * E
  let A' : Matrix (Fin n) (Fin n) K := uM.inv * A
  have hA'_eq : A' = lam • E' - 1 := by
    have h1 : lam • E' - A' = 1 := by
      calc lam • E' - A' = uM.inv * (lam • E - A) := by simp [E', A', Matrix.mul_sub]
        _ = 1 := by rw [← huM, uM.inv_val]
    exact eq_sub_of_add_eq' (by rw [← h1]; abel)
  obtain ⟨p, r, μ, hsum, hr, hsimE'⟩ := exists_isSimilar_jordanNormalMatrix E'
  obtain ⟨nf, nσ, pf₀, pσ₀, rf₀, μf₀, rσ₀, hsum_f₀, hsum_σ₀, hdim, _, hμf₀, _, hsimPart⟩ :=
    exists_isSimilar_jordanNormalMatrix_partition r μ hsum hr
  obtain ⟨T, hT⟩ := isSimilar_iff.mp (hsimE'.trans hsimPart)
  let Ef : Matrix (Fin nf) (Fin nf) K := jordanNormalMatrix rf₀ μf₀ hsum_f₀
  let Eσ : Matrix (Fin nσ) (Fin nσ) K := jordanNormalMatrix rσ₀ (fun _ ↦ 0) hsum_σ₀
  have hTA' : T.val * A' * T.inv = blockDiag2 hdim hdim (lam • Ef - 1) (lam • Eσ - 1) := by
    rw [hA'_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hT,
      Matrix.mul_one, T.val_inv, blockDiag2_smul, ← blockDiag2_one hdim, blockDiag2_sub]
  have hEf_unit : IsUnit Ef := by
    choose uBlk huBlk using fun i : Fin pf₀ ↦
      show IsUnit (upperJordanBlock (rf₀ i) (μf₀ i)) by
        simpa using isUnit_upperJordanBlock_sub_of_ne (K := K) (rf₀ i) (hμf₀ i)
    refine ⟨⟨sigmaBlockDiag rf₀ hsum_f₀ (fun i ↦ (uBlk i).val),
      sigmaBlockDiag rf₀ hsum_f₀ (fun i ↦ (uBlk i).inv), ?_, ?_⟩, ?_⟩
    · rw [← sigmaBlockDiag_mul]
      exact (congrArg (sigmaBlockDiag rf₀ hsum_f₀)
        (funext fun i ↦ (uBlk i).val_inv)).trans (sigmaBlockDiag_one rf₀ hsum_f₀)
    · rw [← sigmaBlockDiag_mul]
      exact (congrArg (sigmaBlockDiag rf₀ hsum_f₀)
        (funext fun i ↦ (uBlk i).inv_val)).trans (sigmaBlockDiag_one rf₀ hsum_f₀)
    · simp only [Ef, jordanNormalMatrix_def]; congr 1; funext i; exact huBlk i
  rcases hEf_unit with ⟨uEf, huEf⟩
  obtain ⟨pf, rf, μf, hsum_f, hrf, hsimAf⟩ :=
    exists_isSimilar_jordanNormalMatrix (uEf.inv * (lam • Ef - 1))
  obtain ⟨Sf, hSf⟩ := isSimilar_iff.mp hsimAf
  have hEσ_nil : Eσ ^ nσ = 0 := jordanNormalMatrix_zero_pow_eq_zero rσ₀ hsum_σ₀
  obtain ⟨uAσ, huAσ_val, huAσ_inv⟩ :=
    isUnit_sub_one_of_pow_eq_zero (show (lam • Eσ) ^ nσ = 0 by rw [smul_pow, hEσ_nil, smul_zero])
  have hcomm : Commute uAσ.inv Eσ := by
    rw [huAσ_inv]
    exact Commute.neg_left (Commute.sum_left _ _ _ fun j _ ↦
      ((Commute.refl Eσ).smul_left lam).pow_left j)
  have hN'_nil : (uAσ.inv * Eσ) ^ nσ = 0 := by rw [hcomm.mul_pow, hEσ_nil, Matrix.mul_zero]
  obtain ⟨pσ, rσ, μσ, hsum_σ, hrσ, hsimN'⟩ := exists_isSimilar_jordanNormalMatrix (uAσ.inv * Eσ)
  have hμσ_zero : μσ = fun _ ↦ 0 := by
    funext k
    have hpow0 : (jordanNormalMatrix rσ μσ hsum_σ) ^ nσ = 0 :=
      ((hsimN'.pow nσ).symm.trans (by rw [hN'_nil])).eq_zero_of_isSimilar_zero
    have hdiag : ((jordanNormalMatrix rσ μσ hsum_σ) ^ nσ)
        (Fin.cast hsum_σ (finSigmaFinEquiv ⟨k, ⟨0, hrσ k⟩⟩))
        (Fin.cast hsum_σ (finSigmaFinEquiv ⟨k, ⟨0, hrσ k⟩⟩)) = (μσ k) ^ nσ := by
      rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow, sigmaBlockDiag_apply_same,
        upperJordanBlock_pow_apply]; simp
    exact eq_zero_of_pow_eq_zero (by rw [← hdiag, hpow0]; rfl)
  obtain ⟨Sσ, hSσ⟩ := isSimilar_iff.mp (show IsSimilar (uAσ.inv * Eσ)
    (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) by rwa [hμσ_zero] at hsimN')
  let Pf := Sf.val * uEf.inv
  let Pσ := Sσ.val * uAσ.inv
  refine ⟨nf, nσ, pf, pσ, rf, μf, rσ, hsum_f, hsum_σ, hdim,
    blockDiag2 hdim hdim Pf Pσ * T.val * uM.inv,
    T.inv * blockDiag2 hdim hdim Sf.inv Sσ.inv, hrf, hrσ,
    ((isUnit_blockDiag2 hdim (Sf.isUnit.mul uEf⁻¹.isUnit)
      (Sσ.isUnit.mul uAσ⁻¹.isUnit)).mul T.isUnit).mul uM⁻¹.isUnit,
    T⁻¹.isUnit.mul (isUnit_blockDiag2 hdim Sf⁻¹.isUnit Sσ⁻¹.isUnit), ?_, ?_⟩
  · calc blockDiag2 hdim hdim Pf Pσ * T.val * uM.inv * E *
          (T.inv * blockDiag2 hdim hdim Sf.inv Sσ.inv)
        = blockDiag2 hdim hdim Pf Pσ * (T.val * E' * T.inv) *
          blockDiag2 hdim hdim Sf.inv Sσ.inv := by simp only [E', Matrix.mul_assoc]
      _ = blockDiag2 hdim hdim (Pf * Ef * Sf.inv) (Pσ * Eσ * Sσ.inv) := by
          rw [hT, blockDiag2_mul, blockDiag2_mul]
      _ = blockDiag2 hdim hdim 1 (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) := by
          congr 1
          · calc Pf * Ef * Sf.inv = Sf.val * (uEf.inv * uEf.val) * Sf.inv := by
                  simp only [Pf, huEf, Matrix.mul_assoc]
              _ = 1 := by rw [uEf.inv_val, Matrix.mul_one, Sf.val_inv]
          · simpa only [Pσ, Matrix.mul_assoc] using hSσ
  · calc blockDiag2 hdim hdim Pf Pσ * T.val * uM.inv * A *
          (T.inv * blockDiag2 hdim hdim Sf.inv Sσ.inv)
        = blockDiag2 hdim hdim Pf Pσ * (T.val * A' * T.inv) *
          blockDiag2 hdim hdim Sf.inv Sσ.inv := by simp only [A', Matrix.mul_assoc]
      _ = blockDiag2 hdim hdim (Pf * (lam • Ef - 1) * Sf.inv)
            (Pσ * (lam • Eσ - 1) * Sσ.inv) := by
          rw [hTA', blockDiag2_mul, blockDiag2_mul]
      _ = blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f) 1 := by
          congr 1
          · simpa only [Pf, Matrix.mul_assoc] using hSf
          · calc Pσ * (lam • Eσ - 1) * Sσ.inv = Sσ.val * (uAσ.inv * uAσ.val) * Sσ.inv := by
                  simp only [Pσ, huAσ_val, Matrix.mul_assoc]
              _ = 1 := by rw [uAσ.inv_val, Matrix.mul_one, Sσ.val_inv]

end PencilsAndWeierstrass

end Matrix
