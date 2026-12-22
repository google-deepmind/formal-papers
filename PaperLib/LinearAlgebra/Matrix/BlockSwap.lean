/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Product-Index Block Transposition and Rectangular 1D Block-Circulant FFT Diagonalization

General theory of product-index block transposition (`PaperLib.Matrix.prodSwap`) switching between
time-outer/state-inner (TOSI, `Fin N × α`) and state-outer/time-inner (SOTI, `α × Fin N`)
block layouts, its compatibility with canonical `Matrix.blockDiagRect` (from
`PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`), and the unitary 1D FFT (`Matrix.unitaryDFT1D`)
block-diagonalization and converse characterization of rectangular 1D block-circulant matrices
(`Matrix.IsBlockCirculant`, `Matrix.blockCirculant`, `Matrix.blockCirculantFreq`) inside
`PaperLib.Matrix`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.prodSwap`: product-index block transposition reindexing `(ι₁ × α₁) × (ι₂ × α₂)`
  matrices to `(α₁ × ι₁) × (α₂ × ι₂)`.
* `PaperLib.Matrix.prodSwapLinearEquiv`: `PaperLib.Matrix.prodSwap` bundled as an `R`-linear
  equivalence via `Matrix.reindexLinearEquiv`.
* `PaperLib.Matrix.prodSwapRingEquiv`: `PaperLib.Matrix.prodSwap` bundled as a ring equivalence on
  square block-indexed matrices via `Matrix.reindexRingEquiv`.
* `PaperLib.Matrix.blockFourierBlocks`: frequency-`k` rectangular `α × β` Fourier symbol block of a
  TOSI complex matrix, scaled from `Matrix.unitaryDFT1D`.

## Main results

* `PaperLib.Matrix.prodSwap_prodSwap`, `PaperLib.Matrix.prodSwap_injective`,
  `PaperLib.Matrix.prodSwap_inj`, `PaperLib.Matrix.prodSwap_zero`, `PaperLib.Matrix.prodSwap_one`,
  `PaperLib.Matrix.prodSwap_add`, `PaperLib.Matrix.prodSwap_sub`, `PaperLib.Matrix.prodSwap_neg`,
  `PaperLib.Matrix.prodSwap_smul`, `PaperLib.Matrix.prodSwap_map`,
  `PaperLib.Matrix.prodSwap_transpose`, `PaperLib.Matrix.prodSwap_conjTranspose`,
  `PaperLib.Matrix.prodSwap_mul`, `PaperLib.Matrix.prodSwap_mul_eq`,
  `PaperLib.Matrix.prodSwap_mulVec`, `PaperLib.Matrix.prodSwap_mulVec'`,
  `PaperLib.Matrix.prodSwap_kronecker_of_commute`, `PaperLib.Matrix.prodSwap_kronecker`,
  `PaperLib.Matrix.prodSwap_eq_kroneckerComm_mul`, `PaperLib.Matrix.coe_prodSwapLinearEquiv`,
  `PaperLib.Matrix.prodSwapLinearEquiv_symm`, `PaperLib.Matrix.coe_prodSwapRingEquiv`,
  `PaperLib.Matrix.prodSwapRingEquiv_symm`:
  algebraic, matrix-vector, equivalence, and Kronecker commutation identities for
  `PaperLib.Matrix.prodSwap`.
* `PaperLib.Matrix.prodSwap_blockDiagRect`,
  `PaperLib.Matrix.blockDiagRect_eq_prodSwap_blockDiagonal`,
  `PaperLib.Matrix.blockDiagRect_injective`, `PaperLib.Matrix.blockDiagRect_inj`,
  `PaperLib.Matrix.diagonal_kronecker_eq_blockDiagRect`,
  `PaperLib.Matrix.one_kronecker_eq_blockDiagRect`, `PaperLib.Matrix.prodSwap_blockDiagRect_apply`,
  `PaperLib.Matrix.blockDiagRect_mulVec_apply_eq_sum`,
  `PaperLib.Matrix.blockDiagRect_mulVec_eq_sum_diagonal_mulVec`,
  `PaperLib.Matrix.conjTranspose_blockDiagRect_mulVec_apply_eq_sum`,
  `PaperLib.Matrix.conjTranspose_blockDiagRect_mulVec_eq_sum_diagonal_mulVec`:
  swap, Kronecker factorization, and TOSI–SOTI action bridge for `Matrix.blockDiagRect`.
* `PaperLib.Matrix.blockFourierBlocks_eq_blockCirculantFreq_neg`,
  `PaperLib.Matrix.blockFourierBlocks_blockCirculant`,
  `PaperLib.Matrix.blockCirculantFreq_eq_blockFourierBlocks_neg`,
  `PaperLib.Matrix.IsBlockCirculant.kronecker_unitaryDFT1D_mul`,
  `PaperLib.Matrix.IsBlockCirculant.eq_unitaryDFT1D_mul_blockDiagRect`,
  `PaperLib.Matrix.IsBlockCirculant.conjTranspose_eq_unitaryDFT1D_mul_blockDiagRect`,
  `PaperLib.Matrix.IsBlockCirculant.blockFourierBlocks_conjTranspose`,
  `PaperLib.Matrix.isBlockCirculant_of_eq_unitaryDFT1D_mul_blockDiagRect`,
  `PaperLib.Matrix.isBlockCirculant_iff_exists_blockDiagRect_unitaryDFT1D`:
  unitary 1D FFT block-diagonalization and converse characterization of rectangular 1D
  block-circulant matrices.
* `PaperLib.Matrix.isBlockCirculant_prodSwap_of_forall_circulant`,
  `PaperLib.Matrix.IsBlockCirculant.forall_circulant_prodSwap`,
  `PaperLib.Matrix.isBlockCirculant_prodSwap_iff_exists_circulant`,
  `PaperLib.Matrix.isBlockCirculant_iff_exists_circulant_prodSwap`,
  `PaperLib.Matrix.kronecker_unitaryDFT1D_mul_of_forall_circulant`:
  SOTI circulant-block equivalence and FFT block-diagonalization.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  Cambridge, 1991, doi:10.1017/cbo9780511840371, ISBN 978-0-521-46713-1.
* R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in Communications
  and Information Theory **2** (2006), no. 3, 155–239, doi:10.1561/0100000006.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2012, doi:10.56021/9781421407944, ISBN 978-1-4214-0859-0.
* Sreeram Venkat, Milinda Fernando, Stefan Henneking, Omar Ghattas, *Fast and Scalable FFT-Based
  GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices with Application to Linear
  Inverse Problems Governed by Autonomous Dynamical Systems*, arXiv:2407.13066 (2024) (source
  licensed under CC BY 4.0).

## Tags

block matrix, block transposition, block circulant, Kronecker product, discrete Fourier transform
-/

public section

open Matrix
open scoped BigOperators Kronecker Matrix

namespace PaperLib.Matrix

/-! ### 1. Product-Index Block Transposition (`PaperLib.Matrix.prodSwap`) -/

section ProdSwap

/-- Product-index block transposition sending a matrix on `(ι₁ × α₁) × (ι₂ × α₂)` to the
index-swapped matrix on `(α₁ × ι₁) × (α₂ × ι₂)` via `Equiv.prodComm`. -/
@[expose]
def prodSwap {ι₁ α₁ ι₂ α₂ R : Type*} (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    Matrix (α₁ × ι₁) (α₂ × ι₂) R :=
  A.reindex (Equiv.prodComm ι₁ α₁) (Equiv.prodComm ι₂ α₂)

/-- Definitional expansion of `PaperLib.Matrix.prodSwap`. -/
theorem prodSwap_def {ι₁ α₁ ι₂ α₂ R : Type*} (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap A = A.reindex (Equiv.prodComm ι₁ α₁) (Equiv.prodComm ι₂ α₂) := rfl

@[simp, grind =]
theorem prodSwap_apply {ι₁ α₁ ι₂ α₂ R : Type*} (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R)
    (a : α₁) (i : ι₁) (b : α₂) (j : ι₂) :
    prodSwap A (a, i) (b, j) = A (i, a) (j, b) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.prodSwap` using `Prod.swap`. -/
theorem prodSwap_apply_swap {ι₁ α₁ ι₂ α₂ R : Type*} (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R)
    (p : α₁ × ι₁) (q : α₂ × ι₂) :
    prodSwap A p q = A p.swap q.swap := rfl

/-- `PaperLib.Matrix.prodSwap` is an involution. -/
@[simp]
theorem prodSwap_prodSwap {ι₁ α₁ ι₂ α₂ R : Type*} (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (prodSwap A) = A := rfl

/-- `PaperLib.Matrix.prodSwap` is injective. -/
theorem prodSwap_injective {ι₁ α₁ ι₂ α₂ R : Type*} :
    Function.Injective (prodSwap :
      Matrix (ι₁ × α₁) (ι₂ × α₂) R → Matrix (α₁ × ι₁) (α₂ × ι₂) R) :=
  fun _ _ h ↦ by simpa only [prodSwap_prodSwap] using congrArg prodSwap h

/-- Equality under `PaperLib.Matrix.prodSwap` is equivalent to equality of the underlying
matrices. -/
@[simp]
theorem prodSwap_inj {ι₁ α₁ ι₂ α₂ R : Type*} {A B : Matrix (ι₁ × α₁) (ι₂ × α₂) R} :
    prodSwap A = prodSwap B ↔ A = B :=
  prodSwap_injective.eq_iff

/-- `PaperLib.Matrix.prodSwap` maps the zero matrix to zero. -/
@[simp]
theorem prodSwap_zero {ι₁ α₁ ι₂ α₂ R : Type*} [Zero R] :
    prodSwap (0 : Matrix (ι₁ × α₁) (ι₂ × α₂) R) = 0 := rfl

/-- `PaperLib.Matrix.prodSwap` maps the identity matrix to the identity matrix. -/
@[simp]
theorem prodSwap_one {ι₁ α₁ R : Type*} [DecidableEq ι₁] [DecidableEq α₁] [Zero R] [One R] :
    prodSwap (1 : Matrix (ι₁ × α₁) (ι₁ × α₁) R) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [prodSwap_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]

/-- `PaperLib.Matrix.prodSwap` preserves matrix addition. -/
@[simp]
theorem prodSwap_add {ι₁ α₁ ι₂ α₂ R : Type*} [Add R]
    (A B : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (A + B) = prodSwap A + prodSwap B := rfl

/-- `PaperLib.Matrix.prodSwap` preserves matrix subtraction. -/
@[simp]
theorem prodSwap_sub {ι₁ α₁ ι₂ α₂ R : Type*} [Sub R]
    (A B : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (A - B) = prodSwap A - prodSwap B := rfl

/-- `PaperLib.Matrix.prodSwap` preserves matrix negation. -/
@[simp]
theorem prodSwap_neg {ι₁ α₁ ι₂ α₂ R : Type*} [Neg R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (-A) = -prodSwap A := rfl

/-- `PaperLib.Matrix.prodSwap` preserves scalar multiplication. -/
@[simp]
theorem prodSwap_smul {ι₁ α₁ ι₂ α₂ S R : Type*} [SMul S R] (c : S)
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (c • A) = c • prodSwap A := rfl

/-- Transposing commutes with `PaperLib.Matrix.prodSwap`. -/
@[simp]
theorem prodSwap_transpose {ι₁ α₁ ι₂ α₂ R : Type*}
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    (prodSwap A)ᵀ = prodSwap Aᵀ := rfl

/-- Conjugate-transposing commutes with `PaperLib.Matrix.prodSwap`. -/
@[simp]
theorem prodSwap_conjTranspose {ι₁ α₁ ι₂ α₂ R : Type*} [Star R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    (prodSwap A)ᴴ = prodSwap Aᴴ := rfl

/-- Applying an entrywise map commutes with `PaperLib.Matrix.prodSwap`. -/
theorem prodSwap_map {ι₁ α₁ ι₂ α₂ R S : Type*} (f : R → S)
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap (A.map f) = (prodSwap A).map f := rfl

/-- `PaperLib.Matrix.prodSwap` preserves matrix multiplication. -/
theorem prodSwap_mul {ι₁ α₁ ι₂ α₂ ι₃ α₃ R : Type*}
    [Fintype ι₂] [Fintype α₂] [AddCommMonoid R] [Mul R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) (B : Matrix (ι₂ × α₂) (ι₃ × α₃) R) :
    prodSwap A * prodSwap B = prodSwap (A * B) := by
  rw [prodSwap_def, prodSwap_def, prodSwap_def, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- `PaperLib.Matrix.prodSwap` distributes over matrix multiplication. -/
@[simp]
theorem prodSwap_mul_eq {ι₁ α₁ ι₂ α₂ ι₃ α₃ R : Type*}
    [Fintype ι₂] [Fintype α₂] [AddCommMonoid R] [Mul R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) (B : Matrix (ι₂ × α₂) (ι₃ × α₃) R) :
    prodSwap (A * B) = prodSwap A * prodSwap B :=
  (prodSwap_mul A B).symm

/-- Exact index-swap equivariance of `Matrix.mulVec` under `PaperLib.Matrix.prodSwap`. -/
theorem prodSwap_mulVec {ι₁ α₁ ι₂ α₂ R : Type*}
    [Fintype ι₂] [Fintype α₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) (v : ι₂ × α₂ → R) :
    prodSwap A *ᵥ (v ∘ Prod.swap) = (A *ᵥ v) ∘ Prod.swap := by
  rw [prodSwap_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  rfl

/-- `PaperLib.Matrix.prodSwap A *ᵥ w` via swapping the coordinates of `w` and the result. -/
theorem prodSwap_mulVec' {ι₁ α₁ ι₂ α₂ R : Type*}
    [Fintype ι₂] [Fintype α₂] [NonUnitalNonAssocSemiring R]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) (w : α₂ × ι₂ → R) :
    prodSwap A *ᵥ w = (A *ᵥ (w ∘ Prod.swap)) ∘ Prod.swap := by
  have hswap : (w ∘ Prod.swap) ∘ Prod.swap = w := funext fun ⟨_, _⟩ ↦ rfl
  simpa only [hswap] using prodSwap_mulVec A (w ∘ Prod.swap)

/-- Swapping Kronecker factors via `PaperLib.Matrix.prodSwap` when entries commute pairwise. -/
theorem prodSwap_kronecker_of_commute {ι₁ α₁ ι₂ α₂ R : Type*} [Mul R]
    (A : Matrix ι₁ ι₂ R) (B : Matrix α₁ α₂ R)
    (hcomm : ∀ i j a b, Commute (A i j) (B a b)) :
    prodSwap (A ⊗ₖ B) = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B hcomm

/-- Over a commutative magma, `PaperLib.Matrix.prodSwap` swaps the factors of a Kronecker product:
`prodSwap (A ⊗ₖ B) = B ⊗ₖ A`. -/
@[simp]
theorem prodSwap_kronecker {ι₁ α₁ ι₂ α₂ R : Type*} [CommMagma R]
    (A : Matrix ι₁ ι₂ R) (B : Matrix α₁ α₂ R) :
    prodSwap (A ⊗ₖ B) = B ⊗ₖ A :=
  submatrix_prodComm_kronecker A B

/-- Over a semiring, `PaperLib.Matrix.prodSwap` coincides with two-sided multiplication by
`Matrix.kroneckerComm`. -/
theorem prodSwap_eq_kroneckerComm_mul {ι₁ α₁ ι₂ α₂ R : Type*} [Semiring R]
    [Fintype ι₁] [Fintype α₁] [Fintype ι₂] [Fintype α₂]
    [DecidableEq ι₁] [DecidableEq α₁] [DecidableEq ι₂] [DecidableEq α₂]
    (A : Matrix (ι₁ × α₁) (ι₂ × α₂) R) :
    prodSwap A = kroneckerComm R α₁ ι₁ * A * kroneckerComm R ι₂ α₂ :=
  (kroneckerComm_mul_mul_kroneckerComm A).symm

/-- `PaperLib.Matrix.prodSwap` bundled as an `R`-linear equivalence via
`Matrix.reindexLinearEquiv`. -/
@[expose]
def prodSwapLinearEquiv (R A ι₁ α₁ ι₂ α₂ : Type*) [Semiring R] [AddCommMonoid A] [Module R A] :
    Matrix (ι₁ × α₁) (ι₂ × α₂) A ≃ₗ[R] Matrix (α₁ × ι₁) (α₂ × ι₂) A :=
  Matrix.reindexLinearEquiv R A (Equiv.prodComm ι₁ α₁) (Equiv.prodComm ι₂ α₂)

/-- Function coercion of `PaperLib.Matrix.prodSwapLinearEquiv` equals
`PaperLib.Matrix.prodSwap`. -/
theorem coe_prodSwapLinearEquiv {R A ι₁ α₁ ι₂ α₂ : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] :
    ⇑(prodSwapLinearEquiv R A ι₁ α₁ ι₂ α₂) = prodSwap :=
  Matrix.coe_reindexLinearEquiv R A (Equiv.prodComm ι₁ α₁) (Equiv.prodComm ι₂ α₂)

/-- The inverse of `PaperLib.Matrix.prodSwapLinearEquiv` is `prodSwapLinearEquiv` with swapped
index factors. -/
theorem prodSwapLinearEquiv_symm {R A ι₁ α₁ ι₂ α₂ : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] :
    (prodSwapLinearEquiv R A ι₁ α₁ ι₂ α₂).symm = prodSwapLinearEquiv R A α₁ ι₁ α₂ ι₂ := by
  rw [prodSwapLinearEquiv, Matrix.symm_reindexLinearEquiv, Equiv.prodComm_symm,
    Equiv.prodComm_symm, prodSwapLinearEquiv]

@[simp]
theorem prodSwapLinearEquiv_apply {R A ι₁ α₁ ι₂ α₂ : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] (M : Matrix (ι₁ × α₁) (ι₂ × α₂) A) :
    prodSwapLinearEquiv R A ι₁ α₁ ι₂ α₂ M = prodSwap M := rfl

@[simp]
theorem prodSwapLinearEquiv_symm_apply {R A ι₁ α₁ ι₂ α₂ : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] (M : Matrix (α₁ × ι₁) (α₂ × ι₂) A) :
    (prodSwapLinearEquiv R A ι₁ α₁ ι₂ α₂).symm M = prodSwap M := rfl

/-- `PaperLib.Matrix.prodSwap` bundled as a ring equivalence on square block-indexed matrices via
`Matrix.reindexRingEquiv`. -/
@[expose]
def prodSwapRingEquiv (R ι α : Type*) [Fintype ι] [Fintype α] [AddCommMonoid R] [Mul R] :
    Matrix (ι × α) (ι × α) R ≃+* Matrix (α × ι) (α × ι) R :=
  Matrix.reindexRingEquiv R (Equiv.prodComm ι α)

/-- Function coercion of `PaperLib.Matrix.prodSwapRingEquiv` equals
`PaperLib.Matrix.prodSwap`. -/
theorem coe_prodSwapRingEquiv {R ι α : Type*} [Fintype ι] [Fintype α] [AddCommMonoid R]
    [Mul R] :
    ⇑(prodSwapRingEquiv R ι α) = prodSwap :=
  Matrix.coe_reindexRingEquiv R (Equiv.prodComm ι α)

/-- The inverse of `PaperLib.Matrix.prodSwapRingEquiv` is `prodSwapRingEquiv` with swapped index
factors. -/
theorem prodSwapRingEquiv_symm {R ι α : Type*} [Fintype ι] [Fintype α] [AddCommMonoid R]
    [Mul R] :
    (prodSwapRingEquiv R ι α).symm = prodSwapRingEquiv R α ι := by
  rw [prodSwapRingEquiv, Matrix.symm_reindexRingEquiv, Equiv.prodComm_symm, prodSwapRingEquiv]

@[simp]
theorem prodSwapRingEquiv_apply {R ι α : Type*} [Fintype ι] [Fintype α] [AddCommMonoid R] [Mul R]
    (M : Matrix (ι × α) (ι × α) R) :
    prodSwapRingEquiv R ι α M = prodSwap M := rfl

@[simp]
theorem prodSwapRingEquiv_symm_apply {R ι α : Type*} [Fintype ι] [Fintype α] [AddCommMonoid R]
    [Mul R] (M : Matrix (α × ι) (α × ι) R) :
    (prodSwapRingEquiv R ι α).symm M = prodSwap M := rfl

end ProdSwap

/-! ### 2. `Matrix.blockDiagRect` Swap, Kronecker, and TOSI ↔ SOTI Bridge -/

section BlockDiagRectBridge

/-- Swapping product factors transforms `Matrix.blockDiagRect B` into Mathlib's
`Matrix.blockDiagonal B`. -/
theorem prodSwap_blockDiagRect {κ α β R : Type*} [DecidableEq κ] [Zero R]
    (B : κ → Matrix α β R) :
    prodSwap (blockDiagRect B) = Matrix.blockDiagonal B := by
  ext ⟨a, k⟩ ⟨b, k'⟩
  simp only [prodSwap_apply, blockDiagRect_apply, Matrix.blockDiagonal_apply]

/-- `Matrix.blockDiagRect B` equals `PaperLib.Matrix.prodSwap (Matrix.blockDiagonal B)`. -/
theorem blockDiagRect_eq_prodSwap_blockDiagonal {κ α β R : Type*} [DecidableEq κ] [Zero R]
    (B : κ → Matrix α β R) :
    blockDiagRect B = prodSwap (Matrix.blockDiagonal B) :=
  (congrArg prodSwap (prodSwap_blockDiagRect B)).symm

/-- `Matrix.blockDiagRect` is injective. -/
theorem blockDiagRect_injective {κ α β R : Type*} [DecidableEq κ] [Zero R] :
    Function.Injective (blockDiagRect : (κ → Matrix α β R) → Matrix (κ × α) (κ × β) R) := by
  intro B C h
  ext k a b
  simpa using congrFun (congrFun h (k, a)) (k, b)

@[simp]
theorem blockDiagRect_inj {κ α β R : Type*} [DecidableEq κ] [Zero R]
    {B C : κ → Matrix α β R} :
    blockDiagRect B = blockDiagRect C ↔ B = C :=
  blockDiagRect_injective.eq_iff

/-- Rectangular Kronecker product with a diagonal matrix expressed via `Matrix.blockDiagRect`. -/
theorem diagonal_kronecker_eq_blockDiagRect {κ α β R : Type*} [DecidableEq κ] [Semiring R]
    (d : κ → R) (B : Matrix α β R) :
    diagonal d ⊗ₖ B = blockDiagRect (fun k ↦ d k • B) := by
  ext ⟨k, a⟩ ⟨k', b⟩
  simp only [kroneckerMap_apply, diagonal_apply, blockDiagRect_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- Rectangular Kronecker product `(1 : Matrix κ κ R) ⊗ₖ B` expressed via
`Matrix.blockDiagRect`. -/
theorem one_kronecker_eq_blockDiagRect {κ α β R : Type*} [DecidableEq κ] [Semiring R]
    (B : Matrix α β R) :
    (1 : Matrix κ κ R) ⊗ₖ B = blockDiagRect (fun _ : κ ↦ B) := by
  simpa only [diagonal_one, one_smul] using
    diagonal_kronecker_eq_blockDiagRect (fun _ : κ ↦ (1 : R)) B

/-! #### SOTI ↔ TOSI diagonalization bridge -/

/-- Entrywise SOTI bridge: swapping indices of `Matrix.blockDiagRect B` places
`diagonal (fun r ↦ B r a b)` in the `(a, b)`-th block. -/
theorem prodSwap_blockDiagRect_apply {κ α β R : Type*} [DecidableEq κ] [Zero R]
    (B : κ → Matrix α β R) (a : α) (b : β) (k k' : κ) :
    prodSwap (blockDiagRect B) (a, k) (b, k') = diagonal (fun r ↦ B r a b) k k' := by
  simp [diagonal_apply]

/-- Explicit summation expansion of `(Matrix.blockDiagRect B *ᵥ v) (k, a)`. -/
theorem blockDiagRect_mulVec_apply_eq_sum {κ α β R : Type*} [DecidableEq κ] [Fintype κ]
    [Fintype β] [NonUnitalNonAssocSemiring R]
    (B : κ → Matrix α β R) (v : κ × β → R) (k : κ) (a : α) :
    (blockDiagRect B *ᵥ v) (k, a) = ∑ b : β, B k a b * v (k, b) := by
  rw [blockDiagRect_mulVec, Matrix.mulVec, dotProduct]

/-- **TOSI ↔ SOTI diagonal-block action equivalence**: multiplying by `Matrix.blockDiagRect B` in
TOSI coordinates agrees entrywise with summing diagonal SOTI block actions
`diagonal (fun r ↦ B r a b) *ᵥ fun r ↦ v (r, b)`. -/
theorem blockDiagRect_mulVec_eq_sum_diagonal_mulVec {κ α β R : Type*} [DecidableEq κ]
    [Fintype κ] [Fintype β] [NonUnitalNonAssocSemiring R]
    (B : κ → Matrix α β R) (v : κ × β → R) (k : κ) (a : α) :
    (blockDiagRect B *ᵥ v) (k, a) =
      (∑ b : β, diagonal (fun r ↦ B r a b) *ᵥ fun r ↦ v (r, b)) k := by
  rw [blockDiagRect_mulVec_apply_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mulVec_diagonal]

/-- Explicit summation expansion of `((Matrix.blockDiagRect B)ᴴ *ᵥ w) (k, b)`. -/
theorem conjTranspose_blockDiagRect_mulVec_apply_eq_sum {κ α β R : Type*} [DecidableEq κ]
    [Fintype κ] [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (B : κ → Matrix α β R) (w : κ × α → R) (k : κ) (b : β) :
    ((blockDiagRect B)ᴴ *ᵥ w) (k, b) = ∑ a : α, star (B k a b) * w (k, a) := by
  rw [blockDiagRect_conjTranspose, blockDiagRect_mulVec, Matrix.mulVec, dotProduct]
  simp [Matrix.conjTranspose_apply]

/-- Adjoint **TOSI ↔ SOTI diagonal-block action equivalence** for `(Matrix.blockDiagRect B)ᴴ`. -/
theorem conjTranspose_blockDiagRect_mulVec_eq_sum_diagonal_mulVec {κ α β R : Type*}
    [DecidableEq κ] [Fintype κ] [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (B : κ → Matrix α β R) (w : κ × α → R) (k : κ) (b : β) :
    ((blockDiagRect B)ᴴ *ᵥ w) (k, b) =
      (∑ a : α, (diagonal (fun r ↦ B r a b))ᴴ *ᵥ fun r ↦ w (r, a)) k := by
  rw [conjTranspose_blockDiagRect_mulVec_apply_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diagonal_conjTranspose, Matrix.mulVec_diagonal, Pi.star_apply]

end BlockDiagRectBridge

/-! ### 3. Rectangular 1D Block-Circulant Matrix FFT Block-Diagonalization -/

section BlockCirculantFFT

/-- Frequency-`k` rectangular `α × β` Fourier block of a TOSI block matrix
`A : Matrix (Fin N × α) (Fin N × β) ℂ`, defined by scaling the 1D unitary DFT of the zeroth block
column: `(blockFourierBlocks A k) a b = √N * (unitaryDFT1D N *ᵥ fun r ↦ A (r, a) (0, b)) k`. -/
@[expose]
noncomputable def blockFourierBlocks {N : ℕ} [NeZero N] {α β : Type*}
    (A : Matrix (Fin N × α) (Fin N × β) ℂ) (k : Fin N) : Matrix α β ℂ :=
  Matrix.of fun a b ↦ (Real.sqrt N : ℂ) * (unitaryDFT1D N *ᵥ fun r ↦ A (r, a) (0, b)) k

@[simp, grind =]
theorem blockFourierBlocks_apply {N : ℕ} [NeZero N] {α β : Type*}
    (A : Matrix (Fin N × α) (Fin N × β) ℂ) (k : Fin N) (a : α) (b : β) :
    blockFourierBlocks A k a b =
      (Real.sqrt N : ℂ) * (unitaryDFT1D N *ᵥ fun r ↦ A (r, a) (0, b)) k := rfl

private lemma unitaryDFT1D_apply_eq_posDFTMatrix_neg {N : ℕ} [NeZero N] (k j : Fin N) :
    unitaryDFT1D N k j = posDFTMatrix N (-k) j := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [unitaryDFT1D_apply, posDFTMatrix_apply]
  congr 1
  by_cases hk0 : (k : ℕ) = 0
  · have hneg : ((-k : Fin N) : ℕ) = 0 := by
      rw [Fin.val_neg' k, hk0, Nat.sub_zero, Nat.mod_self]
    rw [hk0, hneg]; simp
  · have hneg : ((-k : Fin N) : ℕ) = N - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub k.isLt.le,
      show 2 * Real.pi * Complex.I * ((N : ℂ) - (k : ℂ)) * (j : ℂ) / (N : ℂ) =
        ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))) by
        field_simp [hNne]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma unitaryDFT1D_mulVec_eq_posDFTMatrix_neg {N : ℕ} [NeZero N]
    (v : Fin N → ℂ) (k : Fin N) :
    (unitaryDFT1D N *ᵥ v) k = (posDFTMatrix N *ᵥ v) (-k) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [unitaryDFT1D_apply_eq_posDFTMatrix_neg]

/-- Express the negative-phase frequency block `PaperLib.Matrix.blockFourierBlocks A k` in terms
of `Matrix.blockCirculantFreq` (positive-phase DFT) at the negated mode `-k`. -/
theorem blockFourierBlocks_eq_blockCirculantFreq_neg {N : ℕ} [NeZero N] {α β : Type*}
    (A : Matrix (Fin N × α) (Fin N × β) ℂ) (k : Fin N) :
    blockFourierBlocks A k =
      blockCirculantFreq (fun r ↦ Matrix.of fun a b ↦ A (r, a) (0, b)) (-k) := by
  ext a b
  rw [blockFourierBlocks_apply, unitaryDFT1D_mulVec_eq_posDFTMatrix_neg,
    blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec]
  rfl

/-- For `Matrix.blockCirculant B` (`[NeZero N]`),
`PaperLib.Matrix.blockFourierBlocks (blockCirculant B) k` agrees with
`Matrix.blockCirculantFreq B (-k)`. -/
theorem blockFourierBlocks_blockCirculant {N : ℕ} [NeZero N] {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockFourierBlocks (blockCirculant B) k = blockCirculantFreq B (-k) := by
  rw [blockFourierBlocks_eq_blockCirculantFreq_neg]
  congr 1; ext r a b; simp [blockCirculant_apply]

/-- For `[NeZero N]`, `Matrix.blockCirculantFreq B k` equals
`PaperLib.Matrix.blockFourierBlocks (Matrix.blockCirculant B) (-k)`. -/
theorem blockCirculantFreq_eq_blockFourierBlocks_neg {N : ℕ} [NeZero N] {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantFreq B k = blockFourierBlocks (blockCirculant B) (-k) := by
  rw [blockFourierBlocks_blockCirculant, neg_neg]

private noncomputable def finNegPerm (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k l ↦ if k = -l then 1 else 0

private lemma finNegPerm_mul_posDFTMatrix {N : ℕ} [NeZero N] :
    finNegPerm N * posDFTMatrix N = unitaryDFT1D N := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (-k)]
  · simp only [finNegPerm, Matrix.of_apply, neg_neg, ↓reduceIte, one_mul]
    exact (unitaryDFT1D_apply_eq_posDFTMatrix_neg k j).symm
  · intro l _ hl
    have hne : k ≠ -l := fun h ↦ hl (by rw [h, neg_neg])
    simp [finNegPerm, hne]
  · exact fun hm ↦ absurd (Finset.mem_univ (-k)) hm

private lemma conjTranspose_posDFTMatrix_mul_conjTranspose_finNegPerm {N : ℕ} [NeZero N] :
    (posDFTMatrix N)ᴴ * (finNegPerm N)ᴴ = (unitaryDFT1D N)ᴴ := by
  rw [← Matrix.conjTranspose_mul, finNegPerm_mul_posDFTMatrix]

private lemma finNegPerm_kronecker_blockDiagRect_mul_conjTranspose {N : ℕ}
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Fin N → Matrix α β ℂ) :
    (finNegPerm N ⊗ₖ (1 : Matrix α α ℂ)) * blockDiagRect F *
        ((finNegPerm N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) =
      blockDiagRect (fun k ↦ F (-k)) := by
  ext ⟨k, a⟩ ⟨l, b⟩
  rw [mul_kronecker_one_apply, blockDiagRect_apply]
  simp_rw [kronecker_one_mul_apply]
  have hright : ∀ r : Fin N,
      (∑ r' : Fin N, (finNegPerm N) k r' * blockDiagRect F (r', a) (r, b)) =
        blockDiagRect F (-k, a) (r, b) := by
    intro r
    rw [Finset.sum_eq_single (-k)]
    · simp [finNegPerm]
    · intro r' _ hr'
      have hne : k ≠ -r' := fun h ↦ hr' (by rw [h, neg_neg])
      simp [finNegPerm, hne]
    · exact fun hm ↦ absurd (Finset.mem_univ (-k)) hm
  simp_rw [hright, blockDiagRect_apply]
  rw [Finset.sum_eq_single (-l)]
  · simp only [Matrix.conjTranspose_apply, finNegPerm, Matrix.of_apply, neg_neg, ↓reduceIte,
      star_one, mul_one, show (-k = -l ↔ k = l) from neg_inj]
  · intro r _ hr
    have hne : l ≠ -r := fun h ↦ hr (by rw [h, neg_neg])
    simp [finNegPerm, hne]
  · exact fun hm ↦ absurd (Finset.mem_univ (-l)) hm

private lemma unitaryDFT1D_kronecker_cancel {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (Fin N × α) (Fin N × β) ℂ) :
    ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
        ((unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) * A *
          ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ))) *
        (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ)) = A := by
  have hL : ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
      (unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) = 1 := by
    rw [← mul_kronecker_mul, conjTranspose_mul_unitaryDFT1D, Matrix.one_mul, one_kronecker_one]
  have hR : ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
      (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
    rw [← mul_kronecker_mul, conjTranspose_mul_unitaryDFT1D, Matrix.one_mul, one_kronecker_one]
  calc
    ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
        ((unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) * A *
          ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ))) *
        (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ))
      = (((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
          (unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ))) * A *
          (((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
            (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ))) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin N × α) (Fin N × α) ℂ) * A *
          (1 : Matrix (Fin N × β) (Fin N × β) ℂ) := by rw [hL, hR]
    _ = A := by rw [Matrix.one_mul, Matrix.mul_one]

/-- **Unitary 1D FFT block-diagonalization of rectangular block-circulant matrices**:
for `[NeZero N]` and finite block dimensions `α, β`, conjugating a block-circulant matrix `A`
by `unitaryDFT1D N ⊗ₖ 1` on the left and `(unitaryDFT1D N)ᴴ ⊗ₖ 1` on the right yields
`Matrix.blockDiagRect (PaperLib.Matrix.blockFourierBlocks A)` (derived via `Matrix.blockCirculant`
and `Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose`). -/
theorem IsBlockCirculant.kronecker_unitaryDFT1D_mul {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix (Fin N × α) (Fin N × β) ℂ} (hA : IsBlockCirculant A) :
    (unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) * A *
        ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) =
      blockDiagRect (blockFourierBlocks A) := by
  let B : Fin N → Matrix α β ℂ := fun r ↦ Matrix.of fun a b ↦ A (r, a) (0, b)
  have hAeq : A = blockCirculant B := eq_blockCirculant_of_isBlockCirculant hA
  have hL : unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ) =
      (finNegPerm N ⊗ₖ (1 : Matrix α α ℂ)) * (posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← mul_kronecker_mul, finNegPerm_mul_posDFTMatrix, Matrix.one_mul]
  have hR : (unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ) =
      ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) * ((finNegPerm N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by
    rw [← mul_kronecker_mul, conjTranspose_posDFTMatrix_mul_conjTranspose_finNegPerm,
      Matrix.one_mul]
  rw [hAeq, hL, hR]
  calc
    (finNegPerm N ⊗ₖ (1 : Matrix α α ℂ)) * (posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) *
        blockCirculant B *
        (((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) * ((finNegPerm N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)))
      = (finNegPerm N ⊗ₖ (1 : Matrix α α ℂ)) *
          ((posDFTMatrix N ⊗ₖ (1 : Matrix α α ℂ)) * blockCirculant B *
            ((posDFTMatrix N)ᴴ ⊗ₖ (1 : Matrix β β ℂ))) *
          ((finNegPerm N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by simp only [Matrix.mul_assoc]
    _ = (finNegPerm N ⊗ₖ (1 : Matrix α α ℂ)) * blockDiagRect (blockCirculantFreq B) *
          ((finNegPerm N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by
        rw [posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose]
    _ = blockDiagRect (fun k ↦ blockCirculantFreq B (-k)) :=
        finNegPerm_kronecker_blockDiagRect_mul_conjTranspose _
    _ = blockDiagRect (blockFourierBlocks (blockCirculant B)) := by
        congr 1; ext k a b; rw [blockFourierBlocks_blockCirculant]

/-- **Spectral block reconstruction of a rectangular 1D block-circulant matrix**:
`A = ((unitaryDFT1D N)ᴴ ⊗ₖ 1) * blockDiagRect (blockFourierBlocks A) * (unitaryDFT1D N ⊗ₖ 1)`.
-/
theorem IsBlockCirculant.eq_unitaryDFT1D_mul_blockDiagRect {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix (Fin N × α) (Fin N × β) ℂ} (hA : IsBlockCirculant A) :
    A = ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
        blockDiagRect (blockFourierBlocks A) *
        (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [← IsBlockCirculant.kronecker_unitaryDFT1D_mul hA, unitaryDFT1D_kronecker_cancel]

/-- **Adjoint FFT block decomposition of a rectangular 1D block-circulant matrix**:
`Aᴴ = ((unitaryDFT1D N)ᴴ ⊗ₖ 1) * blockDiagRect (fun k ↦ (blockFourierBlocks A k)ᴴ) *`
`(unitaryDFT1D N ⊗ₖ 1)`. -/
theorem IsBlockCirculant.conjTranspose_eq_unitaryDFT1D_mul_blockDiagRect {N : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix (Fin N × α) (Fin N × β) ℂ} (hA : IsBlockCirculant A) :
    Aᴴ = ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
        blockDiagRect (fun k ↦ (blockFourierBlocks A k)ᴴ) *
        (unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) := by
  conv_lhs => rw [IsBlockCirculant.eq_unitaryDFT1D_mul_blockDiagRect hA]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    blockDiagRect_conjTranspose, Matrix.mul_assoc]

/-- For a block-circulant matrix `A`, the frequency blocks of `Aᴴ` are the conjugate transposes of
the frequency blocks of `A`. -/
theorem IsBlockCirculant.blockFourierBlocks_conjTranspose {N : ℕ} [NeZero N] {α β : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) ℂ} (hA : IsBlockCirculant A) (k : Fin N) :
    blockFourierBlocks Aᴴ k = (blockFourierBlocks A k)ᴴ := by
  let B : Fin N → Matrix α β ℂ := fun r ↦ Matrix.of fun a b ↦ A (r, a) (0, b)
  have hAeq : A = blockCirculant B := eq_blockCirculant_of_isBlockCirculant hA
  conv_lhs => rw [hAeq, conjTranspose_blockCirculant, blockFourierBlocks_blockCirculant,
    blockCirculantFreq_conjTranspose_neg]
  rw [hAeq, blockFourierBlocks_blockCirculant]

private lemma unitaryDFT1D_apply_add {N : ℕ} [NeZero N] (k r j : Fin N) :
    unitaryDFT1D N k (r + j) =
      (Real.sqrt N : ℂ) * unitaryDFT1D N k r * unitaryDFT1D N k j := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  set q : ℕ := (r.val + j.val) / N
  have hdiv : (r.val : ℂ) + (j.val : ℂ) = ((r + j).val : ℂ) + (q : ℂ) * (N : ℂ) := by
    exact_mod_cast (show r.val + j.val = (r + j).val + q * N by
      rw [Fin.val_add, mul_comm q N]
      exact (Nat.mod_add_div (r.val + j.val) N).symm)
  have hdiv' : (k.val : ℂ) * (r.val : ℂ) + (k.val : ℂ) * (j.val : ℂ) =
      (k.val : ℂ) * ((r + j).val : ℂ) + (k.val : ℂ) * (q : ℂ) * (N : ℂ) := by
    calc
      (k.val : ℂ) * (r.val : ℂ) + (k.val : ℂ) * (j.val : ℂ)
        = (k.val : ℂ) * ((r.val : ℂ) + (j.val : ℂ)) := by ring
      _ = (k.val : ℂ) * (((r + j).val : ℂ) + (q : ℂ) * (N : ℂ)) := by rw [hdiv]
      _ = (k.val : ℂ) * ((r + j).val : ℂ) + (k.val : ℂ) * (q : ℂ) * (N : ℂ) := by ring
  have hexp_eq :
      Complex.exp (-(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * ((r + j).val : ℂ)) / (N : ℂ))) =
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (r.val : ℂ)) / (N : ℂ))) *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (j.val : ℂ)) / (N : ℂ))) := by
    have harg :
        -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (r.val : ℂ)) / (N : ℂ)) +
          -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (j.val : ℂ)) / (N : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * ((r + j).val : ℂ)) / (N : ℂ)) +
          (((-(k.val * q : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I)) := by
      have hcomb :
          -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (r.val : ℂ)) / (N : ℂ)) +
            -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (j.val : ℂ)) / (N : ℂ)) =
          -(2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (r.val : ℂ) +
            (k.val : ℂ) * (j.val : ℂ)) / (N : ℂ)) := by ring
      rw [hcomb, hdiv']
      push_cast
      field_simp [hN]
      ring
    rw [← Complex.exp_add, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [unitaryDFT1D_apply]
  calc
    (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k.val * ↑(r + j).val / ↑N))
      = (Real.sqrt N : ℂ)⁻¹ *
          (Complex.exp (-(2 * ↑Real.pi * Complex.I * (↑k.val * ↑r.val) / ↑N)) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (↑k.val * ↑j.val) / ↑N))) := by
          rw [← hexp_eq]; ring_nf
    _ = (Real.sqrt N : ℂ) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k.val * ↑r.val / ↑N))) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k.val * ↑j.val / ↑N))) := by
          field_simp [hsqrt]

private lemma star_unitaryDFT1D_mul_unitaryDFT1D_shift {N : ℕ} [NeZero N] (k i j s : Fin N) :
    star (unitaryDFT1D N k (i + s)) * unitaryDFT1D N k (j + s) =
      star (unitaryDFT1D N k i) * unitaryDFT1D N k j := by
  have hNsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have hstar : star (unitaryDFT1D N k s) * unitaryDFT1D N k s = (N : ℂ)⁻¹ := by
    rw [unitaryDFT1D_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ)
        (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (s.val : ℂ) / (N : ℂ))) =
        2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (s.val : ℂ) / (N : ℂ) := by
      simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hconj, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      ← mul_inv, hNsq]
  rw [unitaryDFT1D_apply_add k i s, unitaryDFT1D_apply_add k j s, star_mul', star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  calc
    (Real.sqrt N : ℂ) * star (unitaryDFT1D N k i) * star (unitaryDFT1D N k s) *
        ((Real.sqrt N : ℂ) * unitaryDFT1D N k j * unitaryDFT1D N k s)
      = ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) *
          (star (unitaryDFT1D N k s) * unitaryDFT1D N k s) *
          (star (unitaryDFT1D N k i) * unitaryDFT1D N k j) := by ring
    _ = (N : ℂ) * (N : ℂ)⁻¹ * (star (unitaryDFT1D N k i) * unitaryDFT1D N k j) := by
          rw [hNsq, hstar]
    _ = star (unitaryDFT1D N k i) * unitaryDFT1D N k j := by
          rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- Any matrix unitarily reconstructed from `Matrix.blockDiagRect B` via `unitaryDFT1D N` is
block-circulant. -/
theorem isBlockCirculant_of_eq_unitaryDFT1D_mul_blockDiagRect {N : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Fin N → Matrix α β ℂ) :
    IsBlockCirculant (((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
      blockDiagRect B * (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ))) := by
  intro i j s a b
  have hprod : ∀ i' j' : Fin N,
      ((((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * blockDiagRect B *
          (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ))) (i', a) (j', b)) =
        ∑ k : Fin N, star (unitaryDFT1D N k i') * B k a b * unitaryDFT1D N k j' := by
    intro i' j'
    rw [mul_kronecker_one_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kronecker_one_mul_apply]
    simp [Matrix.conjTranspose_apply]
  rw [hprod (i + s) (j + s), hprod i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    star (unitaryDFT1D N k (i + s)) * B k a b * unitaryDFT1D N k (j + s)
      = (star (unitaryDFT1D N k (i + s)) * unitaryDFT1D N k (j + s)) * B k a b := by ring
    _ = (star (unitaryDFT1D N k i) * unitaryDFT1D N k j) * B k a b := by
          rw [star_unitaryDFT1D_mul_unitaryDFT1D_shift]
    _ = star (unitaryDFT1D N k i) * B k a b * unitaryDFT1D N k j := by ring

/-- **FFT Block-Diagonalization Characterization of Rectangular 1D Block-Circulant Matrices**:
a complex matrix `A` on `(Fin N × α) × (Fin N × β)` (`[NeZero N]`) is block-circulant if and only
if `(unitaryDFT1D N ⊗ₖ 1) * A * ((unitaryDFT1D N)ᴴ ⊗ₖ 1)` is `Matrix.blockDiagRect B` for some
block family `B`. -/
theorem isBlockCirculant_iff_exists_blockDiagRect_unitaryDFT1D {N : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (Fin N × α) (Fin N × β) ℂ) :
    IsBlockCirculant A ↔
      ∃ B : Fin N → Matrix α β ℂ,
        (unitaryDFT1D N ⊗ₖ (1 : Matrix α α ℂ)) * A *
            ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) =
          blockDiagRect B := by
  refine ⟨fun hA ↦ ⟨blockFourierBlocks A, IsBlockCirculant.kronecker_unitaryDFT1D_mul hA⟩, ?_⟩
  rintro ⟨B, hB⟩
  have hA : A = ((unitaryDFT1D N)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) *
      blockDiagRect B * (unitaryDFT1D N ⊗ₖ (1 : Matrix β β ℂ)) := by
    rw [← hB, unitaryDFT1D_kronecker_cancel]
  rw [hA]
  exact isBlockCirculant_of_eq_unitaryDFT1D_mul_blockDiagRect B

/-! #### SOTI Circulant-Block Bridge -/

/-- **SOTI circulant-block bridge (forward direction)**: if every `N × N` block
`(i, j) ↦ A (a, i) (b, j)` of a SOTI matrix `A : Matrix (α × Fin N) (β × Fin N) R` is
`Matrix.circulant (c a b)`, then `prodSwap A` is TOSI block-circulant (`IsBlockCirculant`). -/
theorem isBlockCirculant_prodSwap_of_forall_circulant {N : ℕ} {α β R : Type*}
    (A : Matrix (α × Fin N) (β × Fin N) R) (c : α → β → Fin N → R)
    (hc : ∀ a b, (Matrix.of fun i j ↦ A (a, i) (b, j)) = Matrix.circulant (c a b)) :
    IsBlockCirculant (prodSwap A) := by
  rcases N with _ | n
  · intro i; exact i.elim0
  · intro i j k a b
    have h1 : A (a, i + k) (b, j + k) = Matrix.circulant (c a b) (i + k) (j + k) :=
      congrFun (congrFun (hc a b) (i + k)) (j + k)
    have h2 : A (a, i) (b, j) = Matrix.circulant (c a b) i j :=
      congrFun (congrFun (hc a b) i) j
    simp only [prodSwap_apply, h1, h2, Matrix.circulant_apply, add_sub_add_right_eq_sub]

/-- **SOTI circulant-block bridge (converse direction)**: if `A` is TOSI block-circulant
(`[NeZero N]`), then every `(a, b)` block of `prodSwap A` is `Matrix.circulant`. -/
theorem IsBlockCirculant.forall_circulant_prodSwap {N : ℕ} [NeZero N] {α β R : Type*}
    {A : Matrix (Fin N × α) (Fin N × β) R} (hA : IsBlockCirculant A) (a : α) (b : β) :
    (Matrix.of fun i j ↦ prodSwap A (a, i) (b, j)) =
      Matrix.circulant (fun r ↦ A (r, a) (0, b)) := by
  ext i j
  simp only [Matrix.of_apply, prodSwap_apply, Matrix.circulant_apply]
  exact (isBlockCirculant_iff_sub.mp hA) i j a b

/-- **SOTI circulant-block equivalence**: for `[NeZero N]`, `prodSwap A` is block-circulant if and
only if every `N × N` block `(i, j) ↦ A (a, i) (b, j)` of `A` is a circulant matrix. -/
theorem isBlockCirculant_prodSwap_iff_exists_circulant {N : ℕ} [NeZero N] {α β R : Type*}
    (A : Matrix (α × Fin N) (β × Fin N) R) :
    IsBlockCirculant (prodSwap A) ↔
      ∃ c : α → β → Fin N → R, ∀ a b,
        (Matrix.of fun i j ↦ A (a, i) (b, j)) = Matrix.circulant (c a b) := by
  refine ⟨fun hA ↦ ⟨fun a b r ↦ A (a, r) (b, 0), fun a b ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ isBlockCirculant_prodSwap_of_forall_circulant A c hc⟩
  simpa only [prodSwap_prodSwap, prodSwap_apply] using
    IsBlockCirculant.forall_circulant_prodSwap hA a b

/-- TOSI block-circulant matrices (`[NeZero N]`) are characterized by having circulant `(a, b)`
blocks after `PaperLib.Matrix.prodSwap`. -/
theorem isBlockCirculant_iff_exists_circulant_prodSwap {N : ℕ} [NeZero N] {α β R : Type*}
    (A : Matrix (Fin N × α) (Fin N × β) R) :
    IsBlockCirculant A ↔
      ∃ c : α → β → Fin N → R, ∀ a b,
        (Matrix.of fun i j ↦ prodSwap A (a, i) (b, j)) = Matrix.circulant (c a b) := by
  simpa only [prodSwap_prodSwap] using
    isBlockCirculant_prodSwap_iff_exists_circulant (prodSwap A)

/-- **SOTI FFT block-diagonalization**: if `A : Matrix (α × Fin N) (β × Fin N) ℂ` has circulant
`N × N` blocks `Matrix.circulant (c a b)`, then
`((1 : Matrix α α ℂ) ⊗ₖ unitaryDFT1D N) * A * ((1 : Matrix β β ℂ) ⊗ₖ (unitaryDFT1D N)ᴴ)`
equals `Matrix.blockDiagonal (blockFourierBlocks (prodSwap A))`, whose `(k, a, b)` entry is
`√N * (unitaryDFT1D N *ᵥ c a b) k`. -/
theorem kronecker_unitaryDFT1D_mul_of_forall_circulant {N : ℕ} [NeZero N] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × Fin N) (β × Fin N) ℂ) (c : α → β → Fin N → ℂ)
    (hc : ∀ a b, (Matrix.of fun i j ↦ A (a, i) (b, j)) = Matrix.circulant (c a b)) :
    ((1 : Matrix α α ℂ) ⊗ₖ unitaryDFT1D N) * A *
        ((1 : Matrix β β ℂ) ⊗ₖ (unitaryDFT1D N)ᴴ) =
      Matrix.blockDiagonal (blockFourierBlocks (prodSwap A)) ∧
      ∀ k a b, blockFourierBlocks (prodSwap A) k a b =
        (Real.sqrt N : ℂ) * (unitaryDFT1D N *ᵥ c a b) k := by
  have hBC : IsBlockCirculant (prodSwap A) :=
    isBlockCirculant_prodSwap_of_forall_circulant A c hc
  have hswap : prodSwap (((1 : Matrix α α ℂ) ⊗ₖ unitaryDFT1D N) * A *
      ((1 : Matrix β β ℂ) ⊗ₖ (unitaryDFT1D N)ᴴ)) =
      blockDiagRect (blockFourierBlocks (prodSwap A)) := by
    rw [← prodSwap_mul, ← prodSwap_mul, prodSwap_kronecker, prodSwap_kronecker]
    exact IsBlockCirculant.kronecker_unitaryDFT1D_mul hBC
  refine ⟨?_, fun k a b ↦ ?_⟩
  · simpa only [prodSwap_prodSwap, prodSwap_blockDiagRect] using congrArg prodSwap hswap
  · rw [blockFourierBlocks_apply]
    have hcol : (fun r : Fin N ↦ prodSwap A (r, a) (0, b)) = c a b := funext fun r ↦ by
      have hr := congrFun (congrFun (hc a b) r) 0
      simpa [prodSwap_apply, Matrix.circulant_apply] using hr
    rw [hcol]

end BlockCirculantFFT

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem exists_nontrivial_isBlockCirculant_rect_witness :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ,
      A ≠ 0 ∧
      (∃ a : Fin 2, ∃ b : Fin 3, A (0, a) (1, b) ≠ 0) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) ℂ, A ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) ∧
      (∀ z : ℂ, A ≠ Matrix.of fun _ _ ↦ z) ∧
      IsBlockCirculant A ∧
      (∀ a : Fin 2, ∀ b : Fin 3,
        (Matrix.of fun i j ↦ prodSwap A (a, i) (b, j)) =
          Matrix.circulant (fun r ↦ A (r, a) (0, b))) ∧
      (∀ v : Fin 2 × Fin 3 → ℂ, prodSwap A *ᵥ (v ∘ Prod.swap) = (A *ᵥ v) ∘ Prod.swap) ∧
      (unitaryDFT1D 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A *
          ((unitaryDFT1D 2)ᴴ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        blockDiagRect (blockFourierBlocks A) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ := Matrix.of fun p q ↦
    if p.1 = q.1 then ((p.2.val + 1 : ℕ) : ℂ) + ((q.2.val : ℕ) : ℂ)
    else ((p.2.val : ℕ) : ℂ) + 2 + ((q.2.val : ℕ) : ℂ) * Complex.I
  have hBC : IsBlockCirculant A := by
    intro i j k a b
    have hij : i + k = j + k ↔ i = j := ⟨fun h ↦ add_right_cancel h, fun h ↦ by rw [h]⟩
    simp only [A, Matrix.of_apply, hij]
  refine ⟨A, ?_, ?_, ?_, ?_, hBC, IsBlockCirculant.forall_circulant_prodSwap hBC,
    prodSwap_mulVec A, IsBlockCirculant.kronecker_unitaryDFT1D_mul hBC⟩
  · intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A] at h
  · refine ⟨0, 0, ?_⟩
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    simp [A, h01]
  · intro M hM
    have h := congrFun (congrFun hM (0, 0)) (1, 0)
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    simp [A, h01, Matrix.one_apply_ne h01] at h
  · intro z hz
    have h0 := congrFun (congrFun hz (0, 0)) (0, 0)
    have h1 := congrFun (congrFun hz (0, 0)) (0, 1)
    simp [A] at h0 h1
    norm_num [← h0] at h1

private theorem exists_not_isBlockCirculant_rect_witness :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ,
      A ≠ 0 ∧
      ¬ IsBlockCirculant A ∧
      (∀ B : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ,
        (unitaryDFT1D 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A *
            ((unitaryDFT1D 2)ᴴ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) ≠
          blockDiagRect B) ∧
      (∀ B : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ,
        A ≠ ((unitaryDFT1D 2)ᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * blockDiagRect B *
          (unitaryDFT1D 2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ :=
    Matrix.of fun p q ↦ if p = (0, 0) ∧ q = (0, 0) then 1 else 0
  have hnot : ¬ IsBlockCirculant A := by
    intro hBC
    have h := hBC 0 0 1 0 0
    simp [A] at h
  refine ⟨A, ?_, hnot, ?_, ?_⟩
  · intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A] at h
  · intro B hB
    exact hnot ((isBlockCirculant_iff_exists_blockDiagRect_unitaryDFT1D A).mpr ⟨B, hB⟩)
  · intro B hB
    rw [hB] at hnot
    exact hnot (isBlockCirculant_of_eq_unitaryDFT1D_mul_blockDiagRect B)

end Witnesses

end PaperLib.Matrix
