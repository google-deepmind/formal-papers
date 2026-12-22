module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Partition-Wise (Block) Khatri–Rao Products and Block-Summed Gramians

This module develops the partition-wise (block) Khatri–Rao product, its rank-1 and uniform-block
specializations, block-summed Khatri–Rao matrices, block-scalar diagonal matrices,
diagonal-Kronecker factorizations for row-vector products and frontal slices, and the
block-summed Khatri–Rao Gramian identities, bridged to the canonical column-wise Khatri–Rao
product `Matrix.khatriRao` (`PaperLib.LinearAlgebra.Matrix.CrossApproximation`).

## Main declarations

* `Matrix.blockKhatriRao`: general partition-wise Khatri–Rao product of families
  `A : (r : ι) → Matrix m (p r) R` and `B : (r : ι) → Matrix n (q r) R`, with Kronecker block
  extraction (`Matrix.blockKhatriRao_submatrix_block`), specialization to `Matrix.khatriRao`
  (`Matrix.blockKhatriRao_punit_eq_khatriRao`), mixed-product law
  (`Matrix.kronecker_mul_blockKhatriRao`), and Gramian
  (`Matrix.blockKhatriRao_transpose_mul_apply`).
* `Matrix.blockColKhatriRaoRight`, `Matrix.blockColKhatriRaoLeft`: rank-1 partition specializations
  for pairing a block-partitioned family with a matrix `C : Matrix k ι R`.
* `Matrix.uniformKhatriRaoRight`, `Matrix.uniformKhatriRaoLeft`: uniform-block Khatri–Rao products
  for matrices with column index `ι × κ` and a matrix `C : Matrix k ι R`, bridged to
  `Matrix.khatriRao` via `Matrix.uniformKhatriRaoRight_eq_khatriRao_submatrix` and
  `Matrix.uniformKhatriRaoLeft_eq_khatriRao_submatrix`.
* `Matrix.blockSumKhatriRao`, `Matrix.uniformBlockSumKhatriRao`: block-summed Khatri–Rao matrices
  summing column-wise Khatri–Rao products across each block, bridged via
  `Matrix.uniformBlockSumKhatriRao_eq_khatriRao_mul_blockIndicator`.
* `Matrix.sigmaBlockDiagScalar`, `Matrix.scaleBlocks`, `Matrix.blockIndicator`: block-scalar
  diagonal matrices, block-wise column scaling, and block-indicator matrices.
* `Matrix.scaleBlocks_eq_mul_kronecker`, `Matrix.uniformKhatriRaoRight_row_eq_scaleBlocks`,
  `Matrix.uniformKhatriRaoRight_row_eq_mul_kronecker`,
  `Matrix.uniformKhatriRaoLeft_row_eq_scaleBlocks`,
  `Matrix.uniformKhatriRaoLeft_row_eq_mul_kronecker`,
  `Matrix.mul_sigmaBlockDiagScalar_mul_transpose_apply`,
  `Matrix.mul_diagonal_kronecker_one_mul_transpose_apply`,
  `Matrix.uniformBlockSumKhatriRao_mulVec`: diagonal-Kronecker factorizations for row-vector
  Khatri–Rao products and frontal slices.
* `Matrix.blockSumKhatriRao_transpose_mul_apply`, `Matrix.uniformBlockSumKhatriRao_transpose_mul`,
  `Matrix.uniformBlockSumKhatriRao_transpose_mul_of`,
  `Matrix.blockSumKhatriRao_conjTranspose_mul_apply`,
  `Matrix.uniformBlockSumKhatriRao_conjTranspose_mul`: block-summed Khatri–Rao Gramian theorems.
* Concrete `Fin 2 × Fin 2` and heterogeneous partition witnesses:
  `Matrix.scaleBlocks_fin_two_witness`, `Matrix.uniformBlockSumKhatriRao_gram_fin_two_witness`,
  `Matrix.sigmaBlockDiagScalar_heterogeneous_witness`.

## References

* Athanasios A. Rontogiannis, Eleftherios Kofidis, Paris V. Giampouras, *Online Rank-Revealing
  Block-Term Tensor Decomposition*, arXiv:2106.10755 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Partition-wise (block) Khatri–Rao products and block operators -/

section BlockKhatriRao

variable {ι m n R S : Type*} {p q : ι → Type*}

/-- The **partition-wise (block) Khatri–Rao product** of two block-partitioned matrix families
`A : (r : ι) → Matrix m (p r) R` and `B : (r : ι) → Matrix n (q r) R`, forming the horizontal
concatenation of the Kronecker products `A r ⊗ₖ B r` over `r : ι`. -/
def blockKhatriRao [Mul R] (A : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) : Matrix (m × n) (Σ r, p r × q r) R :=
  Matrix.of fun ij rab ↦ A rab.1 ij.1 rab.2.1 * B rab.1 ij.2 rab.2.2

/-- Definitional expansion of `Matrix.blockKhatriRao`. -/
theorem blockKhatriRao_def [Mul R] (A : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao A B = Matrix.of fun ij rab ↦ A rab.1 ij.1 rab.2.1 * B rab.1 ij.2 rab.2.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockKhatriRao`. -/
@[simp, grind =] theorem blockKhatriRao_apply [Mul R] (A : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) (ij : m × n) (rab : Σ r, p r × q r) :
    blockKhatriRao A B ij rab = A rab.1 ij.1 rab.2.1 * B rab.1 ij.2 rab.2.2 :=
  rfl

/-- Restricting `Matrix.blockKhatriRao A B` to the column block indexed by `r` recovers the
Kronecker product `A r ⊗ₖ B r`. -/
theorem blockKhatriRao_submatrix_block [Mul R] (A : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) (r : ι) :
    (blockKhatriRao A B).submatrix id (fun ab : p r × q r ↦ ⟨r, ab⟩) = A r ⊗ₖ B r :=
  rfl

/-- Single-column specialization: when every block has size `1` (`PUnit`), `Matrix.blockKhatriRao`
reduces directly to `Matrix.khatriRao`. -/
theorem blockKhatriRao_punit_eq_khatriRao [Mul R] (A : Matrix m ι R) (B : Matrix n ι R) :
    (blockKhatriRao (fun r ↦ Matrix.of fun i (_ : PUnit) ↦ A i r)
        (fun r ↦ Matrix.of fun j (_ : PUnit) ↦ B j r)).submatrix
      id (fun r ↦ ⟨r, (PUnit.unit, PUnit.unit)⟩) = A.khatriRao B :=
  rfl

/-- Zero on the left annihilates `Matrix.blockKhatriRao`. -/
@[simp, grind =] theorem blockKhatriRao_zero_left [MulZeroClass R]
    (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao (0 : (r : ι) → Matrix m (p r) R) B = 0 := by
  ext ij rab; simp

/-- Zero on the right annihilates `Matrix.blockKhatriRao`. -/
@[simp, grind =] theorem blockKhatriRao_zero_right [MulZeroClass R]
    (A : (r : ι) → Matrix m (p r) R) :
    blockKhatriRao A (0 : (r : ι) → Matrix n (q r) R) = 0 := by
  ext ij rab; simp

/-- Left additivity of `Matrix.blockKhatriRao`. -/
theorem blockKhatriRao_add_left [Distrib R] (A₁ A₂ : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao (A₁ + A₂) B = blockKhatriRao A₁ B + blockKhatriRao A₂ B := by
  ext ij rab; simp [add_mul]

/-- Right additivity of `Matrix.blockKhatriRao`. -/
theorem blockKhatriRao_add_right [Distrib R] (A : (r : ι) → Matrix m (p r) R)
    (B₁ B₂ : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao A (B₁ + B₂) = blockKhatriRao A B₁ + blockKhatriRao A B₂ := by
  ext ij rab; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.blockKhatriRao`. -/
theorem blockKhatriRao_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (A : (r : ι) → Matrix m (p r) R) (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao (s • A) B = s • blockKhatriRao A B := by
  ext ij rab; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.blockKhatriRao`. -/
theorem blockKhatriRao_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (A : (r : ι) → Matrix m (p r) R) (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao A (s • B) = s • blockKhatriRao A B := by
  ext ij rab; simp [mul_smul_comm]

end BlockKhatriRao

section BlockColKhatriRao

variable {ι k m n R S : Type*} {L : ι → Type*}

/-- Right rank-1 partition Khatri–Rao product pairing a block-partitioned family
`B : (r : ι) → Matrix n (L r) R` with single-column blocks `C : Matrix k ι R`, defined entrywise
by `blockColKhatriRaoRight B C (j, t) ⟨r, l⟩ = B r j l * C t r`. -/
def blockColKhatriRaoRight [Mul R] (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    Matrix (n × k) (Σ r, L r) R :=
  Matrix.of fun jt rl ↦ B rl.1 jt.1 rl.2 * C jt.2 rl.1

/-- Definitional expansion of `Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoRight_def [Mul R] (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    blockColKhatriRaoRight B C = Matrix.of fun jt rl ↦ B rl.1 jt.1 rl.2 * C jt.2 rl.1 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockColKhatriRaoRight`. -/
@[simp, grind =] theorem blockColKhatriRaoRight_apply [Mul R]
    (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) (jt : n × k) (rl : Σ r, L r) :
    blockColKhatriRaoRight B C jt rl = B rl.1 jt.1 rl.2 * C jt.2 rl.1 :=
  rfl

/-- `Matrix.blockColKhatriRaoRight` is the rank-1 right specialization of `Matrix.blockKhatriRao`
when each column of `C` is viewed as a single-column block indexed by `PUnit`. -/
theorem blockColKhatriRaoRight_eq_blockKhatriRao [Mul R]
    (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    blockColKhatriRaoRight B C =
      (blockKhatriRao B (fun r ↦ Matrix.of fun t (_ : PUnit) ↦ C t r)).submatrix
        id (fun rl ↦ ⟨rl.1, (rl.2, PUnit.unit)⟩) :=
  rfl

/-- Zero on the left annihilates `Matrix.blockColKhatriRaoRight`. -/
@[simp, grind =] theorem blockColKhatriRaoRight_zero_left [MulZeroClass R] (C : Matrix k ι R) :
    blockColKhatriRaoRight (0 : (r : ι) → Matrix n (L r) R) C = 0 := by
  ext jt rl; simp

/-- Zero on the right annihilates `Matrix.blockColKhatriRaoRight`. -/
@[simp, grind =] theorem blockColKhatriRaoRight_zero_right [MulZeroClass R]
    (B : (r : ι) → Matrix n (L r) R) :
    blockColKhatriRaoRight B (0 : Matrix k ι R) = 0 := by
  ext jt rl; simp

/-- Left additivity of `Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoRight_add_left [Distrib R]
    (B₁ B₂ : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    blockColKhatriRaoRight (B₁ + B₂) C =
      blockColKhatriRaoRight B₁ C + blockColKhatriRaoRight B₂ C := by
  ext jt rl; simp [add_mul]

/-- Right additivity of `Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoRight_add_right [Distrib R]
    (B : (r : ι) → Matrix n (L r) R) (C₁ C₂ : Matrix k ι R) :
    blockColKhatriRaoRight B (C₁ + C₂) =
      blockColKhatriRaoRight B C₁ + blockColKhatriRaoRight B C₂ := by
  ext jt rl; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoRight_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    blockColKhatriRaoRight (s • B) C = s • blockColKhatriRaoRight B C := by
  ext jt rl; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoRight_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (B : (r : ι) → Matrix n (L r) R) (C : Matrix k ι R) :
    blockColKhatriRaoRight B (s • C) = s • blockColKhatriRaoRight B C := by
  ext jt rl; simp [mul_smul_comm]

/-- Left rank-1 partition Khatri–Rao product pairing single-column blocks `C : Matrix k ι R` with
a block-partitioned family `A : (r : ι) → Matrix m (L r) R`, defined entrywise by
`blockColKhatriRaoLeft C A (t, i) ⟨r, l⟩ = C t r * A r i l`. -/
def blockColKhatriRaoLeft [Mul R] (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    Matrix (k × m) (Σ r, L r) R :=
  Matrix.of fun ti rl ↦ C ti.1 rl.1 * A rl.1 ti.2 rl.2

/-- Definitional expansion of `Matrix.blockColKhatriRaoLeft`. -/
theorem blockColKhatriRaoLeft_def [Mul R] (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft C A = Matrix.of fun ti rl ↦ C ti.1 rl.1 * A rl.1 ti.2 rl.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockColKhatriRaoLeft`. -/
@[simp, grind =] theorem blockColKhatriRaoLeft_apply [Mul R]
    (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) (ti : k × m) (rl : Σ r, L r) :
    blockColKhatriRaoLeft C A ti rl = C ti.1 rl.1 * A rl.1 ti.2 rl.2 :=
  rfl

/-- `Matrix.blockColKhatriRaoLeft` is the rank-1 left specialization of `Matrix.blockKhatriRao`
when each column of `C` is viewed as a single-column block indexed by `PUnit`. -/
theorem blockColKhatriRaoLeft_eq_blockKhatriRao [Mul R]
    (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft C A =
      (blockKhatriRao (fun r ↦ Matrix.of fun t (_ : PUnit) ↦ C t r) A).submatrix
        id (fun rl ↦ ⟨rl.1, (PUnit.unit, rl.2)⟩) :=
  rfl

/-- Zero on the left annihilates `Matrix.blockColKhatriRaoLeft`. -/
@[simp, grind =] theorem blockColKhatriRaoLeft_zero_left [MulZeroClass R]
    (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft (0 : Matrix k ι R) A = 0 := by
  ext ti rl; simp

/-- Zero on the right annihilates `Matrix.blockColKhatriRaoLeft`. -/
@[simp, grind =] theorem blockColKhatriRaoLeft_zero_right [MulZeroClass R] (C : Matrix k ι R) :
    blockColKhatriRaoLeft C (0 : (r : ι) → Matrix m (L r) R) = 0 := by
  ext ti rl; simp

/-- Left additivity of `Matrix.blockColKhatriRaoLeft`. -/
theorem blockColKhatriRaoLeft_add_left [Distrib R]
    (C₁ C₂ : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft (C₁ + C₂) A =
      blockColKhatriRaoLeft C₁ A + blockColKhatriRaoLeft C₂ A := by
  ext ti rl; simp [add_mul]

/-- Right additivity of `Matrix.blockColKhatriRaoLeft`. -/
theorem blockColKhatriRaoLeft_add_right [Distrib R]
    (C : Matrix k ι R) (A₁ A₂ : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft C (A₁ + A₂) =
      blockColKhatriRaoLeft C A₁ + blockColKhatriRaoLeft C A₂ := by
  ext ti rl; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.blockColKhatriRaoLeft`. -/
theorem blockColKhatriRaoLeft_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft (s • C) A = s • blockColKhatriRaoLeft C A := by
  ext ti rl; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.blockColKhatriRaoLeft`. -/
theorem blockColKhatriRaoLeft_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    blockColKhatriRaoLeft C (s • A) = s • blockColKhatriRaoLeft C A := by
  ext ti rl; simp [mul_smul_comm]

/-- Over a commutative magma, swapping row indices exchanges `Matrix.blockColKhatriRaoLeft` and
`Matrix.blockColKhatriRaoRight`. -/
theorem blockColKhatriRaoLeft_submatrix_swap [CommMagma R]
    (C : Matrix k ι R) (A : (r : ι) → Matrix m (L r) R) :
    (blockColKhatriRaoLeft C A).submatrix Prod.swap id = blockColKhatriRaoRight A C := by
  ext ⟨i, t⟩ rl; simp [mul_comm]

end BlockColKhatriRao

section UniformKhatriRao

variable {ι κ k m n R S : Type*}

/-- Uniform-block right Khatri–Rao product pairing a matrix `B : Matrix n (ι × κ) R` whose
columns are uniformly partitioned into `ι` blocks of size `κ` with `C : Matrix k ι R`, defined
entrywise by `uniformKhatriRaoRight B C (j, t) (r, l) = B j (r, l) * C t r`. -/
def uniformKhatriRaoRight [Mul R] (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    Matrix (n × k) (ι × κ) R :=
  Matrix.of fun jt rl ↦ B jt.1 rl * C jt.2 rl.1

/-- Definitional expansion of `Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoRight_def [Mul R] (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight B C = Matrix.of fun jt rl ↦ B jt.1 rl * C jt.2 rl.1 :=
  rfl

/-- Entrywise evaluation of `Matrix.uniformKhatriRaoRight`. -/
@[simp, grind =] theorem uniformKhatriRaoRight_apply [Mul R]
    (B : Matrix n (ι × κ) R) (C : Matrix k ι R) (jt : n × k) (rl : ι × κ) :
    uniformKhatriRaoRight B C jt rl = B jt.1 rl * C jt.2 rl.1 :=
  rfl

/-- `Matrix.uniformKhatriRaoRight` agrees with `Matrix.blockColKhatriRaoRight` on the constant
block partition `fun _ : ι ↦ κ` after converting pairs to sigma coordinates. -/
theorem uniformKhatriRaoRight_eq_blockColKhatriRaoRight [Mul R]
    (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight B C =
      (blockColKhatriRaoRight (fun r ↦ Matrix.of fun j l ↦ B j (r, l)) C).submatrix
        id Prod.toSigma :=
  rfl

/-- Bridge expressing `Matrix.uniformKhatriRaoRight B C` as a column submatrix of the canonical
column-wise Khatri–Rao product `B.khatriRao (C.submatrix id Prod.fst)`. -/
theorem uniformKhatriRaoRight_eq_khatriRao_submatrix [Mul R]
    (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight B C = B.khatriRao (C.submatrix id Prod.fst) :=
  rfl

/-- Zero on the left annihilates `Matrix.uniformKhatriRaoRight`. -/
@[simp, grind =] theorem uniformKhatriRaoRight_zero_left [MulZeroClass R] (C : Matrix k ι R) :
    uniformKhatriRaoRight (0 : Matrix n (ι × κ) R) C = 0 := by
  ext jt rl; simp

/-- Zero on the right annihilates `Matrix.uniformKhatriRaoRight`. -/
@[simp, grind =] theorem uniformKhatriRaoRight_zero_right [MulZeroClass R]
    (B : Matrix n (ι × κ) R) :
    uniformKhatriRaoRight B (0 : Matrix k ι R) = 0 := by
  ext jt rl; simp

/-- Left additivity of `Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoRight_add_left [Distrib R]
    (B₁ B₂ : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight (B₁ + B₂) C =
      uniformKhatriRaoRight B₁ C + uniformKhatriRaoRight B₂ C := by
  ext jt rl; simp [add_mul]

/-- Right additivity of `Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoRight_add_right [Distrib R]
    (B : Matrix n (ι × κ) R) (C₁ C₂ : Matrix k ι R) :
    uniformKhatriRaoRight B (C₁ + C₂) =
      uniformKhatriRaoRight B C₁ + uniformKhatriRaoRight B C₂ := by
  ext jt rl; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoRight_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight (s • B) C = s • uniformKhatriRaoRight B C := by
  ext jt rl; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoRight_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    uniformKhatriRaoRight B (s • C) = s • uniformKhatriRaoRight B C := by
  ext jt rl; simp [mul_smul_comm]

/-- Uniform-block left Khatri–Rao product pairing `C : Matrix k ι R` with a matrix
`A : Matrix m (ι × κ) R` whose columns are uniformly partitioned into `ι` blocks of size `κ`,
defined entrywise by `uniformKhatriRaoLeft C A (t, i) (r, l) = C t r * A i (r, l)`. -/
def uniformKhatriRaoLeft [Mul R] (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    Matrix (k × m) (ι × κ) R :=
  Matrix.of fun ti rl ↦ C ti.1 rl.1 * A ti.2 rl

/-- Definitional expansion of `Matrix.uniformKhatriRaoLeft`. -/
theorem uniformKhatriRaoLeft_def [Mul R] (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft C A = Matrix.of fun ti rl ↦ C ti.1 rl.1 * A ti.2 rl :=
  rfl

/-- Entrywise evaluation of `Matrix.uniformKhatriRaoLeft`. -/
@[simp, grind =] theorem uniformKhatriRaoLeft_apply [Mul R]
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) (ti : k × m) (rl : ι × κ) :
    uniformKhatriRaoLeft C A ti rl = C ti.1 rl.1 * A ti.2 rl :=
  rfl

/-- `Matrix.uniformKhatriRaoLeft` agrees with `Matrix.blockColKhatriRaoLeft` on the constant
block partition `fun _ : ι ↦ κ` after converting pairs to sigma coordinates. -/
theorem uniformKhatriRaoLeft_eq_blockColKhatriRaoLeft [Mul R]
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft C A =
      (blockColKhatriRaoLeft C (fun r ↦ Matrix.of fun i l ↦ A i (r, l))).submatrix
        id Prod.toSigma :=
  rfl

/-- Bridge expressing `Matrix.uniformKhatriRaoLeft C A` as the canonical column-wise Khatri–Rao
product `(C.submatrix id Prod.fst).khatriRao A`. -/
theorem uniformKhatriRaoLeft_eq_khatriRao_submatrix [Mul R]
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft C A = (C.submatrix id Prod.fst).khatriRao A :=
  rfl

/-- Zero on the left annihilates `Matrix.uniformKhatriRaoLeft`. -/
@[simp, grind =] theorem uniformKhatriRaoLeft_zero_left [MulZeroClass R]
    (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft (0 : Matrix k ι R) A = 0 := by
  ext ti rl; simp

/-- Zero on the right annihilates `Matrix.uniformKhatriRaoLeft`. -/
@[simp, grind =] theorem uniformKhatriRaoLeft_zero_right [MulZeroClass R] (C : Matrix k ι R) :
    uniformKhatriRaoLeft C (0 : Matrix m (ι × κ) R) = 0 := by
  ext ti rl; simp

/-- Left additivity of `Matrix.uniformKhatriRaoLeft`. -/
theorem uniformKhatriRaoLeft_add_left [Distrib R]
    (C₁ C₂ : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft (C₁ + C₂) A =
      uniformKhatriRaoLeft C₁ A + uniformKhatriRaoLeft C₂ A := by
  ext ti rl; simp [add_mul]

/-- Right additivity of `Matrix.uniformKhatriRaoLeft`. -/
theorem uniformKhatriRaoLeft_add_right [Distrib R]
    (C : Matrix k ι R) (A₁ A₂ : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft C (A₁ + A₂) =
      uniformKhatriRaoLeft C A₁ + uniformKhatriRaoLeft C A₂ := by
  ext ti rl; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.uniformKhatriRaoLeft`. -/
theorem uniformKhatriRaoLeft_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft (s • C) A = s • uniformKhatriRaoLeft C A := by
  ext ti rl; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.uniformKhatriRaoLeft`. -/
theorem uniformKhatriRaoLeft_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    uniformKhatriRaoLeft C (s • A) = s • uniformKhatriRaoLeft C A := by
  ext ti rl; simp [mul_smul_comm]

/-- Over a commutative magma, swapping row indices exchanges `Matrix.uniformKhatriRaoLeft` and
`Matrix.uniformKhatriRaoRight`. -/
theorem uniformKhatriRaoLeft_submatrix_swap [CommMagma R]
    (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    (uniformKhatriRaoLeft C A).submatrix Prod.swap id = uniformKhatriRaoRight A C := by
  ext ⟨i, t⟩ rl; simp [mul_comm]

end UniformKhatriRao

section BlockSumKhatriRao

variable {ι κ m n R S : Type*} {L : ι → Type*}

/-- The **block-summed Khatri–Rao matrix** of two families `A : (r : ι) → Matrix m (L r) R` and
`B : (r : ι) → Matrix n (L r) R` with matching block sizes `L r`, whose `r`-th column is the
vectorization of `A r * (B r)ᵀ`: `blockSumKhatriRao A B (i, j) r = ∑ l : L r, A r i l * B r j l`.
-/
def blockSumKhatriRao [AddCommMonoid R] [Mul R] [∀ r, Fintype (L r)]
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    Matrix (m × n) ι R :=
  Matrix.of fun ij r ↦ ∑ l : L r, A r ij.1 l * B r ij.2 l

/-- Definitional expansion of `Matrix.blockSumKhatriRao`. -/
theorem blockSumKhatriRao_def [AddCommMonoid R] [Mul R] [∀ r, Fintype (L r)]
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao A B = Matrix.of fun ij r ↦ ∑ l : L r, A r ij.1 l * B r ij.2 l :=
  rfl

/-- Entrywise evaluation of `Matrix.blockSumKhatriRao`. -/
@[simp, grind =] theorem blockSumKhatriRao_apply [AddCommMonoid R] [Mul R] [∀ r, Fintype (L r)]
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) (ij : m × n) (r : ι) :
    blockSumKhatriRao A B ij r = ∑ l : L r, A r ij.1 l * B r ij.2 l :=
  rfl

/-- Each column `r` of `Matrix.blockSumKhatriRao A B` evaluates to the `(i, j)`-entry of
`A r * (B r)ᵀ`. -/
theorem blockSumKhatriRao_apply_eq_mul_transpose [NonUnitalNonAssocSemiring R]
    [∀ r, Fintype (L r)] (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R)
    (i : m) (j : n) (r : ι) :
    blockSumKhatriRao A B (i, j) r = (A r * (B r)ᵀ) i j := by
  simp [Matrix.mul_apply]

/-- Zero on the left annihilates `Matrix.blockSumKhatriRao`. -/
@[simp, grind =] theorem blockSumKhatriRao_zero_left [NonUnitalNonAssocSemiring R]
    [∀ r, Fintype (L r)] (B : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao (0 : (r : ι) → Matrix m (L r) R) B = 0 := by
  ext ij r; simp

/-- Zero on the right annihilates `Matrix.blockSumKhatriRao`. -/
@[simp, grind =] theorem blockSumKhatriRao_zero_right [NonUnitalNonAssocSemiring R]
    [∀ r, Fintype (L r)] (A : (r : ι) → Matrix m (L r) R) :
    blockSumKhatriRao A (0 : (r : ι) → Matrix n (L r) R) = 0 := by
  ext ij r; simp

/-- Left additivity of `Matrix.blockSumKhatriRao`. -/
theorem blockSumKhatriRao_add_left [NonUnitalNonAssocSemiring R] [∀ r, Fintype (L r)]
    (A₁ A₂ : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao (A₁ + A₂) B = blockSumKhatriRao A₁ B + blockSumKhatriRao A₂ B := by
  ext ij r; simp [add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.blockSumKhatriRao`. -/
theorem blockSumKhatriRao_add_right [NonUnitalNonAssocSemiring R] [∀ r, Fintype (L r)]
    (A : (r : ι) → Matrix m (L r) R) (B₁ B₂ : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao A (B₁ + B₂) = blockSumKhatriRao A B₁ + blockSumKhatriRao A B₂ := by
  ext ij r; simp [mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `Matrix.blockSumKhatriRao`. -/
theorem blockSumKhatriRao_smul_left [AddCommMonoid R] [Mul R] [DistribSMul S R]
    [IsScalarTower S R R] [∀ r, Fintype (L r)] (s : S)
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao (s • A) B = s • blockSumKhatriRao A B := by
  ext ij r; simp [smul_mul_assoc, Finset.smul_sum]

/-- Right scalar homogeneity of `Matrix.blockSumKhatriRao`. -/
theorem blockSumKhatriRao_smul_right [AddCommMonoid R] [Mul R] [DistribSMul S R]
    [SMulCommClass S R R] [∀ r, Fintype (L r)] (s : S)
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    blockSumKhatriRao A (s • B) = s • blockSumKhatriRao A B := by
  ext ij r; simp [mul_smul_comm, Finset.smul_sum]

/-- The **uniform block-summed Khatri–Rao matrix** of `A : Matrix m (ι × κ) R` and
`B : Matrix n (ι × κ) R`, defined entrywise by
`uniformBlockSumKhatriRao A B (i, j) r = ∑ l : κ, A i (r, l) * B j (r, l)`. -/
def uniformBlockSumKhatriRao [AddCommMonoid R] [Mul R] [Fintype κ]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) : Matrix (m × n) ι R :=
  Matrix.of fun ij r ↦ ∑ l : κ, A ij.1 (r, l) * B ij.2 (r, l)

/-- Definitional expansion of `Matrix.uniformBlockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_def [AddCommMonoid R] [Mul R] [Fintype κ]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao A B = Matrix.of fun ij r ↦ ∑ l : κ, A ij.1 (r, l) * B ij.2 (r, l) :=
  rfl

/-- Entrywise evaluation of `Matrix.uniformBlockSumKhatriRao`. -/
@[simp, grind =] theorem uniformBlockSumKhatriRao_apply [AddCommMonoid R] [Mul R] [Fintype κ]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) (ij : m × n) (r : ι) :
    uniformBlockSumKhatriRao A B ij r = ∑ l : κ, A ij.1 (r, l) * B ij.2 (r, l) :=
  rfl

/-- `Matrix.uniformBlockSumKhatriRao` is the uniform-block specialization of
`Matrix.blockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_eq_blockSumKhatriRao [AddCommMonoid R] [Mul R] [Fintype κ]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao A B =
      blockSumKhatriRao (fun r ↦ Matrix.of fun i l ↦ A i (r, l))
        (fun r ↦ Matrix.of fun j l ↦ B j (r, l)) :=
  rfl

/-- Zero on the left annihilates `Matrix.uniformBlockSumKhatriRao`. -/
@[simp, grind =] theorem uniformBlockSumKhatriRao_zero_left [NonUnitalNonAssocSemiring R]
    [Fintype κ] (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao (0 : Matrix m (ι × κ) R) B = 0 := by
  ext ij r; simp

/-- Zero on the right annihilates `Matrix.uniformBlockSumKhatriRao`. -/
@[simp, grind =] theorem uniformBlockSumKhatriRao_zero_right [NonUnitalNonAssocSemiring R]
    [Fintype κ] (A : Matrix m (ι × κ) R) :
    uniformBlockSumKhatriRao A (0 : Matrix n (ι × κ) R) = 0 := by
  ext ij r; simp

/-- Left additivity of `Matrix.uniformBlockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_add_left [NonUnitalNonAssocSemiring R] [Fintype κ]
    (A₁ A₂ : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao (A₁ + A₂) B =
      uniformBlockSumKhatriRao A₁ B + uniformBlockSumKhatriRao A₂ B := by
  ext ij r; simp [add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.uniformBlockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_add_right [NonUnitalNonAssocSemiring R] [Fintype κ]
    (A : Matrix m (ι × κ) R) (B₁ B₂ : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao A (B₁ + B₂) =
      uniformBlockSumKhatriRao A B₁ + uniformBlockSumKhatriRao A B₂ := by
  ext ij r; simp [mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `Matrix.uniformBlockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_smul_left [AddCommMonoid R] [Mul R] [DistribSMul S R]
    [IsScalarTower S R R] [Fintype κ] (s : S)
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao (s • A) B = s • uniformBlockSumKhatriRao A B := by
  ext ij r; simp [smul_mul_assoc, Finset.smul_sum]

/-- Right scalar homogeneity of `Matrix.uniformBlockSumKhatriRao`. -/
theorem uniformBlockSumKhatriRao_smul_right [AddCommMonoid R] [Mul R] [DistribSMul S R]
    [SMulCommClass S R R] [Fintype κ] (s : S)
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao A (s • B) = s • uniformBlockSumKhatriRao A B := by
  ext ij r; simp [mul_smul_comm, Finset.smul_sum]

end BlockSumKhatriRao

section BlockDiagScalar

variable {ι R S : Type*} {L : ι → Type*}

/-- The **block-scalar diagonal matrix** associated with `γ : ι → R` and partition `L : ι → Type*`,
whose `r`-th diagonal block is `γ r • (1 : Matrix (L r) (L r) R)`. -/
def sigmaBlockDiagScalar [Semiring R] [DecidableEq ι] [∀ r, DecidableEq (L r)] (γ : ι → R) :
    Matrix (Σ r, L r) (Σ r, L r) R :=
  Matrix.blockDiagonal' (fun r ↦ γ r • (1 : Matrix (L r) (L r) R))

/-- Definitional expansion of `Matrix.sigmaBlockDiagScalar`. -/
theorem sigmaBlockDiagScalar_def [Semiring R] [DecidableEq ι] [∀ r, DecidableEq (L r)]
    (γ : ι → R) :
    sigmaBlockDiagScalar (L := L) γ =
      Matrix.blockDiagonal' (fun r ↦ γ r • (1 : Matrix (L r) (L r) R)) :=
  rfl

/-- `Matrix.sigmaBlockDiagScalar γ` equals the diagonal matrix with `(r, l)`-th diagonal entry
`γ r`. -/
theorem sigmaBlockDiagScalar_eq_diagonal [Semiring R] [DecidableEq ι] [∀ r, DecidableEq (L r)]
    (γ : ι → R) :
    sigmaBlockDiagScalar (L := L) γ = Matrix.diagonal (fun p : Σ r, L r ↦ γ p.1) := by
  rw [sigmaBlockDiagScalar_def]
  have hfun : (fun r ↦ γ r • (1 : Matrix (L r) (L r) R)) =
      fun r ↦ Matrix.diagonal (fun _ : L r ↦ γ r) := by
    funext r
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hfun, Matrix.blockDiagonal'_diagonal]

/-- Entrywise evaluation of `Matrix.sigmaBlockDiagScalar`. -/
@[simp, grind =] theorem sigmaBlockDiagScalar_apply [Semiring R] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] (γ : ι → R) (p q : Σ r, L r) :
    sigmaBlockDiagScalar (L := L) γ p q = if p = q then γ p.1 else 0 := by
  rw [sigmaBlockDiagScalar_eq_diagonal, Matrix.diagonal_apply]

/-- `Matrix.sigmaBlockDiagScalar` of the zero vector is the zero matrix. -/
@[simp, grind =] theorem sigmaBlockDiagScalar_zero [Semiring R] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] :
    sigmaBlockDiagScalar (L := L) (0 : ι → R) = 0 := by
  ext p q; simp

/-- `Matrix.sigmaBlockDiagScalar` of the constant-one vector is the identity matrix. -/
@[simp, grind =] theorem sigmaBlockDiagScalar_one [Semiring R] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] :
    sigmaBlockDiagScalar (L := L) (1 : ι → R) = 1 := by
  ext p q; simp [Matrix.one_apply]

/-- Additivity of `Matrix.sigmaBlockDiagScalar`. -/
theorem sigmaBlockDiagScalar_add [Semiring R] [DecidableEq ι] [∀ r, DecidableEq (L r)]
    (γ₁ γ₂ : ι → R) :
    sigmaBlockDiagScalar (L := L) (γ₁ + γ₂) =
      sigmaBlockDiagScalar (L := L) γ₁ + sigmaBlockDiagScalar (L := L) γ₂ := by
  ext p q
  by_cases hpq : p = q <;> simp [hpq]

/-- Scalar homogeneity of `Matrix.sigmaBlockDiagScalar`. -/
theorem sigmaBlockDiagScalar_smul [Semiring R] [SMulZeroClass S R] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] (s : S) (γ : ι → R) :
    sigmaBlockDiagScalar (L := L) (s • γ) = s • sigmaBlockDiagScalar (L := L) γ := by
  ext p q
  by_cases hpq : p = q <;> simp [hpq]

/-- `Matrix.sigmaBlockDiagScalar` is symmetric under transpose. -/
@[simp, grind =] theorem sigmaBlockDiagScalar_transpose [Semiring R] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] (γ : ι → R) :
    (sigmaBlockDiagScalar (L := L) γ)ᵀ = sigmaBlockDiagScalar (L := L) γ := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, Ne.symm hpq]

/-- Multiplying two block-scalar diagonal matrices multiplies their scalar vectors pointwise. -/
theorem sigmaBlockDiagScalar_mul [Semiring R] [Fintype ι] [∀ r, Fintype (L r)] [DecidableEq ι]
    [∀ r, DecidableEq (L r)] (γ₁ γ₂ : ι → R) :
    sigmaBlockDiagScalar (L := L) γ₁ * sigmaBlockDiagScalar (L := L) γ₂ =
      sigmaBlockDiagScalar (L := L) (γ₁ * γ₂) := by
  rw [sigmaBlockDiagScalar_eq_diagonal, sigmaBlockDiagScalar_eq_diagonal,
    sigmaBlockDiagScalar_eq_diagonal, Matrix.diagonal_mul_diagonal]
  rfl

end BlockDiagScalar

section ScaleBlocks

variable {ι κ n R S : Type*}

/-- Block-wise right scaling of a uniformly block-partitioned matrix `B : Matrix n (ι × κ) R` by
a block-scalar vector `γ : ι → R`, multiplying every column in block `r` by `γ r`. -/
def scaleBlocks [Mul R] (B : Matrix n (ι × κ) R) (γ : ι → R) : Matrix n (ι × κ) R :=
  Matrix.of fun j rl ↦ B j rl * γ rl.1

/-- Definitional expansion of `Matrix.scaleBlocks`. -/
theorem scaleBlocks_def [Mul R] (B : Matrix n (ι × κ) R) (γ : ι → R) :
    scaleBlocks B γ = Matrix.of fun j rl ↦ B j rl * γ rl.1 :=
  rfl

/-- Entrywise evaluation of `Matrix.scaleBlocks`. -/
@[simp, grind =] theorem scaleBlocks_apply [Mul R] (B : Matrix n (ι × κ) R) (γ : ι → R)
    (j : n) (rl : ι × κ) :
    scaleBlocks B γ j rl = B j rl * γ rl.1 :=
  rfl

/-- Zero matrix scaled by any vector is zero. -/
@[simp, grind =] theorem scaleBlocks_zero_left [MulZeroClass R] (γ : ι → R) :
    scaleBlocks (0 : Matrix n (ι × κ) R) γ = 0 := by
  ext j rl; simp

/-- Any matrix scaled by the zero vector is zero. -/
@[simp, grind =] theorem scaleBlocks_zero_right [MulZeroClass R] (B : Matrix n (ι × κ) R) :
    scaleBlocks B (0 : ι → R) = 0 := by
  ext j rl; simp

/-- Scaling every block by `1` leaves `B` unchanged. -/
@[simp, grind =] theorem scaleBlocks_one [MulOneClass R] (B : Matrix n (ι × κ) R) :
    scaleBlocks B 1 = B := by
  ext j rl; simp

/-- Left additivity of `Matrix.scaleBlocks`. -/
theorem scaleBlocks_add_left [Distrib R] (B₁ B₂ : Matrix n (ι × κ) R) (γ : ι → R) :
    scaleBlocks (B₁ + B₂) γ = scaleBlocks B₁ γ + scaleBlocks B₂ γ := by
  ext j rl; simp [add_mul]

/-- Right additivity of `Matrix.scaleBlocks`. -/
theorem scaleBlocks_add_right [Distrib R] (B : Matrix n (ι × κ) R) (γ₁ γ₂ : ι → R) :
    scaleBlocks B (γ₁ + γ₂) = scaleBlocks B γ₁ + scaleBlocks B γ₂ := by
  ext j rl; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.scaleBlocks`. -/
theorem scaleBlocks_smul_left [Mul R] [SMul S R] [IsScalarTower S R R] (s : S)
    (B : Matrix n (ι × κ) R) (γ : ι → R) :
    scaleBlocks (s • B) γ = s • scaleBlocks B γ := by
  ext j rl; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.scaleBlocks`. -/
theorem scaleBlocks_smul_right [Mul R] [SMul S R] [SMulCommClass S R R] (s : S)
    (B : Matrix n (ι × κ) R) (γ : ι → R) :
    scaleBlocks B (s • γ) = s • scaleBlocks B γ := by
  ext j rl; simp [mul_smul_comm]

/-- Iterated block scaling composes via pointwise multiplication of the scaling vectors. -/
theorem scaleBlocks_scaleBlocks [Semigroup R] (B : Matrix n (ι × κ) R) (γ₁ γ₂ : ι → R) :
    scaleBlocks (scaleBlocks B γ₁) γ₂ = scaleBlocks B (γ₁ * γ₂) := by
  ext j rl; simp [mul_assoc]

end ScaleBlocks

section BlockIndicator

/-- The **block-indicator matrix** `blockIndicator R ι κ : Matrix (ι × κ) ι R` whose `(r, l)`-th
row has `1` in column `r` and `0` elsewhere (`I_ι ⊗ 1_κ`). -/
def blockIndicator (R : Type*) [Semiring R] (ι κ : Type*) [DecidableEq ι] :
    Matrix (ι × κ) ι R :=
  Matrix.of fun rl r' ↦ if rl.1 = r' then 1 else 0

/-- Definitional expansion of `Matrix.blockIndicator`. -/
theorem blockIndicator_def (R : Type*) [Semiring R] (ι κ : Type*) [DecidableEq ι] :
    blockIndicator R ι κ = Matrix.of fun rl r' ↦ if rl.1 = r' then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockIndicator`. -/
@[simp, grind =] theorem blockIndicator_apply (R : Type*) [Semiring R] (ι κ : Type*) [DecidableEq ι]
    (rl : ι × κ) (r' : ι) :
    blockIndicator R ι κ rl r' = if rl.1 = r' then 1 else 0 :=
  rfl

/-- Because `Matrix.blockIndicator` has `0`/`1` entries, its conjugate transpose equals its
transpose. -/
theorem blockIndicator_conjTranspose (R : Type*) [Semiring R] [StarRing R] (ι κ : Type*)
    [DecidableEq ι] :
    (blockIndicator R ι κ)ᴴ = (blockIndicator R ι κ)ᵀ := by
  ext r' rl
  by_cases h : rl.1 = r' <;> simp [h]

/-- Multiplying `Matrix.blockIndicator R ι κ` on the right by a vector `γ : ι → R` repeats `γ r`
across all entries of block `r`. -/
theorem blockIndicator_mulVec {R ι κ : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (γ : ι → R) (rl : ι × κ) :
    (blockIndicator R ι κ).mulVec γ rl = γ rl.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- Multiplying `Matrix.blockIndicator R ι κ` on the left by a vector `v : ι × κ → R` sums `v`
over each block. -/
theorem vecMul_blockIndicator {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : ι × κ → R) (r : ι) :
    (v ᵥ* blockIndicator R ι κ) r = ∑ l : κ, v (r, l) := by
  simp only [Matrix.vecMul, dotProduct, blockIndicator_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Multiplying a matrix `M` on the right by `Matrix.blockIndicator R ι κ` sums the columns of `M`
within each block `r`. -/
theorem mul_blockIndicator_apply {R ι κ m : Type*} [Semiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (M : Matrix m (ι × κ) R) (i : m) (r : ι) :
    (M * blockIndicator R ι κ) i r = ∑ l : κ, M i (r, l) := by
  simp only [Matrix.mul_apply, blockIndicator_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Bridge expressing `Matrix.uniformBlockSumKhatriRao A B` as the product of the canonical
column-wise Khatri–Rao product `A.khatriRao B` with `Matrix.blockIndicator R ι κ`. -/
theorem uniformBlockSumKhatriRao_eq_khatriRao_mul_blockIndicator {R ι κ m n : Type*} [Semiring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    uniformBlockSumKhatriRao A B = (A.khatriRao B) * blockIndicator R ι κ := by
  ext ⟨i, j⟩ r
  rw [mul_blockIndicator_apply]
  simp

/-- Multiplying a matrix `N` on the left by `(Matrix.blockIndicator R ι κ)ᵀ` sums the rows of `N`
within each block `r`. -/
theorem transpose_blockIndicator_mul_apply {R ι κ n : Type*} [Semiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (N : Matrix (ι × κ) n R) (r : ι) (j : n) :
    ((blockIndicator R ι κ)ᵀ * N) r j = ∑ l : κ, N (r, l) j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockIndicator_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Sandwiching a block matrix `M : Matrix (ι₁ × κ₁) (ι₂ × κ₂) R` between
`(blockIndicator R ι₁ κ₁)ᵀ` and `blockIndicator R ι₂ κ₂` sums the entries of each
`(r₁, r₂)`-block. -/
theorem transpose_blockIndicator_mul_mul_blockIndicator_apply {R ι₁ ι₂ κ₁ κ₂ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (M : Matrix (ι₁ × κ₁) (ι₂ × κ₂) R) (r₁ : ι₁) (r₂ : ι₂) :
    ((blockIndicator R ι₁ κ₁)ᵀ * M * blockIndicator R ι₂ κ₂) r₁ r₂ =
      ∑ l₁ : κ₁, ∑ l₂ : κ₂, M (r₁, l₁) (r₂, l₂) := by
  rw [mul_blockIndicator_apply]
  simp_rw [transpose_blockIndicator_mul_apply]
  exact Finset.sum_comm

/-- The Gramian `(blockIndicator R ι κ)ᵀ * blockIndicator R ι κ` equals
`(Fintype.card κ : R) • 1`. -/
theorem transpose_blockIndicator_mul_blockIndicator (R : Type*) [Semiring R] (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] :
    (blockIndicator R ι κ)ᵀ * blockIndicator R ι κ = (Fintype.card κ : R) • (1 : Matrix ι ι R) := by
  ext r₁ r₂
  rw [transpose_blockIndicator_mul_apply]
  by_cases h : r₁ = r₂ <;> simp [h]

end BlockIndicator

/-! ### 2. Diagonal-Kronecker factorizations for row-vector products and frontal slices -/

section DiagonalKronecker

variable {ι κ m n R : Type*} {L : ι → Type*}

/-- The Kronecker product `Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)` equals the diagonal matrix on
`ι × κ` whose `(r, l)`-th diagonal entry is `γ r`. -/
theorem diagonal_kronecker_one [MulZeroOneClass R] [DecidableEq ι] [DecidableEq κ] (γ : ι → R) :
    Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R) = Matrix.diagonal fun rl : ι × κ ↦ γ rl.1 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

/-- **Block scaling via diagonal Kronecker product**: over any semiring `R`, right-scaling each
block `r` of `B : Matrix n (ι × κ) R` by `γ r` equals multiplying `B` on the right by
`Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)`. -/
theorem scaleBlocks_eq_mul_kronecker [Semiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix n (ι × κ) R) (γ : ι → R) :
    scaleBlocks B γ = B * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) := by
  rw [diagonal_kronecker_one]
  ext j rl
  simp [Matrix.mul_diagonal]

/-- Extracting the single slice from the right uniform-block Khatri–Rao product with a `1 × ι`
row matrix `γ` recovers `Matrix.scaleBlocks B γ`. -/
theorem uniformKhatriRaoRight_row_eq_scaleBlocks [Mul R] (B : Matrix n (ι × κ) R) (γ : ι → R) :
    (uniformKhatriRaoRight B (Matrix.of fun (_ : Fin 1) r ↦ γ r)).submatrix
        (fun j ↦ (j, 0)) id = scaleBlocks B γ :=
  rfl

/-- Extracting the single slice from the right uniform-block Khatri–Rao product with a `1 × ι`
row matrix `γ` equals `B * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R))`. -/
theorem uniformKhatriRaoRight_row_eq_mul_kronecker [Semiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix n (ι × κ) R) (γ : ι → R) :
    (uniformKhatriRaoRight B (Matrix.of fun (_ : Fin 1) r ↦ γ r)).submatrix
        (fun j ↦ (j, 0)) id = B * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) :=
  (uniformKhatriRaoRight_row_eq_scaleBlocks B γ).trans (scaleBlocks_eq_mul_kronecker B γ)

/-- Over a commutative magma, extracting the single slice from the left uniform-block Khatri–Rao
product with a `1 × ι` row matrix `γ` recovers `Matrix.scaleBlocks A γ`. -/
theorem uniformKhatriRaoLeft_row_eq_scaleBlocks [CommMagma R] (A : Matrix m (ι × κ) R)
    (γ : ι → R) :
    (uniformKhatriRaoLeft (Matrix.of fun (_ : Fin 1) r ↦ γ r) A).submatrix
        (fun i ↦ (0, i)) id = scaleBlocks A γ := by
  ext i rl
  simp [mul_comm]

/-- Over a commutative semiring, extracting the single slice from the left uniform-block
Khatri–Rao product with a `1 × ι` row matrix `γ` equals
`A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R))`. -/
theorem uniformKhatriRaoLeft_row_eq_mul_kronecker [CommSemiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix m (ι × κ) R) (γ : ι → R) :
    (uniformKhatriRaoLeft (Matrix.of fun (_ : Fin 1) r ↦ γ r) A).submatrix
        (fun i ↦ (0, i)) id = A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) :=
  (uniformKhatriRaoLeft_row_eq_scaleBlocks A γ).trans (scaleBlocks_eq_mul_kronecker A γ)

/-- Multiplying a matrix `A : Matrix m (Σ r, L r) R` on the right by
`Matrix.sigmaBlockDiagScalar γ` scales column `⟨r, l⟩` by `γ r`. -/
theorem mul_sigmaBlockDiagScalar_apply [Semiring R] [Fintype ι] [∀ r, Fintype (L r)]
    [DecidableEq ι] [∀ r, DecidableEq (L r)] (A : Matrix m (Σ r, L r) R) (γ : ι → R)
    (i : m) (rl : Σ r, L r) :
    (A * sigmaBlockDiagScalar (L := L) γ) i rl = A i rl * γ rl.1 := by
  rw [sigmaBlockDiagScalar_eq_diagonal, Matrix.mul_diagonal]

/-- **Heterogeneous frontal-slice identity**: over a commutative semiring `R`, the `(i, j)`-entry
of `A * sigmaBlockDiagScalar γ * Bᵀ` equals `∑ r, γ r * ∑ l : L r, A i ⟨r, l⟩ * B j ⟨r, l⟩`. -/
theorem mul_sigmaBlockDiagScalar_mul_transpose_apply [CommSemiring R] [Fintype ι]
    [∀ r, Fintype (L r)] [DecidableEq ι] [∀ r, DecidableEq (L r)]
    (A : Matrix m (Σ r, L r) R) (B : Matrix n (Σ r, L r) R) (γ : ι → R) (i : m) (j : n) :
    (A * sigmaBlockDiagScalar (L := L) γ * Bᵀ) i j =
      ∑ r, γ r * ∑ l : L r, A i ⟨r, l⟩ * B j ⟨r, l⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_sigmaBlockDiagScalar_apply, Matrix.transpose_apply]
  ring

/-- **Uniform frontal-slice identity**: over a commutative semiring `R`, the `(i, j)`-entry of
`A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) * Bᵀ` equals
`∑ r, γ r * ∑ l : κ, A i (r, l) * B j (r, l)`. -/
theorem mul_diagonal_kronecker_one_mul_transpose_apply [CommSemiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R)
    (γ : ι → R) (i : m) (j : n) :
    (A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) * Bᵀ) i j =
      ∑ r, γ r * ∑ l : κ, A i (r, l) * B j (r, l) := by
  rw [← scaleBlocks_eq_mul_kronecker, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [scaleBlocks_apply, Matrix.transpose_apply]
  ring

/-- **Heterogeneous block-summed Khatri–Rao matrix-vector product**: over a commutative semiring
`R`, `(blockSumKhatriRao A B).mulVec γ` evaluates at `(i, j)` to the weighted sum of block outer
products `∑ r, γ r * (A r * (B r)ᵀ) i j`. -/
theorem blockSumKhatriRao_mulVec [CommSemiring R] [Fintype ι] [∀ r, Fintype (L r)]
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) (γ : ι → R)
    (i : m) (j : n) :
    (blockSumKhatriRao A B).mulVec γ (i, j) = ∑ r, γ r * (A r * (B r)ᵀ) i j := by
  simp only [Matrix.mulVec, dotProduct, blockSumKhatriRao_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- **Uniform block-summed Khatri–Rao frontal-slice factorization**: over a commutative semiring
`R`, applying `uniformBlockSumKhatriRao A B` to `γ` produces the vectorization of
`A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) * Bᵀ`. -/
theorem uniformBlockSumKhatriRao_mulVec [CommSemiring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R)
    (γ : ι → R) (i : m) (j : n) :
    (uniformBlockSumKhatriRao A B).mulVec γ (i, j) =
      (A * (Matrix.diagonal γ ⊗ₖ (1 : Matrix κ κ R)) * Bᵀ) i j := by
  rw [mul_diagonal_kronecker_one_mul_transpose_apply]
  simp only [Matrix.mulVec, dotProduct, uniformBlockSumKhatriRao_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

end DiagonalKronecker

/-! ### 3. Mixed-product laws and block-summed Khatri–Rao Gramian theorems -/

section GramianAndMixedProduct

variable {ι ι₁ ι₂ κ κ₁ κ₂ k m m' n n' R : Type*}
variable {p q p₁ p₂ q₁ q₂ L L₁ L₂ : ι → Type*}

/-- **Partition-wise Khatri–Rao Gramian**: over a commutative semiring `R`, the
`(⟨r₁, (a₁, b₁)⟩, ⟨r₂, (a₂, b₂)⟩)`-entry of `(blockKhatriRao A₁ B₁)ᵀ * blockKhatriRao A₂ B₂`
factors as `((A₁ r₁)ᵀ * A₂ r₂) a₁ a₂ * ((B₁ r₁)ᵀ * B₂ r₂) b₁ b₂`. -/
theorem blockKhatriRao_transpose_mul_apply {p₁ q₁ : ι₁ → Type*} {p₂ q₂ : ι₂ → Type*}
    [CommSemiring R] [Fintype m] [Fintype n]
    (A₁ : (r : ι₁) → Matrix m (p₁ r) R) (B₁ : (r : ι₁) → Matrix n (q₁ r) R)
    (A₂ : (r : ι₂) → Matrix m (p₂ r) R) (B₂ : (r : ι₂) → Matrix n (q₂ r) R)
    (u : Σ r, p₁ r × q₁ r) (v : Σ r, p₂ r × q₂ r) :
    ((blockKhatriRao A₁ B₁)ᵀ * blockKhatriRao A₂ B₂) u v =
      ((A₁ u.1)ᵀ * A₂ v.1) u.2.1 v.2.1 * ((B₁ u.1)ᵀ * B₂ v.1) u.2.2 v.2.2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockKhatriRao_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Kronecker–block-Khatri–Rao mixed-product law**: over a commutative semiring `R`,
`(M ⊗ₖ N) * blockKhatriRao A B = blockKhatriRao (fun r ↦ M * A r) (fun r ↦ N * B r)`. -/
theorem kronecker_mul_blockKhatriRao [CommSemiring R] [Fintype m] [Fintype n]
    (M : Matrix m' m R) (N : Matrix n' n R)
    (A : (r : ι) → Matrix m (p r) R) (B : (r : ι) → Matrix n (q r) R) :
    (M ⊗ₖ N) * blockKhatriRao A B = blockKhatriRao (fun r ↦ M * A r) (fun r ↦ N * B r) := by
  ext ⟨i, j⟩ rab
  simp only [Matrix.mul_apply, kroneckerMap_apply, blockKhatriRao_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- **Kronecker mixed-product law for `Matrix.uniformKhatriRaoRight`**: over a commutative
semiring `R`, `(M ⊗ₖ N) * uniformKhatriRaoRight B C = uniformKhatriRaoRight (M * B) (N * C)`. -/
theorem kronecker_mul_uniformKhatriRaoRight [CommSemiring R] [Fintype n] [Fintype k]
    (M : Matrix n' n R) (N : Matrix m' k R) (B : Matrix n (ι × κ) R) (C : Matrix k ι R) :
    (M ⊗ₖ N) * uniformKhatriRaoRight B C = uniformKhatriRaoRight (M * B) (N * C) := by
  ext ⟨i, j⟩ rl
  simp only [Matrix.mul_apply, kroneckerMap_apply, uniformKhatriRaoRight_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- **Kronecker mixed-product law for `Matrix.uniformKhatriRaoLeft`**: over a commutative
semiring `R`, `(M ⊗ₖ N) * uniformKhatriRaoLeft C A = uniformKhatriRaoLeft (M * C) (N * A)`. -/
theorem kronecker_mul_uniformKhatriRaoLeft [CommSemiring R] [Fintype k] [Fintype m]
    (M : Matrix n' k R) (N : Matrix m' m R) (C : Matrix k ι R) (A : Matrix m (ι × κ) R) :
    (M ⊗ₖ N) * uniformKhatriRaoLeft C A = uniformKhatriRaoLeft (M * C) (N * A) := by
  ext ⟨i, j⟩ rl
  simp only [Matrix.mul_apply, kroneckerMap_apply, uniformKhatriRaoLeft_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- **Kronecker mixed-product law for `Matrix.blockSumKhatriRao`**: over a commutative semiring
`R`, `(M ⊗ₖ N) * blockSumKhatriRao A B = blockSumKhatriRao (fun r ↦ M * A r) (fun r ↦ N * B r)`.
-/
theorem kronecker_mul_blockSumKhatriRao [CommSemiring R] [Fintype m] [Fintype n]
    [∀ r, Fintype (L r)] (M : Matrix m' m R) (N : Matrix n' n R)
    (A : (r : ι) → Matrix m (L r) R) (B : (r : ι) → Matrix n (L r) R) :
    (M ⊗ₖ N) * blockSumKhatriRao A B =
      blockSumKhatriRao (fun r ↦ M * A r) (fun r ↦ N * B r) := by
  ext ⟨i, j⟩ r
  simp only [Matrix.mul_apply, kroneckerMap_apply, blockSumKhatriRao_apply, Fintype.sum_prod_type]
  calc
    ∑ x : m, ∑ y : n, M i x * N j y * ∑ l : L r, A r x l * B r y l
      = ∑ x : m, ∑ l : L r, ∑ y : n, M i x * N j y * (A r x l * B r y l) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ l : L r, ∑ x : m, ∑ y : n, M i x * A r x l * (N j y * B r y l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ l : L r, (∑ x : m, M i x * A r x l) * ∑ y : n, N j y * B r y l := by
        refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul_sum _ _ _ _).symm

/-- **Kronecker mixed-product law for `Matrix.uniformBlockSumKhatriRao`**: over a commutative
semiring `R`,
`(M ⊗ₖ N) * uniformBlockSumKhatriRao A B = uniformBlockSumKhatriRao (M * A) (N * B)`. -/
theorem kronecker_mul_uniformBlockSumKhatriRao [CommSemiring R] [Fintype m] [Fintype n]
    [Fintype κ] (M : Matrix m' m R) (N : Matrix n' n R)
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    (M ⊗ₖ N) * uniformBlockSumKhatriRao A B = uniformBlockSumKhatriRao (M * A) (N * B) := by
  ext ⟨i, j⟩ r
  exact congrFun (congrFun (kronecker_mul_blockSumKhatriRao M N
    (fun r ↦ Matrix.of fun x l ↦ A x (r, l)) (fun r ↦ Matrix.of fun y l ↦ B y (r, l))) (i, j)) r

/-- **Block-Summed Khatri–Rao Gramian Theorem (general partition)**: over a commutative semiring
`R`, the `(r₁, r₂)`-entry of `(blockSumKhatriRao A₁ B₁)ᵀ * blockSumKhatriRao A₂ B₂` equals the sum
over `(l₁, l₂) ∈ L₁ r₁ × L₂ r₂` of `((A₁ r₁)ᵀ * A₂ r₂) l₁ l₂ * ((B₁ r₁)ᵀ * B₂ r₂) l₁ l₂`. -/
theorem blockSumKhatriRao_transpose_mul_apply {L₁ : ι₁ → Type*} {L₂ : ι₂ → Type*}
    [CommSemiring R] [Fintype m] [Fintype n] [∀ r, Fintype (L₁ r)] [∀ r, Fintype (L₂ r)]
    (A₁ : (r : ι₁) → Matrix m (L₁ r) R) (B₁ : (r : ι₁) → Matrix n (L₁ r) R)
    (A₂ : (r : ι₂) → Matrix m (L₂ r) R) (B₂ : (r : ι₂) → Matrix n (L₂ r) R)
    (r₁ : ι₁) (r₂ : ι₂) :
    ((blockSumKhatriRao A₁ B₁)ᵀ * blockSumKhatriRao A₂ B₂) r₁ r₂ =
      ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂,
        ((A₁ r₁)ᵀ * A₂ r₂) l₁ l₂ * ((B₁ r₁)ᵀ * B₂ r₂) l₁ l₂ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockSumKhatriRao_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  calc
    ∑ i : m, ∑ j : n, ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂,
        A₁ r₁ i l₁ * B₁ r₁ j l₁ * (A₂ r₂ i l₂ * B₂ r₂ j l₂)
      = ∑ i : m, ∑ l₁ : L₁ r₁, ∑ j : n, ∑ l₂ : L₂ r₂,
          A₁ r₁ i l₁ * B₁ r₁ j l₁ * (A₂ r₂ i l₂ * B₂ r₂ j l₂) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l₁ : L₁ r₁, ∑ i : m, ∑ l₂ : L₂ r₂, ∑ j : n,
          A₁ r₁ i l₁ * B₁ r₁ j l₁ * (A₂ r₂ i l₂ * B₂ r₂ j l₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂, ∑ i : m, ∑ j : n,
          A₁ r₁ i l₁ * A₂ r₂ i l₂ * (B₁ r₁ j l₁ * B₂ r₂ j l₂) := by
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **Bilinear Uniform Block-Summed Khatri–Rao Gramian Theorem**: over a commutative semiring `R`,
`(uniformBlockSumKhatriRao A₁ B₁)ᵀ * uniformBlockSumKhatriRao A₂ B₂` equals
`(blockIndicator R ι₁ κ₁)ᵀ * ((A₁ᵀ * A₂).hadamard (B₁ᵀ * B₂)) * blockIndicator R ι₂ κ₂`. -/
theorem uniformBlockSumKhatriRao_transpose_mul_of [CommSemiring R] [Fintype m] [Fintype n]
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (A₁ : Matrix m (ι₁ × κ₁) R) (B₁ : Matrix n (ι₁ × κ₁) R)
    (A₂ : Matrix m (ι₂ × κ₂) R) (B₂ : Matrix n (ι₂ × κ₂) R) :
    (uniformBlockSumKhatriRao A₁ B₁)ᵀ * uniformBlockSumKhatriRao A₂ B₂ =
      (blockIndicator R ι₁ κ₁)ᵀ * ((A₁ᵀ * A₂).hadamard (B₁ᵀ * B₂)) *
        blockIndicator R ι₂ κ₂ := by
  rw [uniformBlockSumKhatriRao_eq_khatriRao_mul_blockIndicator A₁ B₁,
    uniformBlockSumKhatriRao_eq_khatriRao_mul_blockIndicator A₂ B₂,
    Matrix.transpose_mul, ← Matrix.mul_assoc ((blockIndicator R ι₁ κ₁)ᵀ * (A₁.khatriRao B₁)ᵀ),
    Matrix.mul_assoc (blockIndicator R ι₁ κ₁)ᵀ (A₁.khatriRao B₁)ᵀ,
    transpose_khatriRao_mul_khatriRao_of]
  rfl

/-- **Uniform Block-Summed Khatri–Rao Gramian Theorem**: over a commutative semiring `R`,
`(uniformBlockSumKhatriRao A B)ᵀ * uniformBlockSumKhatriRao A B` equals
`(blockIndicator R ι κ)ᵀ * ((Aᵀ * A).hadamard (Bᵀ * B)) * blockIndicator R ι κ`. -/
theorem uniformBlockSumKhatriRao_transpose_mul [CommSemiring R] [Fintype m] [Fintype n]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    (uniformBlockSumKhatriRao A B)ᵀ * uniformBlockSumKhatriRao A B =
      (blockIndicator R ι κ)ᵀ * ((Aᵀ * A).hadamard (Bᵀ * B)) * blockIndicator R ι κ :=
  uniformBlockSumKhatriRao_transpose_mul_of A B A B

/-- **Hermitian Block-Summed Khatri–Rao Gramian Theorem (general partition)**: over a commutative
star-semiring `R`, the `(r₁, r₂)`-entry of
`(blockSumKhatriRao A₁ B₁)ᴴ * blockSumKhatriRao A₂ B₂` equals the sum over
`(l₁, l₂) ∈ L₁ r₁ × L₂ r₂` of `((A₁ r₁)ᴴ * A₂ r₂) l₁ l₂ * ((B₁ r₁)ᴴ * B₂ r₂) l₁ l₂`. -/
theorem blockSumKhatriRao_conjTranspose_mul_apply {L₁ : ι₁ → Type*} {L₂ : ι₂ → Type*}
    [CommSemiring R] [StarRing R] [Fintype m] [Fintype n]
    [∀ r, Fintype (L₁ r)] [∀ r, Fintype (L₂ r)]
    (A₁ : (r : ι₁) → Matrix m (L₁ r) R) (B₁ : (r : ι₁) → Matrix n (L₁ r) R)
    (A₂ : (r : ι₂) → Matrix m (L₂ r) R) (B₂ : (r : ι₂) → Matrix n (L₂ r) R)
    (r₁ : ι₁) (r₂ : ι₂) :
    ((blockSumKhatriRao A₁ B₁)ᴴ * blockSumKhatriRao A₂ B₂) r₁ r₂ =
      ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂,
        ((A₁ r₁)ᴴ * A₂ r₂) l₁ l₂ * ((B₁ r₁)ᴴ * B₂ r₂) l₁ l₂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockSumKhatriRao_apply,
    Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul_sum]
  calc
    ∑ i : m, ∑ j : n, ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂,
        star (A₁ r₁ i l₁) * star (B₁ r₁ j l₁) * (A₂ r₂ i l₂ * B₂ r₂ j l₂)
      = ∑ i : m, ∑ l₁ : L₁ r₁, ∑ j : n, ∑ l₂ : L₂ r₂,
          star (A₁ r₁ i l₁) * star (B₁ r₁ j l₁) * (A₂ r₂ i l₂ * B₂ r₂ j l₂) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l₁ : L₁ r₁, ∑ i : m, ∑ l₂ : L₂ r₂, ∑ j : n,
          star (A₁ r₁ i l₁) * star (B₁ r₁ j l₁) * (A₂ r₂ i l₂ * B₂ r₂ j l₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l₁ : L₁ r₁, ∑ l₂ : L₂ r₂, ∑ i : m, ∑ j : n,
          star (A₁ r₁ i l₁) * A₂ r₂ i l₂ * (star (B₁ r₁ j l₁) * B₂ r₂ j l₂) := by
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **Hermitian Uniform Block-Summed Khatri–Rao Gramian Theorem**: over a commutative star-semiring
`R`, `(uniformBlockSumKhatriRao A B)ᴴ * uniformBlockSumKhatriRao A B` equals
`(blockIndicator R ι κ)ᵀ * ((Aᴴ * A).hadamard (Bᴴ * B)) * blockIndicator R ι κ`. -/
theorem uniformBlockSumKhatriRao_conjTranspose_mul [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype n] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix m (ι × κ) R) (B : Matrix n (ι × κ) R) :
    (uniformBlockSumKhatriRao A B)ᴴ * uniformBlockSumKhatriRao A B =
      (blockIndicator R ι κ)ᵀ * ((Aᴴ * A).hadamard (Bᴴ * B)) * blockIndicator R ι κ := by
  rw [uniformBlockSumKhatriRao_eq_khatriRao_mul_blockIndicator A B,
    Matrix.conjTranspose_mul, blockIndicator_conjTranspose,
    ← Matrix.mul_assoc ((blockIndicator R ι κ)ᵀ * (A.khatriRao B)ᴴ),
    Matrix.mul_assoc (blockIndicator R ι κ)ᵀ (A.khatriRao B)ᴴ,
    conjTranspose_khatriRao_mul_khatriRao]
  rfl

end GramianAndMixedProduct

/-! ### 4. Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` witness verifying `Matrix.scaleBlocks_eq_mul_kronecker` with explicit
distinct block-scaling entries. -/
theorem scaleBlocks_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ :=
      Matrix.of fun j rl ↦ (j.val : ℤ) + 2 * (rl.1.val : ℤ) + 3 * (rl.2.val : ℤ) + 1
    let γ : Fin 2 → ℤ := fun r ↦ if r = 0 then 2 else 5
    scaleBlocks B γ = B * (Matrix.diagonal γ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      scaleBlocks B γ 0 (0, 1) = 8 ∧ scaleBlocks B γ 1 (1, 1) = 35 ∧
      scaleBlocks B γ 0 (0, 0) ≠ scaleBlocks B γ 0 (1, 0) := by
  intro B γ
  refine ⟨scaleBlocks_eq_mul_kronecker B γ, ?_, ?_, ?_⟩ <;> decide

/-- Concrete `Fin 2 × Fin 2` witness verifying `Matrix.uniformBlockSumKhatriRao_transpose_mul`
together with explicit numerical Gramian entries, including nontrivial off-diagonal cross-block
terms. -/
theorem uniformBlockSumKhatriRao_gram_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ :=
      Matrix.of fun i rl ↦ (i.val : ℤ) + 2 * (rl.1.val : ℤ) + (rl.2.val : ℤ) + 1
    let B : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ :=
      Matrix.of fun j rl ↦ 2 * (j.val : ℤ) + (rl.1.val : ℤ) + 3 * (rl.2.val : ℤ) + 1
    let G := (uniformBlockSumKhatriRao A B)ᵀ * uniformBlockSumKhatriRao A B
    G = (blockIndicator ℤ (Fin 2) (Fin 2))ᵀ * ((Aᵀ * A).hadamard (Bᵀ * B)) *
          blockIndicator ℤ (Fin 2) (Fin 2) ∧
      G 0 0 = 1078 ∧ G 0 1 = 2520 ∧ G 1 1 = 5966 := by
  intro A B G
  refine ⟨uniformBlockSumKhatriRao_transpose_mul A B, ?_, ?_, ?_⟩ <;> decide

/-- Concrete heterogeneous-partition witness (`L 0 = Fin 1`, `L 1 = Fin 2`) verifying
`Matrix.sigmaBlockDiagScalar`, off-block vanishing, and
`Matrix.mul_sigmaBlockDiagScalar_mul_transpose_apply` with explicit asymmetric numerical values. -/
theorem sigmaBlockDiagScalar_heterogeneous_witness :
    let L : Fin 2 → Type := fun r ↦ Fin (r.val + 1)
    let γ : Fin 2 → ℤ := fun r ↦ if r = 0 then 3 else -2
    let A : Matrix (Fin 2) (Σ r : Fin 2, L r) ℤ :=
      Matrix.of fun i rl ↦ (i.val : ℤ) + 2 * (rl.1.val : ℤ) + (rl.2.val : ℤ) + 1
    let B : Matrix (Fin 2) (Σ r : Fin 2, L r) ℤ :=
      Matrix.of fun j rl ↦ 2 * (j.val : ℤ) + (rl.1.val : ℤ) + 3 * (rl.2.val : ℤ) + 1
    let D : Matrix (Σ r : Fin 2, L r) (Σ r : Fin 2, L r) ℤ := sigmaBlockDiagScalar (L := L) γ
    D ⟨0, ⟨0, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩ = 3 ∧
      D ⟨1, ⟨1, by decide⟩⟩ ⟨1, ⟨1, by decide⟩⟩ = -2 ∧
      D ⟨0, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ = 0 ∧
      (A * D * Bᵀ) 0 1 = -71 ∧ (A * D * Bᵀ) 1 0 = -60 := by
  intro L γ A B D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [mul_sigmaBlockDiagScalar_mul_transpose_apply]
    decide
  · rw [mul_sigmaBlockDiagScalar_mul_transpose_apply]
    decide

end Witnesses

end Matrix
