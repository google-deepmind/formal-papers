module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Signature

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Schur Complements, Aitken Block Elimination, and Rank and Inertia Additivity

This module extends `Mathlib.LinearAlgebra.Matrix.SchurComplement`,
`TauCeti.LinearAlgebra.Matrix.SchurComplement`, `TauCeti.LinearAlgebra.Matrix.PosSemidef`,
`TauCeti.LinearAlgebra.Matrix.Rank`, and `TauCeti.LinearAlgebra.Matrix.Signature` with the
generalized (singular-pivot) block elimination, determinant, rank, and inertia calculus for `2 × 2`
partitioned matrices `fromBlocks A B C D`:

1. **Generalized Schur complements and unitriangular block elimination shears**:
   `Matrix.genSchurComplement₁₁` (`D - C * G * B`), `Matrix.genSchurComplement₂₂` (`A - B * H * C`),
   and unitriangular block shears `Matrix.blockLowerShear` / `Matrix.blockUpperShear` together with
   their bundled `Units` lifts `Matrix.blockLowerShearUnit` / `Matrix.blockUpperShearUnit`.
2. **Generalized Aitken block diagonalization and singular-pivot determinant factorization**:
   one-sided left/right block triangularization and two-sided block diagonalization over arbitrary
   rings under off-diagonal generalized-inverse absorption (`C * G * A = C` and `A * G * B = B`, or
   dually `B * H * D = B` and `D * H * C = C`), plus generalized Schur determinant factorizations
   `(fromBlocks A B C D).det = A.det * (D - C * G * B).det` over commutative rings requiring only
   one-sided absorption.
3. **Carlson–Haynsworth–Markham, Guttman, and positive-semidefinite rank additivity**:
   block-diagonal rank additivity `Matrix.rank_fromBlocks_zero`, generalized Schur-complement rank
   additivity `Matrix.rank_fromBlocks_of_mul_eq`, Guttman's nonsingular-pivot rank additivity and
   minimal-rank characterization (`Matrix.rank_fromBlocks_of_isUnit₁₁`,
   `Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁`), and automatic off-diagonal absorption and rank
   additivity for positive-semidefinite Hermitian block matrices over star-ordered fields
   (`Matrix.PosSemidef.rank_fromBlocks_eq_add_schurComplement₁₁` and `₂₂`).
4. **Generalized and classical Haynsworth inertia additivity**:
   singular-pivot congruence additivity `Matrix.signature_fromBlocks_of_mul_eq` and classical
   nonsingular-pivot inertia additivity `Matrix.signature_fromBlocks_of_isUnit₁₁` / `₂₂` for
   `Matrix.signature` over linearly ordered fields.
5. **Non-vacuity and sharpness witnesses**:
   explicit `2 × 2` block witnesses on `Fin 1 ⊕ Fin 1` demonstrating sharpness when off-diagonal
   absorption fails as well as positive-definite and indefinite inertia decompositions.

## Main declarations

* `Matrix.genSchurComplement₁₁`, `Matrix.genSchurComplement₂₂`: generalized `(1,1)` and `(2,2)`
  Schur complements `D - C * G * B` and `A - B * H * C`.
* `Matrix.blockLowerShear`, `Matrix.blockLowerShearUnit`, `Matrix.blockUpperShear`,
  `Matrix.blockUpperShearUnit`: unitriangular block elimination shears and their bundled units.
* `Matrix.blockLowerShear_mul_fromBlocks_of_mul_eq`,
  `Matrix.fromBlocks_mul_blockUpperShear_of_mul_eq`,
  `Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear`,
  `Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁`,
  `Matrix.blockUpperShear_mul_fromBlocks_mul_blockLowerShear`,
  `Matrix.fromBlocks_eq_blockUpperShear_mul_blockLowerShear₂₂`: one-sided and two-sided generalized
  Aitken block elimination and reconstruction identities.
* `Matrix.det_fromBlocks_of_mul_eq_left`, `Matrix.det_fromBlocks_of_mul_eq_right`,
  `Matrix.det_fromBlocks_of_mul_eq_left₂₂`, `Matrix.det_fromBlocks_of_mul_eq_right₂₂`: generalized
  Schur determinant factorizations under one-sided absorption.
* `Matrix.rank_fromBlocks_zero`, `Matrix.rank_fromBlocks_of_mul_eq`,
  `Matrix.rank_fromBlocks_of_mul_eq₂₂`: block-diagonal and Carlson–Haynsworth–Markham rank
  additivity over a field.
* `Matrix.rank_fromBlocks_of_isUnit₁₁`, `Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁`,
  `Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁`, `Matrix.rank_fromBlocks_of_isUnit₂₂`,
  `Matrix.rank_fromBlocks_eq_add_card_of_isUnit₂₂`,
  `Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₂₂`: Guttman's rank additivity and minimal block
  rank characterizations.
* `Matrix.PosSemidef.conjTranspose_mul_eq_of_mul_eq`, `Matrix.PosSemidef.mul_eq_of_mul_eq`,
  `Matrix.PosSemidef.rank_fromBlocks_eq_add_schurComplement₁₁`,
  `Matrix.PosSemidef.rank_fromBlocks_eq_add_schurComplement₂₂`: automatic kernel-range absorption
  and rank additivity for positive-semidefinite block matrices over star-ordered fields.
* `Matrix.signature_fromBlocks_of_mul_eq`, `Matrix.signature_fromBlocks_of_isSymm_mul_eq`,
  `Matrix.signature_fromBlocks_of_isUnit₁₁`, `Matrix.signature_fromBlocks_of_isUnit₂₂`: generalized
  and classical Haynsworth inertia additivity.
* `Matrix.exists_fromBlocks_rank_ne_add_of_not_mul_eq`,
  `Matrix.exists_fromBlocks_rank_and_signature_witnesses`: sharpness and active inertia witnesses
  on `Fin 1 ⊕ Fin 1`.

## References

* Aiping Deng, Alexander Kelmans, Juan Meng, *Laplacian Spectra of Regular Graph
  Transformations*, arXiv:1705.05011 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Generalized Schur complements and unitriangular block elimination shears -/

section GenSchurComplement₁₁

variable {m n p q R : Type*} [Ring R] [Fintype m] [Fintype n]

/-- The generalized `(1,1)` Schur complement `D - C * G * B` of a `2 × 2` partitioned matrix
`fromBlocks A B C D` with respect to a matrix `G : Matrix n m R` playing the role of a generalized
inverse of the `(1,1)` block `A : Matrix m n R`. -/
def genSchurComplement₁₁ (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R)
    (G : Matrix n m R) : Matrix p q R :=
  D - C * G * B

/-- Definitional equation for `Matrix.genSchurComplement₁₁`: `D - C * G * B`. -/
theorem genSchurComplement₁₁_def (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R)
    (G : Matrix n m R) :
    genSchurComplement₁₁ B C D G = D - C * G * B :=
  rfl

/-- Entrywise formula for `Matrix.genSchurComplement₁₁`. -/
@[simp, grind =]
theorem genSchurComplement₁₁_apply (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R)
    (G : Matrix n m R) (i : p) (j : q) :
    genSchurComplement₁₁ B C D G i j = D i j - (C * G * B) i j :=
  rfl

/-- When `B = 0`, `genSchurComplement₁₁ 0 C D G` simplifies to `D`. -/
@[simp, grind =]
theorem genSchurComplement₁₁_zero_left (C : Matrix p n R) (D : Matrix p q R) (G : Matrix n m R) :
    genSchurComplement₁₁ (0 : Matrix m q R) C D G = D := by
  simp [genSchurComplement₁₁]

/-- When `C = 0`, `genSchurComplement₁₁ B 0 D G` simplifies to `D`. -/
@[simp, grind =]
theorem genSchurComplement₁₁_zero_right (B : Matrix m q R) (D : Matrix p q R) (G : Matrix n m R) :
    genSchurComplement₁₁ B (0 : Matrix p n R) D G = D := by
  simp [genSchurComplement₁₁]

/-- When `G = 0`, `genSchurComplement₁₁ B C D 0` simplifies to `D`. -/
@[simp, grind =]
theorem genSchurComplement₁₁_zero_inv (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R) :
    genSchurComplement₁₁ B C D (0 : Matrix n m R) = D := by
  simp [genSchurComplement₁₁]

/-- Conjugate transposition reverses the off-diagonal arguments of `genSchurComplement₁₁`. -/
theorem conjTranspose_genSchurComplement₁₁ [StarRing R] (B : Matrix m q R) (C : Matrix p n R)
    (D : Matrix p q R) (G : Matrix n m R) :
    (genSchurComplement₁₁ B C D G)ᴴ = genSchurComplement₁₁ Cᴴ Bᴴ Dᴴ Gᴴ := by
  simp [genSchurComplement₁₁, Matrix.mul_assoc]

end GenSchurComplement₁₁

section GenSchurComplement₁₁Comm

variable {m n p q R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- Over a commutative ring, transposition reverses the off-diagonal arguments of
`genSchurComplement₁₁`. -/
theorem transpose_genSchurComplement₁₁ (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R)
    (G : Matrix n m R) :
    (genSchurComplement₁₁ B C D G)ᵀ = genSchurComplement₁₁ Cᵀ Bᵀ Dᵀ Gᵀ := by
  simp [genSchurComplement₁₁, Matrix.mul_assoc]

end GenSchurComplement₁₁Comm

section GenSchurComplement₂₂

variable {m n p q R : Type*} [Ring R] [Fintype p] [Fintype q]

/-- The generalized `(2,2)` Schur complement `A - B * H * C` of a `2 × 2` partitioned matrix
`fromBlocks A B C D` with respect to a matrix `H : Matrix q p R` playing the role of a generalized
inverse of the `(2,2)` block `D : Matrix p q R`. -/
def genSchurComplement₂₂ (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R)
    (H : Matrix q p R) : Matrix m n R :=
  A - B * H * C

/-- Definitional equation for `Matrix.genSchurComplement₂₂`: `A - B * H * C`. -/
theorem genSchurComplement₂₂_def (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R)
    (H : Matrix q p R) :
    genSchurComplement₂₂ A B C H = A - B * H * C :=
  rfl

/-- Entrywise formula for `Matrix.genSchurComplement₂₂`. -/
@[simp, grind =]
theorem genSchurComplement₂₂_apply (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R)
    (H : Matrix q p R) (i : m) (j : n) :
    genSchurComplement₂₂ A B C H i j = A i j - (B * H * C) i j :=
  rfl

/-- When `B = 0`, `genSchurComplement₂₂ A 0 C H` simplifies to `A`. -/
@[simp, grind =]
theorem genSchurComplement₂₂_zero_left (A : Matrix m n R) (C : Matrix p n R) (H : Matrix q p R) :
    genSchurComplement₂₂ A (0 : Matrix m q R) C H = A := by
  simp [genSchurComplement₂₂]

/-- When `C = 0`, `genSchurComplement₂₂ A B 0 H` simplifies to `A`. -/
@[simp, grind =]
theorem genSchurComplement₂₂_zero_right (A : Matrix m n R) (B : Matrix m q R) (H : Matrix q p R) :
    genSchurComplement₂₂ A B (0 : Matrix p n R) H = A := by
  simp [genSchurComplement₂₂]

/-- When `H = 0`, `genSchurComplement₂₂ A B C 0` simplifies to `A`. -/
@[simp, grind =]
theorem genSchurComplement₂₂_zero_inv (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R) :
    genSchurComplement₂₂ A B C (0 : Matrix q p R) = A := by
  simp [genSchurComplement₂₂]

/-- Conjugate transposition reverses the off-diagonal arguments of `genSchurComplement₂₂`. -/
theorem conjTranspose_genSchurComplement₂₂ [StarRing R] (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (H : Matrix q p R) :
    (genSchurComplement₂₂ A B C H)ᴴ = genSchurComplement₂₂ Aᴴ Cᴴ Bᴴ Hᴴ := by
  simp [genSchurComplement₂₂, Matrix.mul_assoc]

end GenSchurComplement₂₂

section GenSchurComplement₂₂Comm

variable {m n p q R : Type*} [CommRing R] [Fintype p] [Fintype q]

/-- Over a commutative ring, transposition reverses the off-diagonal arguments of
`genSchurComplement₂₂`. -/
theorem transpose_genSchurComplement₂₂ (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R)
    (H : Matrix q p R) :
    (genSchurComplement₂₂ A B C H)ᵀ = genSchurComplement₂₂ Aᵀ Cᵀ Bᵀ Hᵀ := by
  simp [genSchurComplement₂₂, Matrix.mul_assoc]

end GenSchurComplement₂₂Comm

section BlockShears

variable {m n R : Type*} [Ring R] [DecidableEq m] [DecidableEq n]

/-- The lower unitriangular `2 × 2` block elimination shear `fromBlocks 1 0 L 1`. -/
def blockLowerShear (L : Matrix n m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 1 0 L 1

/-- Definitional equation for `Matrix.blockLowerShear`: `fromBlocks 1 0 L 1`. -/
theorem blockLowerShear_def (L : Matrix n m R) :
    blockLowerShear L = fromBlocks 1 0 L 1 :=
  rfl

/-- The upper unitriangular `2 × 2` block elimination shear `fromBlocks 1 U 0 1`. -/
def blockUpperShear (U : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 1 U 0 1

/-- Definitional equation for `Matrix.blockUpperShear`: `fromBlocks 1 U 0 1`. -/
theorem blockUpperShear_def (U : Matrix m n R) :
    blockUpperShear U = fromBlocks 1 U 0 1 :=
  rfl

/-- The lower block shear with zero off-diagonal block is the identity matrix. -/
@[simp, grind =]
theorem blockLowerShear_zero : blockLowerShear (0 : Matrix n m R) = 1 :=
  fromBlocks_one

/-- The upper block shear with zero off-diagonal block is the identity matrix. -/
@[simp, grind =]
theorem blockUpperShear_zero : blockUpperShear (0 : Matrix m n R) = 1 :=
  fromBlocks_one

/-- Transposing `blockLowerShear L` gives `blockUpperShear Lᵀ`. -/
@[simp, grind =]
theorem transpose_blockLowerShear (L : Matrix n m R) :
    (blockLowerShear L)ᵀ = blockUpperShear Lᵀ := by
  simp [blockLowerShear, blockUpperShear, fromBlocks_transpose]

/-- Transposing `blockUpperShear U` gives `blockLowerShear Uᵀ`. -/
@[simp, grind =]
theorem transpose_blockUpperShear (U : Matrix m n R) :
    (blockUpperShear U)ᵀ = blockLowerShear Uᵀ := by
  simp [blockLowerShear, blockUpperShear, fromBlocks_transpose]

section Fintype

variable [Fintype m] [Fintype n]

/-- Lower block elimination shears convert matrix addition into block-matrix multiplication. -/
theorem blockLowerShear_add (L₁ L₂ : Matrix n m R) :
    blockLowerShear (L₁ + L₂) = blockLowerShear L₁ * blockLowerShear L₂ := by
  simp [blockLowerShear, fromBlocks_multiply]

/-- Upper block elimination shears convert matrix addition into block-matrix multiplication. -/
theorem blockUpperShear_add (U₁ U₂ : Matrix m n R) :
    blockUpperShear (U₁ + U₂) = blockUpperShear U₁ * blockUpperShear U₂ := by
  simp [blockUpperShear, fromBlocks_multiply, add_comm U₁ U₂]

/-- Bundled unit in `(Matrix (m ⊕ n) (m ⊕ n) R)ˣ` corresponding to `blockLowerShear L`, with
explicit inverse `blockLowerShear (-L)`. -/
def blockLowerShearUnit (L : Matrix n m R) : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := blockLowerShear L
  inv := blockLowerShear (-L)
  val_inv := by rw [← blockLowerShear_add, add_neg_cancel, blockLowerShear_zero]
  inv_val := by rw [← blockLowerShear_add, neg_add_cancel, blockLowerShear_zero]

/-- Underlying matrix of `blockLowerShearUnit L`. -/
@[simp, grind =]
theorem coe_blockLowerShearUnit (L : Matrix n m R) :
    (blockLowerShearUnit L : Matrix (m ⊕ n) (m ⊕ n) R) = blockLowerShear L :=
  rfl

/-- Underlying matrix of `(blockLowerShearUnit L)⁻¹` is `blockLowerShear (-L)`. -/
@[simp, grind =]
theorem coe_blockLowerShearUnit_inv (L : Matrix n m R) :
    (((blockLowerShearUnit L)⁻¹ : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ) : Matrix (m ⊕ n) (m ⊕ n) R) =
      blockLowerShear (-L) :=
  rfl

/-- Bundled unit in `(Matrix (m ⊕ n) (m ⊕ n) R)ˣ` corresponding to `blockUpperShear U`, with
explicit inverse `blockUpperShear (-U)`. -/
def blockUpperShearUnit (U : Matrix m n R) : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := blockUpperShear U
  inv := blockUpperShear (-U)
  val_inv := by rw [← blockUpperShear_add, add_neg_cancel, blockUpperShear_zero]
  inv_val := by rw [← blockUpperShear_add, neg_add_cancel, blockUpperShear_zero]

/-- Underlying matrix of `blockUpperShearUnit U`. -/
@[simp, grind =]
theorem coe_blockUpperShearUnit (U : Matrix m n R) :
    (blockUpperShearUnit U : Matrix (m ⊕ n) (m ⊕ n) R) = blockUpperShear U :=
  rfl

/-- Underlying matrix of `(blockUpperShearUnit U)⁻¹` is `blockUpperShear (-U)`. -/
@[simp, grind =]
theorem coe_blockUpperShearUnit_inv (U : Matrix m n R) :
    (((blockUpperShearUnit U)⁻¹ : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ) : Matrix (m ⊕ n) (m ⊕ n) R) =
      blockUpperShear (-U) :=
  rfl

end Fintype

end BlockShears

section DetBlockShears

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A lower unitriangular block elimination shear has determinant `1`. -/
@[simp, grind =]
theorem det_blockLowerShear (L : Matrix n m R) : (blockLowerShear L).det = 1 := by
  simp [blockLowerShear]

/-- An upper unitriangular block elimination shear has determinant `1`. -/
@[simp, grind =]
theorem det_blockUpperShear (U : Matrix m n R) : (blockUpperShear U).det = 1 := by
  simp [blockUpperShear]

end DetBlockShears

/-! ### 2. Generalized Aitken block elimination and determinant factorizations -/

section AitkenElimination

variable {m n p q R : Type*} [Ring R]

/-- One-sided left Aitken block elimination: if `C * G * A = C`, multiplying `fromBlocks A B C D`
on the left by `blockLowerShear (-(C * G))` annihilates the `(2,1)` block and replaces `D` by
`genSchurComplement₁₁ B C D G`. -/
theorem blockLowerShear_mul_fromBlocks_of_mul_eq [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq p] {A : Matrix m n R} (B : Matrix m q R) {C : Matrix p n R}
    (D : Matrix p q R) {G : Matrix n m R} (hC : C * G * A = C) :
    blockLowerShear (-(C * G)) * fromBlocks A B C D =
      fromBlocks A B 0 (genSchurComplement₁₁ B C D G) := by
  simp [blockLowerShear, genSchurComplement₁₁, fromBlocks_multiply, hC, sub_eq_add_neg, add_comm]

/-- One-sided right Aitken block elimination: if `A * G * B = B`, multiplying `fromBlocks A B C D`
on the right by `blockUpperShear (-(G * B))` annihilates the `(1,2)` block and replaces `D` by
`genSchurComplement₁₁ B C D G`. -/
theorem fromBlocks_mul_blockUpperShear_of_mul_eq [Fintype m] [Fintype n] [Fintype q]
    [DecidableEq n] [DecidableEq q] {A : Matrix m n R} {B : Matrix m q R} (C : Matrix p n R)
    (D : Matrix p q R) {G : Matrix n m R} (hB : A * G * B = B) :
    fromBlocks A B C D * blockUpperShear (-(G * B)) =
      fromBlocks A 0 C (genSchurComplement₁₁ B C D G) := by
  have hAGB : A * (G * B) = B := by rwa [← Matrix.mul_assoc]
  simp [blockUpperShear, genSchurComplement₁₁, fromBlocks_multiply, Matrix.mul_assoc, hAGB,
    sub_eq_add_neg, add_comm]

/-- **Generalized Aitken `(1,1)` block diagonalization**: over any ring, if `C * G * A = C` and
`A * G * B = B`, unitriangular shears simultaneously eliminate both off-diagonal blocks and isolate
`A` and `genSchurComplement₁₁ B C D G` on the block diagonal. -/
theorem blockLowerShear_mul_fromBlocks_mul_blockUpperShear [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {A : Matrix m n R} {B : Matrix m q R} {C : Matrix p n R} (D : Matrix p q R)
    {G : Matrix n m R} (hC : C * G * A = C) (hB : A * G * B = B) :
    blockLowerShear (-(C * G)) * fromBlocks A B C D * blockUpperShear (-(G * B)) =
      fromBlocks A 0 0 (genSchurComplement₁₁ B C D G) := by
  have hAGB : A * (G * B) = B := by rwa [← Matrix.mul_assoc]
  rw [blockLowerShear_mul_fromBlocks_of_mul_eq B D hC]
  simp [blockUpperShear, fromBlocks_multiply, hAGB]

/-- Generalized Aitken `(1,1)` block LDU reconstruction: when `C * G * A = C` and `A * G * B = B`,
`fromBlocks A B C D` factors into unitriangular shears around `fromBlocks A 0 0 (D - C * G * B)`. -/
theorem fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {A : Matrix m n R} {B : Matrix m q R} {C : Matrix p n R} (D : Matrix p q R)
    {G : Matrix n m R} (hC : C * G * A = C) (hB : A * G * B = B) :
    fromBlocks A B C D =
      blockLowerShear (C * G) * fromBlocks A 0 0 (genSchurComplement₁₁ B C D G) *
        blockUpperShear (G * B) := by
  have hAGB : A * (G * B) = B := by rwa [← Matrix.mul_assoc]
  simp [blockLowerShear, blockUpperShear, genSchurComplement₁₁, fromBlocks_multiply, hC, hAGB,
    Matrix.mul_assoc]

/-- **Generalized Aitken `(2,2)` block diagonalization**: over any ring, if `B * H * D = B` and
`D * H * C = C`, unitriangular shears simultaneously eliminate both off-diagonal blocks and isolate
`genSchurComplement₂₂ A B C H` and `D` on the block diagonal. -/
theorem blockUpperShear_mul_fromBlocks_mul_blockLowerShear [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n R) {B : Matrix m q R} {C : Matrix p n R} {D : Matrix p q R}
    {H : Matrix q p R} (hB : B * H * D = B) (hC : D * H * C = C) :
    blockUpperShear (-(B * H)) * fromBlocks A B C D * blockLowerShear (-(H * C)) =
      fromBlocks (genSchurComplement₂₂ A B C H) 0 0 D := by
  have hDHC : D * (H * C) = C := by rwa [← Matrix.mul_assoc]
  simp [blockUpperShear, blockLowerShear, genSchurComplement₂₂, fromBlocks_multiply, hB, hDHC,
    sub_eq_add_neg, add_comm]

/-- Generalized Aitken `(2,2)` block UDL reconstruction: when `B * H * D = B` and `D * H * C = C`,
`fromBlocks A B C D` factors into unitriangular shears around `fromBlocks (A - B * H * C) 0 0 D`. -/
theorem fromBlocks_eq_blockUpperShear_mul_blockLowerShear₂₂ [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n R) {B : Matrix m q R} {C : Matrix p n R} {D : Matrix p q R}
    {H : Matrix q p R} (hB : B * H * D = B) (hC : D * H * C = C) :
    fromBlocks A B C D =
      blockUpperShear (B * H) * fromBlocks (genSchurComplement₂₂ A B C H) 0 0 D *
        blockLowerShear (H * C) := by
  have hDHC : D * (H * C) = C := by rwa [← Matrix.mul_assoc]
  simp [blockUpperShear, blockLowerShear, genSchurComplement₂₂, fromBlocks_multiply, hB, hDHC,
    Matrix.mul_assoc]

end AitkenElimination

section GeneralizedSchurDet

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Generalized Schur determinant factorization (left absorption)**: over any commutative ring,
if `C * G * A = C` then `(fromBlocks A B C D).det = A.det * (D - C * G * B).det` without requiring
`A` to be invertible or `A * G * B = B`. -/
theorem det_fromBlocks_of_mul_eq_left {A G : Matrix m m R} (B : Matrix m n R)
    {C : Matrix n m R} (D : Matrix n n R) (hC : C * G * A = C) :
    (fromBlocks A B C D).det = A.det * (D - C * G * B).det := by
  have h := congrArg Matrix.det (blockLowerShear_mul_fromBlocks_of_mul_eq B D hC)
  rwa [det_mul, det_blockLowerShear, one_mul, det_fromBlocks_zero₂₁,
    genSchurComplement₁₁_def] at h

/-- **Generalized Schur determinant factorization (right absorption)**: over any commutative ring,
if `A * G * B = B` then `(fromBlocks A B C D).det = A.det * (D - C * G * B).det` without requiring
`A` to be invertible or `C * G * A = C`. -/
theorem det_fromBlocks_of_mul_eq_right {A G : Matrix m m R} {B : Matrix m n R}
    (C : Matrix n m R) (D : Matrix n n R) (hB : A * G * B = B) :
    (fromBlocks A B C D).det = A.det * (D - C * G * B).det := by
  have h := congrArg Matrix.det (fromBlocks_mul_blockUpperShear_of_mul_eq C D hB)
  rwa [det_mul, det_blockUpperShear, mul_one, det_fromBlocks_zero₁₂,
    genSchurComplement₁₁_def] at h

/-- Dual `(2,2)` generalized Schur determinant factorization under left absorption `B * H * D = B`:
`(fromBlocks A B C D).det = D.det * (A - B * H * C).det`. -/
theorem det_fromBlocks_of_mul_eq_left₂₂ (A : Matrix m m R) {B : Matrix m n R}
    (C : Matrix n m R) {D H : Matrix n n R} (hB : B * H * D = B) :
    (fromBlocks A B C D).det = D.det * (A - B * H * C).det := by
  have hmul : blockUpperShear (-(B * H)) * fromBlocks A B C D =
      fromBlocks (A - B * H * C) 0 C D := by
    simp [blockUpperShear, fromBlocks_multiply, hB, sub_eq_add_neg, add_comm]
  have h := congrArg Matrix.det hmul
  rw [det_mul, det_blockUpperShear, one_mul, det_fromBlocks_zero₁₂, mul_comm] at h
  exact h

/-- Dual `(2,2)` generalized Schur determinant factorization under right absorption `D * H * C = C`:
`(fromBlocks A B C D).det = D.det * (A - B * H * C).det`. -/
theorem det_fromBlocks_of_mul_eq_right₂₂ (A : Matrix m m R) (B : Matrix m n R)
    {C : Matrix n m R} {D H : Matrix n n R} (hC : D * H * C = C) :
    (fromBlocks A B C D).det = D.det * (A - B * H * C).det := by
  have hDHC : D * (H * C) = C := by rwa [← Matrix.mul_assoc]
  have hmul : fromBlocks A B C D * blockLowerShear (-(H * C)) =
      fromBlocks (A - B * H * C) B 0 D := by
    simp [blockLowerShear, fromBlocks_multiply, Matrix.mul_assoc, hDHC, sub_eq_add_neg, add_comm]
  have h := congrArg Matrix.det hmul
  rw [det_mul, det_blockLowerShear, mul_one, det_fromBlocks_zero₂₁, mul_comm] at h
  exact h

end GeneralizedSchurDet

/-! ### 3. Carlson–Haynsworth–Markham, Guttman, and PSD Schur-complement rank additivity -/

section RankOverField

variable {K : Type*} [Field K]

private theorem rank_eq_zero_iff_of_field {m n : Type*} [Finite n] {A : Matrix m n K} :
    A.rank = 0 ↔ A = 0 := by
  let := Fintype.ofFinite n
  rw [← Nat.le_zero, A.rank_le_iff_exists_eq_mul 0]
  refine ⟨?_, fun h ↦ ⟨0, 0, by simp [h]⟩⟩
  rintro ⟨L, R, rfl⟩
  ext i j
  simp [Matrix.mul_apply]

/-- **Block-diagonal rank additivity**: over a field, the rank of `fromBlocks A 0 0 D` is the sum of
the ranks of `A` and `D`, with no decidability or row-finiteness hypotheses. -/
@[simp]
theorem rank_fromBlocks_zero {m n p q : Type*} [Finite n] [Finite q]
    (A : Matrix m n K) (D : Matrix p q K) :
    (fromBlocks A (0 : Matrix m q K) (0 : Matrix p n K) D).rank = A.rank + D.rank := by
  let := Fintype.ofFinite n
  let := Fintype.ofFinite q
  let eDom := LinearEquiv.sumArrowLequivProdArrow n q K K
  let eCod := LinearEquiv.sumArrowLequivProdArrow m p K K
  let M := fromBlocks A (0 : Matrix m q K) (0 : Matrix p n K) D
  have hcomp :
      (eCod : (m ⊕ p → K) →ₗ[K] (m → K) × (p → K)) ∘ₗ M.mulVecLin =
        (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ (eDom : (n ⊕ q → K) →ₗ[K] (n → K) × (q → K)) := by
    ext z i
    · change (M *ᵥ z) (Sum.inl i) = (A *ᵥ (z ∘ Sum.inl)) i
      simp [M, fromBlocks_mulVec]
    · change (M *ᵥ z) (Sum.inr i) = (D *ᵥ (z ∘ Sum.inr)) i
      simp [M, fromBlocks_mulVec]
  have hrange :
      (LinearMap.range M.mulVecLin).map (eCod : (m ⊕ p → K) →ₗ[K] (m → K) × (p → K)) =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ eDom.range,
      LinearMap.range_prodMap]
  let pA := LinearMap.range A.mulVecLin
  let pD := LinearMap.range D.mulVecLin
  let eProd : ↥(pA.prod pD) ≃ₗ[K] pA × pD :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    M.rank = Module.finrank K (LinearMap.range M.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin M).symm
    _ = Module.finrank K
          ((LinearMap.range M.mulVecLin).map (eCod : (m ⊕ p → K) →ₗ[K] (m → K) × (p → K))) :=
      (eCod.finrank_map_eq _).symm
    _ = Module.finrank K ↥(pA.prod pD) := by rw [hrange]
    _ = Module.finrank K (pA × pD) := eProd.finrank_eq
    _ = Module.finrank K pA + Module.finrank K pD := Module.finrank_prod
    _ = A.rank + D.rank := by
      rw [Matrix.finrank_range_mulVecLin A, Matrix.finrank_range_mulVecLin D]

/-- **Carlson–Haynsworth–Markham generalized Schur-complement rank additivity**: over a field, if
`C * G * A = C` and `A * G * B = B`, then
`(fromBlocks A B C D).rank = A.rank + (D - C * G * B).rank`. -/
theorem rank_fromBlocks_of_mul_eq {m n p q : Type*} [Fintype m] [Fintype n] [Finite p]
    [Finite q] {A : Matrix m n K} {B : Matrix m q K} {C : Matrix p n K} (D : Matrix p q K)
    {G : Matrix n m K} (hC : C * G * A = C) (hB : A * G * B = B) :
    (fromBlocks A B C D).rank = A.rank + (D - C * G * B).rank := by
  classical
  cases nonempty_fintype p
  cases nonempty_fintype q
  have hL : IsUnit (blockLowerShear (-(C * G))).det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hU : IsUnit (blockUpperShear (-(G * B))).det := by
    rw [det_blockUpperShear]
    exact isUnit_one
  have hdiag := blockLowerShear_mul_fromBlocks_mul_blockUpperShear D hC hB
  have hr := congrArg Matrix.rank hdiag
  rwa [rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero, genSchurComplement₁₁_def] at hr

/-- Dual `(2,2)` Carlson–Haynsworth–Markham rank additivity: over a field, if `B * H * D = B` and
`D * H * C = C`, then `(fromBlocks A B C D).rank = (A - B * H * C).rank + D.rank`. -/
theorem rank_fromBlocks_of_mul_eq₂₂ {m n p q : Type*} [Finite m] [Finite n] [Fintype p]
    [Fintype q] (A : Matrix m n K) {B : Matrix m q K} {C : Matrix p n K}
    {D : Matrix p q K} {H : Matrix q p K} (hB : B * H * D = B) (hC : D * H * C = C) :
    (fromBlocks A B C D).rank = (A - B * H * C).rank + D.rank := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hL : IsUnit (blockUpperShear (-(B * H))).det := by
    rw [det_blockUpperShear]
    exact isUnit_one
  have hR : IsUnit (blockLowerShear (-(H * C))).det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hdiag := blockUpperShear_mul_fromBlocks_mul_blockLowerShear A hB hC
  have hr := congrArg Matrix.rank hdiag
  rwa [rank_mul_eq_left_of_isUnit_det _ _ hR, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero, genSchurComplement₂₂_def] at hr

/-- **Guttman's rank additivity theorem** around an invertible `(1,1)` block `A`:
`(fromBlocks A B C D).rank = A.rank + (D - C * A⁻¹ * B).rank`. -/
theorem rank_fromBlocks_of_isUnit₁₁ {m p q : Type*} [Fintype m] [DecidableEq m] [Finite p]
    [Finite q] {A : Matrix m m K} (B : Matrix m q K) (C : Matrix p m K) (D : Matrix p q K)
    (hA : IsUnit A) :
    (fromBlocks A B C D).rank = A.rank + (D - C * A⁻¹ * B).rank := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  refine rank_fromBlocks_of_mul_eq D (nonsing_inv_mul_cancel_right A C hAdet) ?_
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left A B hAdet]

/-- **Guttman's rank additivity theorem** around an invertible `(1,1)` block `A`, stated in terms
of `Fintype.card m`: `(fromBlocks A B C D).rank = Fintype.card m + (D - C * A⁻¹ * B).rank`. -/
theorem rank_fromBlocks_eq_card_add_of_isUnit₁₁ {m p q : Type*} [Fintype m] [DecidableEq m]
    [Finite p] [Finite q] {A : Matrix m m K} (B : Matrix m q K) (C : Matrix p m K)
    (D : Matrix p q K) (hA : IsUnit A) :
    (fromBlocks A B C D).rank = Fintype.card m + (D - C * A⁻¹ * B).rank := by
  rw [rank_fromBlocks_of_isUnit₁₁ B C D hA, rank_of_isUnit A hA]

/-- Minimal block rank characterization around an invertible `(1,1)` block: when `IsUnit A`,
`(fromBlocks A B C D).rank = A.rank` if and only if `D = C * A⁻¹ * B`. -/
theorem rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ {m p q : Type*} [Fintype m] [DecidableEq m]
    [Finite p] [Finite q] {A : Matrix m m K} {B : Matrix m q K} {C : Matrix p m K}
    {D : Matrix p q K} (hA : IsUnit A) :
    (fromBlocks A B C D).rank = A.rank ↔ D = C * A⁻¹ * B := by
  rw [rank_fromBlocks_of_isUnit₁₁ B C D hA, Nat.add_eq_left, rank_eq_zero_iff_of_field,
    sub_eq_zero]

/-- Dual `(2,2)` **Guttman rank additivity theorem** around an invertible `(2,2)` block `D`:
`(fromBlocks A B C D).rank = (A - B * D⁻¹ * C).rank + D.rank`. -/
theorem rank_fromBlocks_of_isUnit₂₂ {m n q : Type*} [Finite m] [Finite n] [Fintype q]
    [DecidableEq q] (A : Matrix m n K) (B : Matrix m q K) (C : Matrix q n K) {D : Matrix q q K}
    (hD : IsUnit D) :
    (fromBlocks A B C D).rank = (A - B * D⁻¹ * C).rank + D.rank := by
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD
  refine rank_fromBlocks_of_mul_eq₂₂ A (nonsing_inv_mul_cancel_right D B hDdet) ?_
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left D C hDdet]

/-- Dual `(2,2)` **Guttman rank additivity theorem** stated with `Fintype.card q`:
`(fromBlocks A B C D).rank = (A - B * D⁻¹ * C).rank + Fintype.card q`. -/
theorem rank_fromBlocks_eq_add_card_of_isUnit₂₂ {m n q : Type*} [Finite m] [Finite n]
    [Fintype q] [DecidableEq q] (A : Matrix m n K) (B : Matrix m q K) (C : Matrix q n K)
    {D : Matrix q q K} (hD : IsUnit D) :
    (fromBlocks A B C D).rank = (A - B * D⁻¹ * C).rank + Fintype.card q := by
  rw [rank_fromBlocks_of_isUnit₂₂ A B C hD, rank_of_isUnit D hD]

/-- Dual `(2,2)` minimal block rank characterization: when `IsUnit D`,
`(fromBlocks A B C D).rank = D.rank` if and only if `A = B * D⁻¹ * C`. -/
theorem rank_fromBlocks_eq_rank_iff_of_isUnit₂₂ {m n q : Type*} [Finite m] [Finite n]
    [Fintype q] [DecidableEq q] {A : Matrix m n K} {B : Matrix m q K} {C : Matrix q n K}
    {D : Matrix q q K} (hD : IsUnit D) :
    (fromBlocks A B C D).rank = D.rank ↔ A = B * D⁻¹ * C := by
  rw [rank_fromBlocks_of_isUnit₂₂ A B C hD, Nat.add_eq_right, rank_eq_zero_iff_of_field,
    sub_eq_zero]

end RankOverField

section PosSemidefRank

section PosSemidefRank₁₁

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m]

/-- Automatic lower-left generalized-inverse absorption for positive-semidefinite block matrices
over a star-ordered field: if `(fromBlocks A B Bᴴ D).PosSemidef` and `A * P * A = A`, then
`Bᴴ * P * A = Bᴴ` holds automatically. -/
theorem PosSemidef.conjTranspose_mul_eq_of_mul_eq {A P : Matrix m m R} {B : Matrix m n R}
    {D : Matrix n n R} (h : (fromBlocks A B Bᴴ D).PosSemidef) (hAPA : A * P * A = A) :
    Bᴴ * P * A = Bᴴ := by
  classical
  have hker (x : m → R) : (Bᴴ - Bᴴ * P * A) *ᵥ x = 0 := by
    have hu : (fromBlocks A B Bᴴ D).toBlocks₁₁ *ᵥ ((1 - P * A) *ᵥ x) = 0 := by
      rw [toBlocks_fromBlocks₁₁, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        hAPA, sub_self, zero_mulVec]
    have hb := h.toBlocks₂₁_mulVec_eq_zero hu
    rw [toBlocks_fromBlocks₂₁, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc] at hb
    exact hb
  suffices hsub : Bᴴ - Bᴴ * P * A = 0 from (sub_eq_zero.mp hsub).symm
  ext i j
  simpa using congrFun (hker (Pi.single j 1)) i

/-- Automatic upper-right generalized-inverse absorption for positive-semidefinite block matrices
over a star-ordered field: if `(fromBlocks A B Bᴴ D).PosSemidef`, `P.IsHermitian`, and
`A * P * A = A`, then `A * P * B = B` holds automatically. -/
theorem PosSemidef.mul_eq_of_mul_eq {A P : Matrix m m R} {B : Matrix m n R} {D : Matrix n n R}
    (h : (fromBlocks A B Bᴴ D).PosSemidef) (hP : P.IsHermitian) (hAPA : A * P * A = A) :
    A * P * B = B := by
  have hA : A.IsHermitian := (isHermitian_fromBlocks_iff.mp h.isHermitian).1
  have hleft := congrArg Matrix.conjTranspose (h.conjTranspose_mul_eq_of_mul_eq hAPA)
  simpa [conjTranspose_mul, hA.eq, hP.eq, Matrix.mul_assoc] using hleft

/-- **Positive-semidefinite Hermitian Schur-complement rank additivity** around the `(1,1)` block:
over any star-ordered field, if `(fromBlocks A B Bᴴ D).PosSemidef`, `P.IsHermitian`, and
`A * P * A = A`, then `(fromBlocks A B Bᴴ D).rank = A.rank + (D - Bᴴ * P * B).rank` with no
separate column-space inclusion assumption on `B`. -/
theorem PosSemidef.rank_fromBlocks_eq_add_schurComplement₁₁ [Finite n] {A P : Matrix m m R}
    {B : Matrix m n R} {D : Matrix n n R} (h : (fromBlocks A B Bᴴ D).PosSemidef)
    (hP : P.IsHermitian) (hAPA : A * P * A = A) :
    (fromBlocks A B Bᴴ D).rank = A.rank + (D - Bᴴ * P * B).rank :=
  rank_fromBlocks_of_mul_eq D (h.conjTranspose_mul_eq_of_mul_eq hAPA) (h.mul_eq_of_mul_eq hP hAPA)

end PosSemidefRank₁₁

/-- **Positive-semidefinite Hermitian Schur-complement rank additivity** around the `(2,2)` block:
over any star-ordered field, if `(fromBlocks A B Bᴴ D).PosSemidef`, `Q.IsHermitian`, and
`D * Q * D = D`, then `(fromBlocks A B Bᴴ D).rank = (A - B * Q * Bᴴ).rank + D.rank`. -/
theorem PosSemidef.rank_fromBlocks_eq_add_schurComplement₂₂ {R m n : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Finite m] [Fintype n]
    {A : Matrix m m R} {B : Matrix m n R} {D Q : Matrix n n R}
    (h : (fromBlocks A B Bᴴ D).PosSemidef) (hQ : Q.IsHermitian) (hDQD : D * Q * D = D) :
    (fromBlocks A B Bᴴ D).rank = (A - B * Q * Bᴴ).rank + D.rank := by
  have hswap := h.submatrix (Equiv.sumComm n m)
  rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] at hswap
  have hswap' : (fromBlocks D Bᴴ (Bᴴ)ᴴ A).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hswap
  have hr := hswap'.rank_fromBlocks_eq_add_schurComplement₁₁ hQ hDQD
  simp only [conjTranspose_conjTranspose] at hr
  have hre : (fromBlocks D Bᴴ B A).submatrix (Equiv.sumComm m n) (Equiv.sumComm m n) =
      fromBlocks A B Bᴴ D := by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap]
  rw [← hre, rank_submatrix, hr, add_comm]

end PosSemidefRank

/-! ### 4. Generalized and classical Haynsworth inertia additivity -/

section HaynsworthInertia

variable {𝕜 m n : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Fintype m] [Fintype n]

/-- **Generalized singular-pivot Haynsworth inertia additivity**: over a linearly ordered field,
if `A` is symmetric and `A * G * B = B`, then
`signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * Gᵀ * B)`. -/
theorem signature_fromBlocks_of_mul_eq {A G : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    (D : Matrix n n 𝕜) (hA : A.IsSymm) (hB : A * G * B = B) :
    signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * Gᵀ * B) := by
  classical
  let P : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := blockLowerShear (-(Bᵀ * Gᵀ))
  have hP : IsUnit P.det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hPT : Pᵀ = blockUpperShear (-(G * B)) := by
    simp [P, transpose_mul]
  have hC : Bᵀ * Gᵀ * A = Bᵀ := by
    have ht := congrArg Matrix.transpose hB
    simpa [transpose_mul, hA.eq, Matrix.mul_assoc] using ht
  have hAGB : A * (G * B) = B := by rwa [← Matrix.mul_assoc]
  have hcongr : P * fromBlocks A B Bᵀ D * Pᵀ = fromBlocks A 0 0 (D - Bᵀ * Gᵀ * B) := by
    rw [blockLowerShear_mul_fromBlocks_of_mul_eq B D hC, hPT]
    simp [blockUpperShear, fromBlocks_multiply, hAGB, genSchurComplement₁₁_def]
  rw [← signature_congr hP (fromBlocks A B Bᵀ D), hcongr, signature_fromBlocks_zero]

/-- Generalized Haynsworth inertia additivity for a symmetric generalized inverse `G`: if `A` and
`G` are symmetric and `A * G * B = B`, then
`signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * G * B)`. -/
theorem signature_fromBlocks_of_isSymm_mul_eq {A G : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    (D : Matrix n n 𝕜) (hA : A.IsSymm) (hG : G.IsSymm) (hB : A * G * B = B) :
    signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * G * B) := by
  simpa only [hG.eq] using signature_fromBlocks_of_mul_eq D hA hB

/-- **Classical Haynsworth inertia additivity** around an invertible symmetric `(1,1)` block `A`:
`signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * A⁻¹ * B)`. -/
theorem signature_fromBlocks_of_isUnit₁₁ [DecidableEq m] {A : Matrix m m 𝕜} (B : Matrix m n 𝕜)
    (D : Matrix n n 𝕜) (hA : A.IsSymm) (hu : IsUnit A) :
    signature (fromBlocks A B Bᵀ D) = signature A + signature (D - Bᵀ * A⁻¹ * B) := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hu
  refine signature_fromBlocks_of_isSymm_mul_eq D hA hA.inv ?_
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left A B hAdet]

/-- Dual `(2,2)` **classical Haynsworth inertia additivity** around an invertible symmetric `(2,2)`
block `D`: `signature (fromBlocks A B Bᵀ D) = signature D + signature (A - B * D⁻¹ * Bᵀ)`. -/
theorem signature_fromBlocks_of_isUnit₂₂ [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    {D : Matrix n n 𝕜} (hD : D.IsSymm) (hu : IsUnit D) :
    signature (fromBlocks A B Bᵀ D) = signature D + signature (A - B * D⁻¹ * Bᵀ) := by
  have hre : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).submatrix (Equiv.sumComm n m).symm
      (Equiv.sumComm n m).symm = fromBlocks A B Bᵀ D := by
    rw [Equiv.sumComm_symm, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap,
      transpose_transpose]
  rw [← hre, signature_submatrix_equiv_self (Equiv.sumComm n m),
    signature_fromBlocks_of_isUnit₁₁ Bᵀ A hD hu, transpose_transpose]

end HaynsworthInertia

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem fin_one_matrix_eq_diagonal {R : Type*} [Zero R] (c : R) :
    Matrix.of ![![c]] = diagonal (fun _ : Fin 1 ↦ c) := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- **Sharpness witness on `Fin 1 ⊕ Fin 1`**: over every field `K`, the antidiagonal block matrix
`M = fromBlocks 0 1 1 0` on the nontrivial carrier `Fin 1 ⊕ Fin 1` has zero `(1,1)` and `(2,2)`
blocks, fails the absorption condition `0 * G * 1 = 1` for every `G`, and satisfies `M.rank = 2`
whereas `0.rank + (0 - 1 * G * 1).rank ≤ 1` (and `0.rank + 0.rank = 0`). -/
theorem exists_fromBlocks_rank_ne_add_of_not_mul_eq (K : Type*) [Field K] :
    Nontrivial (Fin 1 ⊕ Fin 1) ∧
      let A : Matrix (Fin 1) (Fin 1) K := 0
      let B : Matrix (Fin 1) (Fin 1) K := 1
      let D : Matrix (Fin 1) (Fin 1) K := 0
      let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := fromBlocks A B B D
      (∀ G : Matrix (Fin 1) (Fin 1) K, A * G * B ≠ B) ∧
        M.rank = 2 ∧
        A.rank + D.rank = 0 ∧
        ∀ G : Matrix (Fin 1) (Fin 1) K, M.rank ≠ A.rank + (D - B * G * B).rank := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  dsimp only
  have hne : (0 : Matrix (Fin 1) (Fin 1) K) ≠ 1 := by
    intro h
    have h01 : (0 : K) = 1 := congrFun₂ h 0 0
    exact zero_ne_one h01
  let M₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := fromBlocks 0 1 1 0
  have hMsq : M₀ * M₀ = 1 := by
    simp [M₀, fromBlocks_multiply]
  have hMunit : IsUnit M₀ :=
    isUnit_iff_exists_inv.mpr ⟨_, hMsq⟩
  have hMrank : M₀.rank = 2 := by
    rw [rank_of_isUnit _ hMunit]
    simp
  refine ⟨fun G ↦ by simp [hne], hMrank, by simp, fun G h ↦ ?_⟩
  have hle := rank_le_card_width
    ((0 : Matrix (Fin 1) (Fin 1) K) - (1 : Matrix (Fin 1) (Fin 1) K) * G * 1)
  rw [Fintype.card_fin] at hle
  rw [hMrank, rank_zero, zero_add] at h
  omega

/-- **Active positive-definite and indefinite Schur-complement witnesses on `Fin 1 ⊕ Fin 1`**:
over every strictly linearly ordered field `𝕜` (such as `ℚ` or `ℝ`),
`M₊ = fromBlocks [2] [1] [1] [1]` has rank `2`, positive Schur complement
`D₁ - B * A⁻¹ * B = [2⁻¹]` around `A = [2]`, and signature `2` (`1 + 1`), whereas replacing the
`(2,2)` block by `0` gives `M₀ = fromBlocks [2] [1] [1] [0]` with rank `2`, negative Schur
complement `D₀ - B * A⁻¹ * B = [-(2⁻¹)]` around `A = [2]`, and signature `0` (`1 + (-1)`). -/
theorem exists_fromBlocks_rank_and_signature_witnesses (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    Nontrivial (Fin 1 ⊕ Fin 1) ∧
      let A : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of ![![2]]
      let B : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of ![![1]]
      let D₁ : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of ![![1]]
      let D₀ : Matrix (Fin 1) (Fin 1) 𝕜 := 0
      (fromBlocks A B B D₁).rank = 2 ∧
        D₁ - B * A⁻¹ * B = Matrix.of ![![2⁻¹]] ∧
        signature (fromBlocks A B B D₁) = 2 ∧
        (fromBlocks A B B D₀).rank = 2 ∧
        D₀ - B * A⁻¹ * B = Matrix.of ![![-(2⁻¹)]] ∧
        signature (fromBlocks A B B D₀) = 0 := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  dsimp only
  have hA_eq : (Matrix.of ![![(2 : 𝕜)]]) = diagonal (fun _ : Fin 1 ↦ (2 : 𝕜)) :=
    fin_one_matrix_eq_diagonal 2
  have hB_eq : (Matrix.of ![![(1 : 𝕜)]]) = 1 :=
    (fin_one_matrix_eq_diagonal (1 : 𝕜)).trans diagonal_one
  have hBT : (Matrix.of ![![(1 : 𝕜)]])ᵀ = Matrix.of ![![(1 : 𝕜)]] := by
    rw [hB_eq, transpose_one]
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hhalf_pos : (0 : 𝕜) < 2⁻¹ := inv_pos.mpr two_pos
  have hhalf_ne : (2⁻¹ : 𝕜) ≠ 0 := hhalf_pos.ne'
  have hA_det : (Matrix.of ![![(2 : 𝕜)]]).det = 2 := by
    rw [hA_eq, det_diagonal]
    simp
  have hA_unit : IsUnit (Matrix.of ![![(2 : 𝕜)]]) := by
    rw [isUnit_iff_isUnit_det, hA_det]
    exact htwo.isUnit
  have hA_symm : (Matrix.of ![![(2 : 𝕜)]]).IsSymm := by
    rw [hA_eq]
    exact isSymm_diagonal _
  have hA_inv : (Matrix.of ![![(2 : 𝕜)]])⁻¹ = diagonal (fun _ : Fin 1 ↦ (2⁻¹ : 𝕜)) := by
    apply inv_eq_right_inv
    rw [hA_eq, diagonal_mul_diagonal]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hS₁ :
      Matrix.of ![![(1 : 𝕜)]] -
          (Matrix.of ![![(1 : 𝕜)]]) * (Matrix.of ![![(2 : 𝕜)]])⁻¹ * Matrix.of ![![(1 : 𝕜)]] =
        diagonal (fun _ : Fin 1 ↦ (2⁻¹ : 𝕜)) := by
    rw [hB_eq, Matrix.one_mul, Matrix.mul_one, ← diagonal_one, hA_inv, diagonal_sub]
    congr 1
    funext _
    ring
  have hS₀ :
      (0 : Matrix (Fin 1) (Fin 1) 𝕜) -
          (Matrix.of ![![(1 : 𝕜)]]) * (Matrix.of ![![(2 : 𝕜)]])⁻¹ * Matrix.of ![![(1 : 𝕜)]] =
        diagonal (fun _ : Fin 1 ↦ -(2⁻¹ : 𝕜)) := by
    rw [hB_eq, Matrix.one_mul, Matrix.mul_one, zero_sub, hA_inv, ← diagonal_neg]
  have hS₁_rank : (diagonal (fun _ : Fin 1 ↦ (2⁻¹ : 𝕜))).rank = 1 := by
    classical
    rw [rank_diagonal]
    simp [hhalf_ne]
  have hS₀_rank : (diagonal (fun _ : Fin 1 ↦ -(2⁻¹ : 𝕜))).rank = 1 := by
    classical
    rw [rank_diagonal]
    simp [hhalf_ne]
  refine ⟨?_, hS₁.trans (fin_one_matrix_eq_diagonal 2⁻¹).symm, ?_, ?_,
    hS₀.trans (fin_one_matrix_eq_diagonal (-(2⁻¹))).symm, ?_⟩
  · rw [rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hA_unit, Fintype.card_fin, hS₁, hS₁_rank]
  · have hblk₁ :
        fromBlocks (Matrix.of ![![(2 : 𝕜)]]) (Matrix.of ![![1]]) (Matrix.of ![![1]])
            (Matrix.of ![![1]]) =
          fromBlocks (Matrix.of ![![2]]) (Matrix.of ![![1]]) (Matrix.of ![![1]])ᵀ
            (Matrix.of ![![1]]) := by rw [hBT]
    rw [hblk₁, signature_fromBlocks_of_isUnit₁₁ _ _ hA_symm hA_unit, hBT, hS₁, hA_eq,
      signature_diagonal, signature_diagonal]
    simp [hhalf_pos]
  · rw [rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hA_unit, Fintype.card_fin, hS₀, hS₀_rank]
  · have hblk₀ :
        fromBlocks (Matrix.of ![![(2 : 𝕜)]]) (Matrix.of ![![1]]) (Matrix.of ![![1]]) 0 =
          fromBlocks (Matrix.of ![![2]]) (Matrix.of ![![1]]) (Matrix.of ![![1]])ᵀ 0 := by
      rw [hBT]
    rw [hblk₀, signature_fromBlocks_of_isUnit₁₁ _ _ hA_symm hA_unit, hBT, hS₀, hA_eq,
      signature_diagonal,
      signature_diagonal]
    have hneg : -(2⁻¹ : 𝕜) < 0 := neg_lt_zero.mpr hhalf_pos
    have hnotpos : ¬ (0 : 𝕜) < -(2⁻¹ : 𝕜) := not_lt_of_gt hneg
    simp [hneg, hnotpos]

end Witnesses

end Matrix
