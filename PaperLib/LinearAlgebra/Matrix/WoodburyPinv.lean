module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Woodbury Updates for Moore–Penrose Pseudoinverses

This module develops the Sherman–Morrison–Woodbury update theory for Moore–Penrose pseudoinverses
of perturbed full-rank matrices `A + U * Vᴴ` (and real/trivial-star transpose variants
`A + U * Vᵀ`) inside `namespace Matrix`:

1. **Partitioned Gram-update factors and capacitance corrections**:
   the `n × (r ⊕ r)` column-partitioned matrices `Matrix.woodburyPinvFactorX`
   (`[V | Aᴴ * U]`) and `Matrix.woodburyPinvFactorY` (`[(A + U * Vᴴ)ᴴ * U | V]`), together with the
   `n × n` column-space correction `Matrix.woodburyPinvCorrection` and the dual `m × m` row-space
   correction `Matrix.woodburyRowPinvCorrection`.
2. **Gram factorization, Sylvester determinant, block Schur complement, and capacitance
   invertibility**:
   the asymmetric rank-`2r` Gram update `(A + U * Vᴴ)ᴴ * (A + U * Vᴴ) = Aᴴ * A + X * Yᴴ`,
   the Sylvester determinant identity and bidirectional capacitance invertibility equivalence,
   the Woodbury inverse formula for `((A + U * Vᴴ)ᴴ * (A + U * Vᴴ))⁻¹`, the block negative Schur
   complement identities for `fromBlocks (-1) Yᴴ X (Aᴴ * A)`, and the full-column-rank
   equivalence `IsUnit (1 + Yᴴ * (Aᴴ * A)⁻¹ * X) ↔ (A + U * Vᴴ).rank = Fintype.card n`.
3. **Full-rank Woodbury pseudoinverse updates, `2r` rank bound, and Gram/thin-QR identities**:
   factored and expanded Woodbury pseudoinverse formulas for tall full-column-rank matrices
   `Matrix.pinv_add_mul_conjTranspose_eq_mul` and `Matrix.pinv_add_mul_conjTranspose`, the
   perturbation range inclusion `Matrix.range_pinv_add_mul_conjTranspose_sub_le`, the rank bound
   `((A + U * Vᴴ).pinv - A.pinv).rank ≤ 2 * Fintype.card r`, the dual fat-matrix full-row-rank
   theorem `Matrix.pinv_add_mul_conjTranspose_of_row_rank_eq_card`, nonsingular Gram-inverse
   identities `(Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv` and `(A * Aᴴ)⁻¹ = Aᴴ.pinv * A.pinv`, and
   algebraic thin-QR identities when `A = Q * R₀` with `Qᴴ * Q = 1` and `IsUnit R₀`.
4. **Non-vacuity and sharpness witnesses**:
   a `3 × 2` real witness verifying exact rank preservation, exact pseudoinverse update, and sharp
   attainment of the `2r` rank bound (`rank = 2 = 2 * 1`); a genuinely complex `3 × 2` witness
   over `ℂ`; a dual `2 × 3` fat-matrix real witness; and a rank-deficient `3 × 2` sharpness
   counterexample demonstrating necessity of `(A + U * Vᵀ).rank = Fintype.card n` and singularity
   of the capacitance matrix.

## Main declarations

* `Matrix.woodburyPinvFactorX`, `Matrix.woodburyPinvFactorY`,
  `Matrix.woodburyPinvCorrection`, `Matrix.woodburyRowPinvCorrection`.
* `Matrix.conjTranspose_add_mul_conjTranspose_mul_self`,
  `Matrix.transpose_add_mul_transpose_mul_self`,
  `Matrix.det_conjTranspose_add_mul_conjTranspose`,
  `Matrix.isUnit_woodburyPinv_capacitance_iff`,
  `Matrix.inv_conjTranspose_add_mul_conjTranspose_of_isUnit`,
  `Matrix.blockShear_neg_mul_fromBlocks_woodburyPinv`,
  `Matrix.blockShear_pos_mul_fromBlocks_woodburyPinv`,
  `Matrix.det_fromBlocks_woodburyPinv`, `Matrix.isUnit_fromBlocks_woodburyPinv_iff`,
  `Matrix.isUnit_woodburyPinv_capacitance_iff_rank_eq_card`,
  `Matrix.det_woodburyPinv_capacitance_ne_zero`,
  `Matrix.inv_conjTranspose_add_mul_conjTranspose`.
* `Matrix.pinv_add_mul_conjTranspose_eq_mul`, `Matrix.pinv_add_mul_conjTranspose`,
  `Matrix.pinv_add_mul_transpose_eq_mul`, `Matrix.pinv_add_mul_transpose`,
  `Matrix.range_pinv_add_mul_conjTranspose_sub_le`,
  `Matrix.rank_pinv_add_mul_conjTranspose_sub_le`,
  `Matrix.rank_pinv_add_mul_transpose_sub_le`,
  `Matrix.pinv_add_mul_conjTranspose_eq_mul_of_row_rank_eq_card`,
  `Matrix.pinv_add_mul_conjTranspose_of_row_rank_eq_card`,
  `Matrix.pinv_add_mul_transpose_of_row_rank_eq_card`,
  `Matrix.inv_conjTranspose_mul_self_of_rank_eq_card`,
  `Matrix.inv_self_mul_conjTranspose_of_rank_eq_card`,
  `Matrix.conjTranspose_mul_self_of_conjTranspose_mul_eq_one`,
  `Matrix.inv_conjTranspose_mul_self_of_conjTranspose_mul_eq_one_of_isUnit`,
  `Matrix.pinv_of_conjTranspose_mul_eq_one_of_isUnit`.
* `Matrix.woodbury_pinv_fin_three_two_real_witness`,
  `Matrix.woodbury_pinv_fin_three_two_complex_witness`,
  `Matrix.woodbury_pinv_fin_two_three_real_witness`,
  `Matrix.woodbury_pinv_rank_deficient_sharpness_witness`.

## References

* Stefan Güttel, Yuji Nakatsukasa, Marcus Webb, Alban Bloor Riley, *A
  Sherman--Morrison--Woodbury approach to solving least squares problems with low-rank updates*,
  arXiv:2406.15120 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Partitioned factors and capacitance correction matrices -/

section FactorX

variable {m n r R : Type*} [Semiring R] [StarRing R] [Fintype m]

/-- Left `n × (r ⊕ r)` partitioned factor `[V | Aᴴ * U]` appearing in the asymmetric rank-`2r`
Gram update `(A + U * Vᴴ)ᴴ * (A + U * Vᴴ) = Aᴴ * A + X * Yᴴ`. -/
def woodburyPinvFactorX (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    Matrix n (r ⊕ r) R :=
  fromCols V (Aᴴ * U)

/-- Definitional expansion of `Matrix.woodburyPinvFactorX`. -/
theorem woodburyPinvFactorX_def (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    woodburyPinvFactorX A U V = fromCols V (Aᴴ * U) := rfl

/-- Left-block entry formula for `Matrix.woodburyPinvFactorX`. -/
@[simp, grind =]
theorem woodburyPinvFactorX_apply_inl (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R)
    (i : n) (j : r) :
    woodburyPinvFactorX A U V i (Sum.inl j) = V i j := rfl

/-- Right-block entry formula for `Matrix.woodburyPinvFactorX`. -/
@[simp, grind =]
theorem woodburyPinvFactorX_apply_inr (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R)
    (i : n) (j : r) :
    woodburyPinvFactorX A U V i (Sum.inr j) = (Aᴴ * U) i j := rfl

/-- Extraction of the first `r` columns of `Matrix.woodburyPinvFactorX`. -/
@[simp, grind =]
theorem toCols₁_woodburyPinvFactorX (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₁ (woodburyPinvFactorX A U V) = V := rfl

/-- Extraction of the last `r` columns of `Matrix.woodburyPinvFactorX`. -/
@[simp, grind =]
theorem toCols₂_woodburyPinvFactorX (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₂ (woodburyPinvFactorX A U V) = Aᴴ * U := rfl

/-- Left multiplication commutes with extracting the first `r` columns of
`Matrix.woodburyPinvFactorX`. -/
theorem toCols₁_mul_woodburyPinvFactorX {p : Type*} [Fintype n] (M : Matrix p n R)
    (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₁ (M * woodburyPinvFactorX A U V) = M * V := by
  rw [woodburyPinvFactorX_def, mul_fromCols, toCols₁_fromCols]

/-- Left multiplication commutes with extracting the last `r` columns of
`Matrix.woodburyPinvFactorX`. -/
theorem toCols₂_mul_woodburyPinvFactorX {p : Type*} [Fintype n] (M : Matrix p n R)
    (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₂ (M * woodburyPinvFactorX A U V) = M * (Aᴴ * U) := by
  rw [woodburyPinvFactorX_def, mul_fromCols, toCols₂_fromCols]

/-- When `U = 0`, `Matrix.woodburyPinvFactorX` reduces to `fromCols V 0`. -/
@[simp, grind =]
theorem woodburyPinvFactorX_zero_left (A : Matrix m n R) (V : Matrix n r R) :
    woodburyPinvFactorX A (0 : Matrix m r R) V = fromCols V 0 := by
  simp [woodburyPinvFactorX_def]

/-- When `V = 0`, `Matrix.woodburyPinvFactorX` reduces to `fromCols 0 (Aᴴ * U)`. -/
@[simp, grind =]
theorem woodburyPinvFactorX_zero_right (A : Matrix m n R) (U : Matrix m r R) :
    woodburyPinvFactorX A U (0 : Matrix n r R) = fromCols 0 (Aᴴ * U) := rfl

/-- Over a ring with trivial star involution, `Matrix.woodburyPinvFactorX` takes the transpose
form `fromCols V (Aᵀ * U)`. -/
theorem woodburyPinvFactorX_trivialStar [TrivialStar R] (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) :
    woodburyPinvFactorX A U V = fromCols V (Aᵀ * U) := by
  rw [woodburyPinvFactorX_def, conjTranspose_eq_transpose_of_trivial]

end FactorX

section FactorY

variable {m n r R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype r]

/-- Right `n × (r ⊕ r)` partitioned factor `[(A + U * Vᴴ)ᴴ * U | V]` appearing in the asymmetric
rank-`2r` Gram update `(A + U * Vᴴ)ᴴ * (A + U * Vᴴ) = Aᴴ * A + X * Yᴴ`. -/
def woodburyPinvFactorY (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    Matrix n (r ⊕ r) R :=
  fromCols ((A + U * Vᴴ)ᴴ * U) V

/-- Definitional expansion of `Matrix.woodburyPinvFactorY`. -/
theorem woodburyPinvFactorY_def (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    woodburyPinvFactorY A U V = fromCols ((A + U * Vᴴ)ᴴ * U) V := rfl

/-- Left-block entry formula for `Matrix.woodburyPinvFactorY`. -/
@[simp, grind =]
theorem woodburyPinvFactorY_apply_inl (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R)
    (i : n) (j : r) :
    woodburyPinvFactorY A U V i (Sum.inl j) = ((A + U * Vᴴ)ᴴ * U) i j := rfl

/-- Right-block entry formula for `Matrix.woodburyPinvFactorY`. -/
@[simp, grind =]
theorem woodburyPinvFactorY_apply_inr (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R)
    (i : n) (j : r) :
    woodburyPinvFactorY A U V i (Sum.inr j) = V i j := rfl

/-- Extraction of the first `r` columns of `Matrix.woodburyPinvFactorY`. -/
@[simp, grind =]
theorem toCols₁_woodburyPinvFactorY (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₁ (woodburyPinvFactorY A U V) = (A + U * Vᴴ)ᴴ * U := rfl

/-- Extraction of the last `r` columns of `Matrix.woodburyPinvFactorY`. -/
@[simp, grind =]
theorem toCols₂_woodburyPinvFactorY (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₂ (woodburyPinvFactorY A U V) = V := rfl

/-- When `U = 0`, `Matrix.woodburyPinvFactorY` reduces to `fromCols 0 V`. -/
@[simp, grind =]
theorem woodburyPinvFactorY_zero_left (A : Matrix m n R) (V : Matrix n r R) :
    woodburyPinvFactorY A (0 : Matrix m r R) V = fromCols 0 V := by
  simp [woodburyPinvFactorY_def]

/-- When `V = 0`, `Matrix.woodburyPinvFactorY` reduces to `fromCols (Aᴴ * U) 0`. -/
@[simp, grind =]
theorem woodburyPinvFactorY_zero_right (A : Matrix m n R) (U : Matrix m r R) :
    woodburyPinvFactorY A U (0 : Matrix n r R) = fromCols (Aᴴ * U) 0 := by
  simp [woodburyPinvFactorY_def]

/-- Over a ring with trivial star involution, `Matrix.woodburyPinvFactorY` takes the transpose
form `fromCols ((A + U * Vᵀ)ᵀ * U) V`. -/
theorem woodburyPinvFactorY_trivialStar [TrivialStar R] (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) :
    woodburyPinvFactorY A U V = fromCols ((A + U * Vᵀ)ᵀ * U) V := by
  simp only [woodburyPinvFactorY_def, conjTranspose_eq_transpose_of_trivial]

end FactorY

section CorrectionToCols

variable {m n r R : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n] [DecidableEq n]

/-- First-`r`-columns extraction for `(Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V`. -/
theorem toCols₁_inv_conjTranspose_mul_self_mul_woodburyPinvFactorX
    (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    toCols₁ ((Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) = (Aᴴ * A)⁻¹ * V :=
  toCols₁_mul_woodburyPinvFactorX (Aᴴ * A)⁻¹ A U V

end CorrectionToCols

section Correction

variable {m n r R : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq n] [DecidableEq r]

/-- The `n × n` Woodbury Gram-capacitance correction matrix
`M = (Aᴴ * A)⁻¹ * X * (1 + Yᴴ * (Aᴴ * A)⁻¹ * X)⁻¹ * Yᴴ` where `X = woodburyPinvFactorX A U V`
and `Y = woodburyPinvFactorY A U V`. -/
noncomputable def woodburyPinvCorrection (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    Matrix n n R :=
  (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V *
    (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ *
    (woodburyPinvFactorY A U V)ᴴ

/-- Definitional expansion of `Matrix.woodburyPinvCorrection`. -/
theorem woodburyPinvCorrection_def (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    woodburyPinvCorrection A U V =
      (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V *
        (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ *
        (woodburyPinvFactorY A U V)ᴴ := rfl

/-- When `U = 0`, `Matrix.woodburyPinvCorrection` vanishes unconditionally. -/
@[simp, grind =]
theorem woodburyPinvCorrection_zero_left (A : Matrix m n R) (V : Matrix n r R) :
    woodburyPinvCorrection A (0 : Matrix m r R) V = 0 := by
  let B : Matrix r r R := Vᴴ * (Aᴴ * A)⁻¹ * V
  have hprod :
      (1 + (fromCols (0 : Matrix n r R) V)ᴴ * (Aᴴ * A)⁻¹ * fromCols V (0 : Matrix n r R)) *
        fromBlocks (1 : Matrix r r R) 0 (-B) (1 : Matrix r r R) = 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
      Matrix.mul_assoc (fromRows _ _), mul_fromCols, Matrix.mul_zero, fromRows_mul_fromCols,
      Matrix.zero_mul, Matrix.mul_zero, ← fromBlocks_one (l := r) (m := r) (α := R),
      fromBlocks_add, add_zero, zero_add, ← Matrix.mul_assoc, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
      add_zero, neg_zero, zero_add, B, add_neg_cancel, fromBlocks_one]
  have hinv :
      (1 + (fromCols (0 : Matrix n r R) V)ᴴ * (Aᴴ * A)⁻¹ * fromCols V (0 : Matrix n r R))⁻¹ =
        fromBlocks (1 : Matrix r r R) 0 (-B) 1 :=
    inv_eq_right_inv hprod
  rw [woodburyPinvCorrection_def, woodburyPinvFactorX_zero_left, woodburyPinvFactorY_zero_left,
    hinv, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
    Matrix.mul_assoc ((Aᴴ * A)⁻¹), Matrix.mul_assoc ((Aᴴ * A)⁻¹),
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero]

/-- When `V = 0`, `Matrix.woodburyPinvCorrection` vanishes unconditionally. -/
@[simp, grind =]
theorem woodburyPinvCorrection_zero_right (A : Matrix m n R) (U : Matrix m r R) :
    woodburyPinvCorrection A U (0 : Matrix n r R) = 0 := by
  let C : Matrix r r R := Uᴴ * A * (Aᴴ * A)⁻¹ * (Aᴴ * U)
  have hprod :
      (1 + (fromCols (Aᴴ * U) (0 : Matrix n r R))ᴴ * (Aᴴ * A)⁻¹ *
          fromCols (0 : Matrix n r R) (Aᴴ * U)) *
        fromBlocks (1 : Matrix r r R) (-C) 0 1 = 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
      Matrix.mul_assoc (fromRows _ _), mul_fromCols, Matrix.mul_zero, fromRows_mul_fromCols,
      Matrix.zero_mul, Matrix.mul_zero, ← fromBlocks_one (l := r) (m := r) (α := R),
      fromBlocks_add, add_zero, zero_add, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (Uᴴ * A), fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
      add_zero, neg_zero, zero_add, C, neg_add_cancel, fromBlocks_one]
  have hinv :
      (1 + (fromCols (Aᴴ * U) (0 : Matrix n r R))ᴴ * (Aᴴ * A)⁻¹ *
          fromCols (0 : Matrix n r R) (Aᴴ * U))⁻¹ =
        fromBlocks (1 : Matrix r r R) (-C) 0 1 :=
    inv_eq_right_inv hprod
  rw [woodburyPinvCorrection_def, woodburyPinvFactorX_zero_right, woodburyPinvFactorY_zero_right,
    hinv, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
    Matrix.mul_assoc ((Aᴴ * A)⁻¹), Matrix.mul_assoc ((Aᴴ * A)⁻¹),
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add]

/-- Over a commutative ring with trivial star involution, `Matrix.woodburyPinvCorrection` takes
the transpose form. -/
theorem woodburyPinvCorrection_trivialStar [TrivialStar R] (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) :
    woodburyPinvCorrection A U V =
      (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V *
        (1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ *
        (woodburyPinvFactorY A U V)ᵀ := by
  simp only [woodburyPinvCorrection_def, conjTranspose_eq_transpose_of_trivial]

end Correction

section RowCorrection

variable {m n r R : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq m] [DecidableEq r]

/-- The dual `m × m` row-space Woodbury capacitance correction matrix
`(woodburyPinvCorrection Aᴴ V U)ᴴ`, governing full-row-rank perturbations `A + U * Vᴴ`. -/
noncomputable def woodburyRowPinvCorrection (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) : Matrix m m R :=
  (woodburyPinvCorrection Aᴴ V U)ᴴ

/-- Definitional expansion of `Matrix.woodburyRowPinvCorrection`. -/
theorem woodburyRowPinvCorrection_def (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    woodburyRowPinvCorrection A U V = (woodburyPinvCorrection Aᴴ V U)ᴴ := rfl

/-- Explicit expanded form of `Matrix.woodburyRowPinvCorrection` in terms of `A * Aᴴ` and the
dual factors `Xᵣ = woodburyPinvFactorX Aᴴ V U` and `Yᵣ = woodburyPinvFactorY Aᴴ V U`. -/
theorem woodburyRowPinvCorrection_eq (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    woodburyRowPinvCorrection A U V =
      woodburyPinvFactorY Aᴴ V U *
        (1 + (woodburyPinvFactorX Aᴴ V U)ᴴ * (A * Aᴴ)⁻¹ * woodburyPinvFactorY Aᴴ V U)⁻¹ *
        (woodburyPinvFactorX Aᴴ V U)ᴴ * (A * Aᴴ)⁻¹ := by
  have hAA : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := by
    rw [conjTranspose_nonsing_inv, (isHermitian_mul_conjTranspose_self A).eq]
  rw [woodburyRowPinvCorrection_def, woodburyPinvCorrection_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    conjTranspose_add, conjTranspose_one, hAA, Matrix.mul_assoc]

/-- When `U = 0`, `Matrix.woodburyRowPinvCorrection` vanishes unconditionally. -/
@[simp, grind =]
theorem woodburyRowPinvCorrection_zero_left (A : Matrix m n R) (V : Matrix n r R) :
    woodburyRowPinvCorrection A (0 : Matrix m r R) V = 0 := by
  simp [woodburyRowPinvCorrection_def]

/-- When `V = 0`, `Matrix.woodburyRowPinvCorrection` vanishes unconditionally. -/
@[simp, grind =]
theorem woodburyRowPinvCorrection_zero_right (A : Matrix m n R) (U : Matrix m r R) :
    woodburyRowPinvCorrection A U (0 : Matrix n r R) = 0 := by
  simp [woodburyRowPinvCorrection_def]

/-- Over a commutative ring with trivial star involution, `Matrix.woodburyRowPinvCorrection` takes
the transpose form. -/
theorem woodburyRowPinvCorrection_trivialStar [TrivialStar R] (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) :
    woodburyRowPinvCorrection A U V = (woodburyPinvCorrection Aᵀ V U)ᵀ := by
  simp only [woodburyRowPinvCorrection_def, conjTranspose_eq_transpose_of_trivial]

end RowCorrection

/-! ### 2. Gram factorization, Sylvester determinant, block Schur, and capacitance invertibility -/

section GramFactorization

variable {m n r R : Type*} [Fintype m] [Fintype r]

/-- **Asymmetric rank-`2r` Gram factorization:** over any star-semiring `R`,
`(A + U * Vᴴ)ᴴ * (A + U * Vᴴ)` equals
`Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ`. -/
theorem conjTranspose_add_mul_conjTranspose_mul_self [Semiring R] [StarRing R]
    (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    (A + U * Vᴴ)ᴴ * (A + U * Vᴴ) =
      Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ := by
  calc (A + U * Vᴴ)ᴴ * (A + U * Vᴴ)
      = (Aᴴ + V * Uᴴ) * (A + U * Vᴴ) := by
          rw [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    _ = Aᴴ * (A + U * Vᴴ) + V * Uᴴ * (A + U * Vᴴ) := Matrix.add_mul _ _ _
    _ = Aᴴ * A + Aᴴ * (U * Vᴴ) + V * Uᴴ * (A + U * Vᴴ) := by rw [Matrix.mul_add]
    _ = Aᴴ * A + (V * (Uᴴ * (A + U * Vᴴ)) + (Aᴴ * U) * Vᴴ) := by
          simp only [Matrix.mul_assoc, add_assoc, add_comm (Aᴴ * (U * Vᴴ))]
    _ = Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ := by
          rw [woodburyPinvFactorX_def, woodburyPinvFactorY_def,
            conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_mul,
            conjTranspose_conjTranspose, fromCols_mul_fromRows]

/-- Over a commutative star-semiring with trivial star involution,
`(A + U * Vᵀ)ᵀ * (A + U * Vᵀ)` equals
`Aᵀ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᵀ`. -/
theorem transpose_add_mul_transpose_mul_self [CommSemiring R] [StarRing R] [TrivialStar R]
    (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    (A + U * Vᵀ)ᵀ * (A + U * Vᵀ) =
      Aᵀ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_add_mul_conjTranspose_mul_self A U V

end GramFactorization

section CommRingCapacitance

variable {m n r R : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq n] [DecidableEq r]

/-- **Block negative Schur determinant identity** (unconditional on `Aᴴ * A`):
`(fromBlocks (-1) Yᴴ X (Aᴴ * A)).det = (Aᴴ * A + X * Yᴴ).det` because `r ⊕ r` has even
cardinality. -/
theorem det_fromBlocks_woodburyPinv (A : Matrix m n R) (U : Matrix m r R) (V : Matrix n r R) :
    (fromBlocks (-1) (woodburyPinvFactorY A U V)ᴴ (woodburyPinvFactorX A U V) (Aᴴ * A)).det =
      (Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ).det := by
  let : Invertible (-1 : Matrix (r ⊕ r) (r ⊕ r) R) :=
    invertibleOfLeftInverse (-1) (-1) (by simp)
  have hinvOf : ⅟(-1 : Matrix (r ⊕ r) (r ⊕ r) R) = -1 := by
    rw [invOf_eq_right_inv]; simp
  have hdet : (-1 : Matrix (r ⊕ r) (r ⊕ r) R).det = 1 := by
    rw [det_neg, det_one, mul_one, Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [det_fromBlocks₁₁, hdet, one_mul, hinvOf, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
    sub_neg_eq_add]

/-- **Block negative Schur determinant identity in terms of the perturbed Gram matrix.** -/
theorem det_fromBlocks_woodburyPinv_eq_det_gram (A : Matrix m n R) (U : Matrix m r R)
    (V : Matrix n r R) :
    (fromBlocks (-1) (woodburyPinvFactorY A U V)ᴴ (woodburyPinvFactorX A U V) (Aᴴ * A)).det =
      ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ)).det := by
  rw [det_fromBlocks_woodburyPinv, ← conjTranspose_add_mul_conjTranspose_mul_self]

/-- **Sylvester determinant identity** for the perturbed Gram matrix `(A + U * Vᴴ)ᴴ * (A + U * Vᴴ)`
when `IsUnit (Aᴴ * A)`. -/
theorem det_conjTranspose_add_mul_conjTranspose {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R) :
    ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ)).det =
      (Aᴴ * A).det *
        (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V).det := by
  rw [conjTranspose_add_mul_conjTranspose_mul_self]
  exact det_add_mul (woodburyPinvFactorX A U V) (woodburyPinvFactorY A U V)ᴴ
    ((isUnit_iff_isUnit_det _).mp hA)

/-- **Bidirectional capacitance invertibility equivalence:** assuming `IsUnit (Aᴴ * A)`, the
capacitance matrix `1 + Yᴴ * (Aᴴ * A)⁻¹ * X` is a unit if and only if `(A + U * Vᴴ)ᴴ * (A + U * Vᴴ)`
is a unit. -/
theorem isUnit_woodburyPinv_capacitance_iff {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R) :
    IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) ↔
      IsUnit ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ)) := by
  rw [conjTranspose_add_mul_conjTranspose_mul_self]
  exact (isUnit_add_mul_iff (woodburyPinvFactorX A U V) (woodburyPinvFactorY A U V)ᴴ hA).symm

/-- **Woodbury Gram-inverse identity** from invertibility of the `2r × 2r` capacitance matrix. -/
theorem inv_conjTranspose_add_mul_conjTranspose_of_isUnit_capacitance {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R)
    (hC : IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V)) :
    ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ))⁻¹ = (1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ := by
  rw [conjTranspose_add_mul_conjTranspose_mul_self, woodbury_inv_add_mul hA hC, Matrix.sub_mul,
    Matrix.one_mul, woodburyPinvCorrection_def]

/-- **Woodbury Gram-inverse identity** from invertibility of the perturbed Gram matrix
`(A + U * Vᴴ)ᴴ * (A + U * Vᴴ)`. -/
theorem inv_conjTranspose_add_mul_conjTranspose_of_isUnit {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) {U : Matrix m r R} {V : Matrix n r R}
    (hB : IsUnit ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ))) :
    ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ))⁻¹ = (1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ :=
  inv_conjTranspose_add_mul_conjTranspose_of_isUnit_capacitance hA U V
    ((isUnit_woodburyPinv_capacitance_iff hA U V).mpr hB)

/-- **Block negative Schur complement factorization (positive `(1,1)` capacitance sign):**
assuming `IsUnit (Aᴴ * A)`, left-multiplying `fromBlocks (-1) Yᴴ X (Aᴴ * A)` by
`fromBlocks (-1) (Yᴴ * (Aᴴ * A)⁻¹) X 1` isolates `1 + Yᴴ * (Aᴴ * A)⁻¹ * X` and
`Aᴴ * A + X * Yᴴ` on the diagonal. -/
theorem blockShear_neg_mul_fromBlocks_woodburyPinv {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R) :
    fromBlocks (-1) ((woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹) (woodburyPinvFactorX A U V) 1 *
        fromBlocks (-1) (woodburyPinvFactorY A U V)ᴴ (woodburyPinvFactorX A U V) (Aᴴ * A) =
      fromBlocks (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) 0 0
        (Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ) := by
  have hdet : IsUnit (Aᴴ * A).det := (isUnit_iff_isUnit_det _).mp hA
  rw [fromBlocks_multiply]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, nonsing_inv_mul _ hdet, neg_add_cancel, add_comm _ (Aᴴ * A)]

/-- **Block negative Schur complement factorization (negative `(1,1)` capacitance sign):**
assuming `IsUnit (Aᴴ * A)`, left-multiplying `fromBlocks (-1) Yᴴ X (Aᴴ * A)` by
`fromBlocks 1 (-Yᴴ * (Aᴴ * A)⁻¹) X 1` isolates `-(1 + Yᴴ * (Aᴴ * A)⁻¹ * X)` and
`Aᴴ * A + X * Yᴴ` on the diagonal. -/
theorem blockShear_pos_mul_fromBlocks_woodburyPinv {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R) :
    fromBlocks 1 (-(woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹) (woodburyPinvFactorX A U V) 1 *
        fromBlocks (-1) (woodburyPinvFactorY A U V)ᴴ (woodburyPinvFactorX A U V) (Aᴴ * A) =
      fromBlocks (-(1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V))
        0 0 (Aᴴ * A + woodburyPinvFactorX A U V * (woodburyPinvFactorY A U V)ᴴ) := by
  have hdet : IsUnit (Aᴴ * A).det := (isUnit_iff_isUnit_det _).mp hA
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
    nonsing_inv_mul _ hdet, add_neg_cancel, neg_add_cancel, neg_add, add_comm _ (Aᴴ * A)]

/-- **Block-matrix capacitance invertibility equivalence:** when `IsUnit (Aᴴ * A)`,
`fromBlocks (-1) Yᴴ X (Aᴴ * A)` is a unit if and only if `1 + Yᴴ * (Aᴴ * A)⁻¹ * X` is a unit. -/
theorem isUnit_fromBlocks_woodburyPinv_iff {A : Matrix m n R}
    (hA : IsUnit (Aᴴ * A)) (U : Matrix m r R) (V : Matrix n r R) :
    IsUnit (fromBlocks (-1) (woodburyPinvFactorY A U V)ᴴ (woodburyPinvFactorX A U V) (Aᴴ * A)) ↔
      IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) := by
  let : Invertible (Aᴴ * A) := hA.invertible
  rw [isUnit_fromBlocks_iff_of_invertible₂₂, invOf_eq_nonsing_inv]
  have heq :
      (-1 - (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) =
        -(1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) := by
    rw [neg_add, sub_eq_add_neg]
  rw [heq, IsUnit.neg_iff]

end CommRingCapacitance

section StarOrderedFieldCapacitance

variable {m n r R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r]

/-- **Full-column-rank capacitance equivalence:** over a star-ordered field `R`, when
`A.rank = Fintype.card n`, the capacitance matrix `1 + Yᴴ * (Aᴴ * A)⁻¹ * X` is a unit if and
only if `(A + U * Vᴴ).rank = Fintype.card n`. -/
theorem isUnit_woodburyPinv_capacitance_iff_rank_eq_card [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} (hA : A.rank = Fintype.card n) (U : Matrix m r R) (V : Matrix n r R) :
    IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) ↔
      (A + U * Vᴴ).rank = Fintype.card n := by
  have hAu : IsUnit (Aᴴ * A) := (isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hA
  rw [isUnit_woodburyPinv_capacitance_iff hAu U V, isUnit_conjTranspose_mul_self_iff_rank_eq_card]

/-- Over a star-ordered field `R`, full column rank of `A` and `A + U * Vᴴ` implies
invertibility of the `2r × 2r` capacitance matrix `1 + Yᴴ * (Aᴴ * A)⁻¹ * X`. -/
theorem isUnit_woodburyPinv_capacitance_of_rank_eq_card [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) :=
  (isUnit_woodburyPinv_capacitance_iff_rank_eq_card hA U V).mpr hB

/-- Over a star-ordered field `R`, injectivity of `A.mulVec` and `(A + U * Vᴴ).mulVec` implies
invertibility of the `2r × 2r` capacitance matrix `1 + Yᴴ * (Aᴴ * A)⁻¹ * X`. -/
theorem isUnit_woodburyPinv_capacitance_of_mulVec_injective [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective (A + U * Vᴴ).mulVec) :
    IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) :=
  isUnit_woodburyPinv_capacitance_of_rank_eq_card
    ((rank_eq_card_iff_mulVec_injective A).mpr hA)
    ((rank_eq_card_iff_mulVec_injective (A + U * Vᴴ)).mpr hB)

/-- **Sylvester capacitance determinant nonvanishing:** over a star-ordered field `R`, if
`A.rank = Fintype.card n` and `(A + U * Vᴴ).rank = Fintype.card n`, then
`(1 + Yᴴ * (Aᴴ * A)⁻¹ * X).det ≠ 0`. -/
theorem det_woodburyPinv_capacitance_ne_zero [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (isUnit_woodburyPinv_capacitance_of_rank_eq_card hA hB)).ne_zero

/-- **Perturbed Gram determinant nonvanishing** under full column rank of `A + U * Vᴴ`. -/
theorem det_conjTranspose_add_mul_conjTranspose_ne_zero [DecidableEq n]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ)).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp
    ((isUnit_conjTranspose_mul_self_iff_rank_eq_card (A + U * Vᴴ)).mpr hB)).ne_zero

/-- **Full-column-rank Woodbury Gram-inverse formula** over a star-ordered field `R`. -/
theorem inv_conjTranspose_add_mul_conjTranspose [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    ((A + U * Vᴴ)ᴴ * (A + U * Vᴴ))⁻¹ = (1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ :=
  inv_conjTranspose_add_mul_conjTranspose_of_isUnit
    ((isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hA)
    ((isUnit_conjTranspose_mul_self_iff_rank_eq_card (A + U * Vᴴ)).mpr hB)

end StarOrderedFieldCapacitance

/-! ### 3. Full-rank Woodbury pseudoinverse updates, `2r` rank bound, and Gram/thin-QR laws -/

section TallWoodburyPinv

variable {m n r R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r]

/-- **Factored Woodbury Moore–Penrose pseudoinverse update (full column rank).** If
`A.rank = Fintype.card n` and `(A + U * Vᴴ).rank = Fintype.card n`, then
`(A + U * Vᴴ).pinv = (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᴴ * A)⁻¹ * V * Uᴴ)`. -/
theorem pinv_add_mul_conjTranspose_eq_mul [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    (A + U * Vᴴ).pinv =
      (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᴴ * A)⁻¹ * V * Uᴴ) := by
  have hAinj : Function.Injective A.mulVec := (rank_eq_card_iff_mulVec_injective A).mp hA
  have hBinj : Function.Injective (A + U * Vᴴ).mulVec :=
    (rank_eq_card_iff_mulVec_injective (A + U * Vᴴ)).mp hB
  rw [pinv_eq_of_mulVec_injective hBinj, pinv_eq_of_mulVec_injective hAinj,
    inv_conjTranspose_add_mul_conjTranspose hA hB, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc ((1 - woodburyPinvCorrection A U V)),
    Matrix.mul_add (Aᴴ * A)⁻¹ Aᴴ (V * Uᴴ), Matrix.mul_assoc (Aᴴ * A)⁻¹ V Uᴴ]

/-- **Expanded Woodbury Moore–Penrose pseudoinverse update (full column rank).** If
`A.rank = Fintype.card n` and `(A + U * Vᴴ).rank = Fintype.card n`, then `(A + U * Vᴴ).pinv`
equals `A.pinv - woodburyPinvCorrection A U V * A.pinv +`
`(1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ * V * Uᴴ`. -/
theorem pinv_add_mul_conjTranspose [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    (A + U * Vᴴ).pinv =
      A.pinv - woodburyPinvCorrection A U V * A.pinv +
        (1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ * V * Uᴴ := by
  rw [pinv_add_mul_conjTranspose_eq_mul hA hB, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- Factored Woodbury Moore–Penrose pseudoinverse update from injectivity of `A.mulVec` and
`(A + U * Vᴴ).mulVec`. -/
theorem pinv_add_mul_conjTranspose_eq_mul_of_mulVec_injective [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective (A + U * Vᴴ).mulVec) :
    (A + U * Vᴴ).pinv =
      (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᴴ * A)⁻¹ * V * Uᴴ) :=
  pinv_add_mul_conjTranspose_eq_mul
    ((rank_eq_card_iff_mulVec_injective A).mpr hA)
    ((rank_eq_card_iff_mulVec_injective (A + U * Vᴴ)).mpr hB)

/-- Expanded Woodbury Moore–Penrose pseudoinverse update from injectivity of `A.mulVec` and
`(A + U * Vᴴ).mulVec`. -/
theorem pinv_add_mul_conjTranspose_of_mulVec_injective [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective (A + U * Vᴴ).mulVec) :
    (A + U * Vᴴ).pinv =
      A.pinv - woodburyPinvCorrection A U V * A.pinv +
        (1 - woodburyPinvCorrection A U V) * (Aᴴ * A)⁻¹ * V * Uᴴ :=
  pinv_add_mul_conjTranspose
    ((rank_eq_card_iff_mulVec_injective A).mpr hA)
    ((rank_eq_card_iff_mulVec_injective (A + U * Vᴴ)).mpr hB)

/-- Factored real/trivial-star Woodbury Moore–Penrose pseudoinverse update for `A + U * Vᵀ`. -/
theorem pinv_add_mul_transpose_eq_mul [TrivialStar R] [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᵀ).rank = Fintype.card n) :
    (A + U * Vᵀ).pinv =
      (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᵀ * A)⁻¹ * V * Uᵀ) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_add_mul_conjTranspose_eq_mul (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

/-- Expanded real/trivial-star Woodbury Moore–Penrose pseudoinverse update for `A + U * Vᵀ`. -/
theorem pinv_add_mul_transpose [TrivialStar R] [DecidableEq n] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᵀ).rank = Fintype.card n) :
    (A + U * Vᵀ).pinv =
      A.pinv - woodburyPinvCorrection A U V * A.pinv +
        (1 - woodburyPinvCorrection A U V) * (Aᵀ * A)⁻¹ * V * Uᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_add_mul_conjTranspose (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

/-- **Perturbation column-space inclusion:** under full column rank of `A` and `A + U * Vᴴ`, the
column space of `(A + U * Vᴴ).pinv - A.pinv` is contained in the column space of
`(Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V`. -/
theorem range_pinv_add_mul_conjTranspose_sub_le [DecidableEq n]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    LinearMap.range ((A + U * Vᴴ).pinv - A.pinv).mulVecLin ≤
      LinearMap.range ((Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V).mulVecLin := by
  classical
  rintro _ ⟨w, rfl⟩
  have hdiff : (A + U * Vᴴ).pinv - A.pinv =
      ((Aᴴ * A)⁻¹ * V) * Uᴴ - woodburyPinvCorrection A U V * (A.pinv + (Aᴴ * A)⁻¹ * V * Uᴴ) := by
    rw [pinv_add_mul_conjTranspose_eq_mul hA hB, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add]
    abel
  have hPV : ((Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) *ᵥ Sum.elim (Uᴴ *ᵥ w) 0 =
      ((Aᴴ * A)⁻¹ * V) *ᵥ (Uᴴ *ᵥ w) := by
    rw [woodburyPinvFactorX_def, mul_fromCols, fromCols_mulVec_sumElim, Matrix.mulVec_zero,
      add_zero]
  let Cinv : Matrix (r ⊕ r) (r ⊕ r) R :=
    (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹
  let z : r ⊕ r → R :=
    Sum.elim (Uᴴ *ᵥ w) 0 -
      (Cinv * (woodburyPinvFactorY A U V)ᴴ * (A.pinv + (Aᴴ * A)⁻¹ * V * Uᴴ)) *ᵥ w
  refine ⟨z, ?_⟩
  simp only [mulVecLin_apply, z, Matrix.mulVec_sub, hPV, hdiff, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, woodburyPinvCorrection_def, Matrix.mul_assoc, Cinv]

/-- **Rank-`2r` pseudoinverse perturbation bound:** under full column rank of `A` and
`A + U * Vᴴ`, `((A + U * Vᴴ).pinv - A.pinv).rank ≤ 2 * Fintype.card r`. -/
theorem rank_pinv_add_mul_conjTranspose_sub_le
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᴴ).rank = Fintype.card n) :
    ((A + U * Vᴴ).pinv - A.pinv).rank ≤ 2 * Fintype.card r := by
  classical
  calc ((A + U * Vᴴ).pinv - A.pinv).rank
      ≤ ((Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V).rank := by
        rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
        exact Submodule.finrank_mono (range_pinv_add_mul_conjTranspose_sub_le hA hB)
    _ ≤ Fintype.card (r ⊕ r) := ((Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V).rank_le_card_width
    _ = 2 * Fintype.card r := by rw [Fintype.card_sum, two_mul]

/-- Real/trivial-star **rank-`2r` pseudoinverse perturbation bound:** under full column rank of
`A` and `A + U * Vᵀ`, `((A + U * Vᵀ).pinv - A.pinv).rank ≤ 2 * Fintype.card r`. -/
theorem rank_pinv_add_mul_transpose_sub_le [TrivialStar R]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card n) (hB : (A + U * Vᵀ).rank = Fintype.card n) :
    ((A + U * Vᵀ).pinv - A.pinv).rank ≤ 2 * Fintype.card r := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    rank_pinv_add_mul_conjTranspose_sub_le (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

end TallWoodburyPinv

section FatWoodburyPinv

variable {m n r R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r]

/-- **Dual factored Woodbury Moore–Penrose pseudoinverse update (full row rank / fat matrix).**
If `A.rank = Fintype.card m` and `(A + U * Vᴴ).rank = Fintype.card m`, then
`(A + U * Vᴴ).pinv = (A.pinv + V * Uᴴ * (A * Aᴴ)⁻¹) * (1 - woodburyRowPinvCorrection A U V)`. -/
theorem pinv_add_mul_conjTranspose_eq_mul_of_row_rank_eq_card [DecidableEq m] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᴴ).rank = Fintype.card m) :
    (A + U * Vᴴ).pinv =
      (A.pinv + V * Uᴴ * (A * Aᴴ)⁻¹) * (1 - woodburyRowPinvCorrection A U V) := by
  have hconj : Aᴴ + V * Uᴴ = (A + U * Vᴴ)ᴴ := by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  have hAh : Aᴴ.rank = Fintype.card m := by rwa [rank_conjTranspose_of_field]
  have hBh : (Aᴴ + V * Uᴴ).rank = Fintype.card m := by
    rwa [hconj, rank_conjTranspose_of_field]
  have hdual := congrArg conjTranspose (pinv_add_mul_conjTranspose_eq_mul hAh hBh)
  have hAA : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := by
    rw [conjTranspose_nonsing_inv, (isHermitian_mul_conjTranspose_self A).eq]
  rw [hconj, pinv_conjTranspose, conjTranspose_conjTranspose] at hdual
  simpa only [conjTranspose_mul, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
    conjTranspose_conjTranspose, pinv_conjTranspose, hAA, woodburyRowPinvCorrection_def,
    Matrix.mul_assoc] using hdual

/-- **Dual expanded Woodbury Moore–Penrose pseudoinverse update (full row rank / fat matrix).**
If `A.rank = Fintype.card m` and `(A + U * Vᴴ).rank = Fintype.card m`, then `(A + U * Vᴴ).pinv`
equals `A.pinv - A.pinv * woodburyRowPinvCorrection A U V +`
`V * Uᴴ * (A * Aᴴ)⁻¹ * (1 - woodburyRowPinvCorrection A U V)`. -/
theorem pinv_add_mul_conjTranspose_of_row_rank_eq_card [DecidableEq m] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᴴ).rank = Fintype.card m) :
    (A + U * Vᴴ).pinv =
      A.pinv - A.pinv * woodburyRowPinvCorrection A U V +
        V * Uᴴ * (A * Aᴴ)⁻¹ * (1 - woodburyRowPinvCorrection A U V) := by
  rw [pinv_add_mul_conjTranspose_eq_mul_of_row_rank_eq_card hA hB, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_one]

/-- Dual factored Woodbury pseudoinverse update from injectivity of `A.vecMul` and
`(A + U * Vᴴ).vecMul`. -/
theorem pinv_add_mul_conjTranspose_eq_mul_of_vecMul_injective [DecidableEq m] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : Function.Injective A.vecMul) (hB : Function.Injective (A + U * Vᴴ).vecMul) :
    (A + U * Vᴴ).pinv =
      (A.pinv + V * Uᴴ * (A * Aᴴ)⁻¹) * (1 - woodburyRowPinvCorrection A U V) :=
  pinv_add_mul_conjTranspose_eq_mul_of_row_rank_eq_card
    ((rank_eq_card_iff_vecMul_injective A).mpr hA)
    ((rank_eq_card_iff_vecMul_injective (A + U * Vᴴ)).mpr hB)

/-- Dual expanded Woodbury pseudoinverse update from injectivity of `A.vecMul` and
`(A + U * Vᴴ).vecMul`. -/
theorem pinv_add_mul_conjTranspose_of_vecMul_injective [DecidableEq m] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : Function.Injective A.vecMul) (hB : Function.Injective (A + U * Vᴴ).vecMul) :
    (A + U * Vᴴ).pinv =
      A.pinv - A.pinv * woodburyRowPinvCorrection A U V +
        V * Uᴴ * (A * Aᴴ)⁻¹ * (1 - woodburyRowPinvCorrection A U V) :=
  pinv_add_mul_conjTranspose_of_row_rank_eq_card
    ((rank_eq_card_iff_vecMul_injective A).mpr hA)
    ((rank_eq_card_iff_vecMul_injective (A + U * Vᴴ)).mpr hB)

/-- Dual factored real/trivial-star Woodbury pseudoinverse update (full row rank). -/
theorem pinv_add_mul_transpose_eq_mul_of_row_rank_eq_card [TrivialStar R] [DecidableEq m]
    [DecidableEq r] {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᵀ).rank = Fintype.card m) :
    (A + U * Vᵀ).pinv =
      (A.pinv + V * Uᵀ * (A * Aᵀ)⁻¹) * (1 - woodburyRowPinvCorrection A U V) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_add_mul_conjTranspose_eq_mul_of_row_rank_eq_card (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

/-- Dual expanded real/trivial-star Woodbury pseudoinverse update (full row rank). -/
theorem pinv_add_mul_transpose_of_row_rank_eq_card [TrivialStar R] [DecidableEq m] [DecidableEq r]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᵀ).rank = Fintype.card m) :
    (A + U * Vᵀ).pinv =
      A.pinv - A.pinv * woodburyRowPinvCorrection A U V +
        V * Uᵀ * (A * Aᵀ)⁻¹ * (1 - woodburyRowPinvCorrection A U V) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_add_mul_conjTranspose_of_row_rank_eq_card (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

/-- Dual full-row-rank **rank-`2r` pseudoinverse perturbation bound**: if `A.rank = Fintype.card m`
and `(A + U * Vᴴ).rank = Fintype.card m`, then
`((A + U * Vᴴ).pinv - A.pinv).rank ≤ 2 * Fintype.card r`. -/
theorem rank_pinv_add_mul_conjTranspose_sub_le_of_row_rank_eq_card
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᴴ).rank = Fintype.card m) :
    ((A + U * Vᴴ).pinv - A.pinv).rank ≤ 2 * Fintype.card r := by
  have hconj : Aᴴ + V * Uᴴ = (A + U * Vᴴ)ᴴ := by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  have hAh : Aᴴ.rank = Fintype.card m := by rwa [rank_conjTranspose_of_field]
  have hBh : (Aᴴ + V * Uᴴ).rank = Fintype.card m := by
    rwa [hconj, rank_conjTranspose_of_field]
  have hsub : ((A + U * Vᴴ).pinv - A.pinv).rank = ((Aᴴ + V * Uᴴ).pinv - Aᴴ.pinv).rank := by
    rw [← rank_conjTranspose_of_field ((A + U * Vᴴ).pinv - A.pinv), conjTranspose_sub,
      ← pinv_conjTranspose, ← pinv_conjTranspose, hconj]
  rw [hsub]
  exact rank_pinv_add_mul_conjTranspose_sub_le hAh hBh

/-- Dual real/trivial-star full-row-rank **rank-`2r` pseudoinverse perturbation bound**. -/
theorem rank_pinv_add_mul_transpose_sub_le_of_row_rank_eq_card [TrivialStar R]
    {A : Matrix m n R} {U : Matrix m r R} {V : Matrix n r R}
    (hA : A.rank = Fintype.card m) (hB : (A + U * Vᵀ).rank = Fintype.card m) :
    ((A + U * Vᵀ).pinv - A.pinv).rank ≤ 2 * Fintype.card r := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    rank_pinv_add_mul_conjTranspose_sub_le_of_row_rank_eq_card (A := A) (U := U) (V := V) hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

end FatWoodburyPinv

section NonsingularGramAndThinQR

section GramIdentities

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Nonsingular Gram-inverse pseudoinverse identity (column form):** if `A.mulVec` is injective,
then `(Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv`. -/
theorem inv_conjTranspose_mul_self_of_mulVec_injective [DecidableEq n] {A : Matrix m n R}
    (hA : Function.Injective A.mulVec) :
    (Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv := by
  refine inv_eq_right_inv ?_
  have hPA : A.pinv * A = 1 := by
    rw [pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
        ((isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA))]
  calc (Aᴴ * A) * (A.pinv * Aᴴ.pinv)
      = (Aᴴ * A * A.pinv) * Aᴴ.pinv := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * Aᴴ.pinv := by rw [conjTranspose_mul_self_mul_pinv]
    _ = (A.pinv * A)ᴴ := by rw [pinv_conjTranspose, ← conjTranspose_mul]
    _ = 1 := by rw [hPA, conjTranspose_one]

/-- **Nonsingular Gram-inverse pseudoinverse identity (full column rank):** if
`A.rank = Fintype.card n`, then `(Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv`. -/
theorem inv_conjTranspose_mul_self_of_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) :
    (Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv :=
  inv_conjTranspose_mul_self_of_mulVec_injective ((rank_eq_card_iff_mulVec_injective A).mp hA)

/-- Real/trivial-star **nonsingular Gram-inverse pseudoinverse identity (full column rank)**. -/
theorem inv_transpose_mul_self_of_rank_eq_card [TrivialStar R] [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) :
    (Aᵀ * A)⁻¹ = A.pinv * Aᵀ.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_conjTranspose_mul_self_of_rank_eq_card hA

/-- **Nonsingular dual Gram-inverse pseudoinverse identity (row form):** if `A.vecMul` is
injective, then `(A * Aᴴ)⁻¹ = Aᴴ.pinv * A.pinv`. -/
theorem inv_self_mul_conjTranspose_of_vecMul_injective [DecidableEq m] {A : Matrix m n R}
    (hA : Function.Injective A.vecMul) :
    (A * Aᴴ)⁻¹ = Aᴴ.pinv * A.pinv := by
  have hAh : Function.Injective Aᴴ.mulVec := by
    rw [← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_of_field]
    exact (rank_eq_card_iff_vecMul_injective A).mpr hA
  simpa only [conjTranspose_conjTranspose] using
    inv_conjTranspose_mul_self_of_mulVec_injective hAh

/-- **Nonsingular dual Gram-inverse pseudoinverse identity (full row rank):** if
`A.rank = Fintype.card m`, then `(A * Aᴴ)⁻¹ = Aᴴ.pinv * A.pinv`. -/
theorem inv_self_mul_conjTranspose_of_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) :
    (A * Aᴴ)⁻¹ = Aᴴ.pinv * A.pinv :=
  inv_self_mul_conjTranspose_of_vecMul_injective ((rank_eq_card_iff_vecMul_injective A).mp hA)

/-- Real/trivial-star **nonsingular dual Gram-inverse pseudoinverse identity (full row rank)**. -/
theorem inv_self_mul_transpose_of_rank_eq_card [TrivialStar R] [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) :
    (A * Aᵀ)⁻¹ = Aᵀ.pinv * A.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_self_mul_conjTranspose_of_rank_eq_card hA

end GramIdentities

section ThinQRAlgebra

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- **Algebraic thin-QR Gram identity:** if `A = Q * R₀` with `Qᴴ * Q = 1`, then
`Aᴴ * A = R₀ᴴ * R₀`. -/
theorem conjTranspose_mul_self_of_conjTranspose_mul_eq_one [Semiring R] [StarRing R] [DecidableEq n]
    {A Q : Matrix m n R} {R₀ : Matrix n n R} (hA : A = Q * R₀) (hQ : Qᴴ * Q = 1) :
    Aᴴ * A = R₀ᴴ * R₀ := by
  calc Aᴴ * A
      = R₀ᴴ * (Qᴴ * Q) * R₀ := by rw [hA, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = R₀ᴴ * R₀ := by rw [hQ, Matrix.mul_one]

/-- Real/trivial-star **algebraic thin-QR Gram identity**. -/
theorem transpose_mul_self_of_transpose_mul_eq_one [CommSemiring R] [StarRing R] [TrivialStar R]
    [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᵀ * Q = 1) :
    Aᵀ * A = R₀ᵀ * R₀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_self_of_conjTranspose_mul_eq_one hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ)

/-- **Algebraic thin-QR Gram-inverse identity:** if `A = Q * R₀` with `Qᴴ * Q = 1` and
`IsUnit R₀`, then `(Aᴴ * A)⁻¹ = R₀⁻¹ * (R₀ᴴ)⁻¹`. -/
theorem inv_conjTranspose_mul_self_of_conjTranspose_mul_eq_one_of_isUnit [CommRing R] [StarRing R]
    [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᴴ * Q = 1) (hR₀ : IsUnit R₀) :
    (Aᴴ * A)⁻¹ = R₀⁻¹ * (R₀ᴴ)⁻¹ := by
  rw [conjTranspose_mul_self_of_conjTranspose_mul_eq_one hA hQ]
  refine inv_eq_right_inv ?_
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det _).mp hR₀
  have hR₀H : IsUnit R₀ᴴ := ⟨⟨R₀ᴴ, R₀⁻¹ᴴ,
    by rw [← conjTranspose_mul, nonsing_inv_mul _ hdet, conjTranspose_one],
    by rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]⟩, rfl⟩
  have hdetH : IsUnit R₀ᴴ.det := (isUnit_iff_isUnit_det _).mp hR₀H
  calc (R₀ᴴ * R₀) * (R₀⁻¹ * (R₀ᴴ)⁻¹)
      = R₀ᴴ * (R₀ * R₀⁻¹) * (R₀ᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R₀ᴴ * (R₀ᴴ)⁻¹ := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = 1 := mul_nonsing_inv _ hdetH

/-- Real/trivial-star **algebraic thin-QR Gram-inverse identity**. -/
theorem inv_transpose_mul_self_of_transpose_mul_eq_one_of_isUnit [CommRing R] [StarRing R]
    [TrivialStar R] [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᵀ * Q = 1) (hR₀ : IsUnit R₀) :
    (Aᵀ * A)⁻¹ = R₀⁻¹ * (R₀ᵀ)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_conjTranspose_mul_self_of_conjTranspose_mul_eq_one_of_isUnit hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ) hR₀

/-- If `A = Q * R₀` with `Qᴴ * Q = 1` and `IsUnit R₀` over a star-ordered field `R`, then `A` has
full column rank `A.rank = Fintype.card n`. -/
theorem rank_of_conjTranspose_mul_eq_one_of_isUnit [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᴴ * Q = 1) (hR₀ : IsUnit R₀) :
    A.rank = Fintype.card n := by
  rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card,
    conjTranspose_mul_self_of_conjTranspose_mul_eq_one hA hQ]
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det _).mp hR₀
  have hR₀H : IsUnit R₀ᴴ := ⟨⟨R₀ᴴ, R₀⁻¹ᴴ,
    by rw [← conjTranspose_mul, nonsing_inv_mul _ hdet, conjTranspose_one],
    by rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]⟩, rfl⟩
  exact hR₀H.mul hR₀

/-- **Algebraic thin-QR pseudoinverse identity:** over a star-ordered field `R`, if `A = Q * R₀`
with `Qᴴ * Q = 1` and `IsUnit R₀`, then `A.pinv = R₀⁻¹ * Qᴴ`. -/
theorem pinv_of_conjTranspose_mul_eq_one_of_isUnit [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᴴ * Q = 1) (hR₀ : IsUnit R₀) :
    A.pinv = R₀⁻¹ * Qᴴ := by
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det _).mp hR₀
  have hAG : A * (R₀⁻¹ * Qᴴ) = Q * Qᴴ := by
    calc A * (R₀⁻¹ * Qᴴ)
        = Q * (R₀ * R₀⁻¹) * Qᴴ := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hGA : (R₀⁻¹ * Qᴴ) * A = 1 := by
    calc (R₀⁻¹ * Qᴴ) * A
        = R₀⁻¹ * (Qᴴ * Q) * R₀ := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = R₀⁻¹ * R₀ := by rw [hQ, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul _ hdet
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hAG ▸ isHermitian_mul_conjTranspose_self Q, hGA ▸ isHermitian_one⟩
  · calc A * (R₀⁻¹ * Qᴴ) * A
        = Q * (Qᴴ * Q) * R₀ := by rw [hAG, hA]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hQ, Matrix.mul_one, ← hA]
  · calc (R₀⁻¹ * Qᴴ) * A * (R₀⁻¹ * Qᴴ)
        = R₀⁻¹ * Qᴴ := by rw [hGA, Matrix.one_mul]

/-- Real/trivial-star **algebraic thin-QR pseudoinverse identity**: if `A = Q * R₀` with
`Qᵀ * Q = 1` and `IsUnit R₀`, then `A.pinv = R₀⁻¹ * Qᵀ`. -/
theorem pinv_of_transpose_mul_eq_one_of_isUnit [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [TrivialStar R] [DecidableEq n] {A Q : Matrix m n R} {R₀ : Matrix n n R}
    (hA : A = Q * R₀) (hQ : Qᵀ * Q = 1) (hR₀ : IsUnit R₀) :
    A.pinv = R₀⁻¹ * Qᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_of_conjTranspose_mul_eq_one_of_isUnit hA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ) hR₀

end ThinQRAlgebra

end NonsingularGramAndThinQR

/-! ### 4. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- **Concrete `3 × 2` real Woodbury pseudoinverse witness:** for
`A = [[1, 0], [0, 1], [0, 0]]`, `U = [[1], [0], [1]]`, `V = [[0], [1]]` over `ℝ`, both `A` and
`A + U * Vᵀ` have full column rank `2`, `woodburyPinvCorrection A U V` equals
`[[-1/2, 1/2], [1/2, 1/2]]`, `(A + U * Vᵀ).pinv` equals `[[1, -1/2, -1/2], [0, 1/2, 1/2]]`,
and the perturbation rank bound `2 = 2 * 1` is attained with equality. -/
theorem woodbury_pinv_fin_three_two_real_witness :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
      let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![1]]
      let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
      A.rank = 2 ∧
        (A + U * Vᵀ).rank = 2 ∧
        woodburyPinvCorrection A U V =
          Matrix.of ![![-(1 / 2 : ℝ), (1 / 2 : ℝ)], ![(1 / 2 : ℝ), (1 / 2 : ℝ)]] ∧
        (A + U * Vᵀ).pinv =
          Matrix.of
            ![![(1 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![(0 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)]] ∧
        ((A + U * Vᵀ).pinv - A.pinv).rank = 2 ∧
        ((A + U * Vᵀ).pinv - A.pinv).rank = 2 * Fintype.card (Fin 1) := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A U V
  set B : Matrix (Fin 3) (Fin 2) ℝ := A + U * Vᵀ
  have hBmat : B = Matrix.of ![![(1 : ℝ), 1], ![0, 1], ![0, 1]] := by
    ext i j
    dsimp only [B]
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [A, U, V]
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hArank : A.rank = 2 := by
    change A.rank = Fintype.card (Fin 2)
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card,
      conjTranspose_eq_transpose_of_trivial, hAtA]
    exact isUnit_one
  have hBtB : Bᵀ * B = Matrix.of ![![(1 : ℝ), 1], ![1, 3]] := by
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hBtBinv : (Bᵀ * B)⁻¹ =
      Matrix.of ![![(3 / 2 : ℝ), -(1 / 2 : ℝ)], ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
    rw [hBtB]
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBrank : B.rank = 2 := by
    change B.rank = Fintype.card (Fin 2)
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card,
      conjTranspose_eq_transpose_of_trivial, hBtB, isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [Matrix.det_fin_two]
    norm_num
  have hAtU : Aᵀ * U = Matrix.of ![![(1 : ℝ)], ![0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, U, Matrix.mul_apply, Fin.sum_univ_three]
  have hBtU : (A + U * Vᵀ)ᵀ * U = Matrix.of ![![(1 : ℝ)], ![2]] := by
    change Bᵀ * U = _
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hCap :
      1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V =
        fromBlocks (Matrix.of ![![(3 : ℝ)]]) (Matrix.of ![![(1 : ℝ)]])
          (Matrix.of ![![(1 : ℝ)]]) (Matrix.of ![![(1 : ℝ)]]) := by
    rw [woodburyPinvFactorX_trivialStar, woodburyPinvFactorY_trivialStar, hAtA, inv_one,
      Matrix.mul_one, hAtU, hBtU, transpose_fromCols, fromRows_mul_fromCols,
      ← fromBlocks_one (l := Fin 1) (m := Fin 1) (α := ℝ), fromBlocks_add]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCapInv :
      (1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ =
        fromBlocks (Matrix.of ![![(1 / 2 : ℝ)]]) (Matrix.of ![![-(1 / 2 : ℝ)]])
          (Matrix.of ![![-(1 / 2 : ℝ)]]) (Matrix.of ![![(3 / 2 : ℝ)]]) := by
    rw [hCap]
    refine inv_eq_right_inv ?_
    rw [fromBlocks_multiply, ← fromBlocks_one (l := Fin 1) (m := Fin 1) (α := ℝ)]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hM : woodburyPinvCorrection A U V =
      Matrix.of ![![-(1 / 2 : ℝ), (1 / 2 : ℝ)], ![(1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
    rw [woodburyPinvCorrection_trivialStar, hCapInv, woodburyPinvFactorX_trivialStar,
      woodburyPinvFactorY_trivialStar, hAtA, inv_one, Matrix.one_mul, hAtU, hBtU,
      transpose_fromCols]
    simp only [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.vecHead, Function.swap] <;> norm_num
  have hApinv : A.pinv = Aᵀ := by
    have hAinj : Function.Injective A.mulVec := (rank_eq_card_iff_mulVec_injective A).mp hArank
    rw [pinv_eq_of_mulVec_injective hAinj, conjTranspose_eq_transpose_of_trivial, hAtA, inv_one,
      Matrix.one_mul]
  have hBpinv : B.pinv = Matrix.of
      ![![(1 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![(0 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
    have hBinj : Function.Injective B.mulVec := (rank_eq_card_iff_mulVec_injective B).mp hBrank
    rw [pinv_eq_of_mulVec_injective hBinj, conjTranspose_eq_transpose_of_trivial, hBtBinv, hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hDiffRank : (B.pinv - A.pinv).rank = 2 := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_fin, mul_one] using
        rank_pinv_add_mul_transpose_sub_le hArank hBrank
    · have hrange : LinearMap.range (B.pinv - A.pinv).mulVecLin = ⊤ := by
        refine top_unique fun x _ ↦ ⟨![0, -(x 0) - x 1, -(x 0) + x 1], ?_⟩
        ext i
        fin_cases i <;>
          simp [hBpinv, hApinv, A, Matrix.vecHead, Matrix.vecTail, Function.swap] <;> ring
      rw [← finrank_range_mulVecLin, hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
  exact ⟨hArank, hBrank, hM, hBpinv, hDiffRank, by simpa using hDiffRank⟩

open scoped ComplexOrder in
/-- **Concrete `3 × 2` complex Woodbury pseudoinverse witness:** for
`A = [[1, I], [0, 1], [0, 0]]`, `U = [[I], [0], [1]]`, `V = [[0], [1]]` over `ℂ`, verifies
full column rank of `A` and `A + U * Vᴴ`, invertibility of the `2 × 2` capacitance matrix,
the Gram-inverse identity `(Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv`, exact correction matrix
`woodburyPinvCorrection A U V`, and exact updated pseudoinverse `(A + U * Vᴴ).pinv`. -/
theorem woodbury_pinv_fin_three_two_complex_witness :
    Nontrivial (Fin 2) ∧ Nontrivial ℂ ∧
      let A : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1], ![0, 0]]
      let U : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![Complex.I], ![0], ![1]]
      let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
      A.rank = 2 ∧
        (A + U * Vᴴ).rank = 2 ∧
        IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) ∧
        (Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv ∧
        woodburyPinvCorrection A U V =
          Matrix.of ![![(-1 : ℂ), -Complex.I], ![-(Complex.I / 2), (1 : ℂ)]] ∧
        (A + U * Vᴴ).pinv = Matrix.of
          ![![(1 : ℂ), -Complex.I, -Complex.I], ![(0 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)]] := by
  refine ⟨⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A U V
  set B : Matrix (Fin 3) (Fin 2) ℂ := A + U * Vᴴ
  have hBmat : B = Matrix.of ![![(1 : ℂ), 2 * Complex.I], ![0, 1], ![0, 1]] := by
    ext i j
    dsimp only [B]
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [A, U, V]; ring
  have hAhA : Aᴴ * A = Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hAhAinv : (Aᴴ * A)⁻¹ = Matrix.of ![![(2 : ℂ), -Complex.I], ![Complex.I, 1]] := by
    rw [hAhA]
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  have hArank : A.rank = 2 := by
    change A.rank = Fintype.card (Fin 2)
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card, hAhA, isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [Matrix.det_fin_two]
    ring_nf; norm_num [Complex.I_sq]
  have hBhB : Bᴴ * B = Matrix.of ![![(1 : ℂ), 2 * Complex.I], ![-(2 * Complex.I), 6]] := by
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; ring_nf; norm_num [Complex.I_sq]
  have hBhBinv :
      (Bᴴ * B)⁻¹ = Matrix.of ![![(3 : ℂ), -Complex.I], ![Complex.I, (1 / 2 : ℂ)]] := by
    rw [hBhB]
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hBrank : B.rank = 2 := by
    change B.rank = Fintype.card (Fin 2)
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card, hBhB, isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [Matrix.det_fin_two]
    ring_nf; norm_num [Complex.I_sq]
  have hCapUnit :
      IsUnit (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V) :=
    isUnit_woodburyPinv_capacitance_of_rank_eq_card hArank hBrank
  have hGramInv : (Aᴴ * A)⁻¹ = A.pinv * Aᴴ.pinv :=
    inv_conjTranspose_mul_self_of_rank_eq_card hArank
  have hAhU : Aᴴ * U = Matrix.of ![![Complex.I], ![(1 : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, U, Matrix.mul_apply, Fin.sum_univ_three]
  have hBhU : (A + U * Vᴴ)ᴴ * U = Matrix.of ![![Complex.I], ![(3 : ℂ)]] := by
    change Bᴴ * U = _
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; ring_nf; norm_num [Complex.I_sq]
  have hCap :
      1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V =
        fromBlocks (Matrix.of ![![(3 : ℂ)]]) (Matrix.of ![![(1 : ℂ)]])
          (Matrix.of ![![(1 : ℂ)]]) (Matrix.of ![![(1 : ℂ)]]) := by
    rw [woodburyPinvFactorX_def, woodburyPinvFactorY_def, hAhAinv, hAhU, hBhU,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      ← fromBlocks_one (l := Fin 1) (m := Fin 1) (α := ℂ),
      Matrix.mul_assoc (fromRows _ _), mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; ring_nf; norm_num [Complex.I_sq]
  have hCapInv :
      (1 + (woodburyPinvFactorY A U V)ᴴ * (Aᴴ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ =
        fromBlocks (Matrix.of ![![(1 / 2 : ℂ)]]) (Matrix.of ![![-(1 / 2 : ℂ)]])
          (Matrix.of ![![-(1 / 2 : ℂ)]]) (Matrix.of ![![(3 / 2 : ℂ)]]) := by
    rw [hCap]
    refine inv_eq_right_inv ?_
    rw [fromBlocks_multiply, ← fromBlocks_one (l := Fin 1) (m := Fin 1) (α := ℂ)]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hM : woodburyPinvCorrection A U V =
      Matrix.of ![![(-1 : ℂ), -Complex.I], ![-(Complex.I / 2), (1 : ℂ)]] := by
    rw [woodburyPinvCorrection_def, hCapInv, woodburyPinvFactorX_def, woodburyPinvFactorY_def,
      hAhAinv, hAhU, hBhU, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp only [mul_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, vecMul, dotProduct]
    · ring_nf; norm_num [Complex.I_sq]
    · ring
    · ring
    · ring
  have hBpinv : B.pinv = Matrix.of
      ![![(1 : ℂ), -Complex.I, -Complex.I], ![(0 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)]] := by
    have hBinj : Function.Injective B.mulVec := (rank_eq_card_iff_mulVec_injective B).mp hBrank
    rw [pinv_eq_of_mulVec_injective hBinj, hBhBinv, hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; ring_nf; norm_num [Complex.I_sq]
  exact ⟨hArank, hBrank, hCapUnit, hGramInv, hM, hBpinv⟩

/-- **Concrete `2 × 3` real fat-matrix Woodbury pseudoinverse witness:** for
`A = [[1, 0, 0], [0, 1, 0]]`, `U = [[0], [1]]`, `V = [[1], [0], [1]]` over `ℝ`, verifies full
row rank `2` of both `A` and `A + U * Vᵀ`, exact `woodburyRowPinvCorrection A U V`, and exact
`(A + U * Vᵀ).pinv`. -/
theorem woodbury_pinv_fin_two_three_real_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
      let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
      let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![1]]
      A.rank = 2 ∧
        (A + U * Vᵀ).rank = 2 ∧
        woodburyRowPinvCorrection A U V =
          Matrix.of ![![-(1 / 2 : ℝ), (1 / 2 : ℝ)], ![(1 / 2 : ℝ), (1 / 2 : ℝ)]] ∧
        (A + U * Vᵀ).pinv = Matrix.of
          ![![(1 : ℝ), 0], ![-(1 / 2 : ℝ), (1 / 2 : ℝ)], ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A U V
  obtain ⟨_, _, _, hAr, hBr, hM, hBp, _⟩ := woodbury_pinv_fin_three_two_real_witness
  set A₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  set U₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![1]]
  set V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hAt : A = A₀ᵀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₀]
  have hUt : U = V₀ := rfl
  have hVt : V = U₀ := rfl
  have hBt : A + U * Vᵀ = (A₀ + U₀ * V₀ᵀ)ᵀ := by
    rw [hAt, hUt, hVt, transpose_add, transpose_mul, transpose_transpose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAt, rank_transpose]; exact hAr
  · rw [hBt, rank_transpose]; exact hBr
  · rw [woodburyRowPinvCorrection_trivialStar, hAt, transpose_transpose, hUt, hVt, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [hBt, ← conjTranspose_eq_transpose_of_trivial, pinv_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, hBp]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Sharpness counterexample (rank-drop breaks capacitance invertibility and Woodbury formula):**
for `A = [[1, 0], [0, 1], [0, 0]]`, `U = [[1], [1], [0]]`, `V = [[-1], [0]]` over `ℝ`,
`A.rank = 2` yet `(A + U * Vᵀ).rank = 1 < 2`, the capacitance matrix
`1 + Yᵀ * (Aᵀ * A)⁻¹ * X` is singular, and the formal Woodbury expression disagrees with
`(A + U * Vᵀ).pinv` at `(0, 1)` (`-1 ≠ -(1 / 2)`). -/
theorem woodbury_pinv_rank_deficient_sharpness_witness :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
      let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![0]]
      let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![0]]
      A.rank = 2 ∧
        (A + U * Vᵀ).rank = 1 ∧ (A + U * Vᵀ).rank < 2 ∧
        ¬ IsUnit (1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V) ∧
        (((1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᵀ * A)⁻¹ * V * Uᵀ)) :
          Matrix (Fin 2) (Fin 3) ℝ) 0 1 = -1 ∧
        (A + U * Vᵀ).pinv 0 1 = -(1 / 2 : ℝ) ∧
        (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᵀ * A)⁻¹ * V * Uᵀ) ≠
          (A + U * Vᵀ).pinv := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A U V
  set B : Matrix (Fin 3) (Fin 2) ℝ := A + U * Vᵀ
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hArank : A.rank = 2 := by
    change A.rank = Fintype.card (Fin 2)
    rw [← isUnit_conjTranspose_mul_self_iff_rank_eq_card,
      conjTranspose_eq_transpose_of_trivial, hAtA]
    exact isUnit_one
  have hBmat : B = Matrix.of ![![(0 : ℝ), 0], ![-1, 1], ![0, 0]] := by
    ext i j
    dsimp only [B]
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [A, U, V]
  have hBfact : B = Matrix.of ![![(0 : ℝ)], ![1], ![0]] * Matrix.of ![![(-1 : ℝ), 1]] := by
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hBrank : B.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hBfact]
      exact (rank_mul_le_left _ _).trans
        (by simpa using (Matrix.of ![![(0 : ℝ)], ![1], ![0]]).rank_le_card_width)
    · rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero] at h0
      have hvec : B *ᵥ ![0, 1] ∈ LinearMap.range B.mulVecLin := ⟨![0, 1], rfl⟩
      rw [h0, Submodule.mem_bot] at hvec
      have h1 := congrFun hvec 1
      simp [hBmat, mulVec, dotProduct, Fin.sum_univ_two] at h1
  have hAtU : Aᵀ * U = Matrix.of ![![(1 : ℝ)], ![1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, U, Matrix.mul_apply, Fin.sum_univ_three]
  have hBtU : (A + U * Vᵀ)ᵀ * U = Matrix.of ![![(-1 : ℝ)], ![1]] := by
    change Bᵀ * U = _
    rw [hBmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hCap :
      1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V =
        fromBlocks (Matrix.of ![![(2 : ℝ)]]) 0 (Matrix.of ![![(1 : ℝ)]]) 0 := by
    rw [woodburyPinvFactorX_trivialStar, woodburyPinvFactorY_trivialStar, hAtA, inv_one,
      Matrix.mul_one, hAtU, hBtU, transpose_fromCols, fromRows_mul_fromCols,
      ← fromBlocks_one (l := Fin 1) (m := Fin 1) (α := ℝ), fromBlocks_add]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCapSing :
      ¬ IsUnit (1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V) := by
    rw [hCap, isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂, det_zero, mul_zero]
    exact not_isUnit_zero
  have hCapInv :
      (1 + (woodburyPinvFactorY A U V)ᵀ * (Aᵀ * A)⁻¹ * woodburyPinvFactorX A U V)⁻¹ = 0 := by
    rw [nonsing_inv_eq_ringInverse]
    exact Ring.inverse_non_unit _ hCapSing
  have hM0 : woodburyPinvCorrection A U V = 0 := by
    rw [woodburyPinvCorrection_trivialStar, hCapInv, Matrix.mul_zero, Matrix.zero_mul]
  have hApinv : A.pinv = Aᵀ := by
    have hAinj : Function.Injective A.mulVec := (rank_eq_card_iff_mulVec_injective A).mp hArank
    rw [pinv_eq_of_mulVec_injective hAinj, conjTranspose_eq_transpose_of_trivial, hAtA, inv_one,
      Matrix.one_mul]
  have hBpinv : B.pinv =
      Matrix.of ![![(0 : ℝ), -(1 / 2 : ℝ), 0], ![(0 : ℝ), (1 / 2 : ℝ), 0]] := by
    let G : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of ![![(0 : ℝ), -(1 / 2 : ℝ), 0], ![(0 : ℝ), (1 / 2 : ℝ), 0]]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    have hBG : B * G = Matrix.of ![![(0 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
      rw [hBmat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hGB : G * B =
        Matrix.of ![![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![-(1 / 2 : ℝ), (1 / 2 : ℝ)]] := by
      rw [hBmat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hBG, hBmat]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hGB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [hBG]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · rw [hGB]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hLHS :
      (((1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᵀ * A)⁻¹ * V * Uᵀ)) :
        Matrix (Fin 2) (Fin 3) ℝ) 0 1 = -1 := by
    rw [hM0, sub_zero, Matrix.one_mul, hApinv, hAtA, inv_one, Matrix.one_mul]
    simp [A, U, V, Matrix.vecHead, Function.swap]
  have hRHS : B.pinv 0 1 = -(1 / 2 : ℝ) := by
    rw [hBpinv]
    simp
  have hNe : (1 - woodburyPinvCorrection A U V) * (A.pinv + (Aᵀ * A)⁻¹ * V * Uᵀ) ≠ B.pinv := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hLHS, hRHS] at h01
    norm_num at h01
  exact ⟨hArank, hBrank, by omega, hCapSing, hLHS, hRHS, hNe⟩

end Witnesses

end Matrix
