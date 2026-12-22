module

public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Positive-Definite Block Schur Complements and Scherer's Dualization Lemma

For real finite-dimensional block matrices `Matrix (m ⊕ n) (m ⊕ n) ℝ`, this module develops the
positive-definite block Schur-complement calculus and Scherer's Primal-Dual Matrix Inequality
Dualization Lemma:

1. **Positive-definite block extraction and Schur complements**:
   principal block positivity extraction (`Matrix.posDef_toBlocks₁₁`,
   `Matrix.posDef_toBlocks₂₂`), negated block-diagonal `PosDef` characterization
   (`Matrix.neg_posDef_fromBlocks_diag_iff`, building on TauCeti's
   `Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff`), and symmetric positive-definite block
   Schur-complement equivalences (`Matrix.fromBlocks_posDef_iff_of_posDef₁₁`,
   `Matrix.fromBlocks_posDef_iff_of_posDef₂₂`).
2. **Partitioned `fromRows` / `fromCols` congruence and unitriangular factorizations**:
   general two-column congruence (`Matrix.transpose_fromCols_mul_mul_fromCols`), coordinate-block
   extraction identities (`Matrix.transpose_fromRows_one_zero_mul_mul`,
   `Matrix.transpose_fromRows_zero_one_mul_mul`), expansions for `fromRows 1 W` and
   `fromRows Wᵀ (-1)`, and the involutive signature-conjugate inversion formulas linking
   `fromBlocks 1 0 W 1` and `fromBlocks 1 Wᵀ 0 (-1)` across `P` and `P⁻¹`.
3. **Scherer's Primal-Dual Matrix Inequality Dualization Lemma**:
   automatic invertibility forced by either the primal inequalities
   (`Matrix.isUnit_of_primal_dualization`) or the dual inequalities
   (`Matrix.isUnit_of_dual_dualization`), the unit-guarded equivalence
   (`Matrix.scherer_dualization_of_isUnit`), the unconditional equivalence for symmetric `P`
   (`Matrix.scherer_dualization_iff`), and the block-extraction form
   (`Matrix.scherer_dualization_toBlocks_iff`).
4. **Non-vacuity and sharpness witnesses on `Fin 1 ⊕ Fin 1`**:
   a symmetric indefinite non-vacuity witness satisfying both sides simultaneously, together with
   sharpness witnesses showing failure when `P.toBlocks₂₂.PosDef` or `P.IsSymm` fails.

## Main declarations

- `Matrix.posDef_toBlocks₁₁`, `Matrix.posDef_toBlocks₂₂`, `Matrix.neg_posDef_fromBlocks_diag_iff`,
  `Matrix.fromBlocks_posDef_iff_of_posDef₁₁`, `Matrix.fromBlocks_posDef_iff_of_posDef₂₂`.
- `Matrix.transpose_fromCols_mul_mul_fromCols`, `Matrix.transpose_fromRows_one_zero_mul_mul`,
  `Matrix.transpose_fromRows_zero_one_mul_mul`,
  `Matrix.transpose_fromRows_one_mul_mul_fromRows_one`,
  `Matrix.transpose_fromRows_transpose_neg_one_mul_mul`,
  `Matrix.isUnit_fromBlocks_one_zero_one`, `Matrix.isUnit_fromBlocks_one_neg_one`,
  `Matrix.fromBlocks_one_neg_one_mul_self`, `Matrix.fromBlocks_one_zero_one_mul_diag_neg`,
  `Matrix.fromBlocks_diag_neg_mul_fromBlocks_mul_diag_neg`,
  `Matrix.inv_transpose_fromBlocks_one_zero_one_mul_mul`,
  `Matrix.inv_transpose_fromBlocks_one_neg_one_mul_inv_mul`.
- `Matrix.isUnit_of_primal_dualization`, `Matrix.isUnit_of_dual_dualization`,
  `Matrix.scherer_dualization_of_isUnit`, `Matrix.scherer_dualization_iff`,
  `Matrix.scherer_dualization_toBlocks_iff`.
- `Matrix.exists_scherer_dualization_witness_fin_one_sum`,
  `Matrix.exists_scherer_dualization_sharpness_toBlocks₂₂_fin_one_sum`,
  `Matrix.exists_scherer_dualization_not_isSymm_sharpness_fin_one_sum`.

## References

* Dennis Gramlich, Carsten W. Scherer, Christian Ebenbauer, *Robust Differential Dynamic
  Programming*, arXiv:2205.12632 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Positive-Definite Block Extraction and Schur Complements -/

section BlockPosDef

/-- The top-left `(1, 1)` principal block of a positive-definite block matrix is positive
definite. -/
theorem posDef_toBlocks₁₁ {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.PosDef) : M.toBlocks₁₁.PosDef :=
  hM.submatrix Sum.inl_injective

/-- The bottom-right `(2, 2)` principal block of a positive-definite block matrix is positive
definite. -/
theorem posDef_toBlocks₂₂ {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix (m ⊕ n) (m ⊕ n) R} (hM : M.PosDef) : M.toBlocks₂₂.PosDef :=
  hM.submatrix Sum.inr_injective

/-- The negation `-fromBlocks A 0 0 D` of a `2 × 2` block-diagonal matrix is positive definite
if and only if both `-A` and `-D` are positive definite. -/
theorem neg_posDef_fromBlocks_diag_iff {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {A : Matrix m m R} {D : Matrix n n R} :
    (-fromBlocks A (0 : Matrix m n R) 0 D).PosDef ↔ (-A).PosDef ∧ (-D).PosDef := by
  simp only [fromBlocks_neg, neg_zero, posDef_fromBlocks_zero₁₂_zero₂₁_iff]

/-- **Positive-definite block Schur complement (top-left pivot)**: for positive definite
`A : Matrix m m ℝ`, `(fromBlocks A B Bᵀ D).PosDef` if and only if
`(D - Bᵀ * A⁻¹ * B).PosDef`. -/
theorem fromBlocks_posDef_iff_of_posDef₁₁ {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have hblk : fromBlocks A B Bᵀ D = -fromBlocks (-A) (-B) (-B)ᵀ (-D) := by
    simp only [fromBlocks_neg, transpose_neg, neg_neg]
  have hschur : D - Bᵀ * A⁻¹ * B = -(-D + (-B)ᵀ * A⁻¹ * (-B)) := by
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_add, sub_eq_add_neg]
  rw [hblk, hschur]
  exact neg_fromBlocks_posDef_iff_of_posDef₁₁ hA (-B) (-D)

/-- **Positive-definite block Schur complement (bottom-right pivot)**: for positive definite
`D : Matrix n n ℝ`, `(fromBlocks A B Bᵀ D).PosDef` if and only if
`(A - B * D⁻¹ * Bᵀ).PosDef`. -/
theorem fromBlocks_posDef_iff_of_posDef₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  let _ := hD.isUnit.invertible
  rw [← conjTranspose_eq_transpose_of_trivial B]
  exact posDef_fromBlocks₂₂_iff A B hD

end BlockPosDef

/-! ### Partitioned Congruence and Unitriangular Factorization Helpers -/

section CongruenceHelpers

/-- Congruence of a square matrix `P` by a column-partitioned matrix `fromCols A B` yields the
`2 × 2` block matrix of pairwise `A` and `B` quadratic blocks. -/
theorem transpose_fromCols_mul_mul_fromCols {l m n R : Type*} [Fintype l] [Semiring R]
    (A : Matrix l m R) (B : Matrix l n R) (P : Matrix l l R) :
    (fromCols A B)ᵀ * P * fromCols A B =
      fromBlocks (Aᵀ * P * A) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := by
  rw [transpose_fromCols, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Congruence of `P : Matrix (m ⊕ n) (m ⊕ n) R` by `fromRows 1 0` extracts `P.toBlocks₁₁`. -/
theorem transpose_fromRows_one_zero_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Semiring R] (P : Matrix (m ⊕ n) (m ⊕ n) R) :
    (fromRows (1 : Matrix m m R) (0 : Matrix n m R))ᵀ * P *
      fromRows (1 : Matrix m m R) (0 : Matrix n m R) = P.toBlocks₁₁ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁, Matrix.one_apply]

/-- Congruence of `P : Matrix (m ⊕ n) (m ⊕ n) R` by `fromRows 0 1` extracts `P.toBlocks₂₂`. -/
theorem transpose_fromRows_zero_one_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Semiring R] (P : Matrix (m ⊕ n) (m ⊕ n) R) :
    (fromRows (0 : Matrix m n R) (1 : Matrix n n R))ᵀ * P *
      fromRows (0 : Matrix m n R) (1 : Matrix n n R) = P.toBlocks₂₂ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₂₂, Matrix.one_apply]

/-- Explicit block expansion of `(fromRows 1 W)ᵀ * P * fromRows 1 W`. -/
theorem transpose_fromRows_one_mul_mul_fromRows_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Semiring R] (P : Matrix (m ⊕ n) (m ⊕ n) R) (W : Matrix n m R) :
    (fromRows (1 : Matrix m m R) W)ᵀ * P * fromRows (1 : Matrix m m R) W =
      P.toBlocks₁₁ + Wᵀ * P.toBlocks₂₁ + P.toBlocks₁₂ * W + Wᵀ * P.toBlocks₂₂ * W := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks P, transpose_fromRows, transpose_one]
  rw [fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.one_mul, fromCols_mul_fromRows,
    Matrix.mul_one, Matrix.add_mul]
  simp only [Matrix.mul_assoc, add_assoc]

/-- Explicit block expansion of `(fromRows Wᵀ (-1))ᵀ * Q * fromRows Wᵀ (-1)`. -/
theorem transpose_fromRows_transpose_neg_one_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Ring R] (Q : Matrix (m ⊕ n) (m ⊕ n) R) (W : Matrix n m R) :
    (fromRows Wᵀ (-1 : Matrix n n R))ᵀ * Q * fromRows Wᵀ (-1 : Matrix n n R) =
      W * Q.toBlocks₁₁ * Wᵀ - Q.toBlocks₂₁ * Wᵀ - W * Q.toBlocks₁₂ + Q.toBlocks₂₂ := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks Q, transpose_fromRows, transpose_transpose, transpose_neg,
      transpose_one]
  rw [fromCols_mul_fromBlocks, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul,
    fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul]
  simp only [Matrix.mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
  abel

/-- The lower-unitriangular block matrix `fromBlocks 1 0 W 1` is always a unit. -/
theorem isUnit_fromBlocks_one_zero_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (W : Matrix n m R) :
    IsUnit (fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R)) :=
  isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩

/-- The upper-triangular involution `fromBlocks 1 Wᵀ 0 (-1)` is always a unit. -/
theorem isUnit_fromBlocks_one_neg_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (W : Matrix n m R) :
    IsUnit (fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R)) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one.neg⟩

/-- The block matrix `fromBlocks 1 Wᵀ 0 (-1)` is self-inverse. -/
theorem fromBlocks_one_neg_one_mul_self {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring R] (W : Matrix n m R) :
    fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R) *
      fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R) = 1 := by
  simp [fromBlocks_multiply, fromBlocks_one]

/-- Right multiplication of `fromBlocks 1 0 W 1` by the signature matrix `fromBlocks 1 0 0 (-1)`
equals `(fromBlocks 1 Wᵀ 0 (-1))ᵀ`. -/
theorem fromBlocks_one_zero_one_mul_diag_neg {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring R] (W : Matrix n m R) :
    fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R) *
      fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) =
      (fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R))ᵀ := by
  simp [fromBlocks_multiply, fromBlocks_transpose]

/-- Conjugation by the signature matrix `fromBlocks 1 0 0 (-1)` flips the signs of the off-diagonal
blocks while fixing the diagonal blocks. -/
theorem fromBlocks_diag_neg_mul_fromBlocks_mul_diag_neg {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) * fromBlocks A B C D *
      fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) =
      fromBlocks A (-B) (-C) D := by
  simp [fromBlocks_multiply]

private lemma inv_congruence_signature {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {P : Matrix (m ⊕ n) (m ⊕ n) R}
    (hP : IsUnit P) (W : Matrix n m R) :
    let U₁ := fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R)
    let U₂ := fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R)
    let J := fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R)
    (U₁ᵀ * P * U₁) * (J * (U₂ᵀ * P⁻¹ * U₂) * J) = 1 ∧
      (U₂ᵀ * P⁻¹ * U₂) * (J * (U₁ᵀ * P * U₁) * J) = 1 := by
  intro U₁ U₂ J
  have hPU : P * P⁻¹ = 1 := mul_nonsing_inv P (isUnit_iff_isUnit_det P |>.mp hP)
  have hUP : P⁻¹ * P = 1 := nonsing_inv_mul P (isUnit_iff_isUnit_det P |>.mp hP)
  have hU₁J : U₁ * J = U₂ᵀ := fromBlocks_one_zero_one_mul_diag_neg W
  have hU₂Tsq : U₂ᵀ * U₂ᵀ = 1 := by
    rw [← transpose_mul, fromBlocks_one_neg_one_mul_self, transpose_one]
  have hU₁TU₂ : U₁ᵀ * U₂ = J := by
    simp [U₁, U₂, J, fromBlocks_transpose, fromBlocks_multiply]
  have hU₂J : U₂ * J * U₁ᵀ = 1 := by
    calc U₂ * J * U₁ᵀ
        = U₂ * (J * U₁ᵀ) := Matrix.mul_assoc _ _ _
      _ = U₂ * U₂ := by
          congr 1
          have hJ : Jᵀ = J := by simp [J, fromBlocks_transpose]
          rw [← hJ, ← transpose_mul, hU₁J, transpose_transpose]
      _ = 1 := fromBlocks_one_neg_one_mul_self W
  constructor
  · calc (U₁ᵀ * P * U₁) * (J * (U₂ᵀ * P⁻¹ * U₂) * J)
        = U₁ᵀ * P * ((U₁ * J) * U₂ᵀ) * P⁻¹ * U₂ * J := by simp only [Matrix.mul_assoc]
      _ = U₁ᵀ * (P * P⁻¹) * U₂ * J := by
          rw [hU₁J, hU₂Tsq, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U₁ᵀ * U₂) * J := by rw [hPU, Matrix.mul_one, Matrix.mul_assoc]
      _ = J * J := by rw [hU₁TU₂]
      _ = 1 := by simp [J, fromBlocks_multiply, fromBlocks_one]
  · calc (U₂ᵀ * P⁻¹ * U₂) * (J * (U₁ᵀ * P * U₁) * J)
        = U₂ᵀ * P⁻¹ * (U₂ * J * U₁ᵀ) * P * (U₁ * J) := by simp only [Matrix.mul_assoc]
      _ = U₂ᵀ * (P⁻¹ * P) * U₂ᵀ := by
          rw [hU₂J, Matrix.mul_one, hU₁J]
          simp only [Matrix.mul_assoc]
      _ = U₂ᵀ * U₂ᵀ := by rw [hUP, Matrix.mul_one]
      _ = 1 := hU₂Tsq

/-- For invertible `P : Matrix (m ⊕ n) (m ⊕ n) R`, the inverse of the primal congruence
`U₁ᵀ * P * U₁` (where `U₁ = fromBlocks 1 0 W 1`) equals the signature-conjugated dual congruence
`J * (U₂ᵀ * P⁻¹ * U₂) * J` (where `U₂ = fromBlocks 1 Wᵀ 0 (-1)` and `J = fromBlocks 1 0 0 (-1)`).
-/
theorem inv_transpose_fromBlocks_one_zero_one_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {P : Matrix (m ⊕ n) (m ⊕ n) R}
    (hP : IsUnit P) (W : Matrix n m R) :
    ((fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R))ᵀ * P *
      fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R))⁻¹ =
      fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) *
        ((fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R))ᵀ * P⁻¹ *
          fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R)) *
        fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) :=
  Matrix.inv_eq_right_inv (inv_congruence_signature hP W).1

/-- For invertible `P : Matrix (m ⊕ n) (m ⊕ n) R`, the inverse of the dual congruence
`U₂ᵀ * P⁻¹ * U₂` (where `U₂ = fromBlocks 1 Wᵀ 0 (-1)`) equals the signature-conjugated primal
congruence `J * (U₁ᵀ * P * U₁) * J` (where `U₁ = fromBlocks 1 0 W 1` and
`J = fromBlocks 1 0 0 (-1)`). -/
theorem inv_transpose_fromBlocks_one_neg_one_mul_inv_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {P : Matrix (m ⊕ n) (m ⊕ n) R}
    (hP : IsUnit P) (W : Matrix n m R) :
    ((fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R))ᵀ * P⁻¹ *
      fromBlocks (1 : Matrix m m R) Wᵀ 0 (-1 : Matrix n n R))⁻¹ =
      fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) *
        ((fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R))ᵀ * P *
          fromBlocks (1 : Matrix m m R) 0 W (1 : Matrix n n R)) *
        fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R) :=
  Matrix.inv_eq_right_inv (inv_congruence_signature hP W).2

end CongruenceHelpers

/-! ### Scherer's Primal-Dual Matrix Inequality Dualization Lemma -/

section SchererDualization

private lemma nonsing_inv_neg {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix l l ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)]

private lemma isUnit_and_inv_blocks_of_symm_posDef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {X : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hX : X.IsSymm)
    (h1 : (-X.toBlocks₁₁).PosDef) (h2 : X.toBlocks₂₂.PosDef) :
    IsUnit X ∧ (-(X⁻¹).toBlocks₁₁).PosDef ∧ (X⁻¹).toBlocks₂₂.PosDef := by
  let A := X.toBlocks₁₁
  let B := X.toBlocks₁₂
  let D := X.toBlocks₂₂
  have hX_blk : X = fromBlocks A B Bᵀ D := by
    have h21 : X.toBlocks₂₁ = Bᵀ := by
      have ht : Xᵀ.toBlocks₂₁ = X.toBlocks₁₂ᵀ := by
        ext i j; rfl
      rw [← ht, hX.eq]
    rw [← fromBlocks_toBlocks X, h21]
  have hAu : IsUnit A := by simpa using h1.isUnit.neg
  have hDu : IsUnit D := h2.isUnit
  have hS1_pos : (D - Bᵀ * A⁻¹ * B).PosDef := by
    have heq : D - Bᵀ * A⁻¹ * B = D + Bᵀ * (-A)⁻¹ * B := by
      rw [nonsing_inv_neg hAu, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    rw [heq]
    have hB_psd : (Bᵀ * (-A)⁻¹ * B).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        h1.inv.posSemidef.conjTranspose_mul_mul_same B
    exact h2.add_posSemidef hB_psd
  have hS2_neg_pos : (-(A - B * D⁻¹ * Bᵀ)).PosDef := by
    have heq : -(A - B * D⁻¹ * Bᵀ) = (-A) + B * D⁻¹ * Bᵀ := by
      rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [heq]
    have hB_psd : (B * D⁻¹ * Bᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        h2.inv.posSemidef.mul_mul_conjTranspose_same B
    exact h1.add_posSemidef hB_psd
  have hS2u : IsUnit (A - B * D⁻¹ * Bᵀ) := by simpa using hS2_neg_pos.isUnit.neg
  have hXu : IsUnit X := by
    cases hDu.nonempty_invertible
    rw [hX_blk, isUnit_fromBlocks_iff_of_invertible₂₂, invOf_eq_nonsing_inv]
    exact hS2u
  have hXdet : IsUnit (fromBlocks A B Bᵀ D).det := (isUnit_iff_isUnit_det _).mp (hX_blk ▸ hXu)
  refine ⟨hXu, ?_, ?_⟩
  · have hinv22 := inv_fromBlocks₂₂_eq hXdet ((isUnit_iff_isUnit_det D).mp hDu)
    rw [← hX_blk] at hinv22
    rw [hinv22, toBlocks_fromBlocks₁₁, ← nonsing_inv_neg hS2u]
    exact hS2_neg_pos.inv
  · have hinv11 := inv_fromBlocks₁₁_eq hXdet ((isUnit_iff_isUnit_det A).mp hAu)
    rw [← hX_blk] at hinv11
    rw [hinv11, toBlocks_fromBlocks₂₂]
    exact hS1_pos.inv

private lemma primal_congruence_blocks {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix (m ⊕ n) (m ⊕ n) ℝ) (W : Matrix n m ℝ) :
    let U₁ := fromBlocks (1 : Matrix m m ℝ) 0 W (1 : Matrix n n ℝ)
    (U₁ᵀ * P * U₁).toBlocks₁₁ =
        (fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W ∧
      (U₁ᵀ * P * U₁).toBlocks₂₂ =
        (fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
          fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ) := by
  intro U₁
  have hU₁_cols :
      U₁ = fromCols (fromRows (1 : Matrix m m ℝ) W)
        (fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)) :=
    (fromCols_fromRows_eq_fromBlocks 1 0 W 1).symm
  rw [hU₁_cols, transpose_fromCols_mul_mul_fromCols, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  exact ⟨rfl, rfl⟩

private lemma dual_congruence_blocks {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Q : Matrix (m ⊕ n) (m ⊕ n) ℝ) (W : Matrix n m ℝ) :
    let U₂ := fromBlocks (1 : Matrix m m ℝ) Wᵀ 0 (-1 : Matrix n n ℝ)
    (U₂ᵀ * Q * U₂).toBlocks₁₁ =
        (fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * Q *
          fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ) ∧
      (U₂ᵀ * Q * U₂).toBlocks₂₂ =
        (fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * Q * fromRows Wᵀ (-1 : Matrix n n ℝ) := by
  intro U₂
  have hU₂_cols :
      U₂ = fromCols (fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))
        (fromRows Wᵀ (-1 : Matrix n n ℝ)) :=
    (fromCols_fromRows_eq_fromBlocks 1 Wᵀ 0 (-1)).symm
  rw [hU₂_cols, transpose_fromCols_mul_mul_fromCols, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  exact ⟨rfl, rfl⟩

private lemma isUnit_of_isUnit_conj {l : Type*} [Fintype l] [DecidableEq l]
    {U P : Matrix l l ℝ} (hU : IsUnit U) (h : IsUnit (Uᵀ * P * U)) : IsUnit P := by
  have hUT : IsUnit Uᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hU
  obtain ⟨u, hu⟩ := hU
  obtain ⟨ut, hut⟩ := hUT
  obtain ⟨m, hm⟩ := h
  have hP : P = ((ut⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) * (m : Matrix l l ℝ) *
      ((u⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) := by
    have hmul : ((ut⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) * (Uᵀ * P * U) *
        ((u⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) = P := by
      rw [← hut, ← hu]
      calc ((ut⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) *
            ((ut : Matrix l l ℝ) * P * (u : Matrix l l ℝ)) *
            ((u⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ)
          = (((ut⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ) * (ut : Matrix l l ℝ)) * P *
              ((u : Matrix l l ℝ) * ((u⁻¹ : (Matrix l l ℝ)ˣ) : Matrix l l ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = P := by
            rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel,
              Units.val_one, Matrix.one_mul, Matrix.mul_one]
    rw [hm, hmul]
  rw [hP]
  exact ((Units.isUnit _).mul (Units.isUnit _)).mul (Units.isUnit _)

/-- **Primal invertibility in Scherer's Dualization Lemma**: if `P : Matrix (m ⊕ n) (m ⊕ n) ℝ` is
symmetric and satisfies the primal matrix inequalities `-((1, W)ᵀ P (1, W)) ≻ 0` and
`(0, 1)ᵀ P (0, 1) ≻ 0`, then `P` is invertible (`IsUnit P`). -/
theorem isUnit_of_primal_dualization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hP : P.IsSymm)
    {W : Matrix n m ℝ}
    (h1 : (-((fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W)).PosDef)
    (h2 : ((fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
      fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)).PosDef) :
    IsUnit P := by
  let U₁ := fromBlocks (1 : Matrix m m ℝ) 0 W (1 : Matrix n n ℝ)
  let M := U₁ᵀ * P * U₁
  have hMsymm : M.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, ← Matrix.mul_assoc]
  obtain ⟨hb1, hb2⟩ := primal_congruence_blocks P W
  have h1' : (-M.toBlocks₁₁).PosDef := by dsimp only [M]; rw [hb1]; exact h1
  have h2' : M.toBlocks₂₂.PosDef := by dsimp only [M]; rw [hb2]; exact h2
  have hMu : IsUnit M := (isUnit_and_inv_blocks_of_symm_posDef hMsymm h1' h2').1
  exact isUnit_of_isUnit_conj (isUnit_fromBlocks_one_zero_one W) hMu

/-- **Dual invertibility in Scherer's Dualization Lemma**: if `P : Matrix (m ⊕ n) (m ⊕ n) ℝ`
satisfies the dual matrix inequalities `(Wᵀ, -1)ᵀ P⁻¹ (Wᵀ, -1) ≻ 0` and
`-(1, 0)ᵀ P⁻¹ (1, 0) ≻ 0`, then `P` is invertible (`IsUnit P`). Handles both empty and nonempty
index types `m`, `n`. -/
theorem isUnit_of_dual_dualization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} {W : Matrix n m ℝ}
    (h1 : ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ *
      fromRows Wᵀ (-1 : Matrix n n ℝ)).PosDef)
    (h2 : (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
      fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef) :
    IsUnit P := by
  by_cases hPu : IsUnit P
  · exact hPu
  · have hPinv0 : P⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit P (mt (isUnit_iff_isUnit_det P).mpr hPu)
    rcases isEmpty_or_nonempty m with _ | hm
    · rcases isEmpty_or_nonempty n with _ | hn
      · have hP1 : P = 1 := by
          ext (i | j)
          · exact isEmptyElim i
          · exact isEmptyElim j
        rw [hP1]
        exact isUnit_one
      · cases hn with
        | intro j₀ =>
          have hzero :
              ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ *
                fromRows Wᵀ (-1 : Matrix n n ℝ)) = 0 := by
            rw [hPinv0, Matrix.mul_zero, Matrix.zero_mul]
          rw [hzero] at h1
          exact False.elim (lt_irrefl (0 : ℝ) (h1.diag_pos (i := j₀)))
    · cases hm with
      | intro i₀ =>
        have hzero :
            (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
              fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))) = 0 := by
          rw [hPinv0, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
        rw [hzero] at h2
        exact False.elim (lt_irrefl (0 : ℝ) (h2.diag_pos (i := i₀)))

/-- **Scherer's Primal-Dual Matrix Inequality Dualization Lemma (invertible symmetric case)**:
for symmetric invertible `P : Matrix (m ⊕ n) (m ⊕ n) ℝ` and `W : Matrix n m ℝ`,
`-((1, W)ᵀ P (1, W)) ≻ 0 ∧ (0, 1)ᵀ P (0, 1) ≻ 0 ↔
  (Wᵀ, -1)ᵀ P⁻¹ (Wᵀ, -1) ≻ 0 ∧ -((1, 0)ᵀ P⁻¹ (1, 0)) ≻ 0`. -/
theorem scherer_dualization_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hP : P.IsSymm)
    (hPu : IsUnit P) (W : Matrix n m ℝ) :
    (-((fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W)).PosDef ∧
      ((fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
        fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)).PosDef ↔
    ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ * fromRows Wᵀ (-1 : Matrix n n ℝ)).PosDef ∧
      (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
        fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef := by
  let U₁ := fromBlocks (1 : Matrix m m ℝ) 0 W (1 : Matrix n n ℝ)
  let U₂ := fromBlocks (1 : Matrix m m ℝ) Wᵀ 0 (-1 : Matrix n n ℝ)
  let J := fromBlocks (1 : Matrix m m ℝ) 0 0 (-1 : Matrix n n ℝ)
  let M := U₁ᵀ * P * U₁
  let N := U₂ᵀ * P⁻¹ * U₂
  have hPinv_symm : P⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hP.eq]
  have hMsymm : M.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, ← Matrix.mul_assoc]
  have hNsymm : N.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hPinv_symm.eq,
      ← Matrix.mul_assoc]
  obtain ⟨hp1, hp2⟩ := primal_congruence_blocks P W
  obtain ⟨hd1, hd2⟩ := dual_congruence_blocks P⁻¹ W
  have hMinv : M⁻¹ = fromBlocks N.toBlocks₁₁ (-N.toBlocks₁₂) (-N.toBlocks₂₁) N.toBlocks₂₂ := by
    have h1 := inv_transpose_fromBlocks_one_zero_one_mul_mul hPu W
    have hJ : J * N * J = fromBlocks N.toBlocks₁₁ (-N.toBlocks₁₂) (-N.toBlocks₂₁) N.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks N]
      exact fromBlocks_diag_neg_mul_fromBlocks_mul_diag_neg _ _ _ _
    exact h1.trans hJ
  have hNinv : N⁻¹ = fromBlocks M.toBlocks₁₁ (-M.toBlocks₁₂) (-M.toBlocks₂₁) M.toBlocks₂₂ := by
    have h1 := inv_transpose_fromBlocks_one_neg_one_mul_inv_mul hPu W
    have hJ : J * M * J = fromBlocks M.toBlocks₁₁ (-M.toBlocks₁₂) (-M.toBlocks₂₁) M.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks M]
      exact fromBlocks_diag_neg_mul_fromBlocks_mul_diag_neg _ _ _ _
    exact h1.trans hJ
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (-M.toBlocks₁₁).PosDef := by dsimp only [M]; rw [hp1]; exact h1
    have h2' : M.toBlocks₂₂.PosDef := by dsimp only [M]; rw [hp2]; exact h2
    obtain ⟨-, hinv1, hinv2⟩ := isUnit_and_inv_blocks_of_symm_posDef hMsymm h1' h2'
    rw [hMinv, toBlocks_fromBlocks₁₁] at hinv1
    rw [hMinv, toBlocks_fromBlocks₂₂] at hinv2
    refine ⟨?_, ?_⟩
    · dsimp only [N] at hinv2; rw [hd2] at hinv2; exact hinv2
    · dsimp only [N] at hinv1; rw [hd1] at hinv1; exact hinv1
  · rintro ⟨h1, h2⟩
    have h1' : N.toBlocks₂₂.PosDef := by dsimp only [N]; rw [hd2]; exact h1
    have h2' : (-N.toBlocks₁₁).PosDef := by dsimp only [N]; rw [hd1]; exact h2
    obtain ⟨-, hinv1, hinv2⟩ := isUnit_and_inv_blocks_of_symm_posDef hNsymm h2' h1'
    rw [hNinv, toBlocks_fromBlocks₁₁] at hinv1
    rw [hNinv, toBlocks_fromBlocks₂₂] at hinv2
    refine ⟨?_, ?_⟩
    · dsimp only [M] at hinv1; rw [hp1] at hinv1; exact hinv1
    · dsimp only [M] at hinv2; rw [hp2] at hinv2; exact hinv2

/-- **Scherer's Primal-Dual Matrix Inequality Dualization Lemma (unconditional symmetric
version)**: for any symmetric `P : Matrix (m ⊕ n) (m ⊕ n) ℝ` and `W : Matrix n m ℝ`,
`-((1, W)ᵀ P (1, W)) ≻ 0 ∧ (0, 1)ᵀ P (0, 1) ≻ 0 ↔
  (Wᵀ, -1)ᵀ P⁻¹ (Wᵀ, -1) ≻ 0 ∧ -((1, 0)ᵀ P⁻¹ (1, 0)) ≻ 0`. -/
theorem scherer_dualization_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hP : P.IsSymm)
    (W : Matrix n m ℝ) :
    (-((fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W)).PosDef ∧
      ((fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
        fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)).PosDef ↔
    ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ * fromRows Wᵀ (-1 : Matrix n n ℝ)).PosDef ∧
      (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
        fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef := by
  by_cases hPu : IsUnit P
  · exact scherer_dualization_of_isUnit hP hPu W
  · constructor
    · rintro ⟨h1, h2⟩
      exact False.elim (hPu (isUnit_of_primal_dualization hP h1 h2))
    · rintro ⟨h1, h2⟩
      exact False.elim (hPu (isUnit_of_dual_dualization h1 h2))

/-- **Scherer's Dualization Lemma (block-extraction form)**: for symmetric
`P : Matrix (m ⊕ n) (m ⊕ n) ℝ` and `W : Matrix n m ℝ`,
`-((1, W)ᵀ P (1, W)) ≻ 0 ∧ P.toBlocks₂₂ ≻ 0 ↔
  (Wᵀ, -1)ᵀ P⁻¹ (Wᵀ, -1) ≻ 0 ∧ -((P⁻¹).toBlocks₁₁) ≻ 0`. -/
theorem scherer_dualization_toBlocks_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hP : P.IsSymm)
    (W : Matrix n m ℝ) :
    (-((fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W)).PosDef ∧
      P.toBlocks₂₂.PosDef ↔
    ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ * fromRows Wᵀ (-1 : Matrix n n ℝ)).PosDef ∧
      (-(P⁻¹).toBlocks₁₁).PosDef := by
  simpa only [transpose_fromRows_zero_one_mul_mul, transpose_fromRows_one_zero_mul_mul] using
    scherer_dualization_iff hP W

end SchererDualization

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 1 ⊕ Fin 1` -/

section Witnesses

/-- Nontrivial indefinite symmetric witness on `Fin 1 ⊕ Fin 1` for Scherer's Dualization Lemma:
taking `P = fromBlocks (-1) 2 2 1` and `W = -1`, `P` is symmetric and indefinite
(`¬ P.PosSemidef ∧ ¬ (-P).PosSemidef`) while satisfying both the primal and dual strict matrix
inequalities simultaneously. -/
theorem exists_scherer_dualization_witness_fin_one_sum :
    ∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      P.IsSymm ∧ ¬ P.PosSemidef ∧ ¬ (-P).PosSemidef ∧
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)ᵀ * P *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)).PosDef ∧
      ((fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P *
        fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      ((fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P⁻¹ *
        fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P⁻¹ *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks (-1) 2 2 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hP_symm : P.IsSymm := by
    rw [IsSymm, fromBlocks_transpose]
    simp [P]
  have hnot_psd : ¬ P.PosSemidef := by
    intro h
    have hd := h.diag_nonneg (i := Sum.inl 0)
    simp [P] at hd
    linarith
  have hnot_nsd : ¬ (-P).PosSemidef := by
    intro h
    have hd := h.diag_nonneg (i := Sum.inr 0)
    simp [P] at hd
    linarith
  have hp1 :
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)ᵀ * P *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)).PosDef := by
    rw [posDef_fin_one_iff]
    simp [P, W, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.ofNat_apply]
    norm_num
  have hp2 :
      ((fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P *
        fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    rw [transpose_fromRows_zero_one_mul_mul, posDef_fin_one_iff]
    simp [P]
  obtain ⟨hd1, hd2⟩ := (scherer_dualization_iff hP_symm W).mp ⟨hp1, hp2⟩
  exact ⟨P, W, hP_symm, hnot_psd, hnot_nsd, hp1, hp2, hd1, hd2⟩

/-- Sharpness witness on `Fin 1 ⊕ Fin 1` showing that omitting `P.toBlocks₂₂.PosDef` (or
dually `(-(P⁻¹).toBlocks₁₁).PosDef`) breaks Scherer's dualization: for `P = fromBlocks (-1) 1 1 0`
and `W = 0`, `P` is symmetric and invertible and satisfies `-((1, W)ᵀ P (1, W)) ≻ 0` and
`(Wᵀ, -1)ᵀ P⁻¹ (Wᵀ, -1) ≻ 0`, yet both `P.toBlocks₂₂.PosDef` and `(-(P⁻¹).toBlocks₁₁).PosDef`
fail. -/
theorem exists_scherer_dualization_sharpness_toBlocks₂₂_fin_one_sum :
    ∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      P.IsSymm ∧ IsUnit P ∧
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)ᵀ * P *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)).PosDef ∧
      ((fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P⁻¹ *
        fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      ¬ P.toBlocks₂₂.PosDef ∧ ¬ (-(P⁻¹).toBlocks₁₁).PosDef := by
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks (-1) 1 1 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 1 1 1
  have hP_symm : P.IsSymm := by
    rw [IsSymm, fromBlocks_transpose]
    simp [P]
  have hPQ : P * Q = 1 := by
    simp only [P, Q, fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hQP : Q * P = 1 := by
    simp only [P, Q, fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  refine ⟨P, W, hP_symm, hPu, ?_, ?_, ?_, ?_⟩
  · rw [posDef_fin_one_iff]
    simp [P, W, transpose_fromRows_one_zero_mul_mul]
  · rw [hPinv, posDef_fin_one_iff]
    simp [Q, W, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · intro h
    have hd := h.diag_pos (i := 0)
    simp [P] at hd
  · intro h
    have hd := h.diag_pos (i := 0)
    simp [hPinv, Q] at hd

/-- Sharpness witness on `Fin 1 ⊕ Fin 1` showing that symmetry `P.IsSymm` cannot be dropped from
`Matrix.isUnit_of_primal_dualization` or `Matrix.scherer_dualization_iff`: the non-symmetric
matrix `P = fromBlocks (-1) 1 (-1) 1` with `W = 0` satisfies both primal strict inequalities
while failing `P.IsSymm`, `IsUnit P`, and both dual inequalities. -/
theorem exists_scherer_dualization_not_isSymm_sharpness_fin_one_sum :
    ∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      ¬ P.IsSymm ∧ ¬ IsUnit P ∧
      (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)ᵀ * P *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) W)).PosDef ∧
      ((fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P *
        fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      ¬ ((fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P⁻¹ *
        fromRows Wᵀ (-1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      ¬ (-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * P⁻¹ *
        fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks (-1) 1 (-1) 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hnot_symm : ¬ P.IsSymm := by
    intro h
    have h12 : P (Sum.inl 0) (Sum.inr 0) = P (Sum.inr 0) (Sum.inl 0) := by
      simpa using congrFun (congrFun h.eq (Sum.inr 0)) (Sum.inl 0)
    simp [P] at h12
    linarith
  have hnot_unit : ¬ IsUnit P := by
    intro hu
    have hv : P *ᵥ (Sum.elim 1 1) = 0 := by
      ext (i | i) <;> fin_cases i <;> simp [P, mulVec, dotProduct]
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have h0 : Sum.elim (1 : Fin 1 → ℝ) 1 = 0 := hinj (hv.trans (mulVec_zero P).symm)
    have hval := congrFun h0 (Sum.inl 0)
    simp at hval
  have hPinv0 : P⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit P (mt (isUnit_iff_isUnit_det P).mpr hnot_unit)
  refine ⟨P, W, hnot_symm, hnot_unit, ?_, ?_, ?_, ?_⟩
  · rw [posDef_fin_one_iff]
    simp [P, W, transpose_fromRows_one_zero_mul_mul]
  · rw [transpose_fromRows_zero_one_mul_mul, posDef_fin_one_iff]
    simp [P]
  · intro h
    rw [hPinv0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact lt_irrefl (0 : ℝ) (h.diag_pos (i := 0))
  · intro h
    rw [hPinv0, Matrix.mul_zero, Matrix.zero_mul, neg_zero] at h
    exact lt_irrefl (0 : ℝ) (h.diag_pos (i := 0))

end Witnesses

end Matrix
