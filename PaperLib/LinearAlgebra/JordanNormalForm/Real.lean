/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Real Jordan Normal Form Blocks and Normal Matrices

Reusable algebraic and spectral infrastructure for real Jordan blocks and real Jordan normal
matrices:

1. **Real `2 × 2` rotation-scaling blocks** `Matrix.complexRealRotationBlock α β` representing the
   action of `α + i β` on `ℝ²` via `[[α, -β], [β, α]]`: entrywise evaluation, `0`/`1`/addition/
   negation/subtraction/scalar-multiplication/multiplication laws, commutativity over commutative
   rings, trace `2 * α`, determinant `α ^ 2 + β ^ 2`, and invertibility over fields when
   `α ^ 2 + β ^ 2 ≠ 0`.
2. **Complex-conjugate-pair real Jordan blocks** `Matrix.complexRealJordanBlock r α β` of size
   `(2 * r) × (2 * r)`: block upper-bidiagonal matrix with `2 × 2` diagonal blocks
   `Matrix.complexRealRotationBlock α β` and `2 × 2` superdiagonal identity blocks `I₂`, including
   entrywise evaluation and `r = 1` reindexing.
3. **Real Jordan normal matrices** `Matrix.realJordanNormalMatrix r lam s α β hsum`: flattened
   block-diagonal matrix combining `p_r` upper Jordan blocks `Matrix.upperJordanBlock (r i) (lam i)`
   and `p_c` complex-pair real Jordan blocks `Matrix.complexRealJordanBlock (s j) (α j) (β j)`,
   including blockwise evaluation, pure-real (`p_c = 0`) and single-complex-block (`p_r = 0,
   p_c = 1`) reductions, and similarity invariance under independent permutations of the real and
   complex-pair blocks.
4. **Non-vacuity and sharpness witnesses on `Fin 2` over `ℝ`**: the `90°` rotation matrix
   `Matrix.complexRealRotationBlock 0 1` has no real eigenvalues, is not similar to `1`, equals
   `Matrix.complexRealJordanBlock 1 0 1` up to reindexing, and admits a `p_r = 0, p_c = 1` real
   Jordan normal form.

## Main declarations

* `Matrix.complexRealRotationBlock`, `Matrix.complexRealRotationBlock_def`,
  `Matrix.complexRealRotationBlock_apply`, `Matrix.complexRealRotationBlock_zero`,
  `Matrix.complexRealRotationBlock_one_zero`, `Matrix.complexRealRotationBlock_add`,
  `Matrix.complexRealRotationBlock_neg`, `Matrix.complexRealRotationBlock_sub`,
  `Matrix.complexRealRotationBlock_smul`, `Matrix.complexRealRotationBlock_mul`,
  `Matrix.commute_complexRealRotationBlock`, `Matrix.trace_complexRealRotationBlock`,
  `Matrix.det_complexRealRotationBlock`, `Matrix.isUnit_complexRealRotationBlock_of_ne_zero`.
* `Matrix.complexRealJordanBlock`, `Matrix.complexRealJordanBlock_def`,
  `Matrix.complexRealJordanBlock_apply`, `Matrix.complexRealJordanBlock_apply_diag_block`,
  `Matrix.complexRealJordanBlock_apply_superdiag_block`,
  `Matrix.complexRealJordanBlock_apply_of_ne`, `Matrix.complexRealJordanBlock_one`,
  `Matrix.isSimilar_complexRealJordanBlock_one`.
* `Matrix.realJordanNormalMatrix`, `Matrix.realJordanNormalMatrix_def`,
  `Matrix.realJordanNormalMatrix_apply_real`, `Matrix.realJordanNormalMatrix_apply_complex`,
  `Matrix.realJordanNormalMatrix_apply_real_complex`,
  `Matrix.realJordanNormalMatrix_apply_complex_real`,
  `Matrix.realJordanNormalMatrix_p_c_zero`, `Matrix.realJordanNormalMatrix_p_r_zero_p_c_one`,
  `Matrix.isSimilar_realJordanNormalMatrix_equiv`.
* `Matrix.not_hasEigenvalue_complexRealRotationBlock_zero_one`,
  `Matrix.not_isSimilar_complexRealRotationBlock_zero_one_one`.

## References

* Balázs Szegedy, Domonkos Czifra, Péter Kőrösi-Szabó, *Dynamic Memory Based Adaptive
  Optimization*, arXiv:2402.15262 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-! ### 1. Real `2 × 2` rotation-scaling blocks -/

section ComplexRealRotationBlock

section Neg

variable {R : Type*} [Neg R]

/-- The `2 × 2` real matrix block `[[α, -β], [β, α]]` representing multiplication by `α + i β`
on `ℝ²`. -/
@[expose] def complexRealRotationBlock (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then α else if i = 0 then -β else β

/-- Definitional expansion of `Matrix.complexRealRotationBlock`. -/
theorem complexRealRotationBlock_def (α β : R) :
    complexRealRotationBlock α β =
      Matrix.of fun i j ↦ if i = j then α else if i = 0 then -β else β :=
  rfl

/-- Entrywise evaluation of `Matrix.complexRealRotationBlock`. -/
@[simp, grind =]
theorem complexRealRotationBlock_apply (α β : R) (i j : Fin 2) :
    complexRealRotationBlock α β i j = if i = j then α else if i = 0 then -β else β :=
  rfl

/-- The `(0, 0)` entry of `Matrix.complexRealRotationBlock α β` is `α`. -/
theorem complexRealRotationBlock_apply_zero_zero (α β : R) :
    complexRealRotationBlock α β 0 0 = α :=
  rfl

/-- The `(0, 1)` entry of `Matrix.complexRealRotationBlock α β` is `-β`. -/
theorem complexRealRotationBlock_apply_zero_one (α β : R) :
    complexRealRotationBlock α β 0 1 = -β :=
  rfl

/-- The `(1, 0)` entry of `Matrix.complexRealRotationBlock α β` is `β`. -/
theorem complexRealRotationBlock_apply_one_zero (α β : R) :
    complexRealRotationBlock α β 1 0 = β :=
  rfl

/-- The `(1, 1)` entry of `Matrix.complexRealRotationBlock α β` is `α`. -/
theorem complexRealRotationBlock_apply_one_one (α β : R) :
    complexRealRotationBlock α β 1 1 = α :=
  rfl

end Neg

section AddGroup

variable {R : Type*} [AddGroup R]

/-- `Matrix.complexRealRotationBlock 0 0` is the zero matrix. -/
@[simp]
theorem complexRealRotationBlock_zero :
    complexRealRotationBlock (0 : R) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Negation of `Matrix.complexRealRotationBlock`. -/
theorem complexRealRotationBlock_neg (α β : R) :
    -complexRealRotationBlock α β = complexRealRotationBlock (-α) (-β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end AddGroup

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

/-- Addition of `Matrix.complexRealRotationBlock` matrices adds their parameters componentwise. -/
theorem complexRealRotationBlock_add (α₁ β₁ α₂ β₂ : R) :
    complexRealRotationBlock α₁ β₁ + complexRealRotationBlock α₂ β₂ =
      complexRealRotationBlock (α₁ + α₂) (β₁ + β₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Subtraction of `Matrix.complexRealRotationBlock` matrices subtracts their parameters
componentwise. -/
theorem complexRealRotationBlock_sub (α₁ β₁ α₂ β₂ : R) :
    complexRealRotationBlock α₁ β₁ - complexRealRotationBlock α₂ β₂ =
      complexRealRotationBlock (α₁ - α₂) (β₁ - β₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

end AddCommGroup

section SMul

variable {S R : Type*} [Ring S] [AddCommGroup R] [Module S R]

/-- Scalar multiplication distributes into `Matrix.complexRealRotationBlock`. -/
theorem complexRealRotationBlock_smul (c : S) (α β : R) :
    c • complexRealRotationBlock α β = complexRealRotationBlock (c • α) (c • β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end SMul

section Ring

variable {R : Type*} [Ring R]

/-- `Matrix.complexRealRotationBlock 1 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem complexRealRotationBlock_one_zero :
    complexRealRotationBlock (1 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of `Matrix.complexRealRotationBlock` matrices follows the complex product rule
`(α₁ + i β₁)(α₂ + i β₂) = (α₁ α₂ - β₁ β₂) + i (α₁ β₂ + β₁ α₂)`. -/
theorem complexRealRotationBlock_mul (α₁ β₁ α₂ β₂ : R) :
    complexRealRotationBlock α₁ β₁ * complexRealRotationBlock α₂ β₂ =
      complexRealRotationBlock (α₁ * α₂ - β₁ * β₂) (α₁ * β₂ + β₁ * α₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The trace of `Matrix.complexRealRotationBlock α β` is `2 * α`. -/
theorem trace_complexRealRotationBlock (α β : R) :
    (complexRealRotationBlock α β).trace = 2 * α := by
  simp [Matrix.trace, two_mul]

/-- First coordinate of `Matrix.complexRealRotationBlock α β *ᵥ u`. -/
theorem complexRealRotationBlock_mulVec_zero (α β : R) (u : Fin 2 → R) :
    (complexRealRotationBlock α β *ᵥ u) 0 = α * u 0 - β * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Second coordinate of `Matrix.complexRealRotationBlock α β *ᵥ u`. -/
theorem complexRealRotationBlock_mulVec_one (α β : R) (u : Fin 2 → R) :
    (complexRealRotationBlock α β *ᵥ u) 1 = β * u 0 + α * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, any two `Matrix.complexRealRotationBlock` matrices commute. -/
theorem commute_complexRealRotationBlock (α₁ β₁ α₂ β₂ : R) :
    Commute (complexRealRotationBlock α₁ β₁) (complexRealRotationBlock α₂ β₂) := by
  rw [Commute, SemiconjBy, complexRealRotationBlock_mul, complexRealRotationBlock_mul]
  congr 1 <;> ring

/-- Over a commutative ring, the determinant of `Matrix.complexRealRotationBlock α β` is
`α ^ 2 + β ^ 2`. -/
theorem det_complexRealRotationBlock (α β : R) :
    (complexRealRotationBlock α β).det = α ^ 2 + β ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [complexRealRotationBlock_apply_zero_zero, complexRealRotationBlock_apply_one_one,
    complexRealRotationBlock_apply_zero_one, complexRealRotationBlock_apply_one_zero]
  ring

/-- Conjugation product
`complexRealRotationBlock α β * complexRealRotationBlock α (-β) = (α ^ 2 + β ^ 2) • 1`. -/
theorem complexRealRotationBlock_mul_conj (α β : R) :
    complexRealRotationBlock α β * complexRealRotationBlock α (-β) =
      (α ^ 2 + β ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [complexRealRotationBlock_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over a commutative ring, `Matrix.complexRealRotationBlock α β` is a unit iff `α ^ 2 + β ^ 2`
is. -/
theorem isUnit_complexRealRotationBlock_iff (α β : R) :
    IsUnit (complexRealRotationBlock α β) ↔ IsUnit (α ^ 2 + β ^ 2) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_complexRealRotationBlock]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, `Matrix.complexRealRotationBlock α β` is invertible whenever
`α ^ 2 + β ^ 2 ≠ 0`. -/
theorem isUnit_complexRealRotationBlock_of_ne_zero {α β : K} (h : α ^ 2 + β ^ 2 ≠ 0) :
    IsUnit (complexRealRotationBlock α β) :=
  (isUnit_complexRealRotationBlock_iff α β).mpr (Ne.isUnit h)

/-- Explicit inverse of `Matrix.complexRealRotationBlock α β` over a field when
`α ^ 2 + β ^ 2 ≠ 0`. -/
theorem inv_complexRealRotationBlock {α β : K} (h : α ^ 2 + β ^ 2 ≠ 0) :
    (complexRealRotationBlock α β)⁻¹ = (α ^ 2 + β ^ 2)⁻¹ • complexRealRotationBlock α (-β) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, complexRealRotationBlock_mul_conj, smul_smul, inv_mul_cancel₀ h, one_smul]

end Field

end ComplexRealRotationBlock

/-! ### 2. Complex-conjugate-pair real Jordan blocks -/

section ComplexRealJordanBlock

variable {R : Type*} [Ring R]

/-- The `(2 * r) × (2 * r)` real Jordan block corresponding to a conjugate pair `α ± i β` of
Jordan chain length `r`: block upper-bidiagonal with `2 × 2` diagonal blocks
`Matrix.complexRealRotationBlock α β` and `2 × 2` superdiagonal identity blocks `I₂`. -/
@[expose] def complexRealJordanBlock (r : ℕ) (α β : R) : Matrix (Fin (2 * r)) (Fin (2 * r)) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) / 2 = (i : ℕ) / 2 then
      complexRealRotationBlock α β ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
    else if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2 then
      1
    else 0

/-- Definitional expansion of `Matrix.complexRealJordanBlock`. -/
theorem complexRealJordanBlock_def (r : ℕ) (α β : R) :
    complexRealJordanBlock r α β =
      Matrix.of fun (i j : Fin (2 * r)) ↦
        if (j : ℕ) / 2 = (i : ℕ) / 2 then
          complexRealRotationBlock α β ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
            ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
        else if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2 then
          1
        else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.complexRealJordanBlock`. -/
@[simp, grind =]
theorem complexRealJordanBlock_apply (r : ℕ) (α β : R) (i j : Fin (2 * r)) :
    complexRealJordanBlock r α β i j =
      if (j : ℕ) / 2 = (i : ℕ) / 2 then
        complexRealRotationBlock α β ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
          ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
      else if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2 then
        1
      else 0 :=
  rfl

/-- Diagonal `2 × 2` blocks of `Matrix.complexRealJordanBlock r α β` equal
`Matrix.complexRealRotationBlock α β`. -/
theorem complexRealJordanBlock_apply_diag_block (r : ℕ) (α β : R) {i j : Fin (2 * r)}
    (h : (j : ℕ) / 2 = (i : ℕ) / 2) :
    complexRealJordanBlock r α β i j =
      complexRealRotationBlock α β ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp [h]

/-- Superdiagonal `2 × 2` blocks of `Matrix.complexRealJordanBlock r α β` equal the `2 × 2`
identity matrix. -/
theorem complexRealJordanBlock_apply_superdiag_block (r : ℕ) (α β : R) {i j : Fin (2 * r)}
    (hdiv : (j : ℕ) / 2 = (i : ℕ) / 2 + 1) (hmod : (j : ℕ) % 2 = (i : ℕ) % 2) :
    complexRealJordanBlock r α β i j = 1 := by
  simp [hdiv, hmod]

/-- Entries of `Matrix.complexRealJordanBlock r α β` outside the `2 × 2` diagonal and first
superdiagonal blocks vanish. -/
theorem complexRealJordanBlock_apply_of_ne (r : ℕ) (α β : R) {i j : Fin (2 * r)}
    (h1 : (j : ℕ) / 2 ≠ (i : ℕ) / 2)
    (h2 : ¬ ((j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2)) :
    complexRealJordanBlock r α β i j = 0 := by
  simp [h1, h2]

/-- A size-`1` (`2 × 2`) complex-pair real Jordan block reindexes directly to
`Matrix.complexRealRotationBlock α β`. -/
theorem complexRealJordanBlock_one (α β : R) :
    (complexRealJordanBlock 1 α β).reindex (finCongr (mul_one 2)) (finCongr (mul_one 2)) =
      complexRealRotationBlock α β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- A size-`1` (`2 × 2`) complex-pair real Jordan block is similar to the reindexed
`Matrix.complexRealRotationBlock α β`. -/
theorem isSimilar_complexRealJordanBlock_one (α β : R) :
    IsSimilar (complexRealJordanBlock 1 α β)
      ((complexRealRotationBlock α β).reindex
        (finCongr (mul_one 2).symm) (finCongr (mul_one 2).symm)) := by
  have h :
      ((complexRealRotationBlock α β).reindex
        (finCongr (mul_one 2).symm) (finCongr (mul_one 2).symm)) =
        complexRealJordanBlock 1 α β := by
    rw [← complexRealJordanBlock_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h]

/-- `Matrix.complexRealJordanBlock r α β` is block upper triangular with respect to
`i ↦ i.1 / 2`. -/
theorem blockTriangular_complexRealJordanBlock (r : ℕ) (α β : R) :
    (complexRealJordanBlock r α β).BlockTriangular
      (fun i : Fin (2 * r) ↦ (⟨i.val / 2, by omega⟩ : Fin r)) := by
  intro i j hij
  have hlt : j.val / 2 < i.val / 2 := hij
  exact complexRealJordanBlock_apply_of_ne r α β (by omega) (by intro h; omega)

end ComplexRealJordanBlock

section ComplexRealJordanBlockCommRing

variable {R : Type*} [CommRing R]

/-- Determinant of `Matrix.complexRealJordanBlock r α β` over a commutative ring:
`(α ^ 2 + β ^ 2) ^ r`. -/
@[simp]
theorem det_complexRealJordanBlock (r : ℕ) (α β : R) :
    (complexRealJordanBlock r α β).det = (α ^ 2 + β ^ 2) ^ r := by
  rw [(blockTriangular_complexRealJordanBlock r α β).det_fintype]
  have hblk (p : Fin r) :
      ((complexRealJordanBlock r α β).toSquareBlock
        (fun i : Fin (2 * r) ↦ (⟨i.val / 2, by omega⟩ : Fin r)) p).det = α ^ 2 + β ^ 2 := by
    let e : Fin 2 ≃ {i : Fin (2 * r) // (⟨i.val / 2, by omega⟩ : Fin r) = p} :=
      { toFun u := ⟨⟨2 * p.val + u.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
        invFun i := ⟨i.val.val % 2, Nat.mod_lt i.val.val (by decide)⟩
        left_inv u := by ext; dsimp; omega
        right_inv i := by
          ext; have hdiv : i.val.val / 2 = p.val := congrArg Fin.val i.property
          dsimp; omega }
    rw [← Matrix.det_reindex_self e.symm]
    have hmat :
        Matrix.reindex e.symm e.symm
          ((complexRealJordanBlock r α β).toSquareBlock
            (fun i : Fin (2 * r) ↦ (⟨i.val / 2, by omega⟩ : Fin r)) p) =
          complexRealRotationBlock α β := by
      ext u v
      simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.submatrix_apply,
        Equiv.symm_symm]
      change complexRealJordanBlock r α β ⟨2 * p.val + u.val, by omega⟩
        ⟨2 * p.val + v.val, by omega⟩ = complexRealRotationBlock α β u v
      have hd : (2 * p.val + v.val) / 2 = (2 * p.val + u.val) / 2 := by omega
      rw [complexRealJordanBlock_apply_diag_block r α β hd]
      congr 1 <;> ext <;> dsimp <;> omega
    rw [hmat, det_complexRealRotationBlock]
  simp [hblk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Over a commutative ring, `Matrix.complexRealJordanBlock r α β` is a unit iff
`(α ^ 2 + β ^ 2) ^ r` is. -/
theorem isUnit_complexRealJordanBlock_iff (r : ℕ) (α β : R) :
    IsUnit (complexRealJordanBlock r α β) ↔ IsUnit ((α ^ 2 + β ^ 2) ^ r) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_complexRealJordanBlock]

end ComplexRealJordanBlockCommRing

/-! ### 3. Flattened real Jordan normal matrices -/

section RealJordanNormalMatrix

variable {R : Type*} [Ring R]

/-- Flattened real Jordan normal matrix combining `p_r` upper Jordan blocks
`Matrix.upperJordanBlock (r i) (lam i)` and `p_c` complex-pair real Jordan blocks
`Matrix.complexRealJordanBlock (s j) (α j) (β j)` along
`finSumFinEquiv.trans (finCongr hsum)`. -/
@[expose] def realJordanNormalMatrix {p_r p_c : ℕ} (r : Fin p_r → ℕ) (lam : Fin p_r → R)
    (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) : Matrix (Fin n) (Fin n) R :=
  let J_r : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) R := jordanNormalMatrix r lam rfl
  let J_c : Matrix (Fin (∑ j, 2 * s j)) (Fin (∑ j, 2 * s j)) R :=
    sigmaBlockDiag (fun j ↦ 2 * s j) rfl (fun j ↦ complexRealJordanBlock (s j) (α j) (β j))
  (Matrix.fromBlocks J_r 0 0 J_c).reindex
    (finSumFinEquiv.trans (finCongr hsum)) (finSumFinEquiv.trans (finCongr hsum))

/-- Definitional expansion of `Matrix.realJordanNormalMatrix`. -/
theorem realJordanNormalMatrix_def {p_r p_c : ℕ} (r : Fin p_r → ℕ) (lam : Fin p_r → R)
    (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) :
    realJordanNormalMatrix r lam s α β hsum =
      let J_r : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) R := jordanNormalMatrix r lam rfl
      let J_c : Matrix (Fin (∑ j, 2 * s j)) (Fin (∑ j, 2 * s j)) R :=
        sigmaBlockDiag (fun j ↦ 2 * s j) rfl (fun j ↦ complexRealJordanBlock (s j) (α j) (β j))
      (Matrix.fromBlocks J_r 0 0 J_c).reindex
        (finSumFinEquiv.trans (finCongr hsum)) (finSumFinEquiv.trans (finCongr hsum)) :=
  rfl

/-- Evaluating `Matrix.realJordanNormalMatrix` on two indices in the real-eigenvalue sector
recovers `Matrix.jordanNormalMatrix r lam rfl`. -/
theorem realJordanNormalMatrix_apply_real {p_r p_c : ℕ} (r : Fin p_r → ℕ) (lam : Fin p_r → R)
    (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) (a b : Fin (∑ i, r i)) :
    realJordanNormalMatrix r lam s α β hsum
        (finCongr hsum (finSumFinEquiv (Sum.inl a)))
        (finCongr hsum (finSumFinEquiv (Sum.inl b))) =
      jordanNormalMatrix r lam rfl a b := by
  rw [realJordanNormalMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have ha : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inl a))) = Sum.inl a :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inl a)
  have hb : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inl b))) = Sum.inl b :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inl b)
  rw [ha, hb, Matrix.fromBlocks_apply₁₁]

/-- Evaluating `Matrix.realJordanNormalMatrix` on two indices in the complex-pair sector
recovers `Matrix.sigmaBlockDiag` of `Matrix.complexRealJordanBlock`. -/
theorem realJordanNormalMatrix_apply_complex {p_r p_c : ℕ} (r : Fin p_r → ℕ) (lam : Fin p_r → R)
    (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) (a b : Fin (∑ j, 2 * s j)) :
    realJordanNormalMatrix r lam s α β hsum
        (finCongr hsum (finSumFinEquiv (Sum.inr a)))
        (finCongr hsum (finSumFinEquiv (Sum.inr b))) =
      sigmaBlockDiag (fun j ↦ 2 * s j) rfl
        (fun j ↦ complexRealJordanBlock (s j) (α j) (β j)) a b := by
  rw [realJordanNormalMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have ha : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inr a))) = Sum.inr a :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inr a)
  have hb : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inr b))) = Sum.inr b :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inr b)
  rw [ha, hb, Matrix.fromBlocks_apply₂₂]

/-- Off-diagonal block entries of `Matrix.realJordanNormalMatrix` between the real and complex
sectors vanish. -/
theorem realJordanNormalMatrix_apply_real_complex {p_r p_c : ℕ} (r : Fin p_r → ℕ)
    (lam : Fin p_r → R) (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) (a : Fin (∑ i, r i)) (b : Fin (∑ j, 2 * s j)) :
    realJordanNormalMatrix r lam s α β hsum
        (finCongr hsum (finSumFinEquiv (Sum.inl a)))
        (finCongr hsum (finSumFinEquiv (Sum.inr b))) = 0 := by
  rw [realJordanNormalMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have ha : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inl a))) = Sum.inl a :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inl a)
  have hb : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inr b))) = Sum.inr b :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inr b)
  rw [ha, hb, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- Off-diagonal block entries of `Matrix.realJordanNormalMatrix` between the complex and real
sectors vanish. -/
theorem realJordanNormalMatrix_apply_complex_real {p_r p_c : ℕ} (r : Fin p_r → ℕ)
    (lam : Fin p_r → R) (s : Fin p_c → ℕ) (α β : Fin p_c → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) (a : Fin (∑ j, 2 * s j)) (b : Fin (∑ i, r i)) :
    realJordanNormalMatrix r lam s α β hsum
        (finCongr hsum (finSumFinEquiv (Sum.inr a)))
        (finCongr hsum (finSumFinEquiv (Sum.inl b))) = 0 := by
  rw [realJordanNormalMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have ha : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inr a))) = Sum.inr a :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inr a)
  have hb : (finSumFinEquiv.trans (finCongr hsum)).symm
      (finCongr hsum (finSumFinEquiv (Sum.inl b))) = Sum.inl b :=
    (finSumFinEquiv.trans (finCongr hsum)).symm_apply_apply (Sum.inl b)
  rw [ha, hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- When `p_c = 0`, `Matrix.realJordanNormalMatrix` reduces to `Matrix.jordanNormalMatrix`. -/
theorem realJordanNormalMatrix_p_c_zero {p_r : ℕ} (r : Fin p_r → ℕ) (lam : Fin p_r → R)
    (s : Fin 0 → ℕ) (α β : Fin 0 → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) :
    realJordanNormalMatrix r lam s α β hsum =
      jordanNormalMatrix r lam (by simpa using hsum) := by
  have hsum' : ∑ i, r i = n := by simpa using hsum
  ext x y
  have hx : x = finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum'.symm x))) := by
    apply Fin.ext
    simp
  have hy : y = finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum'.symm y))) := by
    apply Fin.ext
    simp
  conv_lhs => rw [hx, hy]
  rw [realJordanNormalMatrix_apply_real]
  simp only [jordanNormalMatrix_def, sigmaBlockDiag_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  congr 1

/-- When `p_r = 0` and `p_c = 1`, `Matrix.realJordanNormalMatrix` reduces to a reindex of the
single complex-pair block `Matrix.complexRealJordanBlock (s 0) (α 0) (β 0)`. -/
theorem realJordanNormalMatrix_p_r_zero_p_c_one (r : Fin 0 → ℕ) (lam : Fin 0 → R)
    (s : Fin 1 → ℕ) (α β : Fin 1 → R) {n : ℕ}
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) :
    let h0 : 2 * s 0 = n := by simpa using hsum
    realJordanNormalMatrix r lam s α β hsum =
      (complexRealJordanBlock (s 0) (α 0) (β 0)).reindex (finCongr h0) (finCongr h0) := by
  intro h0
  have hsum' : ∑ j, 2 * s j = n := by simpa using hsum
  ext x y
  have hx : x = finCongr hsum (finSumFinEquiv (Sum.inr (finCongr hsum'.symm x))) := by
    apply Fin.ext
    simp
  have hy : y = finCongr hsum (finSumFinEquiv (Sum.inr (finCongr hsum'.symm y))) := by
    apply Fin.ext
    simp
  conv_lhs => rw [hx, hy]
  rw [realJordanNormalMatrix_apply_complex, sigmaBlockDiag_fin_one, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1

/-- Permuting the real blocks along `e_r` and the complex-pair blocks along `e_c` produces a
similar `Matrix.realJordanNormalMatrix`. -/
theorem isSimilar_realJordanNormalMatrix_equiv {p_r₁ p_r₂ p_c₁ p_c₂ n : ℕ}
    {r₁ : Fin p_r₁ → ℕ} {r₂ : Fin p_r₂ → ℕ} {lam₁ : Fin p_r₁ → R} {lam₂ : Fin p_r₂ → R}
    {s₁ : Fin p_c₁ → ℕ} {s₂ : Fin p_c₂ → ℕ} {α₁ : Fin p_c₁ → R} {α₂ : Fin p_c₂ → R}
    {β₁ : Fin p_c₁ → R} {β₂ : Fin p_c₂ → R}
    (hsum₁ : (∑ i, r₁ i) + (∑ j, 2 * s₁ j) = n)
    (hsum₂ : (∑ i, r₂ i) + (∑ j, 2 * s₂ j) = n)
    (e_r : Fin p_r₁ ≃ Fin p_r₂) (hr : ∀ i, r₂ (e_r i) = r₁ i) (hlam : ∀ i, lam₂ (e_r i) = lam₁ i)
    (e_c : Fin p_c₁ ≃ Fin p_c₂) (hs : ∀ j, s₂ (e_c j) = s₁ j)
    (hα : ∀ j, α₂ (e_c j) = α₁ j) (hβ : ∀ j, β₂ (e_c j) = β₁ j) :
    IsSimilar (realJordanNormalMatrix r₁ lam₁ s₁ α₁ β₁ hsum₁)
      (realJordanNormalMatrix r₂ lam₂ s₂ α₂ β₂ hsum₂) := by
  have hnr : ∑ i, r₁ i = ∑ i, r₂ i := by
    rw [← e_r.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ (hr i).symm
  have hnc : ∑ j, 2 * s₁ j = ∑ j, 2 * s₂ j := by
    rw [← e_c.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (2 * ·) (hs j).symm
  have hsim_r :
      IsSimilar (jordanNormalMatrix r₁ lam₁ rfl)
        ((jordanNormalMatrix r₂ lam₂ rfl).reindex (finCongr hnr.symm) (finCongr hnr.symm)) := by
    have h1 := isSimilar_jordanNormalMatrix_equiv rfl hnr.symm e_r hr hlam
    convert h1 using 1
    ext x y
    simp only [jordanNormalMatrix_def, sigmaBlockDiag_def, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    congr 1
  have hsim_c :
      IsSimilar
        (sigmaBlockDiag (fun j ↦ 2 * s₁ j) rfl
          (fun j ↦ complexRealJordanBlock (s₁ j) (α₁ j) (β₁ j)))
        ((sigmaBlockDiag (fun j ↦ 2 * s₂ j) rfl
          (fun j ↦ complexRealJordanBlock (s₂ j) (α₂ j) (β₂ j))).reindex
          (finCongr hnc.symm) (finCongr hnc.symm)) := by
    have h1 := isSimilar_sigmaBlockDiag_equiv rfl hnc.symm
      (fun j ↦ complexRealJordanBlock (s₁ j) (α₁ j) (β₁ j))
      (fun j ↦ complexRealJordanBlock (s₂ j) (α₂ j) (β₂ j))
      e_c (fun j ↦ congrArg (2 * ·) (hs j)) fun j ↦ ?_
    · convert h1 using 1
      ext x y
      simp only [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
    · ext a b
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have ha : ((finCongr (congrArg (2 * ·) (hs j)) a : ℕ)) = a := finCongr_apply_coe _ _
      have hb : ((finCongr (congrArg (2 * ·) (hs j)) b : ℕ)) = b := finCongr_apply_coe _ _
      simp only [complexRealJordanBlock_apply, finCongr_symm, ha, hb, hα j, hβ j]
  obtain ⟨Pr, hPr⟩ := hsim_r
  obtain ⟨Pc, hPc⟩ := hsim_c
  let σ₁ : Fin (∑ i, r₁ i) ⊕ Fin (∑ j, 2 * s₁ j) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum₁)
  let σ₂ : Fin (∑ i, r₂ i) ⊕ Fin (∑ j, 2 * s₂ j) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum₂)
  let Pval : Matrix (Fin n) (Fin n) R :=
    (Matrix.fromBlocks Pr.val 0 0 Pc.val).reindex σ₁ σ₁
  let Pinv : Matrix (Fin n) (Fin n) R :=
    (Matrix.fromBlocks Pr.inv 0 0 Pc.inv).reindex σ₁ σ₁
  have hvi : Pval * Pinv = 1 := by
    change (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.val 0 0 Pc.val) *
      (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.inv 0 0 Pc.inv) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hiv : Pinv * Pval = 1 := by
    change (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.inv 0 0 Pc.inv) *
      (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.val 0 0 Pc.val) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
  rw [realJordanNormalMatrix_def]
  change (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.val 0 0 Pc.val) *
    (Matrix.reindexRingEquiv R σ₁)
      (Matrix.fromBlocks (jordanNormalMatrix r₁ lam₁ rfl) 0 0
        (sigmaBlockDiag (fun j ↦ 2 * s₁ j) rfl
          (fun j ↦ complexRealJordanBlock (s₁ j) (α₁ j) (β₁ j)))) *
    (Matrix.reindexRingEquiv R σ₁) (Matrix.fromBlocks Pr.inv 0 0 Pc.inv) = _
  rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hPr, hPc]
  change Matrix.reindex σ₁ σ₁ _ = Matrix.reindex σ₂ σ₂ _
  ext x y
  obtain ⟨u, rfl⟩ := σ₂.surjective x
  obtain ⟨v, rfl⟩ := σ₂.surjective y
  let τ : Fin (∑ i, r₁ i) ⊕ Fin (∑ j, 2 * s₁ j) ≃ Fin (∑ i, r₂ i) ⊕ Fin (∑ j, 2 * s₂ j) :=
    Equiv.sumCongr (finCongr hnr) (finCongr hnc)
  have hσ : ∀ w, σ₁.symm (σ₂ w) = τ.symm w := fun w ↦ by
    apply σ₁.injective
    rw [Equiv.apply_symm_apply]
    rcases w with a | b <;> apply Fin.ext <;> simp [σ₁, σ₂, τ, hnr]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hσ u, hσ v, Equiv.symm_apply_apply]
  rcases u with a | b <;> rcases v with c | d <;>
    simp [τ, Matrix.submatrix_apply]

end RealJordanNormalMatrix

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin 2` over `ℝ` -/

section Witnesses

/-- Over `ℝ`, the `90°` rotation matrix `Matrix.complexRealRotationBlock 0 1` has no real
eigenvalues. -/
theorem not_hasEigenvalue_complexRealRotationBlock_zero_one (μ : ℝ) :
    ¬ Module.End.HasEigenvalue (complexRealRotationBlock (0 : ℝ) 1).mulVecLin μ := by
  intro hev
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hev
  obtain ⟨v, hv, hv0⟩ := hev
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexRealRotationBlock_apply_zero_zero,
    complexRealRotationBlock_apply_zero_one, complexRealRotationBlock_apply_one_zero,
    complexRealRotationBlock_apply_one_one, zero_mul, zero_add, neg_mul, one_mul,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hsq : (μ ^ 2 + 1) * v 1 = 0 := by
    calc
      (μ ^ 2 + 1) * v 1 = μ * (μ * v 1) + v 1 := by ring
      _ = μ * (v 0 + 0) + v 1 := by rw [h1]
      _ = 0 := by linarith
  have hpos : 0 < μ ^ 2 + 1 := by positivity
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos.ne'
  have hv0' : v 0 = 0 := by
    rw [hv1, mul_zero, add_zero] at h1
    exact h1
  apply hv0
  ext i
  fin_cases i <;> simp [hv0', hv1]

/-- Over `ℝ`, `Matrix.complexRealRotationBlock 0 1` is not similar to the `2 × 2` identity
matrix. -/
theorem not_isSimilar_complexRealRotationBlock_zero_one_one :
    ¬ IsSimilar (complexRealRotationBlock (0 : ℝ) 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro hsim
  have htr := hsim.trace_eq
  rw [trace_complexRealRotationBlock] at htr
  simp [Matrix.trace] at htr

/-- Explicit non-vacuity witness on `Fin 2` over `ℝ`: `Matrix.complexRealRotationBlock 0 1`
admits a real Jordan normal form with `p_r = 0`, `p_c = 1`, `s = ![1]`, `α = ![0]`, and
`β = ![1]`. -/
private theorem exists_isSimilar_realJordanNormalMatrix_fin_two_witness :
    ∃ (p_r p_c : ℕ) (r : Fin p_r → ℕ) (lam : Fin p_r → ℝ)
      (s : Fin p_c → ℕ) (α β : Fin p_c → ℝ)
      (hsum : (∑ i, r i) + (∑ j, 2 * s j) = 2),
      p_r = 0 ∧ p_c = 1 ∧ (∀ j, 0 < s j) ∧ (∀ j, 0 < β j) ∧
        IsSimilar (complexRealRotationBlock (0 : ℝ) 1)
          (realJordanNormalMatrix r lam s α β hsum) := by
  let r : Fin 0 → ℕ := Fin.elim0
  let lam : Fin 0 → ℝ := Fin.elim0
  let s : Fin 1 → ℕ := fun _ ↦ 1
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let β : Fin 1 → ℝ := fun _ ↦ 1
  have hsum : (∑ i, r i) + (∑ j, 2 * s j) = 2 := by simp [s]
  refine ⟨0, 1, r, lam, s, α, β, hsum, rfl, rfl, fun j ↦ by fin_cases j; exact zero_lt_one,
    fun j ↦ by fin_cases j; exact zero_lt_one, ?_⟩
  rw [realJordanNormalMatrix_p_r_zero_p_c_one]
  dsimp only [s, α, β]
  have hre :
      (complexRealJordanBlock 1 (0 : ℝ) 1).reindex (finCongr (by simp)) (finCongr (by simp)) =
        complexRealRotationBlock (0 : ℝ) 1 := by
    have h1 := complexRealJordanBlock_one (0 : ℝ) 1
    convert h1 using 1
  rw [hre]

end Witnesses

end Matrix
