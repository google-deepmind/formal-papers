/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic

/-!
# Symmetric Reversal Matrices and Symmetric Jordan Factors

This module develops determinant, trace, and real Sylvester inertia formulas for the
anti-diagonal reversal matrix `PaperLib.Matrix.reversal`, together with symmetric Hankel Jordan
factors, $2 \times 2$ and $2\ell \times 2\ell$ real complex-Jordan blocks and their symmetric Hankel
factorizations:

1. **Reversal matrix (`PaperLib.Matrix.reversal`)**: symmetry (`PaperLib.Matrix.isSymm_reversal`),
   trace `(if n % 2 = 1 then 1 else 0)`, and determinant `(-1 : R) ^ (n / 2)`.
2. **Symmetric Jordan factor (`PaperLib.Matrix.symJordanFactor`)**: the symmetric Hankel matrix
   with `lam` on the main anti-diagonal `(i : ℕ) + (j : ℕ) + 1 = n` and `1` on the first
   sub-anti-diagonal `(i : ℕ) + (j : ℕ) = n`, factoring `Matrix.upperJordanBlock n lam =
   reversal n R * symJordanFactor n lam`, with determinant `(reversal n R).det * lam ^ n` and unit
   criterion when `IsUnit lam`.
3. **Real $2 \times 2$ complex block (`PaperLib.Matrix.realComplexBlock`,
   `PaperLib.Matrix.symComplexBlock`)**: the standard real $2 \times 2$ representation
   `!![a, -b; b, a]` of `a + b * I` and its symmetric factor `!![b, a; a, -b]`, satisfying
   `reversal 2 R * symComplexBlock a b = realComplexBlock a b`,
   `(symComplexBlock a b) ^ 2 = (a ^ 2 + b ^ 2) • 1`, determinant `-(a ^ 2 + b ^ 2)`, and trace `0`.
4. **General $2\ell \times 2\ell$ real complex-Jordan block
   (`PaperLib.Matrix.realComplexJordanBlock`, `PaperLib.Matrix.symComplexJordanFactor`)**: block
   upper-triangular $2\ell \times 2\ell$ real Jordan block with
   `PaperLib.Matrix.realComplexBlock a b` on the $\ell$ diagonal $2 \times 2$ blocks and `1` on the
   $2 \times 2$ superdiagonal blocks, its symmetric Hankel factor `symComplexJordanFactor l a b`
   satisfying `reversal (2 * l) R * symComplexJordanFactor l a b = realComplexJordanBlock l a b`,
   determinant `(a ^ 2 + b ^ 2) ^ l` (and `(reversal (2 * l) R).det * (a ^ 2 + b ^ 2) ^ l` for
   the symmetric factor), and trace `0`.
5. **Real inertia indices and signatures**: exact formulas over `ℝ` for `sigPos`, `sigNeg`, and
   `Matrix.signature` of `reversal n ℝ` (`(n + 1) / 2`, `n / 2`, and
   `if n % 2 = 1 then 1 else 0`) and of `symComplexBlock a b` (`1`, `1`, and `0` whenever
   `a ^ 2 + b ^ 2 ≠ 0`).

## Main definitions

* `PaperLib.Matrix.symJordanFactor`: symmetric Hankel Jordan factor of an upper Jordan block.
* `PaperLib.Matrix.realComplexBlock`, `PaperLib.Matrix.symComplexBlock`: real $2 \times 2$ complex
  block and its symmetric Hankel factor.
* `PaperLib.Matrix.realComplexJordanBlock`, `PaperLib.Matrix.symComplexJordanFactor`: real
  $2\ell \times 2\ell$ complex-Jordan block and its symmetric Hankel factor.

## Main results

* `PaperLib.Matrix.isSymm_reversal`, `PaperLib.Matrix.trace_reversal`,
  `PaperLib.Matrix.det_reversal`, `PaperLib.Matrix.det_reversal_two_mul`,
  `PaperLib.Matrix.det_reversal_eq_neg_one_pow_mul`.
* `PaperLib.Matrix.symJordanFactor_apply`, `PaperLib.Matrix.isSymm_symJordanFactor`,
  `PaperLib.Matrix.reversal_mul_symJordanFactor`, `PaperLib.Matrix.symJordanFactor_eq_reversal_mul`,
  `PaperLib.Matrix.det_upperJordanBlock`, `PaperLib.Matrix.det_symJordanFactor`,
  `PaperLib.Matrix.isUnit_upperJordanBlock`, `PaperLib.Matrix.isUnit_symJordanFactor`.
* `PaperLib.Matrix.realComplexBlock_apply`, `PaperLib.Matrix.symComplexBlock_apply`,
  `PaperLib.Matrix.isSymm_symComplexBlock`, `PaperLib.Matrix.reversal_two_mul_symComplexBlock`,
  `PaperLib.Matrix.symComplexBlock_sq`, `PaperLib.Matrix.det_realComplexBlock`,
  `PaperLib.Matrix.det_symComplexBlock`, `PaperLib.Matrix.trace_symComplexBlock`.
* `PaperLib.Matrix.realComplexJordanBlock_apply`, `PaperLib.Matrix.symComplexJordanFactor_apply`,
  `PaperLib.Matrix.isSymm_symComplexJordanFactor`,
  `PaperLib.Matrix.reversal_mul_symComplexJordanFactor`,
  `PaperLib.Matrix.det_realComplexJordanBlock`, `PaperLib.Matrix.det_symComplexJordanFactor`,
  `PaperLib.Matrix.isUnit_realComplexJordanBlock`, `PaperLib.Matrix.isUnit_symComplexJordanFactor`,
  `PaperLib.Matrix.trace_symComplexJordanFactor`.
* `PaperLib.Matrix.sigPos_reversal`, `PaperLib.Matrix.sigNeg_reversal`,
  `PaperLib.Matrix.signature_reversal`, `PaperLib.Matrix.signature_symComplexBlock`,
  `PaperLib.Matrix.sigPos_symComplexBlock`, `PaperLib.Matrix.sigNeg_symComplexBlock`.

## References

* I. Gohberg, P. Lancaster, and L. Rodman, *Indefinite Linear Algebra and Applications*,
  Birkhäuser, 2005, Chapter 12 (DOI `10.1007/b137517`).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 3.4 (DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`).
* Andy Wathen, *On complex eigenvalues of a real nonsymmetric matrix*, arXiv:2503.18501 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix (det_mul transpose_apply isUnit_reversal)

/-! ### 1. Algebraic, trace, and determinant properties of `PaperLib.Matrix.reversal` -/

section Reversal

/-- The reversal matrix `PaperLib.Matrix.reversal n R` is symmetric. -/
theorem isSymm_reversal (n : ℕ) (R : Type*) [Zero R] [One R] :
    (reversal n R).IsSymm :=
  reversal_transpose n R

/-- The trace of `PaperLib.Matrix.reversal n R` is `1` when `n` is odd and `0` when `n` is
even. -/
theorem trace_reversal (n : ℕ) (R : Type*) [AddCommMonoid R] [One R] :
    (reversal n R).trace = if n % 2 = 1 then 1 else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, reversal_apply]
  split_ifs with hodd
  · have hlt : n / 2 < n := by omega
    rw [Finset.sum_eq_single ⟨n / 2, hlt⟩]
    · simp [Fin.ext_iff, Fin.val_rev]; omega
    · intro i _ hi
      have hne : Fin.rev i ≠ i := by
        intro heq
        apply hi
        ext
        have hv := congrArg Fin.val heq
        rw [Fin.val_rev] at hv
        dsimp only
        omega
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro i _
    have hne : Fin.rev i ≠ i := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [Fin.val_rev] at hv
      omega
    simp [hne]

private theorem neg_one_pow_eq_mod_two {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k = (-1 : R) ^ (k % 2) := by
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  simp

/-- The determinant of `PaperLib.Matrix.reversal n R` equals `(-1 : R) ^ (n / 2)`. -/
theorem det_reversal (n : ℕ) (R : Type*) [CommRing R] :
    (reversal n R).det = (-1 : R) ^ (n / 2) := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty]
    simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have hsub :
          (reversal (n + 1) R).submatrix Fin.succ (Fin.last n).succAbove =
            reversal n R := by
        ext i k
        simp only [Matrix.submatrix_apply, reversal_apply, Fin.succAbove_last, Fin.ext_iff,
          Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        split_ifs with h1 h2 <;> first | rfl | omega
      have hent : reversal (n + 1) R 0 (Fin.last n) = 1 := by
        simp [reversal_apply]
      rw [hsub, hent, ih, Fin.val_last, mul_one, ← pow_add,
        neg_one_pow_eq_mod_two (n + n / 2), neg_one_pow_eq_mod_two ((n + 1) / 2)]
      congr 1
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, rfl⟩
      · rw [← two_mul] at hk
        subst hk
        have h1 : (2 * k + (2 * k) / 2) = 3 * k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        rw [h1, h2]
        omega
      · have h1 : (2 * k + 1 + (2 * k + 1) / 2) = 3 * k + 1 := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [h1, h2]
        omega
    · intro j _ hj
      have hent : reversal (n + 1) R 0 j = 0 := by
        simp [reversal_apply, hj.symm]
      rw [hent, mul_zero, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- For even dimension `2 * l`, `(PaperLib.Matrix.reversal (2 * l) R).det = (-1 : R) ^ l`. -/
@[simp]
theorem det_reversal_two_mul (l : ℕ) (R : Type*) [CommRing R] :
    (reversal (2 * l) R).det = (-1 : R) ^ l := by
  rw [det_reversal, Nat.mul_div_cancel_left l (by decide)]

/-- Alternative exponent formula
`(PaperLib.Matrix.reversal n R).det = (-1 : R) ^ (n * (n - 1) / 2)`. -/
theorem det_reversal_eq_neg_one_pow_mul (n : ℕ) (R : Type*) [CommRing R] :
    (reversal n R).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  rw [det_reversal, neg_one_pow_eq_mod_two (n / 2),
    neg_one_pow_eq_mod_two (n * (n - 1) / 2)]
  congr 1
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at hk
    subst hk
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (2 * (m + 1)) / 2 = m + 1 := by omega
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hmul : 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      rw [h1, hsub, hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod,
        show (2 * m + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hmul : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [h1, hsub, hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod,
      show (2 * k + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]

end Reversal

/-! ### 2. Symmetric Hankel Jordan factors -/

section SymJordanFactor

/-- The `n × n` symmetric Hankel Jordan factor with eigenvalue `lam`, having `lam` on the main
anti-diagonal `(i : ℕ) + (j : ℕ) + 1 = n`, `1` on the first sub-anti-diagonal
`(i : ℕ) + (j : ℕ) = n`, and `0` elsewhere. -/
def symJordanFactor (n : ℕ) {R : Type*} [Zero R] [One R] (lam : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) + 1 = n then lam
    else if (i : ℕ) + (j : ℕ) = n then 1
    else 0

/-- Definitional expansion of `PaperLib.Matrix.symJordanFactor`. -/
theorem symJordanFactor_def (n : ℕ) {R : Type*} [Zero R] [One R] (lam : R) :
    symJordanFactor n lam =
      Matrix.of fun (i j : Fin n) ↦
        if (i : ℕ) + (j : ℕ) + 1 = n then lam
        else if (i : ℕ) + (j : ℕ) = n then 1
        else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.symJordanFactor n lam`. -/
@[simp, grind =]
theorem symJordanFactor_apply (n : ℕ) {R : Type*} [Zero R] [One R] (lam : R) (i j : Fin n) :
    symJordanFactor n lam i j =
      if (i : ℕ) + (j : ℕ) + 1 = n then lam
      else if (i : ℕ) + (j : ℕ) = n then 1
      else 0 := by
  rfl

/-- The symmetric Jordan factor `PaperLib.Matrix.symJordanFactor n lam` is symmetric. -/
theorem isSymm_symJordanFactor (n : ℕ) {R : Type*} [Zero R] [One R] (lam : R) :
    (symJordanFactor n lam).IsSymm := by
  ext i j
  simp [add_comm]

/-- Left-multiplying `PaperLib.Matrix.symJordanFactor n lam` by `PaperLib.Matrix.reversal n R`
recovers `Matrix.upperJordanBlock n lam`. -/
theorem reversal_mul_symJordanFactor (n : ℕ) {R : Type*} [Semiring R] (lam : R) :
    reversal n R * symJordanFactor n lam = Matrix.upperJordanBlock n lam := by
  ext i j
  rw [reversal_mul_apply, symJordanFactor_apply, Matrix.upperJordanBlock_apply]
  have hirev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
  have hi : (i : ℕ) < n := i.isLt
  have h1 : (i.rev : ℕ) + (j : ℕ) + 1 = n ↔ i = j := by
    rw [hirev, Fin.ext_iff]
    omega
  have h2 : (i.rev : ℕ) + (j : ℕ) = n ↔ (j : ℕ) = (i : ℕ) + 1 := by
    rw [hirev]
    omega
  simp only [h1, h2]

/-- Factorization `PaperLib.Matrix.symJordanFactor n lam = PaperLib.Matrix.reversal n R *
Matrix.upperJordanBlock n lam`. -/
theorem symJordanFactor_eq_reversal_mul (n : ℕ) {R : Type*} [Semiring R] (lam : R) :
    symJordanFactor n lam = reversal n R * Matrix.upperJordanBlock n lam := by
  rw [← reversal_mul_symJordanFactor, ← mul_assoc, reversal_mul_self, one_mul]

/-- The determinant of `Matrix.upperJordanBlock n lam` is `lam ^ n`. -/
@[simp]
theorem det_upperJordanBlock (n : ℕ) {R : Type*} [CommRing R] (lam : R) :
    (Matrix.upperJordanBlock n lam).det = lam ^ n := by
  rw [Matrix.det_of_isUpperTriangular (Matrix.upperJordanBlock_isUpperTriangular n lam)]
  simp

/-- The determinant of `PaperLib.Matrix.symJordanFactor n lam` equals
`(reversal n R).det * lam ^ n`. -/
theorem det_symJordanFactor (n : ℕ) {R : Type*} [CommRing R] (lam : R) :
    (symJordanFactor n lam).det = (reversal n R).det * lam ^ n := by
  rw [symJordanFactor_eq_reversal_mul, det_mul, det_upperJordanBlock]

/-- Over any ring `R`, `Matrix.upperJordanBlock n lam` is invertible whenever `lam` is a
unit. -/
theorem isUnit_upperJordanBlock (n : ℕ) {R : Type*} [Ring R] {lam : R} (hlam : IsUnit lam) :
    IsUnit (Matrix.upperJordanBlock n lam) := by
  obtain ⟨u, rfl⟩ := hlam
  let D : (Matrix (Fin n) (Fin n) R)ˣ :=
    { val := Matrix.scalar (Fin n) (u : R)
      inv := Matrix.scalar (Fin n) ((u⁻¹ : Rˣ) : R)
      val_inv := by rw [← map_mul, Units.mul_inv, map_one]
      inv_val := by rw [← map_mul, Units.inv_mul, map_one] }
  have hfac :
      Matrix.upperJordanBlock n (u : R) =
        D.val * (1 + ((u⁻¹ : Rˣ) : R) •
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R)) := by
    ext i j
    simp only [D, Matrix.upperJordanBlock_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, TauCeti.superdiagonalShift_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · intro k _ hk
      simp [hk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  rw [hfac]
  exact D.isUnit.mul (PaperLib.Matrix.isUnit_one_add_smul_superdiagonalShift n ((u⁻¹ : Rˣ) : R))

/-- Over any ring `R`, `PaperLib.Matrix.symJordanFactor n lam` is invertible whenever `lam` is a
unit. -/
theorem isUnit_symJordanFactor (n : ℕ) {R : Type*} [Ring R] {lam : R} (hlam : IsUnit lam) :
    IsUnit (symJordanFactor n lam) := by
  rw [symJordanFactor_eq_reversal_mul]
  exact isUnit_reversal.mul (isUnit_upperJordanBlock n hlam)

end SymJordanFactor

/-! ### 3. Real 2 × 2 complex-eigenvalue blocks and symmetric factors -/

section RealComplexBlock

/-- The `2 × 2` real matrix `!![a, -b; b, a]` representing multiplication by `a + b * I` in the
standard basis `{1, I}` of `ℂ` over `ℝ`. -/
def realComplexBlock {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else -b) else if j = 0 then b else a

/-- The `2 × 2` symmetric matrix `!![b, a; a, -b]` satisfying
`reversal 2 R * symComplexBlock a b = realComplexBlock a b`. -/
def symComplexBlock {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then b else a) else if j = 0 then a else -b

/-- Entrywise formula for `PaperLib.Matrix.realComplexBlock a b`. -/
@[simp, grind =]
theorem realComplexBlock_apply {R : Type*} [Neg R] (a b : R) (i j : Fin 2) :
    realComplexBlock a b i j =
      if i = 0 then (if j = 0 then a else -b) else if j = 0 then b else a := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.symComplexBlock a b`. -/
@[simp, grind =]
theorem symComplexBlock_apply {R : Type*} [Neg R] (a b : R) (i j : Fin 2) :
    symComplexBlock a b i j =
      if i = 0 then (if j = 0 then b else a) else if j = 0 then a else -b := by
  rfl

/-- Matrix notation representation of `PaperLib.Matrix.realComplexBlock a b`. -/
theorem realComplexBlock_eq_of {R : Type*} [Neg R] (a b : R) :
    realComplexBlock a b = !![a, -b; b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Matrix notation representation of `PaperLib.Matrix.symComplexBlock a b`. -/
theorem symComplexBlock_eq_of {R : Type*} [Neg R] (a b : R) :
    symComplexBlock a b = !![b, a; a, -b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `PaperLib.Matrix.symComplexBlock a b` is symmetric. -/
theorem isSymm_symComplexBlock {R : Type*} [Neg R] (a b : R) :
    (symComplexBlock a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplying `PaperLib.Matrix.symComplexBlock a b` on the left by `PaperLib.Matrix.reversal 2 R`
recovers `PaperLib.Matrix.realComplexBlock a b`. -/
theorem reversal_two_mul_symComplexBlock {R : Type*} [Ring R] (a b : R) :
    reversal 2 R * symComplexBlock a b = realComplexBlock a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Factorization `PaperLib.Matrix.symComplexBlock a b = PaperLib.Matrix.reversal 2 R *
PaperLib.Matrix.realComplexBlock a b`. -/
theorem symComplexBlock_eq_reversal_two_mul {R : Type*} [Ring R] (a b : R) :
    symComplexBlock a b = reversal 2 R * realComplexBlock a b := by
  rw [← reversal_two_mul_symComplexBlock, ← mul_assoc, reversal_mul_self, one_mul]

/-- Squaring `PaperLib.Matrix.symComplexBlock a b` yields `(a ^ 2 + b ^ 2) • 1`. -/
theorem symComplexBlock_sq {R : Type*} [CommRing R] (a b : R) :
    symComplexBlock a b * symComplexBlock a b =
      (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The determinant of `PaperLib.Matrix.realComplexBlock a b` is `a ^ 2 + b ^ 2`. -/
@[simp]
theorem det_realComplexBlock {R : Type*} [CommRing R] (a b : R) :
    (realComplexBlock a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [realComplexBlock_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- The determinant of `PaperLib.Matrix.symComplexBlock a b` is `-(a ^ 2 + b ^ 2)`. -/
@[simp]
theorem det_symComplexBlock {R : Type*} [CommRing R] (a b : R) :
    (symComplexBlock a b).det = -(a ^ 2 + b ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [symComplexBlock_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- The trace of `PaperLib.Matrix.symComplexBlock a b` is `0`. -/
@[simp]
theorem trace_symComplexBlock {R : Type*} [AddCommGroup R] (a b : R) :
    (symComplexBlock a b).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp

end RealComplexBlock

/-! ### 4. General 2l × 2l real complex-Jordan blocks and symmetric factors -/

section RealComplexJordanBlock

/-- The `2l × 2l` real complex-Jordan block with `PaperLib.Matrix.realComplexBlock a b` on the `l`
diagonal `2 × 2` blocks and `1` on the first `2 × 2` block superdiagonal. -/
def realComplexJordanBlock (l : ℕ) {R : Type*} [Zero R] [One R] [Neg R] (a b : R) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun i j ↦
    if i = j then a
    else if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -b
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then b
    else if (j : ℕ) = (i : ℕ) + 2 then 1
    else 0

/-- The `2l × 2l` symmetric Hankel factor of `PaperLib.Matrix.realComplexJordanBlock l a b`,
satisfying `PaperLib.Matrix.reversal (2 * l) R * PaperLib.Matrix.symComplexJordanFactor l a b =
PaperLib.Matrix.realComplexJordanBlock l a b`. -/
def symComplexJordanFactor (l : ℕ) {R : Type*} [Zero R] [One R] [Neg R] (a b : R) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) + 1 = 2 * l then a
    else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l then -b
    else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l then b
    else if (i : ℕ) + (j : ℕ) = 2 * l + 1 then 1
    else 0

/-- Entrywise formula for `PaperLib.Matrix.realComplexJordanBlock l a b`. -/
@[simp, grind =]
theorem realComplexJordanBlock_apply (l : ℕ) {R : Type*} [Zero R] [One R] [Neg R] (a b : R)
    (i j : Fin (2 * l)) :
    realComplexJordanBlock l a b i j =
      if i = j then a
      else if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -b
      else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then b
      else if (j : ℕ) = (i : ℕ) + 2 then 1
      else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.symComplexJordanFactor l a b`. -/
@[simp, grind =]
theorem symComplexJordanFactor_apply (l : ℕ) {R : Type*} [Zero R] [One R] [Neg R] (a b : R)
    (i j : Fin (2 * l)) :
    symComplexJordanFactor l a b i j =
      if (i : ℕ) + (j : ℕ) + 1 = 2 * l then a
      else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l then -b
      else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l then b
      else if (i : ℕ) + (j : ℕ) = 2 * l + 1 then 1
      else 0 := by
  rfl

/-- `PaperLib.Matrix.symComplexJordanFactor l a b` is symmetric. -/
theorem isSymm_symComplexJordanFactor (l : ℕ) {R : Type*} [Zero R] [One R] [Neg R] (a b : R) :
    (symComplexJordanFactor l a b).IsSymm := by
  ext i j
  rw [transpose_apply, symComplexJordanFactor_apply, symComplexJordanFactor_apply]
  have h1 : (j : ℕ) + (i : ℕ) + 1 = 2 * l ↔ (i : ℕ) + (j : ℕ) + 1 = 2 * l := by omega
  have h2 : (j : ℕ) % 2 = 1 ∧ (j : ℕ) + (i : ℕ) = 2 * l ↔
      (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l := by omega
  have h3 : (j : ℕ) % 2 = 0 ∧ (j : ℕ) + (i : ℕ) + 2 = 2 * l ↔
      (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l := by omega
  have h4 : (j : ℕ) + (i : ℕ) = 2 * l + 1 ↔ (i : ℕ) + (j : ℕ) = 2 * l + 1 := by omega
  simp only [h1, h2, h3, h4]

/-- Left-multiplying `PaperLib.Matrix.symComplexJordanFactor l a b` by
`PaperLib.Matrix.reversal (2 * l) R` recovers `PaperLib.Matrix.realComplexJordanBlock l a b`. -/
theorem reversal_mul_symComplexJordanFactor (l : ℕ) {R : Type*} [Ring R] (a b : R) :
    reversal (2 * l) R * symComplexJordanFactor l a b = realComplexJordanBlock l a b := by
  ext i j
  rw [reversal_mul_apply, symComplexJordanFactor_apply, realComplexJordanBlock_apply]
  have hirev : (i.rev : ℕ) = 2 * l - ((i : ℕ) + 1) := Fin.val_rev i
  have hi : (i : ℕ) < 2 * l := i.isLt
  have h1 : (i.rev : ℕ) + (j : ℕ) + 1 = 2 * l ↔ i = j := by
    rw [hirev, Fin.ext_iff]
    omega
  have h2 : (i.rev : ℕ) % 2 = 1 ∧ (i.rev : ℕ) + (j : ℕ) = 2 * l ↔
      (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 := by
    rw [hirev]
    omega
  have h3 : (i.rev : ℕ) % 2 = 0 ∧ (i.rev : ℕ) + (j : ℕ) + 2 = 2 * l ↔
      (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 := by
    rw [hirev]
    omega
  have h4 : (i.rev : ℕ) + (j : ℕ) = 2 * l + 1 ↔ (j : ℕ) = (i : ℕ) + 2 := by
    rw [hirev]
    omega
  simp only [h1, h2, h3, h4]

/-- Factorization `PaperLib.Matrix.symComplexJordanFactor l a b =
PaperLib.Matrix.reversal (2 * l) R * PaperLib.Matrix.realComplexJordanBlock l a b`. -/
theorem symComplexJordanFactor_eq_reversal_mul (l : ℕ) {R : Type*} [Ring R] (a b : R) :
    symComplexJordanFactor l a b = reversal (2 * l) R * realComplexJordanBlock l a b := by
  rw [← reversal_mul_symComplexJordanFactor, ← mul_assoc, reversal_mul_self, one_mul]

private def complexJordanBlockIndex (l : ℕ) (i : Fin (2 * l)) : Fin l :=
  ⟨(i : ℕ) / 2, Nat.div_lt_of_lt_mul (by omega)⟩

private theorem realComplexJordanBlock_blockTriangular (l : ℕ) {R : Type*} [Zero R] [One R]
    [Neg R] (a b : R) :
    (realComplexJordanBlock l a b).BlockTriangular (complexJordanBlockIndex l) := by
  intro i j hij
  rw [realComplexJordanBlock_apply]
  have hij' : (j : ℕ) / 2 < (i : ℕ) / 2 := hij
  have h1 : i ≠ j := by
    intro h
    subst h
    exact Nat.lt_irrefl _ hij'
  have h2 : ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) := by omega
  have h3 : ¬ ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1) := by omega
  have h4 : (j : ℕ) ≠ (i : ℕ) + 2 := by omega
  simp [h1, h2, h3, h4]

private def complexJordanFiberEquiv (l : ℕ) (k : Fin l) :
    Fin 2 ≃ {i : Fin (2 * l) // complexJordanBlockIndex l i = k} where
  toFun r :=
    ⟨⟨2 * (k : ℕ) + (r : ℕ), by omega⟩, Fin.ext (by simp [complexJordanBlockIndex]; omega)⟩
  invFun i := ⟨(i.val : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
  left_inv r := by
    ext
    simp
    omega
  right_inv i := by
    ext
    have hi : (i.val : ℕ) / 2 = (k : ℕ) := congrArg Fin.val i.property
    simp
    omega

private theorem reindex_toSquareBlock_realComplexJordanBlock (l : ℕ) {R : Type*} [Zero R] [One R]
    [Neg R] (a b : R) (k : Fin l) :
    ((realComplexJordanBlock l a b).toSquareBlock (complexJordanBlockIndex l) k).reindex
        (complexJordanFiberEquiv l k).symm (complexJordanFiberEquiv l k).symm =
      realComplexBlock a b := by
  ext r s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Equiv.symm_symm, realComplexJordanBlock_apply, complexJordanFiberEquiv, Equiv.coe_fn_mk,
    realComplexBlock_apply]
  fin_cases r <;> fin_cases s <;> dsimp only
  · simp
  · have hne : (⟨2 * (k : ℕ) + 0, by omega⟩ : Fin (2 * l)) ≠
        ⟨2 * (k : ℕ) + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hev : (2 * (k : ℕ) + 0) % 2 = 0 ∧ 2 * (k : ℕ) + 1 = 2 * (k : ℕ) + 0 + 1 := by
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp
  · have hne : (⟨2 * (k : ℕ) + 1, by omega⟩ : Fin (2 * l)) ≠
        ⟨2 * (k : ℕ) + 0, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hnot : ¬ ((2 * (k : ℕ) + 1) % 2 = 0 ∧
        2 * (k : ℕ) + 0 = 2 * (k : ℕ) + 1 + 1) := by
      omega
    have hev : (2 * (k : ℕ) + 0) % 2 = 0 ∧ 2 * (k : ℕ) + 1 = 2 * (k : ℕ) + 0 + 1 := by
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp
  · simp

/-- The determinant of `PaperLib.Matrix.realComplexJordanBlock l a b` is `(a ^ 2 + b ^ 2) ^ l`. -/
@[simp]
theorem det_realComplexJordanBlock (l : ℕ) {R : Type*} [CommRing R] (a b : R) :
    (realComplexJordanBlock l a b).det = (a ^ 2 + b ^ 2) ^ l := by
  rw [(realComplexJordanBlock_blockTriangular l a b).det_fintype]
  have hblock :
      ∀ k : Fin l,
        ((realComplexJordanBlock l a b).toSquareBlock (complexJordanBlockIndex l) k).det =
          a ^ 2 + b ^ 2 := by
    intro k
    rw [← Matrix.det_reindex_self (complexJordanFiberEquiv l k).symm,
      reindex_toSquareBlock_realComplexJordanBlock, det_realComplexBlock]
  simp [hblock]

/-- The determinant of `PaperLib.Matrix.symComplexJordanFactor l a b` equals
`(reversal (2 * l) R).det * (a ^ 2 + b ^ 2) ^ l`. -/
theorem det_symComplexJordanFactor (l : ℕ) {R : Type*} [CommRing R] (a b : R) :
    (symComplexJordanFactor l a b).det =
      (reversal (2 * l) R).det * (a ^ 2 + b ^ 2) ^ l := by
  rw [symComplexJordanFactor_eq_reversal_mul, det_mul, det_realComplexJordanBlock]

/-- Over a commutative ring `R`, `PaperLib.Matrix.realComplexJordanBlock l a b` is invertible
whenever `a ^ 2 + b ^ 2` is a unit. -/
theorem isUnit_realComplexJordanBlock (l : ℕ) {R : Type*} [CommRing R] {a b : R}
    (hab : IsUnit (a ^ 2 + b ^ 2)) :
    IsUnit (realComplexJordanBlock l a b) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_realComplexJordanBlock]
  exact hab.pow l

/-- Over a commutative ring `R`, `PaperLib.Matrix.symComplexJordanFactor l a b` is invertible
whenever `a ^ 2 + b ^ 2` is a unit. -/
theorem isUnit_symComplexJordanFactor (l : ℕ) {R : Type*} [CommRing R] {a b : R}
    (hab : IsUnit (a ^ 2 + b ^ 2)) :
    IsUnit (symComplexJordanFactor l a b) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_symComplexJordanFactor]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_reversal).mul (hab.pow l)

/-- The trace of `PaperLib.Matrix.symComplexJordanFactor l a b` is `0`. -/
@[simp]
theorem trace_symComplexJordanFactor (l : ℕ) {R : Type*} [AddCommGroup R] [One R] (a b : R) :
    (symComplexJordanFactor l a b).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, symComplexJordanFactor_apply]
  by_cases hl : l % 2 = 1
  · have hl0 : 0 < l := by omega
    let i0 : Fin (2 * l) := ⟨l - 1, by omega⟩
    let i1 : Fin (2 * l) := ⟨l, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [i0, i1] at hv
      omega
    have hsum :
        (∑ i : Fin (2 * l),
          if (i : ℕ) + (i : ℕ) + 1 = 2 * l then a
          else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (i : ℕ) = 2 * l then -b
          else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (i : ℕ) + 2 = 2 * l then b
          else if (i : ℕ) + (i : ℕ) = 2 * l + 1 then 1
          else 0) =
        (∑ i ∈ ({i0, i1} : Finset (Fin (2 * l))),
          if (i : ℕ) + (i : ℕ) + 1 = 2 * l then a
          else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (i : ℕ) = 2 * l then -b
          else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (i : ℕ) + 2 = 2 * l then b
          else if (i : ℕ) + (i : ℕ) = 2 * l + 1 then 1
          else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
      have hi0 : (i : ℕ) ≠ l - 1 := hi.1
      have hi1 : (i : ℕ) ≠ l := hi.2
      have c1 : (i : ℕ) + (i : ℕ) + 1 ≠ 2 * l := by omega
      have c2 : ¬ ((i : ℕ) % 2 = 1 ∧ (i : ℕ) + (i : ℕ) = 2 * l) := by omega
      have c3 : ¬ ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + (i : ℕ) + 2 = 2 * l) := by omega
      have c4 : (i : ℕ) + (i : ℕ) ≠ 2 * l + 1 := by omega
      simp [c1, c2, c3, c4]
    rw [hsum, Finset.sum_pair hne]
    have v0 :
        (if (i0 : ℕ) + (i0 : ℕ) + 1 = 2 * l then a
        else if (i0 : ℕ) % 2 = 1 ∧ (i0 : ℕ) + (i0 : ℕ) = 2 * l then -b
        else if (i0 : ℕ) % 2 = 0 ∧ (i0 : ℕ) + (i0 : ℕ) + 2 = 2 * l then b
        else if (i0 : ℕ) + (i0 : ℕ) = 2 * l + 1 then 1
        else 0) = b := by
      have c1 : (i0 : ℕ) + (i0 : ℕ) + 1 ≠ 2 * l := by simp [i0]; omega
      have c3 : (i0 : ℕ) % 2 = 0 ∧ (i0 : ℕ) + (i0 : ℕ) + 2 = 2 * l := by simp [i0]; omega
      simp [c1, c3]
    have v1 :
        (if (i1 : ℕ) + (i1 : ℕ) + 1 = 2 * l then a
        else if (i1 : ℕ) % 2 = 1 ∧ (i1 : ℕ) + (i1 : ℕ) = 2 * l then -b
        else if (i1 : ℕ) % 2 = 0 ∧ (i1 : ℕ) + (i1 : ℕ) + 2 = 2 * l then b
        else if (i1 : ℕ) + (i1 : ℕ) = 2 * l + 1 then 1
        else 0) = -b := by
      have c2 : (i1 : ℕ) % 2 = 1 ∧ (i1 : ℕ) + (i1 : ℕ) = 2 * l := by simp [i1]; omega
      simp [c2]
    rw [v0, v1, add_neg_cancel]
  · apply Finset.sum_eq_zero
    intro i _
    have c1 : (i : ℕ) + (i : ℕ) + 1 ≠ 2 * l := by omega
    have c2 : ¬ ((i : ℕ) % 2 = 1 ∧ (i : ℕ) + (i : ℕ) = 2 * l) := by omega
    have c3 : ¬ ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + (i : ℕ) + 2 = 2 * l) := by omega
    have c4 : (i : ℕ) + (i : ℕ) ≠ 2 * l + 1 := by omega
    simp [c1, c2, c3, c4]

end RealComplexJordanBlock

/-! ### 5. Real inertia indices and signatures -/

section RealSignatures

private def reversalSplitEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨n + 1, by omega⟩
    | Sum.inr k => ⟨k.val + 1, by omega⟩
  invFun i :=
    if h0 : (i : ℕ) = 0 then Sum.inl ⟨0, by decide⟩
    else if hlast : (i : ℕ) = n + 1 then Sum.inl ⟨1, by decide⟩
    else Sum.inr ⟨(i : ℕ) - 1, by omega⟩
  left_inv x := by
    rcases x with r | k
    · fin_cases r
      · rfl
      · dsimp only
        split_ifs <;> first | contradiction | omega | rfl
    · dsimp only
      split_ifs <;> first | contradiction | omega | rfl
  right_inv i := by
    dsimp only
    split_ifs with h0 hlast <;> dsimp only
    · ext
      exact h0.symm
    · ext
      exact hlast.symm
    · ext
      simp
      omega

private theorem reversal_reindex_split (n : ℕ) (R : Type*) [Zero R] [One R] :
    (reversal (n + 2) R).reindex (reversalSplitEquiv n).symm (reversalSplitEquiv n).symm =
      Matrix.fromBlocks (Matrix.hyperbolicPlaneGram R) 0 0 (reversal n R) := by
  ext x y
  rcases x with r | k <;> rcases y with s | l
  · fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, reversalSplitEquiv, Equiv.coe_fn_mk, reversal_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.hyperbolicPlaneGram_apply, ← Fin.val_eq_val,
        Fin.val_rev, Fin.val_zero, Fin.val_one] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  · fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, reversalSplitEquiv, Equiv.coe_fn_mk, reversal_apply,
        ← Fin.val_eq_val, Fin.val_rev, Fin.val_zero, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, ite_eq_right_iff]
      intro h
      have hl : (l : ℕ) < n := l.isLt
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, reversalSplitEquiv, Equiv.coe_fn_mk, reversal_apply,
        ← Fin.val_eq_val, Fin.val_rev, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, ite_eq_right_iff]
      intro h
      have hl : (l : ℕ) < n := l.isLt
      omega
  · fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, reversalSplitEquiv, Equiv.coe_fn_mk, reversal_apply,
        ← Fin.val_eq_val, Fin.val_rev, Fin.val_zero, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, ite_eq_right_iff]
      intro h
      have hk : (k : ℕ) < n := k.isLt
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, reversalSplitEquiv, Equiv.coe_fn_mk, reversal_apply,
        ← Fin.val_eq_val, Fin.val_rev, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, ite_eq_right_iff]
      intro h
      have hk : (k : ℕ) < n := k.isLt
      omega
  · have hk : (k : ℕ) < n := k.isLt
    have hl : (l : ℕ) < n := l.isLt
    have hiff : n + 2 - (k + 1 + 1) = l + 1 ↔ n - (k + 1) = l := by omega
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.fromBlocks_apply₂₂, reversal_apply, reversalSplitEquiv, Equiv.coe_fn_mk,
      ← Fin.val_eq_val, Fin.val_rev, hiff]

private theorem sigPos_and_sigNeg_reversal (n : ℕ) :
    _root_.sigPos (reversal n ℝ).toQuadraticForm' = (n + 1) / 2 ∧
      _root_.sigNeg (reversal n ℝ).toQuadraticForm' = n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Matrix.sigPos_of_isEmpty, Matrix.sigNeg_of_isEmpty]
    simp
  | one =>
    have hdiag : reversal 1 ℝ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have hsig : (reversal 1 ℝ).signature = 1 := by
      rw [hdiag, Matrix.signature_diagonal, Fin.sum_univ_one]
      norm_num
    have hdet : IsUnit (reversal 1 ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp isUnit_reversal
    have hpair := Matrix.sigPos_and_sigNeg_of_signature (isSymm_reversal 1 ℝ) hdet
    rw [hsig, Fintype.card_fin] at hpair
    omega
  | more n ih =>
    have heq :
        ((reversal (n + 2) ℝ).reindex (reversalSplitEquiv n).symm
            (reversalSplitEquiv n).symm).toQuadraticForm'.Equivalent
          (reversal (n + 2) ℝ).toQuadraticForm' :=
      ⟨Matrix.isometryEquivReindex (reversalSplitEquiv n).symm (reversal (n + 2) ℝ)⟩
    have hpos :
        _root_.sigPos (reversal (n + 2) ℝ).toQuadraticForm' =
          _root_.sigPos (reversal n ℝ).toQuadraticForm' + 1 := by
      rw [← heq.sigPos_eq, reversal_reindex_split, Matrix.sigPos_fromBlocks_zero,
        Matrix.sigPos_hyperbolicPlaneGram]
      ring
    have hneg :
        _root_.sigNeg (reversal (n + 2) ℝ).toQuadraticForm' =
          _root_.sigNeg (reversal n ℝ).toQuadraticForm' + 1 := by
      rw [← heq.sigNeg_eq, reversal_reindex_split, Matrix.sigNeg_fromBlocks_zero,
        Matrix.sigNeg_hyperbolicPlaneGram]
      ring
    omega

/-- The positive index of inertia of `PaperLib.Matrix.reversal n ℝ` is `(n + 1) / 2`. -/
@[simp]
theorem sigPos_reversal (n : ℕ) :
    _root_.sigPos (reversal n ℝ).toQuadraticForm' = (n + 1) / 2 :=
  (sigPos_and_sigNeg_reversal n).1

/-- The negative index of inertia of `PaperLib.Matrix.reversal n ℝ` is `n / 2`. -/
@[simp]
theorem sigNeg_reversal (n : ℕ) :
    _root_.sigNeg (reversal n ℝ).toQuadraticForm' = n / 2 :=
  (sigPos_and_sigNeg_reversal n).2

/-- The signature of `PaperLib.Matrix.reversal n ℝ` is `1` when `n` is odd and `0` when `n` is
even. -/
@[simp]
theorem signature_reversal (n : ℕ) :
    (reversal n ℝ).signature = if n % 2 = 1 then 1 else 0 := by
  rw [Matrix.signature_def, sigPos_reversal, sigNeg_reversal]
  omega

private theorem realSign_of_pos {x : ℝ} (hx : 0 < x) :
    (if 0 < x then (1 : ℤ) else if x < 0 then -1 else 0) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private theorem realSign_of_neg {x : ℝ} (hx : x < 0) :
    (if 0 < x then (1 : ℤ) else if x < 0 then -1 else 0) = -1 := by
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hx.trans h) (lt_irrefl x)),
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Over `ℝ`, `PaperLib.Matrix.symComplexBlock a b` has signature `0` whenever
`a ^ 2 + b ^ 2 ≠ 0`. -/
theorem signature_symComplexBlock {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (symComplexBlock a b).signature = 0 := by
  have hpos : 0 < a ^ 2 + b ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) h.symm
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      simp at h
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    have hP : IsUnit P.det := by
      rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      norm_num
    have hd : P * symComplexBlock a 0 * Pᵀ = Matrix.diagonal ![2 * a, -2 * a] := by
      rw [Matrix.diagonal_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, symComplexBlock_eq_of, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [Matrix.signature_eq_of_congr_diagonal hP hd, Fin.sum_univ_two]
    have hd0 : (![2 * a, -2 * a] : Fin 2 → ℝ) 0 = 2 * a := rfl
    have hd1 : (![2 * a, -2 * a] : Fin 2 → ℝ) 1 = -2 * a := rfl
    rw [hd0, hd1]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · rw [realSign_of_neg (by linarith), realSign_of_pos (by linarith)]
      norm_num
    · rw [realSign_of_pos (by linarith), realSign_of_neg (by linarith)]
      norm_num
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -a / b, 1]
    have hP : IsUnit P.det := by
      rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      norm_num
    have hd : P * symComplexBlock a b * Pᵀ = Matrix.diagonal ![b, -(a ^ 2 + b ^ 2) / b] := by
      rw [Matrix.diagonal_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, symComplexBlock_eq_of, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    rw [Matrix.signature_eq_of_congr_diagonal hP hd, Fin.sum_univ_two]
    have hd0 : (![b, -(a ^ 2 + b ^ 2) / b] : Fin 2 → ℝ) 0 = b := rfl
    have hd1 : (![b, -(a ^ 2 + b ^ 2) / b] : Fin 2 → ℝ) 1 = -(a ^ 2 + b ^ 2) / b := rfl
    rw [hd0, hd1]
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hdiv : 0 < -(a ^ 2 + b ^ 2) / b :=
        div_pos_of_neg_of_neg (neg_lt_zero.mpr hpos) hb_neg
      rw [realSign_of_neg hb_neg, realSign_of_pos hdiv]
      norm_num
    · have hdiv : -(a ^ 2 + b ^ 2) / b < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hb_pos
      rw [realSign_of_pos hb_pos, realSign_of_neg hdiv]
      norm_num

/-- Over `ℝ`, `PaperLib.Matrix.symComplexBlock a b` has positive index of inertia `1` whenever
`a ^ 2 + b ^ 2 ≠ 0`. -/
theorem sigPos_symComplexBlock {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    _root_.sigPos (symComplexBlock a b).toQuadraticForm' = 1 := by
  have hdet : IsUnit (symComplexBlock a b).det := by
    rw [det_symComplexBlock, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr h
  have hpair := Matrix.sigPos_and_sigNeg_of_signature (isSymm_symComplexBlock a b) hdet
  rw [signature_symComplexBlock h, Fintype.card_fin] at hpair
  omega

/-- Over `ℝ`, `PaperLib.Matrix.symComplexBlock a b` has negative index of inertia `1` whenever
`a ^ 2 + b ^ 2 ≠ 0`. -/
theorem sigNeg_symComplexBlock {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    _root_.sigNeg (symComplexBlock a b).toQuadraticForm' = 1 := by
  have hdet : IsUnit (symComplexBlock a b).det := by
    rw [det_symComplexBlock, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr h
  have hpair := Matrix.sigPos_and_sigNeg_of_signature (isSymm_symComplexBlock a b) hdet
  rw [signature_symComplexBlock h, Fintype.card_fin] at hpair
  omega

end RealSignatures

/-! ### 6. Nontrivial low-dimensional and degenerate sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` witness over `ℤ` verifying symmetry, involutivity, trace, and determinant
of `PaperLib.Matrix.reversal 3 ℤ`. -/
private theorem reversal_fin_three_int_witness :
    (reversal 3 ℤ).IsSymm ∧
      reversal 3 ℤ * reversal 3 ℤ = 1 ∧
      (reversal 3 ℤ).trace = 1 ∧
      (reversal 3 ℤ).det = -1 := by
  refine ⟨isSymm_reversal 3 ℤ, reversal_mul_self 3 ℤ, ?_, ?_⟩
  · rw [trace_reversal]
    decide
  · rw [det_reversal]
    norm_num

/-- Concrete `4 × 4` (`l = 2`) witness over `ℤ` verifying symmetry, reversal factorization, trace,
and determinant of `PaperLib.Matrix.symComplexJordanFactor 2 3 4`. -/
private theorem symComplexJordanFactor_fin_four_int_witness :
    (symComplexJordanFactor 2 (3 : ℤ) 4).IsSymm ∧
      reversal 4 ℤ * symComplexJordanFactor 2 (3 : ℤ) 4 =
        realComplexJordanBlock 2 (3 : ℤ) 4 ∧
      (symComplexJordanFactor 2 (3 : ℤ) 4).trace = 0 ∧
      (symComplexJordanFactor 2 (3 : ℤ) 4).det = 625 := by
  refine ⟨isSymm_symComplexJordanFactor 2 3 4,
    reversal_mul_symComplexJordanFactor 2 3 4,
    trace_symComplexJordanFactor 2 3 4, ?_⟩
  rw [det_symComplexJordanFactor, det_reversal_two_mul]
  norm_num

/-- Nondegenerate (`a = 1, b = 2`) and degenerate (`a = 0, b = 0`) real witnesses for
`PaperLib.Matrix.symComplexBlock`, showing sharpness of the hypothesis `a ^ 2 + b ^ 2 ≠ 0`. -/
private theorem symComplexBlock_real_witness :
    (_root_.sigPos (symComplexBlock (1 : ℝ) 2).toQuadraticForm' = 1 ∧
      _root_.sigNeg (symComplexBlock (1 : ℝ) 2).toQuadraticForm' = 1 ∧
      (symComplexBlock (1 : ℝ) 2).signature = 0) ∧
    (symComplexBlock (0 : ℝ) 0 = 0 ∧
      _root_.sigPos (symComplexBlock (0 : ℝ) 0).toQuadraticForm' = 0 ∧
      _root_.sigNeg (symComplexBlock (0 : ℝ) 0).toQuadraticForm' = 0) := by
  have hne : (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 ≠ 0 := by norm_num
  refine ⟨⟨sigPos_symComplexBlock hne, sigNeg_symComplexBlock hne,
    signature_symComplexBlock hne⟩, ?_⟩
  have hzero : symComplexBlock (0 : ℝ) 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hqzero : (0 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' = 0 := by
    ext x
    simp [Matrix.toQuadraticForm'_apply]
  refine ⟨hzero, ?_, ?_⟩
  · rw [hzero, hqzero]
    exact (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero 0).mp fun _ ↦ le_rfl
  · rw [hzero, hqzero]
    exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero 0).mp fun _ ↦ le_rfl

end Witnesses

end PaperLib.Matrix
