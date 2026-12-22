/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic

import Mathlib.Algebra.Ring.GeomSum

/-!
# Kronecker Products of Shift Matrices and Canonical Reindexing

This module develops `PaperLib.Matrix.kroneckerReindex` (canonical flattening of `A ⊗ₖ B` along
`finProdFinEquiv`), `PaperLib.Matrix.kroneckerVec` (rank-one tensor vectors), the Kronecker power
and nilpotency calculus for `TauCeti.superdiagonalShift`, and the explicit truncated Neumann-series
inverses `PaperLib.Matrix.kroneckerShiftInv` and `PaperLib.Matrix.kroneckerReindexShiftInv` for
unipotent perturbations `1 + c • (T ⊗ₖ T)`.

## Main definitions

* `PaperLib.Matrix.kroneckerReindex`: canonical reindexing of `Fin`-indexed Kronecker products via
  `finProdFinEquiv`.
* `PaperLib.Matrix.kroneckerVec`: rank-one Kronecker product vector `(i, j) ↦ f i * g j`.
* `PaperLib.Matrix.kroneckerShiftInv`: truncated Neumann-series inverse for `1 + c • (T ⊗ₖ T)`.
* `PaperLib.Matrix.kroneckerReindexShiftInv`: flattened `Fin (n * n)` counterpart.

## Main results

* `PaperLib.Matrix.kroneckerReindex_one_one`, `PaperLib.Matrix.kroneckerReindex_mul`,
  `PaperLib.Matrix.kroneckerReindex_pow`, `PaperLib.Matrix.kroneckerReindex_add_left`,
  `PaperLib.Matrix.kroneckerReindex_add_right`, `PaperLib.Matrix.smul_kroneckerReindex`,
  `PaperLib.Matrix.kroneckerReindex_smul`: algebraic identities for reindexed Kronecker products.
* `PaperLib.Matrix.kronecker_mulVec_kroneckerVec`, `PaperLib.Matrix.kroneckerReindex_mulVec_comp`:
  covariance of rank-one product vectors under Kronecker matrix-vector multiplication.
* `PaperLib.Matrix.commute_kronecker_one_left_right`, `PaperLib.Matrix.kronecker_one_pow`,
  `PaperLib.Matrix.one_kronecker_pow`, `PaperLib.Matrix.superdiagonalShift_kronecker_one_pow`,
  `PaperLib.Matrix.one_kronecker_superdiagonalShift_pow`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow_eq_zero_of_le`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow_self_eq_zero`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow_apply`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow_mulVec_kroneckerVec`,
  `PaperLib.Matrix.superdiagonalShift_kronecker_pow_mulVec_kroneckerVec_zero`: Kronecker shift
  powers, nilpotency, entrywise formulas, and evaluations at `(0, 0)`.
* `PaperLib.Matrix.one_add_smul_superdiagonalShift_kronecker_mul_inv`,
  `PaperLib.Matrix.kroneckerShiftInv_mul_one_add_smul_superdiagonalShift_kronecker`,
  `PaperLib.Matrix.isUnit_one_add_smul_superdiagonalShift_kronecker`,
  `PaperLib.Matrix.inv_one_add_smul_superdiagonalShift_kronecker`: Neumann inversion of
  `1 + c • (T ⊗ₖ T)`.
* `PaperLib.Matrix.kroneckerReindex_superdiagonalShift_pow`,
  `PaperLib.Matrix.kroneckerReindex_superdiagonalShift_pow_self_eq_zero`,
  `PaperLib.Matrix.kroneckerReindex_superdiagonalShift_pow_apply`,
  `PaperLib.Matrix.kroneckerReindex_superdiagonalShift_pow_mulVec_comp`,
  `PaperLib.Matrix.kroneckerReindex_superdiagonalShift_pow_mulVec_comp_zero`,
  `PaperLib.Matrix.one_add_smul_kroneckerReindex_superdiagonalShift_mul_inv`,
  `PaperLib.Matrix.kroneckerReindexShiftInv_mul_one_add_smul_kroneckerReindex`,
  `PaperLib.Matrix.isUnit_one_add_smul_kroneckerReindex_superdiagonalShift`,
  `PaperLib.Matrix.inv_one_add_smul_kroneckerReindex_superdiagonalShift`: flattened `Fin (n * n)`
  counterparts.

## References

* J. W. Brewer, *Kronecker products and matrix calculus in system theory*, IEEE Trans. Circuits
  Syst. **25** (1978), 772–781, DOI: `10.1109/tcs.1978.1084534`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
* Sanne ter Horst, Alma Naude, *Linear matrix maps for which positivity and complete positivity
  coincide*, arXiv:2103.14501 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker
open TauCeti

/-! ### 1. Reindexed Kronecker product and product vectors -/

section KroneckerReindex
variable {m₁ n₁ m₂ n₂ : ℕ}

/-- Canonical reindexing of `A ⊗ₖ B` onto `Fin (m₁ * m₂) × Fin (n₁ * n₂)` via
`finProdFinEquiv`. -/
def kroneckerReindex {α : Type*} [Mul α] (A : Matrix (Fin m₁) (Fin n₁) α)
    (B : Matrix (Fin m₂) (Fin n₂) α) : Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) α :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

/-- Definitional expansion of `PaperLib.Matrix.kroneckerReindex`. -/
theorem kroneckerReindex_def {α : Type*} [Mul α] (A : Matrix (Fin m₁) (Fin n₁) α)
    (B : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := by rfl

/-- Entrywise formula for `PaperLib.Matrix.kroneckerReindex A B` via `Fin.divNat` and
`Fin.modNat`. -/
@[simp, grind =]
theorem kroneckerReindex_apply {α : Type*} [Mul α] (A : Matrix (Fin m₁) (Fin n₁) α)
    (B : Matrix (Fin m₂) (Fin n₂) α) (i : Fin (m₁ * m₂)) (j : Fin (n₁ * n₂)) :
    kroneckerReindex A B i j = A i.divNat j.divNat * B i.modNat j.modNat := by rfl

/-- Evaluating `PaperLib.Matrix.kroneckerReindex A B` at `finProdFinEquiv` pairs recovers
`A i₁ j₁ * B i₂ j₂`. -/
theorem kroneckerReindex_apply_finProdFinEquiv {α : Type*} [Mul α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α)
    (i₁ : Fin m₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    kroneckerReindex A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      A i₁ j₁ * B i₂ j₂ := by
  rw [kroneckerReindex_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, kronecker_apply]

/-- Left zero annihilation for `PaperLib.Matrix.kroneckerReindex`. -/
@[simp]
theorem kroneckerReindex_zero_left {α : Type*} [MulZeroClass α]
    (B : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex (0 : Matrix (Fin m₁) (Fin n₁) α) B = 0 := by ext i j; simp

/-- Right zero annihilation for `PaperLib.Matrix.kroneckerReindex`. -/
@[simp]
theorem kroneckerReindex_zero_right {α : Type*} [MulZeroClass α]
    (A : Matrix (Fin m₁) (Fin n₁) α) :
    kroneckerReindex A (0 : Matrix (Fin m₂) (Fin n₂) α) = 0 := by ext i j; simp

/-- `PaperLib.Matrix.kroneckerReindex 1 1` is the identity matrix on `Fin (m * n)`. -/
@[simp]
theorem kroneckerReindex_one_one {m n : ℕ} {α : Type*} [MulZeroOneClass α] :
    kroneckerReindex (1 : Matrix (Fin m) (Fin m) α) (1 : Matrix (Fin n) (Fin n) α) = 1 := by
  rw [kroneckerReindex_def, one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- `PaperLib.Matrix.kroneckerReindex` satisfies the mixed-product property over a commutative
semiring. -/
theorem kroneckerReindex_mul {p₁ p₂ : ℕ} {R : Type*} [CommSemiring R]
    (A₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ : Matrix (Fin n₁) (Fin p₁) R)
    (B₁ : Matrix (Fin m₂) (Fin n₂) R) (B₂ : Matrix (Fin n₂) (Fin p₂) R) :
    kroneckerReindex (A₁ * A₂) (B₁ * B₂) =
      kroneckerReindex A₁ B₁ * kroneckerReindex A₂ B₂ := by
  rw [kroneckerReindex_def, mul_kronecker_mul, kroneckerReindex_def, kroneckerReindex_def]
  exact (Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm

/-- Powers distribute into both slots of `PaperLib.Matrix.kroneckerReindex` over a commutative
semiring. -/
theorem kroneckerReindex_pow {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    kroneckerReindex (A ^ k) (B ^ k) = kroneckerReindex A B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, kroneckerReindex_mul, ih, pow_succ]

/-- `PaperLib.Matrix.kroneckerReindex` is additive in the left matrix. -/
theorem kroneckerReindex_add_left {α : Type*} [Distrib α]
    (A₁ A₂ : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex (A₁ + A₂) B = kroneckerReindex A₁ B + kroneckerReindex A₂ B := by
  ext i j; simp [add_mul]

/-- `PaperLib.Matrix.kroneckerReindex` is additive in the right matrix. -/
theorem kroneckerReindex_add_right {α : Type*} [Distrib α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B₁ B₂ : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex A (B₁ + B₂) = kroneckerReindex A B₁ + kroneckerReindex A B₂ := by
  ext i j; simp [mul_add]

/-- Scalar multiplication on the left factor pulls out of `PaperLib.Matrix.kroneckerReindex`. -/
theorem smul_kroneckerReindex {R α : Type*} [Mul α] [SMul R α] [IsScalarTower R α α] (c : R)
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex (c • A) B = c • kroneckerReindex A B := by ext i j; simp [smul_mul_assoc]

/-- Scalar multiplication on the right factor pulls out of `PaperLib.Matrix.kroneckerReindex`. -/
theorem kroneckerReindex_smul {R α : Type*} [Mul α] [SMul R α] [SMulCommClass R α α] (c : R)
    (A : Matrix (Fin m₁) (Fin n₁) α) (B : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex A (c • B) = c • kroneckerReindex A B := by ext i j; simp [mul_smul_comm]

end KroneckerReindex

section KroneckerVec

/-- The rank-one Kronecker product vector `(i, j) ↦ f i * g j` on `m × n`. -/
def kroneckerVec {m n α : Type*} [Mul α] (f : m → α) (g : n → α) : m × n → α :=
  fun p ↦ f p.1 * g p.2

/-- Definitional expansion of `PaperLib.Matrix.kroneckerVec`. -/
theorem kroneckerVec_def {m n α : Type*} [Mul α] (f : m → α) (g : n → α) :
    kroneckerVec f g = fun p ↦ f p.1 * g p.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.kroneckerVec f g` at `(i, j)`. -/
@[simp, grind =]
theorem kroneckerVec_apply {m n α : Type*} [Mul α] (f : m → α) (g : n → α) (i : m) (j : n) :
    kroneckerVec f g (i, j) = f i * g j := by rfl

/-- Action of `A ⊗ₖ B` on `kroneckerVec f g` yields `kroneckerVec (A *ᵥ f) (B *ᵥ g)`. -/
theorem kronecker_mulVec_kroneckerVec {l m n p R : Type*} [CommSemiring R] [Fintype m] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (f : m → R) (g : p → R) :
    (A ⊗ₖ B) *ᵥ kroneckerVec f g = kroneckerVec (A *ᵥ f) (B *ᵥ g) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, kroneckerVec_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    mul_mul_mul_comm (A i a) (B j b) (f a) (g b)

/-- Compatibility of `PaperLib.Matrix.kroneckerReindex` with `Matrix.mulVec` on flattened
product vectors. -/
theorem kroneckerReindex_mulVec_comp {m₁ n₁ m₂ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (f : Fin n₁ → R) (g : Fin n₂ → R) :
    kroneckerReindex A B *ᵥ (kroneckerVec f g ∘ finProdFinEquiv.symm) =
      kroneckerVec (A *ᵥ f) (B *ᵥ g) ∘ finProdFinEquiv.symm := by
  rw [kroneckerReindex_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm, _root_.Function.comp_assoc, Equiv.symm_comp_self, _root_.Function.comp_id,
    kronecker_mulVec_kroneckerVec]

end KroneckerVec

/-! ### 2. Product-indexed Kronecker shift calculus -/

private lemma mul_kronecker_mul_of_commute {R m n p q r s : Type*} [Semiring R]
    [Fintype n] [Fintype r] (A₁ : Matrix m n R) (A₂ : Matrix n p R)
    (B₁ : Matrix q r R) (B₂ : Matrix r s R)
    (hcomm : ∀ (i : n) (j : p) (k : q) (l : r), Commute (B₁ k l) (A₂ i j)) :
    (A₁ * A₂) ⊗ₖ (B₁ * B₂) = (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kronecker_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc (A₂ a j) (B₁ k b) (B₂ b l), (hcomm a j k b).symm.eq,
    mul_assoc (B₁ k b) (A₂ a j) (B₂ b l)]

private lemma commute_one_apply {n R : Type*} [Semiring R] [DecidableEq n] (r : R) (i j : n) :
    Commute ((1 : Matrix n n R) i j) r := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h, Commute.one_left, Commute.zero_left]

private lemma commute_superdiagonalShift_pow_apply {R : Type*} [Semiring R]
    (m k : ℕ) (r : R) (i j : Fin m) :
    Commute (((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ^ k) i j) r := by
  rw [superdiagonalShift_pow_apply]
  split_ifs <;> simp [Commute.one_left, Commute.zero_left]

section KroneckerShiftPowers

/-- `A ⊗ₖ 1` and `1 ⊗ₖ B` commute over any commutative semiring. -/
theorem commute_kronecker_one_left_right {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Powers of `A ⊗ₖ 1` equal `A ^ k ⊗ₖ 1` over any semiring. -/
theorem kronecker_one_pow {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m R) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix n n R)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih,
      ← mul_kronecker_mul_of_commute (A ^ k) A (1 : Matrix n n R) (1 : Matrix n n R)
        fun i j a b ↦ commute_one_apply (A i j) a b, Matrix.mul_one]

/-- Powers of `1 ⊗ₖ B` equal `1 ⊗ₖ B ^ k` over any semiring. -/
theorem one_kronecker_pow {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n R) (k : ℕ) :
    ((1 : Matrix m m R) ⊗ₖ B) ^ k = (1 : Matrix m m R) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih,
      ← mul_kronecker_mul_of_commute (1 : Matrix m m R) (1 : Matrix m m R) (B ^ k) B
        fun i j a b ↦ (commute_one_apply ((B ^ k) a b) i j).symm, Matrix.mul_one]

variable {R : Type*} [Semiring R]

/-- Powers of `T_m ⊗ₖ 1` equal `T_m ^ k ⊗ₖ 1`. -/
theorem superdiagonalShift_kronecker_one_pow (m n k : ℕ) :
    ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) ^ k =
      ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ^ k) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) R) :=
  kronecker_one_pow (superdiagonalShift m : Matrix (Fin m) (Fin m) R) k

/-- Powers of `1 ⊗ₖ T_n` equal `1 ⊗ₖ T_n ^ k`. -/
theorem one_kronecker_superdiagonalShift_pow (m n k : ℕ) :
    ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k =
      (1 : Matrix (Fin m) (Fin m) R) ⊗ₖ
        ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) :=
  one_kronecker_pow (superdiagonalShift n : Matrix (Fin n) (Fin n) R) k

/-- Powers of `T_m ⊗ₖ T_n` split factorwise as `T_m ^ k ⊗ₖ T_n ^ k` over any semiring. -/
theorem superdiagonalShift_kronecker_pow (m n k : ℕ) :
    ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k =
      ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ^ k) ⊗ₖ
        ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    exact (mul_kronecker_mul_of_commute _ _ _ _ fun i j a b ↦
      commute_superdiagonalShift_pow_apply n k
        ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) i j) a b).symm

/-- If `m ≤ k` or `n ≤ k`, then `(T_m ⊗ₖ T_n) ^ k = 0`. -/
theorem superdiagonalShift_kronecker_pow_eq_zero_of_le {m n k : ℕ} (hk : m ≤ k ∨ n ≤ k) :
    ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k = 0 := by
  rw [superdiagonalShift_kronecker_pow]
  rcases hk with hm | hn
  · rw [superdiagonalShift_pow_eq_zero_of_le hm, zero_kronecker]
  · rw [superdiagonalShift_pow_eq_zero_of_le hn, kronecker_zero]

/-- The `n`-th power of `T_n ⊗ₖ T_n` vanishes over any semiring. -/
@[simp]
theorem superdiagonalShift_kronecker_pow_self_eq_zero (n : ℕ) :
    ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ n = 0 :=
  superdiagonalShift_kronecker_pow_eq_zero_of_le (Or.inl le_rfl)

/-- `T_m ⊗ₖ T_n` is nilpotent over any semiring. -/
theorem isNilpotent_superdiagonalShift_kronecker (m n : ℕ) :
    IsNilpotent ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) :=
  ⟨m, superdiagonalShift_kronecker_pow_eq_zero_of_le (Or.inl le_rfl)⟩

/-- Entrywise formula for `(T_m ⊗ₖ T_n) ^ k`. -/
@[simp, grind =]
theorem superdiagonalShift_kronecker_pow_apply (m n k : ℕ) (i j : Fin m × Fin n) :
    (((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) i j =
      if (i.1 : ℕ) + k = j.1 ∧ (i.2 : ℕ) + k = j.2 then 1 else 0 := by
  rw [superdiagonalShift_kronecker_pow, kronecker_apply,
    superdiagonalShift_pow_apply, superdiagonalShift_pow_apply]
  by_cases h1 : (i.1 : ℕ) + k = j.1 <;> by_cases h2 : (i.2 : ℕ) + k = j.2 <;> simp [h1, h2]

/-- Action of `(T_m ⊗ₖ T_n) ^ k` on `kroneckerVec f g` shifts both coordinates by `k`. -/
theorem superdiagonalShift_kronecker_pow_mulVec_kroneckerVec {m n : ℕ} (k : ℕ)
    (f : Fin m → R) (g : Fin n → R) (i : Fin m × Fin n) :
    ((((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) *ᵥ kroneckerVec f g) i =
      if h : (i.1 : ℕ) + k < m ∧ (i.2 : ℕ) + k < n then
        f ⟨i.1 + k, h.1⟩ * g ⟨i.2 + k, h.2⟩
      else 0 := by
  simp only [mulVec, dotProduct, superdiagonalShift_kronecker_pow_apply, kroneckerVec_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i.1 : ℕ) + k, h.1⟩]
    · rw [Finset.sum_eq_single ⟨(i.2 : ℕ) + k, h.2⟩]
      · simp
      · intro b _ hb; simp [show (i.2 : ℕ) + k ≠ b from fun heq ↦ hb (Fin.ext heq.symm)]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · intro a _ ha; simp [show (i.1 : ℕ) + k ≠ a from fun heq ↦ ha (Fin.ext heq.symm)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.2 fun heq ↦ ?_
    exact False.elim (h ⟨by omega, by omega⟩)

/-- Evaluating `(T_n ⊗ₖ T_n) ^ k *ᵥ kroneckerVec f g` at `(0, 0)` yields `f k * g k` for
`k < n` and `0` otherwise. -/
theorem superdiagonalShift_kronecker_pow_mulVec_kroneckerVec_zero {n : ℕ} [NeZero n] (k : ℕ)
    (f g : Fin n → R) :
    ((((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) *ᵥ kroneckerVec f g) (0, 0) =
      if h : k < n then f ⟨k, h⟩ * g ⟨k, h⟩ else 0 := by
  simpa using superdiagonalShift_kronecker_pow_mulVec_kroneckerVec k f g ((0 : Fin n), (0 : Fin n))

/-- Scalar multiples of `T_m ⊗ₖ T_n` pull scalar powers to the left over any semiring. -/
theorem smul_superdiagonalShift_kronecker_pow (m n : ℕ) (c : R) (k : ℕ) :
    (c • ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) ^ k =
      c ^ k • ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', pow_succ']
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨l₁, l₂⟩ _ ↦ ?_
    simp only [kronecker_apply, superdiagonalShift_apply]
    split_ifs <;> simp

end KroneckerShiftPowers

/-! ### 3. Truncated Neumann inverse for `1 + c • (T ⊗ₖ T)` -/

section KroneckerShiftInv
variable {R : Type*} [Ring R]

/-- The truncated Neumann series `∑ k < n, (-c) ^ k • (T_n ⊗ₖ T_n) ^ k`, inverse to
`1 + c • (T_n ⊗ₖ T_n)`. -/
def kroneckerShiftInv (n : ℕ) (c : R) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  ∑ k ∈ Finset.range n,
    (-c) ^ k • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k

/-- Definitional expansion of `PaperLib.Matrix.kroneckerShiftInv`. -/
theorem kroneckerShiftInv_def (n : ℕ) (c : R) :
    kroneckerShiftInv n c = ∑ k ∈ Finset.range n,
      (-c) ^ k • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k := by rfl

/-- Entrywise formula for `PaperLib.Matrix.kroneckerShiftInv n c`. -/
@[simp, grind =]
theorem kroneckerShiftInv_apply (n : ℕ) (c : R) (i j : Fin n × Fin n) :
    kroneckerShiftInv n c i j =
      if (i.1 : ℕ) ≤ j.1 ∧ (i.2 : ℕ) ≤ j.2 ∧ (j.1 : ℕ) - i.1 = (j.2 : ℕ) - i.2 then
        (-c) ^ ((j.1 : ℕ) - i.1)
      else 0 := by
  rw [kroneckerShiftInv]
  simp only [Matrix.sum_apply, Matrix.smul_apply, superdiagonalShift_kronecker_pow_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ((j.1 : ℕ) - i.1)]
    · rw [ite_eq_left_iff.2 fun hne ↦ absurd ⟨Nat.add_sub_cancel' h.1,
        by rw [h.2.2]; exact Nat.add_sub_cancel' h.2.1⟩ hne]
    · intro k _ hk; rw [ite_eq_right_iff.2 fun heq ↦ absurd (by omega) hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.2 (by omega)))
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun heq ↦
      absurd ⟨by omega, by omega, by omega⟩ h

private lemma kroneckerShiftInv_eq_geom_sum (n : ℕ) (c : R) :
    kroneckerShiftInv n c = ∑ k ∈ Finset.range n,
      ((-c) • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) ^ k :=
  Finset.sum_congr rfl fun k _ ↦ (smul_superdiagonalShift_kronecker_pow n n (-c) k).symm

/-- Right inverse identity: `(1 + c • (T_n ⊗ₖ T_n)) * kroneckerShiftInv n c = 1`. -/
theorem one_add_smul_superdiagonalShift_kronecker_mul_inv (n : ℕ) (c : R) :
    (1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) * kroneckerShiftInv n c = 1 := by
  have h1 :
      1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
          (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) =
        1 - (-c) • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
          (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) := by simp [neg_smul, sub_neg_eq_add]
  rw [h1, kroneckerShiftInv_eq_geom_sum, mul_neg_geom_sum, smul_superdiagonalShift_kronecker_pow,
    superdiagonalShift_kronecker_pow_self_eq_zero, smul_zero, sub_zero]

/-- Left inverse identity: `kroneckerShiftInv n c * (1 + c • (T_n ⊗ₖ T_n)) = 1`. -/
theorem kroneckerShiftInv_mul_one_add_smul_superdiagonalShift_kronecker (n : ℕ) (c : R) :
    kroneckerShiftInv n c * (1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) = 1 := by
  have h1 :
      1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
          (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) =
        1 - (-c) • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
          (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) := by simp [neg_smul, sub_neg_eq_add]
  rw [h1, kroneckerShiftInv_eq_geom_sum, geom_sum_mul_neg, smul_superdiagonalShift_kronecker_pow,
    superdiagonalShift_kronecker_pow_self_eq_zero, smul_zero, sub_zero]

/-- `1 + c • (T_n ⊗ₖ T_n)` is a unit over any ring. -/
theorem isUnit_one_add_smul_superdiagonalShift_kronecker (n : ℕ) (c : R) :
    IsUnit (1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) :=
  ⟨⟨_, kroneckerShiftInv n c, one_add_smul_superdiagonalShift_kronecker_mul_inv n c,
    kroneckerShiftInv_mul_one_add_smul_superdiagonalShift_kronecker n c⟩, rfl⟩

/-- Over a commutative ring, `(1 + c • (T_n ⊗ₖ T_n))⁻¹ = Matrix.kroneckerShiftInv n c`. -/
theorem inv_one_add_smul_superdiagonalShift_kronecker {S : Type*} [CommRing S] (n : ℕ) (c : S) :
    (1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) S) ⊗ₖ
      (superdiagonalShift n : Matrix (Fin n) (Fin n) S)))⁻¹ = kroneckerShiftInv n c :=
  Matrix.inv_eq_right_inv (one_add_smul_superdiagonalShift_kronecker_mul_inv n c)

end KroneckerShiftInv

/-! ### 4. Reindexed `Fin (n * n)` Kronecker shift calculus -/

section KroneckerReindexShift

/-- Powers of `kroneckerReindex T_m T_n` split factorwise over any semiring. -/
theorem kroneckerReindex_superdiagonalShift_pow {R : Type*} [Semiring R] (m n k : ℕ) :
    (kroneckerReindex (superdiagonalShift m : Matrix (Fin m) (Fin m) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k =
      kroneckerReindex ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ^ k)
        ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ k) := by
  change (reindexRingEquiv R finProdFinEquiv
      ((superdiagonalShift m : Matrix (Fin m) (Fin m) R) ⊗ₖ
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) ^ k = _
  rw [← map_pow, superdiagonalShift_kronecker_pow]; rfl

/-- The `n`-th power of `kroneckerReindex T_n T_n` vanishes over any semiring. -/
@[simp]
theorem kroneckerReindex_superdiagonalShift_pow_self_eq_zero {R : Type*} [Semiring R] (n : ℕ) :
    (kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ n = 0 := by
  rw [kroneckerReindex_superdiagonalShift_pow, superdiagonalShift_pow_self_eq_zero,
    kroneckerReindex_zero_left]

/-- Entrywise formula for `(kroneckerReindex T_m T_n) ^ k`. -/
@[simp, grind =]
theorem kroneckerReindex_superdiagonalShift_pow_apply {R : Type*} [Semiring R] (m n k : ℕ)
    (i j : Fin (m * n)) :
    ((kroneckerReindex (superdiagonalShift m : Matrix (Fin m) (Fin m) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) i j =
      if (i.divNat : ℕ) + k = j.divNat ∧ (i.modNat : ℕ) + k = j.modNat then 1 else 0 := by
  rw [kroneckerReindex_superdiagonalShift_pow, kroneckerReindex_apply,
    superdiagonalShift_pow_apply, superdiagonalShift_pow_apply]
  by_cases h1 : (i.divNat : ℕ) + k = j.divNat <;>
    by_cases h2 : (i.modNat : ℕ) + k = j.modNat <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]

/-- Action of `(kroneckerReindex T_m T_n) ^ k` on `kroneckerVec f g ∘ finProdFinEquiv.symm`. -/
theorem kroneckerReindex_superdiagonalShift_pow_mulVec_comp {R : Type*} [CommSemiring R]
    {m n : ℕ} (k : ℕ) (f : Fin m → R) (g : Fin n → R) (i : Fin (m * n)) :
    (((kroneckerReindex (superdiagonalShift m : Matrix (Fin m) (Fin m) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) *ᵥ
        (kroneckerVec f g ∘ finProdFinEquiv.symm)) i =
      if h : (i.divNat : ℕ) + k < m ∧ (i.modNat : ℕ) + k < n then
        f ⟨i.divNat + k, h.1⟩ * g ⟨i.modNat + k, h.2⟩
      else 0 := by
  rw [kroneckerReindex_superdiagonalShift_pow, kroneckerReindex_mulVec_comp,
    _root_.Function.comp_apply,
    finProdFinEquiv_symm_apply, kroneckerVec_apply, superdiagonalShift_pow_mulVec_apply,
    superdiagonalShift_pow_mulVec_apply]
  by_cases h1 : (i.divNat : ℕ) + k < m <;>
    by_cases h2 : (i.modNat : ℕ) + k < n <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceDIte, mul_zero, zero_mul]

/-- Evaluating `(kroneckerReindex T_n T_n) ^ k *ᵥ (kroneckerVec f g ∘ finProdFinEquiv.symm)` at
index `0` yields `f k * g k` for `k < n` and `0` otherwise. -/
theorem kroneckerReindex_superdiagonalShift_pow_mulVec_comp_zero {R : Type*} [CommSemiring R]
    {n : ℕ} [NeZero n] (k : ℕ) (f g : Fin n → R) :
    (((kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k) *ᵥ
        (kroneckerVec f g ∘ finProdFinEquiv.symm)) 0 =
      if h : k < n then f ⟨k, h⟩ * g ⟨k, h⟩ else 0 := by
  simpa using kroneckerReindex_superdiagonalShift_pow_mulVec_comp k f g (0 : Fin (n * n))

section ReindexInv
variable {R : Type*} [Ring R]

/-- Canonical `Fin (n * n)` reindexing of `PaperLib.Matrix.kroneckerShiftInv n c`, inverse to
`1 + c • kroneckerReindex T_n T_n`. -/
def kroneckerReindexShiftInv (n : ℕ) (c : R) : Matrix (Fin (n * n)) (Fin (n * n)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (kroneckerShiftInv n c)

/-- Definitional expansion of `PaperLib.Matrix.kroneckerReindexShiftInv`. -/
theorem kroneckerReindexShiftInv_def (n : ℕ) (c : R) :
    kroneckerReindexShiftInv n c =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (kroneckerShiftInv n c) := by rfl

/-- Truncated geometric sum expansion of `PaperLib.Matrix.kroneckerReindexShiftInv n c`. -/
theorem kroneckerReindexShiftInv_eq_sum (n : ℕ) (c : R) :
    kroneckerReindexShiftInv n c = ∑ k ∈ Finset.range n,
      (-c) ^ k • (kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) ^ k := by
  ext i j
  simp only [kroneckerReindexShiftInv_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finProdFinEquiv_symm_apply, kroneckerShiftInv, Matrix.sum_apply, Matrix.smul_apply,
    superdiagonalShift_kronecker_pow_apply, kroneckerReindex_superdiagonalShift_pow_apply]

/-- Entrywise formula for `PaperLib.Matrix.kroneckerReindexShiftInv n c`. -/
@[simp, grind =]
theorem kroneckerReindexShiftInv_apply (n : ℕ) (c : R) (i j : Fin (n * n)) :
    kroneckerReindexShiftInv n c i j =
      if (i.divNat : ℕ) ≤ j.divNat ∧ (i.modNat : ℕ) ≤ j.modNat ∧
          (j.divNat : ℕ) - i.divNat = (j.modNat : ℕ) - i.modNat then
        (-c) ^ ((j.divNat : ℕ) - i.divNat)
      else 0 := by simp [kroneckerReindexShiftInv_def]

private lemma one_add_smul_kroneckerReindex_eq_reindexRingEquiv (n : ℕ) (c : R) :
    1 + c • kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
        (superdiagonalShift n : Matrix (Fin n) (Fin n) R) =
      reindexRingEquiv R finProdFinEquiv
        (1 + c • ((superdiagonalShift n : Matrix (Fin n) (Fin n) R) ⊗ₖ
          (superdiagonalShift n : Matrix (Fin n) (Fin n) R))) := by
  rw [map_add, map_one, coe_reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_smul]; rfl

/-- Right inverse identity for `PaperLib.Matrix.kroneckerReindexShiftInv`. -/
theorem one_add_smul_kroneckerReindex_superdiagonalShift_mul_inv (n : ℕ) (c : R) :
    (1 + c • kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) * kroneckerReindexShiftInv n c = 1 := by
  change _ * reindexRingEquiv R finProdFinEquiv (kroneckerShiftInv n c) = 1
  rw [one_add_smul_kroneckerReindex_eq_reindexRingEquiv, ← map_mul,
    one_add_smul_superdiagonalShift_kronecker_mul_inv, map_one]

/-- Left inverse identity for `PaperLib.Matrix.kroneckerReindexShiftInv`. -/
theorem kroneckerReindexShiftInv_mul_one_add_smul_kroneckerReindex (n : ℕ) (c : R) :
    kroneckerReindexShiftInv n c * (1 + c • kroneckerReindex
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) = 1 := by
  change reindexRingEquiv R finProdFinEquiv (kroneckerShiftInv n c) * _ = 1
  rw [one_add_smul_kroneckerReindex_eq_reindexRingEquiv, ← map_mul,
    kroneckerShiftInv_mul_one_add_smul_superdiagonalShift_kronecker, map_one]

/-- `1 + c • kroneckerReindex T_n T_n` is a unit over any ring. -/
theorem isUnit_one_add_smul_kroneckerReindex_superdiagonalShift (n : ℕ) (c : R) :
    IsUnit (1 + c • kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) R)
      (superdiagonalShift n : Matrix (Fin n) (Fin n) R)) :=
  ⟨⟨_, kroneckerReindexShiftInv n c,
    one_add_smul_kroneckerReindex_superdiagonalShift_mul_inv n c,
    kroneckerReindexShiftInv_mul_one_add_smul_kroneckerReindex n c⟩, rfl⟩

/-- Over a commutative ring, `(1 + c • kroneckerReindex T_n T_n)⁻¹ =
PaperLib.Matrix.kroneckerReindexShiftInv n c`. -/
theorem inv_one_add_smul_kroneckerReindex_superdiagonalShift {S : Type*} [CommRing S]
    (n : ℕ) (c : S) :
    (1 + c • kroneckerReindex (superdiagonalShift n : Matrix (Fin n) (Fin n) S)
      (superdiagonalShift n : Matrix (Fin n) (Fin n) S))⁻¹ = kroneckerReindexShiftInv n c :=
  Matrix.inv_eq_right_inv (one_add_smul_kroneckerReindex_superdiagonalShift_mul_inv n c)

end ReindexInv
end KroneckerReindexShift

/-! ### 5. Nontrivial low-dimensional Kronecker shift witnesses -/

section Witnesses

/-- On `Fin 3 × Fin 3` over any nontrivial semiring, `(T_3 ⊗ₖ T_3) ^ 2 ≠ 0`. -/
theorem superdiagonalShift_kronecker_fin_three_sq_ne_zero {R : Type*} [Semiring R] [Nontrivial R] :
    ((superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ
      (superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) R)) ^ 2 ≠ 0 := by
  intro h
  have h02 := congrFun (congrFun h (0, 0)) (2, 2)
  rw [superdiagonalShift_kronecker_pow_apply, Matrix.zero_apply] at h02
  simp at h02

/-- Explicit `Fin 2` witness over `ℤ` for `PaperLib.Matrix.kroneckerReindex`,
`PaperLib.Matrix.kroneckerVec`, and `PaperLib.Matrix.kroneckerReindexShiftInv`. -/
private theorem kroneckerReindex_superdiagonalShift_fin_two_int_witness :
    ((kroneckerReindex (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℤ)
        (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (kroneckerVec (![3, 5] : Fin 2 → ℤ) (![7, 11] : Fin 2 → ℤ) ∘
          finProdFinEquiv.symm)) 0 = 55) ∧
      (kroneckerReindexShiftInv 2 (2 : ℤ)) 0 3 = -2 ∧
      (1 + (2 : ℤ) • kroneckerReindex (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℤ)
          (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) ℤ)) *
        kroneckerReindexShiftInv 2 2 = 1 := by
  refine ⟨?_, ?_, one_add_smul_kroneckerReindex_superdiagonalShift_mul_inv 2 2⟩
  · simpa [pow_one] using
      kroneckerReindex_superdiagonalShift_pow_mulVec_comp_zero 1 (![3, 5] : Fin 2 → ℤ) ![7, 11]
  · rw [kroneckerReindexShiftInv_apply]; decide

end Witnesses

end PaperLib.Matrix
