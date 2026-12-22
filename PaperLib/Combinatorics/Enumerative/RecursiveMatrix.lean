module

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.Combinatorics.Enumerative.Catalan.Hankel
import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation

/-!
# Recursive Matrices, Catalan-Like Numbers, and Hankel Determinants

Develops Aigner's theory of recursive matrices, Catalan-like sequences, tridiagonal transition
matrices, and Hankel determinant factorizations over commutative semirings and rings:

- `Combinatorics.recursiveMatrix b c n k` (where `c k` represents Aigner's $c_{k+1}$) with
  zeroth column `Combinatorics.catalanLike b c n` and weight products
  `Combinatorics.catalanLikeProd c k = ∏ i ∈ Finset.range k, c i`.
- Addition identity `sum_mul_recursiveMatrix_mul_catalanLikeProd`, LDLᵀ factorization
  `Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose`, unit-triangular determinant
  `Matrix.det_recursiveMatrixBlock_eq_one`, and `Matrix.det_hankelBlock_catalanLike`.
- Tridiagonal transition matrix `Combinatorics.recTridiagMatrix`, row-step and matrix-power
  identities, and shifted Hankel determinant `det_hankelBlock_catalanLike_succ_shift`.
- Witnesses bridging `catalanLike` to `Nat.motzkin` and `catalan` with unit Hankel determinants.

## Main declarations

- `Combinatorics.recursiveMatrix`, `Combinatorics.recursiveMatrix_def`,
  `Combinatorics.recursiveMatrix_zero`, `Combinatorics.recursiveMatrix_succ`,
  `Combinatorics.recursiveMatrix_succ_zero`, `Combinatorics.recursiveMatrix_succ_succ`,
  `Combinatorics.recursiveMatrix_eq_zero_of_lt`, `Combinatorics.recursiveMatrix_self`,
  `Combinatorics.map_recursiveMatrix`, `Combinatorics.catalanLike`,
  `Combinatorics.catalanLike_def`, `Combinatorics.catalanLike_zero`,
  `Combinatorics.catalanLike_succ`, `Combinatorics.map_catalanLike`,
  `Combinatorics.catalanLikeProd`, `Combinatorics.catalanLikeProd_def`,
  `Combinatorics.catalanLikeProd_zero`, `Combinatorics.catalanLikeProd_succ`,
  `Combinatorics.map_catalanLikeProd`.
- `Combinatorics.sum_mul_recursiveMatrix_mul_catalanLikeProd`,
  `Combinatorics.sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt`,
  `Combinatorics.sum_range_succ_mul_recursiveMatrix_mul_catalanLikeProd`,
  `Combinatorics.sum_univ_mul_recursiveMatrix_mul_catalanLikeProd`.
- `Matrix.hankelBlock`, `Matrix.hankelBlock_def`, `Matrix.hankelBlock_apply`,
  `Matrix.hankelBlock_transpose`, `Matrix.map_hankelBlock`, `Matrix.recursiveMatrixBlock`,
  `Matrix.recursiveMatrixBlock_def`, `Matrix.recursiveMatrixBlock_apply`,
  `Matrix.map_recursiveMatrixBlock`, `Matrix.recursiveMatrixBlock_isLowerTriangular`,
  `Matrix.recursiveMatrixBlock_diag`,
  `Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose`,
  `Matrix.det_recursiveMatrixBlock_eq_one`, `Matrix.det_hankelBlock_catalanLike`,
  `Matrix.det_hankelBlock_catalanLike_range`, `Matrix.det_hankelBlock_catalanLike_succ`.
- `Combinatorics.recTridiagMatrix`, `Combinatorics.recTridiagMatrix_def`,
  `Combinatorics.recTridiagMatrix_apply`, `Combinatorics.map_recTridiagMatrix`,
  `Combinatorics.vecMul_recTridiagMatrix`,
  `Combinatorics.recursiveMatrixBlock_mul_recTridiagMatrix_apply`,
  `Combinatorics.recTridiagMatrix_pow_zero_apply`, `Combinatorics.hankelBlock_catalanLike_succ_eq`,
  `Combinatorics.det_hankelBlock_catalanLike_succ_shift`.
- `Combinatorics.recursiveMatrix_motzkin_eq_coeff`, `Combinatorics.catalanLike_motzkin`,
  `Combinatorics.catalanLike_motzkin_cast`, `Combinatorics.recursiveMatrix_catalan_eq_coeff`,
  `Combinatorics.catalanLike_catalan`, `Combinatorics.catalanLike_catalan_update`,
  `Combinatorics.catalanLike_catalan_succ`, `Combinatorics.det_hankelBlock_motzkin`,
  `Combinatorics.det_hankelBlock_catalan`, `Combinatorics.det_hankelBlock_catalan_succ`,
  `Combinatorics.hankelBlock_witnesses`.

## References

* Huyile Liang, Yaling Wang, Yi Wang, *Analytic aspects of generalized central trinomial
  coefficients*, arXiv:2303.06922 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Combinatorics

/-! ### Recursive matrices, Catalan-like sequences, and basic API -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Aigner's recursive matrix entry `a(n, k)` attached to diagonal sequence `b : ℕ → R` and
superdiagonal sequence `c : ℕ → R` (where `c k` represents Aigner's $c_{k+1}$):
$a(0, k) = \delta_{k, 0}$ and
$a(n + 1, k) = a(n, k - 1) + b_k a(n, k) + c_k a(n, k + 1)$ (with $a(n, -1) = 0$). -/
def recursiveMatrix (b c : ℕ → R) : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    (if k = 0 then 0 else recursiveMatrix b c n (k - 1)) +
      b k * recursiveMatrix b c n k +
      c k * recursiveMatrix b c n (k + 1)

/-- Pattern-matching definitional unfolding of `Combinatorics.recursiveMatrix`. -/
theorem recursiveMatrix_def (b c : ℕ → R) (n k : ℕ) :
    recursiveMatrix b c n k =
      match n with
      | 0 => if k = 0 then 1 else 0
      | m + 1 =>
        (if k = 0 then 0 else recursiveMatrix b c m (k - 1)) +
          b k * recursiveMatrix b c m k +
          c k * recursiveMatrix b c m (k + 1) := by cases n <;> rfl

/-- Row `0` of `recursiveMatrix b c` has `1` at column `0` and `0` elsewhere. -/
@[simp] theorem recursiveMatrix_zero (b c : ℕ → R) (k : ℕ) :
    recursiveMatrix b c 0 k = if k = 0 then 1 else 0 := rfl

/-- Recurrence equation for `recursiveMatrix b c (n + 1) k`. -/
theorem recursiveMatrix_succ (b c : ℕ → R) (n k : ℕ) :
    recursiveMatrix b c (n + 1) k =
      (if k = 0 then 0 else recursiveMatrix b c n (k - 1)) +
        b k * recursiveMatrix b c n k +
        c k * recursiveMatrix b c n (k + 1) := rfl

/-- Boundary recurrence at column `0`: $a(n + 1, 0) = b_0 a(n, 0) + c_0 a(n, 1)$. -/
theorem recursiveMatrix_succ_zero (b c : ℕ → R) (n : ℕ) :
    recursiveMatrix b c (n + 1) 0 =
      b 0 * recursiveMatrix b c n 0 + c 0 * recursiveMatrix b c n 1 := by
  simp [recursiveMatrix_succ]

/-- Interior recurrence at column `k + 1`:
$a(n + 1, k + 1) = a(n, k) + b_{k+1} a(n, k + 1) + c_{k+1} a(n, k + 2)$. -/
theorem recursiveMatrix_succ_succ (b c : ℕ → R) (n k : ℕ) :
    recursiveMatrix b c (n + 1) (k + 1) =
      recursiveMatrix b c n k +
        b (k + 1) * recursiveMatrix b c n (k + 1) +
        c (k + 1) * recursiveMatrix b c n (k + 2) := by
  simp [recursiveMatrix_succ]

/-- Lower-triangular vanishing: `recursiveMatrix b c n k = 0` whenever `n < k`. -/
theorem recursiveMatrix_eq_zero_of_lt {b c : ℕ → R} {n k : ℕ} (h : n < k) :
    recursiveMatrix b c n k = 0 := by
  induction n generalizing k with
  | zero => rw [recursiveMatrix_zero, ite_eq_right (Nat.ne_of_gt h)]
  | succ n ih =>
    rw [recursiveMatrix_succ, ite_eq_right (by omega), ih (by omega), ih (by omega), ih (by omega),
      mul_zero, mul_zero, add_zero, add_zero]

/-- Main diagonal of `recursiveMatrix b c`: `recursiveMatrix b c n n = 1` for all `n`. -/
@[simp] theorem recursiveMatrix_self (b c : ℕ → R) (n : ℕ) : recursiveMatrix b c n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recursiveMatrix_succ_succ, ih, recursiveMatrix_eq_zero_of_lt (by omega : n < n + 1),
      recursiveMatrix_eq_zero_of_lt (by omega : n < n + 2), mul_zero, mul_zero, add_zero, add_zero]

/-- Semiring homomorphisms commute with `Combinatorics.recursiveMatrix`. -/
@[simp] theorem map_recursiveMatrix {S : Type*} [Semiring S] (φ : R →+* S) (b c : ℕ → R)
    (n k : ℕ) : φ (recursiveMatrix b c n k) = recursiveMatrix (φ ∘ b) (φ ∘ c) n k := by
  induction n generalizing k with
  | zero => simp only [recursiveMatrix_zero]; split_ifs <;> simp
  | succ n ih =>
    rw [recursiveMatrix_succ, recursiveMatrix_succ, map_add, map_add, map_mul, map_mul, ih, ih]
    congr 2; split_ifs <;> simp [ih]

/-- The Catalan-like sequence attached to `(b, c)` is `recursiveMatrix b c n 0`. -/
def catalanLike (b c : ℕ → R) (n : ℕ) : R := recursiveMatrix b c n 0

/-- Definitional unfolding of `Combinatorics.catalanLike`. -/
theorem catalanLike_def (b c : ℕ → R) (n : ℕ) :
    catalanLike b c n = recursiveMatrix b c n 0 := rfl

/-- Initial value `catalanLike b c 0 = 1`. -/
@[simp] theorem catalanLike_zero (b c : ℕ → R) : catalanLike b c 0 = 1 := by
  simp [catalanLike_def]

/-- Boundary step
`catalanLike b c (n + 1) = b 0 * catalanLike b c n + c 0 * recursiveMatrix b c n 1`. -/
theorem catalanLike_succ (b c : ℕ → R) (n : ℕ) :
    catalanLike b c (n + 1) = b 0 * catalanLike b c n + c 0 * recursiveMatrix b c n 1 := by
  rw [catalanLike_def, catalanLike_def, recursiveMatrix_succ_zero]

/-- Semiring homomorphisms commute with `Combinatorics.catalanLike`. -/
@[simp] theorem map_catalanLike {S : Type*} [Semiring S] (φ : R →+* S) (b c : ℕ → R) (n : ℕ) :
    φ (catalanLike b c n) = catalanLike (φ ∘ b) (φ ∘ c) n := by simp [catalanLike_def]

end Semiring

section CatalanLikeProd

variable {R : Type*} [CommMonoid R]

/-- Cumulative weight product `∏ i ∈ Finset.range k, c i` appearing in Aigner's orthogonality and
Hankel determinant formulas. -/
def catalanLikeProd (c : ℕ → R) (k : ℕ) : R := ∏ i ∈ Finset.range k, c i

/-- Definitional unfolding of `Combinatorics.catalanLikeProd`. -/
theorem catalanLikeProd_def (c : ℕ → R) (k : ℕ) :
    catalanLikeProd c k = ∏ i ∈ Finset.range k, c i := rfl

/-- Empty weight product `catalanLikeProd c 0 = 1`. -/
@[simp] theorem catalanLikeProd_zero (c : ℕ → R) : catalanLikeProd c 0 = 1 := by
  simp [catalanLikeProd_def]

/-- Successor formula `catalanLikeProd c (k + 1) = catalanLikeProd c k * c k`. -/
@[simp] theorem catalanLikeProd_succ (c : ℕ → R) (k : ℕ) :
    catalanLikeProd c (k + 1) = catalanLikeProd c k * c k := by
  simp [catalanLikeProd_def, Finset.prod_range_succ]

/-- Monoid homomorphisms commute with `Combinatorics.catalanLikeProd`. -/
@[simp] theorem map_catalanLikeProd {S : Type*} [CommMonoid S] (φ : R →* S) (c : ℕ → R)
    (k : ℕ) : φ (catalanLikeProd c k) = catalanLikeProd (φ ∘ c) k := by
  simp [catalanLikeProd_def, map_prod]

end CatalanLikeProd

/-! ### Aigner addition identity and weighted orthogonality -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma sum_range_mul_recursiveMatrix_eq_min (b c : ℕ → R) (m n : ℕ) {N : ℕ}
    (hN : min m n < N) :
    ∑ k ∈ Finset.range N,
        recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k =
      ∑ k ∈ Finset.range (min m n + 1),
        recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k := by
  refine (Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rcases lt_or_ge m k with hmk | hkm
  · rw [recursiveMatrix_eq_zero_of_lt hmk, zero_mul, zero_mul]
  · rw [recursiveMatrix_eq_zero_of_lt (by omega : n < k), mul_zero, zero_mul]

/-- **Aigner's addition identity (full-range form).** Over any commutative semiring `R`, for any
`m, n : ℕ` and any cutoff `N > min m n`,
$\sum_{k < N} a(m, k)\, a(n, k)\, p_k = a(m + n, 0)$. -/
theorem sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt (b c : ℕ → R) {m n N : ℕ}
    (hN : min m n < N) :
    ∑ k ∈ Finset.range N,
        recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k =
      catalanLike b c (m + n) := by
  suffices hmain : ∀ m' n' : ℕ,
      ∑ k ∈ Finset.range (min m' n' + 1),
          recursiveMatrix b c m' k * recursiveMatrix b c n' k * catalanLikeProd c k =
        catalanLike b c (m' + n') by
    rw [sum_range_mul_recursiveMatrix_eq_min b c m n hN, hmain m n]
  intro m'
  induction m' with
  | zero => intro n'; simp [catalanLike_def]
  | succ m' ih =>
    intro n'
    let K := m' + n' + 2
    have hK1 : min (m' + 1) n' < K := by dsimp [K]; omega
    have hK2 : min m' (n' + 1) < K := by dsimp [K]; omega
    rw [← sum_range_mul_recursiveMatrix_eq_min b c (m' + 1) n' hK1]
    have hterm : ∀ k ∈ Finset.range K,
        recursiveMatrix b c (m' + 1) k * recursiveMatrix b c n' k * catalanLikeProd c k =
          (if k = 0 then 0 else
              recursiveMatrix b c m' (k - 1) * recursiveMatrix b c n' k * catalanLikeProd c k) +
            recursiveMatrix b c m' k * (b k * recursiveMatrix b c n' k) * catalanLikeProd c k +
            recursiveMatrix b c m' (k + 1) *
              (c k * recursiveMatrix b c n' k * catalanLikeProd c k) := by
      intro k _; rw [recursiveMatrix_succ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS1 :
        ∑ k ∈ Finset.range K,
            (if k = 0 then 0 else
              recursiveMatrix b c m' (k - 1) * recursiveMatrix b c n' k * catalanLikeProd c k) =
          ∑ k ∈ Finset.range K,
            recursiveMatrix b c m' k * (c k * recursiveMatrix b c n' (k + 1)) *
              catalanLikeProd c k := by
      rw [show K = (m' + n' + 1) + 1 from rfl, Finset.sum_range_succ' _ (m' + n' + 1),
        Finset.sum_range_succ _ (m' + n' + 1)]
      rw [ite_eq_left rfl, add_zero,
        recursiveMatrix_eq_zero_of_lt (by omega : m' < m' + n' + 1), zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, catalanLikeProd_succ]; ring
    have hS3 :
        ∑ k ∈ Finset.range K,
            recursiveMatrix b c m' (k + 1) *
              (c k * recursiveMatrix b c n' k * catalanLikeProd c k) =
          ∑ k ∈ Finset.range K,
            recursiveMatrix b c m' k * (if k = 0 then 0 else recursiveMatrix b c n' (k - 1)) *
              catalanLikeProd c k := by
      rw [show K = (m' + n' + 1) + 1 from rfl, Finset.sum_range_succ _ (m' + n' + 1),
        Finset.sum_range_succ' _ (m' + n' + 1)]
      rw [recursiveMatrix_eq_zero_of_lt (by omega : m' < m' + n' + 1 + 1), zero_mul, add_zero,
        ite_eq_left rfl, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, catalanLikeProd_succ]; ring
    rw [hS1, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb :
        ∑ k ∈ Finset.range K,
            ((recursiveMatrix b c m' k * (c k * recursiveMatrix b c n' (k + 1)) *
                catalanLikeProd c k +
              recursiveMatrix b c m' k * (b k * recursiveMatrix b c n' k) *
                catalanLikeProd c k) +
              recursiveMatrix b c m' k *
                (if k = 0 then 0 else recursiveMatrix b c n' (k - 1)) *
                catalanLikeProd c k) =
          ∑ k ∈ Finset.range K,
            recursiveMatrix b c m' k * recursiveMatrix b c (n' + 1) k * catalanLikeProd c k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [recursiveMatrix_succ]; ring
    rw [hcomb, sum_range_mul_recursiveMatrix_eq_min b c m' (n' + 1) hK2, ih (n' + 1),
      show m' + (n' + 1) = m' + 1 + n' by omega]

/-- **Aigner's addition identity (minimal range form).** Over any commutative semiring `R`,
$\sum_{k=0}^{\min(m, n)} a(m, k)\, a(n, k)\, p_k = a(m + n, 0)$. -/
theorem sum_mul_recursiveMatrix_mul_catalanLikeProd (b c : ℕ → R) (m n : ℕ) :
    ∑ k ∈ Finset.range (min m n + 1),
        recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k =
      catalanLike b c (m + n) :=
  sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt b c (Nat.lt_succ_self (min m n))

/-- **Aigner's addition identity (cutoff `N ≥ max m n` form).** Over any commutative semiring `R`,
for every `N ≥ max m n`,
$\sum_{k=0}^{N} a(m, k)\, a(n, k)\, p_k = a(m + n, 0)$. -/
theorem sum_range_succ_mul_recursiveMatrix_mul_catalanLikeProd (b c : ℕ → R) {m n N : ℕ}
    (hN : max m n ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        recursiveMatrix b c m k * recursiveMatrix b c n k * catalanLikeProd c k =
      catalanLike b c (m + n) :=
  sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt b c (by omega : min m n < N + 1)

/-- Finite-index (`Fin N`) form of Aigner's addition identity. -/
theorem sum_univ_mul_recursiveMatrix_mul_catalanLikeProd (b c : ℕ → R) {N : ℕ} (i j : Fin N) :
    ∑ k : Fin N,
        recursiveMatrix b c i.val k.val * recursiveMatrix b c j.val k.val * catalanLikeProd c
            k.val =
      catalanLike b c (i.val + j.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    recursiveMatrix b c i.val k * recursiveMatrix b c j.val k * catalanLikeProd c k)]
  exact sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt b c (by omega)

end CommSemiring

end Combinatorics

/-! ### Hankel and recursive matrix blocks, factorization, and determinants -/

namespace Matrix

section HankelDef

variable {R : Type*}

/-- The `N × N` Hankel matrix block `H_N(a)` with `(i, j)`-entry `a (i + j)`. -/
def hankelBlock (a : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ a (i.val + j.val)

/-- Definitional unfolding of `Matrix.hankelBlock`. -/
theorem hankelBlock_def (a : ℕ → R) (N : ℕ) :
    hankelBlock a N = Matrix.of fun i j ↦ a (i.val + j.val) := rfl

/-- Entry evaluation of `Matrix.hankelBlock`. -/
@[simp]
theorem hankelBlock_apply (a : ℕ → R) (N : ℕ) (i j : Fin N) :
    hankelBlock a N i j = a (i.val + j.val) := rfl

/-- Every Hankel matrix block is symmetric (`(hankelBlock a N)ᵀ = hankelBlock a N`). -/
@[simp]
theorem hankelBlock_transpose (a : ℕ → R) (N : ℕ) :
    (hankelBlock a N)ᵀ = hankelBlock a N := by
  ext i j; simp [Nat.add_comm]

/-- Any function `φ` maps `hankelBlock a N` to `hankelBlock (φ ∘ a) N`. -/
@[simp]
theorem map_hankelBlock {S : Type*} (φ : R → S) (a : ℕ → R) (N : ℕ) :
    (hankelBlock a N).map φ = hankelBlock (φ ∘ a) N := by
  ext i j; simp

end HankelDef

section BlockSemiring

variable {R : Type*} [Semiring R]

/-- Leading `N × N` block of Aigner's recursive matrix `Combinatorics.recursiveMatrix b c`. -/
def recursiveMatrixBlock (b c : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ Combinatorics.recursiveMatrix b c i.val j.val

/-- Definitional unfolding of `Matrix.recursiveMatrixBlock`. -/
theorem recursiveMatrixBlock_def (b c : ℕ → R) (N : ℕ) :
    recursiveMatrixBlock b c N =
        Matrix.of fun i j ↦ Combinatorics.recursiveMatrix b c i.val j.val :=
  rfl

/-- Entry evaluation of `Matrix.recursiveMatrixBlock`. -/
@[simp]
theorem recursiveMatrixBlock_apply (b c : ℕ → R) (N : ℕ) (i j : Fin N) :
    recursiveMatrixBlock b c N i j = Combinatorics.recursiveMatrix b c i.val j.val := rfl

/-- Semiring homomorphisms preserve `Matrix.recursiveMatrixBlock`. -/
@[simp]
theorem map_recursiveMatrixBlock {S : Type*} [Semiring S] (φ : R →+* S) (b c : ℕ → R) (N : ℕ) :
    (recursiveMatrixBlock b c N).map φ = recursiveMatrixBlock (φ ∘ b) (φ ∘ c) N := by
  ext i j; simp

/-- `recursiveMatrixBlock b c N` is lower triangular. -/
theorem recursiveMatrixBlock_isLowerTriangular (b c : ℕ → R) (N : ℕ) :
    (recursiveMatrixBlock b c N).IsLowerTriangular := fun _ _ hij ↦
  Combinatorics.recursiveMatrix_eq_zero_of_lt hij

/-- Diagonal entries of `recursiveMatrixBlock b c N` are all `1`. -/
theorem recursiveMatrixBlock_diag (b c : ℕ → R) (N : ℕ) (i : Fin N) :
    recursiveMatrixBlock b c N i i = 1 :=
  Combinatorics.recursiveMatrix_self b c i.val

end BlockSemiring

section BlockCommSemiring

variable {R : Type*} [CommSemiring R]

/-- **LDLᵀ factorization of the Hankel block of a Catalan-like sequence.**
Over any commutative semiring `R`,
$H_N(a_{\bullet,0}) = A_N\, \mathrm{diag}(p_0, \dots, p_{N-1})\, A_N^{\mathsf{T}}$. -/
theorem hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose (b c : ℕ → R) (N : ℕ) :
    hankelBlock (Combinatorics.catalanLike b c) N =
      recursiveMatrixBlock b c N *
        Matrix.diagonal (fun k : Fin N ↦ Combinatorics.catalanLikeProd c k.val) *
        (recursiveMatrixBlock b c N)ᵀ := by
  ext i j
  rw [hankelBlock_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, recursiveMatrixBlock_apply]
  rw [← Combinatorics.sum_univ_mul_recursiveMatrix_mul_catalanLikeProd b c i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end BlockCommSemiring

section BlockCommRing

variable {R : Type*} [CommRing R]

/-- `recursiveMatrixBlock b c N` is lower unitriangular and therefore has determinant `1`. -/
theorem det_recursiveMatrixBlock_eq_one (b c : ℕ → R) (N : ℕ) :
    (recursiveMatrixBlock b c N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (recursiveMatrixBlock_isLowerTriangular b c N)]
  simp

/-- **Aigner's Hankel determinant formula.** Over any commutative ring `R`,
$\det H_N(a_{\bullet,0}) = \prod_{k \in \mathrm{Fin}\, N} p_k$. -/
theorem det_hankelBlock_catalanLike (b c : ℕ → R) (N : ℕ) :
    (hankelBlock (Combinatorics.catalanLike b c) N).det =
      ∏ k : Fin N, Combinatorics.catalanLikeProd c k.val := by
  rw [hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose, det_recursiveMatrixBlock_eq_one, one_mul, mul_one]

/-- Range-product form of Aigner's Hankel determinant formula for any `N`. -/
theorem det_hankelBlock_catalanLike_range (b c : ℕ → R) (N : ℕ) :
    (hankelBlock (Combinatorics.catalanLike b c) N).det =
      ∏ k ∈ Finset.range N, Combinatorics.catalanLikeProd c k := by
  rw [det_hankelBlock_catalanLike, Fin.prod_univ_eq_prod_range]

/-- Range-product form of Aigner's Hankel determinant formula for order `n + 1`. -/
theorem det_hankelBlock_catalanLike_succ (b c : ℕ → R) (n : ℕ) :
    (hankelBlock (Combinatorics.catalanLike b c) (n + 1)).det =
      ∏ k ∈ Finset.range (n + 1), Combinatorics.catalanLikeProd c k :=
  det_hankelBlock_catalanLike_range b c (n + 1)

end BlockCommRing

end Matrix

/-! ### Tridiagonal transition matrix and shifted Hankel determinant -/

namespace Combinatorics

section TridiagSemiring

variable {R : Type*} [Semiring R]

/-- Aigner's `N × N` tridiagonal transition matrix `T_N(b, c)` with `1` on the superdiagonal,
`b j` on the diagonal, and `c j` on the subdiagonal, so that right multiplication shifts row `n`
of `recursiveMatrix b c` to row `n + 1`. -/
def recTridiagMatrix (b c : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then 1
    else if i.val = j.val then b j.val
    else if i.val = j.val + 1 then c j.val
    else 0

/-- Definitional unfolding of `Combinatorics.recTridiagMatrix`. -/
theorem recTridiagMatrix_def (b c : ℕ → R) (N : ℕ) :
    recTridiagMatrix b c N =
      Matrix.of fun i j ↦
        if i.val + 1 = j.val then 1
        else if i.val = j.val then b j.val
        else if i.val = j.val + 1 then c j.val
        else 0 := rfl

/-- Entry evaluation of `Combinatorics.recTridiagMatrix`. -/
@[simp]
theorem recTridiagMatrix_apply (b c : ℕ → R) (N : ℕ) (i j : Fin N) :
    recTridiagMatrix b c N i j =
      if i.val + 1 = j.val then 1
      else if i.val = j.val then b j.val
      else if i.val = j.val + 1 then c j.val
      else 0 := rfl

/-- Semiring homomorphisms preserve `Combinatorics.recTridiagMatrix`. -/
@[simp]
theorem map_recTridiagMatrix {S : Type*} [Semiring S] (φ : R →+* S) (b c : ℕ → R) (N : ℕ) :
    (recTridiagMatrix b c N).map φ = recTridiagMatrix (φ ∘ b) (φ ∘ c) N := by
  ext i j
  simp only [Matrix.map_apply, recTridiagMatrix_apply, Function.comp_apply]
  split_ifs <;> simp

end TridiagSemiring

section TridiagComm

variable {R : Type*} [CommSemiring R]

private lemma sum_univ_recursiveMatrix_mul_recTridiag (b c : ℕ → R) {N n : ℕ} (hn : n < N)
    (j : Fin N) :
    ∑ i : Fin N, recursiveMatrix b c n i.val * recTridiagMatrix b c N i j =
      recursiveMatrix b c (n + 1) j.val := by
  classical
  have hsuper :
      (if j.val = 0 then (0 : R) else recursiveMatrix b c n (j.val - 1)) =
        ∑ i : Fin N, if i.val + 1 = j.val then recursiveMatrix b c n i.val else 0 := by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · simp [hj0]
    · rw [ite_eq_right hjpos.ne', Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [show j.val - 1 + 1 = j.val by omega]
      · intro i _ hij; exact ite_eq_right fun h ↦ hij (Fin.ext (by dsimp; omega))
      · intro hj; exact absurd (Finset.mem_univ _) hj
  have hdiag :
      b j.val * recursiveMatrix b c n j.val =
        ∑ i : Fin N, if i.val = j.val then recursiveMatrix b c n i.val * b j.val else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij; exact ite_eq_right fun h ↦ hij (Fin.ext h)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsub :
      c j.val * recursiveMatrix b c n (j.val + 1) =
        ∑ i : Fin N, if i.val = j.val + 1 then recursiveMatrix b c n i.val * c j.val else 0 := by
    by_cases hlt : j.val + 1 < N
    · rw [Finset.sum_eq_single ⟨j.val + 1, hlt⟩]
      · simp [mul_comm]
      · intro i _ hij; exact ite_eq_right fun h ↦ hij (Fin.ext h)
      · intro hj; exact absurd (Finset.mem_univ _) hj
    · rw [recursiveMatrix_eq_zero_of_lt (by omega : n < j.val + 1), mul_zero,
        Finset.sum_eq_zero]
      intro i _; exact ite_eq_right (by omega)
  rw [recursiveMatrix_succ, hsuper, hdiag, hsub, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [recTridiagMatrix_apply]
  by_cases h1 : i.val + 1 = j.val
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · by_cases h2 : i.val = j.val
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2,
        ite_eq_right (by omega)]
      ring
    · by_cases h3 : i.val = j.val + 1
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
          ite_eq_left h3, ite_eq_left h3]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
          ite_eq_right h3, ite_eq_right h3]
        ring

/-- **Row step identity for `recTridiagMatrix`.** For every `n < N`, right multiplication of the
`n`-th row vector of `recursiveMatrix b c` by `recTridiagMatrix b c N` produces row `n + 1`. -/
theorem vecMul_recTridiagMatrix {b c : ℕ → R} {N n : ℕ} (hn : n < N) :
    Matrix.vecMul (fun j : Fin N ↦ recursiveMatrix b c n j.val) (recTridiagMatrix b c N) =
      fun j : Fin N ↦ recursiveMatrix b c (n + 1) j.val := by
  ext j; exact sum_univ_recursiveMatrix_mul_recTridiag b c hn j

/-- **Matrix row step identity.** For all `i, j : Fin N`, the `(i, j)`-entry of
`recursiveMatrixBlock b c N * recTridiagMatrix b c N` equals `recursiveMatrix b c (i + 1) j`. -/
theorem recursiveMatrixBlock_mul_recTridiagMatrix_apply (b c : ℕ → R) {N : ℕ} (i j : Fin N) :
    (Matrix.recursiveMatrixBlock b c N * recTridiagMatrix b c N) i j =
      recursiveMatrix b c (i.val + 1) j.val := by
  simp only [Matrix.mul_apply, Matrix.recursiveMatrixBlock_apply]
  exact sum_univ_recursiveMatrix_mul_recTridiag b c i.isLt j

/-- The `0`-th row of `(recTridiagMatrix b c N) ^ n` agrees with row `n` of `recursiveMatrix b c`
for every `n < N`. -/
theorem recTridiagMatrix_pow_zero_apply (b c : ℕ → R) {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : n < N)
    (j : Fin N) :
    ((recTridiagMatrix b c N) ^ n) ⟨0, hN⟩ j = recursiveMatrix b c n j.val := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih (by omega)]
    exact sum_univ_recursiveMatrix_mul_recTridiag b c (by omega) j

/-- Factorization of the shifted Hankel block $H_N^{(1)}(a_{\bullet,0})$ with `(i, j)`-entry
`catalanLike b c (i + j + 1)`. -/
theorem hankelBlock_catalanLike_succ_eq (b c : ℕ → R) (N : ℕ) :
    Matrix.hankelBlock (fun n ↦ catalanLike b c (n + 1)) N =
      Matrix.recursiveMatrixBlock b c N * recTridiagMatrix b c N *
        Matrix.diagonal (fun k : Fin N ↦ catalanLikeProd c k.val) *
        Matrix.transpose (Matrix.recursiveMatrixBlock b c N) := by
  ext i j
  rw [Matrix.hankelBlock_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.recursiveMatrixBlock_apply,
    recursiveMatrixBlock_mul_recTridiagMatrix_apply]
  rw [show i.val + j.val + 1 = (i.val + 1) + j.val by omega,
    ← sum_range_mul_recursiveMatrix_mul_catalanLikeProd_of_lt b c (N := N) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun k ↦
      recursiveMatrix b c (i.val + 1) k * recursiveMatrix b c j.val k * catalanLikeProd c k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end TridiagComm

section TridiagCommRing

variable {R : Type*} [CommRing R]

/-- **Aigner's shifted Hankel determinant formula.** Over any commutative ring `R`,
$\det H_N^{(1)}(a_{\bullet,0}) = \det(T_N(b, c)) \prod_{k \in \mathrm{Fin}\, N} p_k$. -/
theorem det_hankelBlock_catalanLike_succ_shift (b c : ℕ → R) (N : ℕ) :
    (Matrix.hankelBlock (fun n ↦ catalanLike b c (n + 1)) N).det =
      (recTridiagMatrix b c N).det * ∏ k : Fin N, catalanLikeProd c k.val := by
  rw [hankelBlock_catalanLike_succ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_recursiveMatrixBlock_eq_one,
    one_mul, mul_one]

end TridiagCommRing

end Combinatorics

/-! ### Motzkin, Catalan, and general weight witnesses -/

namespace Combinatorics

private lemma recursiveMatrix_eq_coeff_of_gf {b c : ℕ → ℕ} {b₀ c₀ β γ : ℕ}
    (hb0 : b 0 = b₀) (hbs : ∀ k, b (k + 1) = β)
    (hc0 : c 0 = c₀) (hcs : ∀ k, c (k + 1) = γ)
    {g f : PowerSeries ℕ} (hg0 : PowerSeries.constantCoeff g = 1)
    (hg : g = 1 + b₀ • (PowerSeries.X * g) + c₀ • (PowerSeries.X * (g * (PowerSeries.X * f))))
    (hf : f = 1 + β • (PowerSeries.X * f) + γ • (PowerSeries.X * f) ^ 2)
    (n k : ℕ) :
    recursiveMatrix b c n k = PowerSeries.coeff n (g * (PowerSeries.X * f) ^ k) := by
  induction n generalizing k with
  | zero =>
    rw [recursiveMatrix_zero]
    rcases k with _ | k
    · simp [hg0]
    · have hpow : g * (PowerSeries.X * f) ^ (k + 1) =
          PowerSeries.X ^ (k + 1) * (g * f ^ (k + 1)) := by ring
      rw [ite_eq_right k.succ_ne_zero, hpow, PowerSeries.coeff_X_pow_mul']
      simp
  | succ n ih =>
    rcases k with _ | k
    · rw [recursiveMatrix_succ_zero, hb0, hc0]
      conv_rhs => rw [pow_zero, mul_one, hg]
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
        map_nsmul, map_nsmul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        smul_eq_mul, smul_eq_mul, ih 0, ih 1]
      simp
    · have hsucc : g * (PowerSeries.X * f) ^ (k + 1) =
          PowerSeries.X * (g * (PowerSeries.X * f) ^ k +
            β • (g * (PowerSeries.X * f) ^ (k + 1)) +
            γ • (g * (PowerSeries.X * f) ^ (k + 2))) := by
        calc
          g * (PowerSeries.X * f) ^ (k + 1)
              = PowerSeries.X * (g * (PowerSeries.X * f) ^ k) * f := by ring
          _ = PowerSeries.X * (g * (PowerSeries.X * f) ^ k) *
                (1 + β • (PowerSeries.X * f) + γ • (PowerSeries.X * f) ^ 2) := by rw [← hf]
          _ = PowerSeries.X * (g * (PowerSeries.X * f) ^ k +
                β • (g * (PowerSeries.X * f) ^ (k + 1)) +
                γ • (g * (PowerSeries.X * f) ^ (k + 2))) := by
              simp only [nsmul_eq_mul]; ring
      rw [recursiveMatrix_succ_succ, hbs k, hcs k, hsucc, PowerSeries.coeff_succ_X_mul,
        map_add, map_add, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul,
        ih k, ih (k + 1), ih (k + 2)]

/-- The recursive matrix with `b = 1` and `c = 1` has column generating functions
$M(X)\, (X M(X))^k$, where $M(X)$ is the Motzkin generating series. -/
theorem recursiveMatrix_motzkin_eq_coeff (n k : ℕ) :
    recursiveMatrix (fun _ : ℕ ↦ 1) (fun _ ↦ 1) n k =
      PowerSeries.coeff n
        (PowerSeries.motzkinSeries ℕ * (PowerSeries.X * PowerSeries.motzkinSeries ℕ) ^ k) := by
  have hM : PowerSeries.motzkinSeries ℕ =
      1 + (1 : ℕ) • (PowerSeries.X * PowerSeries.motzkinSeries ℕ) +
        (1 : ℕ) • (PowerSeries.X *
          (PowerSeries.motzkinSeries ℕ * (PowerSeries.X * PowerSeries.motzkinSeries ℕ))) := by
    conv_lhs => rw [← PowerSeries.motzkinSeries_eq ℕ]
    simp only [one_nsmul]; ring
  have hM' : PowerSeries.motzkinSeries ℕ =
      1 + (1 : ℕ) • (PowerSeries.X * PowerSeries.motzkinSeries ℕ) +
        (1 : ℕ) • (PowerSeries.X * PowerSeries.motzkinSeries ℕ) ^ 2 := by
    conv_lhs => rw [← PowerSeries.motzkinSeries_eq ℕ]
    simp only [one_nsmul]; ring
  exact recursiveMatrix_eq_coeff_of_gf rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl)
    PowerSeries.constantCoeff_motzkinSeries hM hM' n k

/-- `catalanLike (fun _ ↦ 1) (fun _ ↦ 1) n` equals the `n`-th Motzkin number `Nat.motzkin n`. -/
theorem catalanLike_motzkin (n : ℕ) :
    catalanLike (fun _ : ℕ ↦ 1) (fun _ ↦ 1) n = Nat.motzkin n := by
  rw [catalanLike_def, recursiveMatrix_motzkin_eq_coeff n 0, pow_zero, mul_one]
  simp

/-- Over any semiring `R`, `catalanLike (fun _ ↦ 1) (fun _ ↦ 1) n = (Nat.motzkin n : R)`. -/
theorem catalanLike_motzkin_cast {R : Type*} [Semiring R] (n : ℕ) :
    catalanLike (fun _ : ℕ ↦ (1 : R)) (fun _ ↦ 1) n = (Nat.motzkin n : R) := by
  have h := congrArg (Nat.castRingHom R) (catalanLike_motzkin n)
  rw [map_catalanLike] at h
  simpa [Function.comp_def] using h

private lemma catalanSeries_sq_eq :
    PowerSeries.catalanSeries ^ 2 =
      1 + (2 : ℕ) • (PowerSeries.X * PowerSeries.catalanSeries ^ 2) +
        (1 : ℕ) • (PowerSeries.X * PowerSeries.catalanSeries ^ 2) ^ 2 := by
  let C : PowerSeries ℕ := PowerSeries.catalanSeries
  have hC : C ^ 2 * PowerSeries.X + 1 = C := PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
  calc
    C ^ 2 = (C ^ 2 * PowerSeries.X + 1) ^ 2 := by rw [hC]
    _ = 1 + 2 * (PowerSeries.X * C ^ 2) + (PowerSeries.X * C ^ 2) ^ 2 := by ring

/-- The recursive matrix with `b 0 = 1`, `b (k + 1) = 2`, and `c k = 1` has column generating
functions $C(X)\, (X C(X)^2)^k$, where $C(X)$ is `PowerSeries.catalanSeries`. -/
theorem recursiveMatrix_catalan_eq_coeff {b c : ℕ → ℕ} (hb0 : b 0 = 1) (hbs : ∀ k, b (k + 1) = 2)
    (hc : ∀ k, c k = 1) (n k : ℕ) :
    recursiveMatrix b c n k =
      PowerSeries.coeff n
        (PowerSeries.catalanSeries * (PowerSeries.X * PowerSeries.catalanSeries ^ 2) ^ k) := by
  let C : PowerSeries ℕ := PowerSeries.catalanSeries
  have hC : C ^ 2 * PowerSeries.X + 1 = C := PowerSeries.catalanSeries_sq_mul_X_add_one
  have hg : C = 1 + (1 : ℕ) • (PowerSeries.X * C) +
      (1 : ℕ) • (PowerSeries.X * (C * (PowerSeries.X * C ^ 2))) := by
    simp only [one_nsmul]
    calc
      C = C ^ 2 * PowerSeries.X + 1 := hC.symm
      _ = 1 + PowerSeries.X * C * C := by ring
      _ = 1 + PowerSeries.X * C * (C ^ 2 * PowerSeries.X + 1) := by rw [hC]
      _ = 1 + PowerSeries.X * C + PowerSeries.X * (C * (PowerSeries.X * C ^ 2)) := by ring
  exact recursiveMatrix_eq_coeff_of_gf hb0 hbs (hc 0) (fun k ↦ hc (k + 1))
    PowerSeries.catalanSeries_constantCoeff hg catalanSeries_sq_eq n k

/-- `catalanLike b c n` equals `catalan n` whenever `b 0 = 1`, `b (k + 1) = 2`, and `c k = 1`. -/
theorem catalanLike_catalan {b c : ℕ → ℕ} (hb0 : b 0 = 1) (hbs : ∀ k, b (k + 1) = 2)
    (hc : ∀ k, c k = 1) (n : ℕ) :
    catalanLike b c n = catalan n := by
  rw [catalanLike_def, recursiveMatrix_catalan_eq_coeff hb0 hbs hc n 0, pow_zero, mul_one]
  simp

/-- Explicit `Function.update` witness for the Catalan numbers:
`catalanLike (Function.update (fun _ ↦ 2) 0 1) (fun _ ↦ 1) n = catalan n`. -/
theorem catalanLike_catalan_update (n : ℕ) :
    catalanLike (Function.update (fun _ : ℕ ↦ 2) 0 1) (fun _ ↦ 1) n = catalan n :=
  catalanLike_catalan (Function.update_self 0 1 _)
    (fun k ↦ Function.update_of_ne k.succ_ne_zero 1 _) (fun _ ↦ rfl) n

/-- Constant parameters `b = 2, c = 1` generate the shifted Catalan numbers `catalan (n + 1)`. -/
theorem catalanLike_catalan_succ (n : ℕ) :
    catalanLike (fun _ : ℕ ↦ 2) (fun _ ↦ 1) n = catalan (n + 1) := by
  let C : PowerSeries ℕ := PowerSeries.catalanSeries
  have hg : C ^ 2 = 1 + (2 : ℕ) • (PowerSeries.X * C ^ 2) +
      (1 : ℕ) • (PowerSeries.X * (C ^ 2 * (PowerSeries.X * C ^ 2))) := by
    have hf := catalanSeries_sq_eq
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul] at hf ⊢
    conv_lhs => rw [hf]
    ring
  have h := recursiveMatrix_eq_coeff_of_gf (b := fun _ ↦ 2) (c := fun _ ↦ 1)
    rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (by simp [C]) hg catalanSeries_sq_eq n 0
  rw [catalanLike_def, h, pow_zero, mul_one, sq, PowerSeries.coeff_mul, catalan_succ']
  simp [C]

/-- Over any commutative ring `R`, the `N × N` Hankel block of the Motzkin numbers has
determinant `1`. -/
theorem det_hankelBlock_motzkin {R : Type*} [CommRing R] (N : ℕ) :
    (Matrix.hankelBlock (fun n ↦ (Nat.motzkin n : R)) N).det = 1 := by
  have hseq : (fun n ↦ (Nat.motzkin n : R)) = catalanLike (fun _ ↦ (1 : R)) (fun _ ↦ 1) := by
    ext n; exact (catalanLike_motzkin_cast n).symm
  rw [hseq, Matrix.det_hankelBlock_catalanLike]
  simp [catalanLikeProd_def]

/-- Over any commutative ring `R`, the `N × N` Hankel block of the Catalan numbers has
determinant `1`. -/
theorem det_hankelBlock_catalan {R : Type*} [CommRing R] (N : ℕ) :
    (Matrix.hankelBlock (fun n ↦ (catalan n : R)) N).det = 1 := by
  have hseq : (fun n ↦ (catalan n : R)) =
      catalanLike (Function.update (fun _ : ℕ ↦ (2 : R)) 0 1) (fun _ ↦ 1) := by
    ext n
    have hc := congrArg (Nat.castRingHom R) (catalanLike_catalan_update n)
    rw [map_catalanLike] at hc
    have hb : (Nat.castRingHom R ∘ Function.update (fun _ : ℕ ↦ 2) 0 1) =
        Function.update (fun _ : ℕ ↦ (2 : R)) 0 1 := by
      ext k; rcases k with _ | k <;> simp
    have h1 : (Nat.castRingHom R ∘ fun _ : ℕ ↦ 1) = fun _ : ℕ ↦ (1 : R) := by
      ext k; simp
    rw [hb, h1] at hc
    simpa using hc.symm
  rw [hseq, Matrix.det_hankelBlock_catalanLike]
  simp [catalanLikeProd_def]

/-- Over any commutative ring `R`, the `N × N` Hankel block of the shifted Catalan numbers
`catalan (n + 1)` has determinant `1`. -/
theorem det_hankelBlock_catalan_succ {R : Type*} [CommRing R] (N : ℕ) :
    (Matrix.hankelBlock (fun n ↦ (catalan (n + 1) : R)) N).det = 1 := by
  have hseq : (fun n ↦ (catalan (n + 1) : R)) = catalanLike (fun _ ↦ (2 : R)) (fun _ ↦ 1) := by
    ext n
    have hc := congrArg (Nat.castRingHom R) (catalanLike_catalan_succ n)
    rw [map_catalanLike] at hc
    simpa [Function.comp_def] using hc.symm
  rw [hseq, Matrix.det_hankelBlock_catalanLike]
  simp [catalanLikeProd_def]

/-- Concrete Hankel and recursive-matrix witnesses: nontrivial weight `c = 2` yields determinant
`8` at `N = 3`, degenerate `c 0 = 0` gives determinant `0` at `N = 2`, and `Nat.motzkin` /
`catalan` give `1`. -/
theorem hankelBlock_witnesses :
    (Matrix.hankelBlock (catalanLike (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 2)) 3).det = 8 ∧
    (Matrix.hankelBlock (catalanLike (fun _ : ℕ ↦ (1 : ℤ))
      (Function.update (fun _ ↦ 1) 0 0)) 2).det = 0 ∧
    catalanLike (fun _ : ℕ ↦ 1) (fun _ ↦ 1) 4 = 9 ∧
    catalanLike (Function.update (fun _ : ℕ ↦ 2) 0 1) (fun _ ↦ 1) 4 = 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_hankelBlock_catalanLike, Fin.prod_univ_three]
    simp [catalanLikeProd_def]
  · rw [Matrix.det_hankelBlock_catalanLike, Fin.prod_univ_two]
    simp [catalanLikeProd_def]
  · rw [catalanLike_motzkin]; exact Nat.motzkin_four
  · rw [catalanLike_catalan_update, catalan_eq_centralBinom_div]; decide

end Combinatorics
