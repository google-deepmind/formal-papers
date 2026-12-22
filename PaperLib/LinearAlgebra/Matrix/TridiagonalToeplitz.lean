/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric `(0,1)`-Tridiagonal Toeplitz Matrices and Chebyshev-II Diagonalization

Algebraic determinant theory over arbitrary commutative rings and complete real spectral
diagonalization and integer power formulas for the `n × n` symmetric `(0,1)`-tridiagonal
Toeplitz matrix `Matrix.tridiagUnit R n` (the adjacency matrix of the path graph `P_n`).

## Main declarations

* `Matrix.tridiagUnit`, `Matrix.tridiagUnit_def`, `Matrix.tridiagUnit_apply`,
  `Matrix.tridiagUnit_transpose`, `Matrix.isSymm_tridiagUnit`, `Matrix.map_tridiagUnit`:
  the `n × n` symmetric `(0,1)`-tridiagonal Toeplitz matrix and basic symmetries.
* `Matrix.det_smul_one_add_tridiagUnit_succ_succ`, `Matrix.det_smul_one_add_tridiagUnit`,
  `Matrix.det_smul_one_sub_tridiagUnit_eq_add`, `Matrix.det_smul_one_sub_tridiagUnit`,
  `Matrix.charpoly_tridiagUnit`, `Matrix.det_smul_one_add_tridiagUnit_eq_chebyshevU`:
  three-term determinant recurrence, identification with the rescaled Chebyshev polynomials
  `Polynomial.Chebyshev.S`, sign-similarity invariance, and `Polynomial.Chebyshev.U`
  characterization when `2` is invertible.
* `Matrix.tridiagUnit_mulVec_chebyshevS`: Chebyshev-II eigenvector identity over any commutative
  ring at roots of `Polynomial.Chebyshev.S R m`.
* `Matrix.tridiagEigenvalue`, `Matrix.tridiagEigenWeight`, `Matrix.tridiagEigenMatrix`,
  `Matrix.tridiagEigenMatrixInv`, `Matrix.sum_sin_tridiagAngle_mul_sin`,
  `Matrix.det_smul_one_sub_tridiagUnit_eq_zero_iff`,
  `Matrix.chebyshevU_rev_eval_tridiagEigenvalue`, `Matrix.tridiagUnit_mul_tridiagEigenMatrix`,
  `Matrix.tridiagEigenMatrixInv_mul_tridiagEigenMatrix`,
  `Matrix.tridiagEigenMatrix_mul_tridiagEigenMatrixInv`, `Matrix.tridiagUnit_pow_eq`,
  `Matrix.tridiagUnit_pow_apply`: real eigenvalues, discrete sine orthogonality, explicit
  Chebyshev-II eigenvector diagonalization, inverse, and integer powers.
* `Matrix.tridiagUnit_finTwo_witness`, `Matrix.tridiagUnit_finThree_eigen_witness`,
  `Matrix.tridiagUnit_finTwo_nonEigen_sharpness`: concrete low-dimensional witnesses and
  sharpness counterexamples.

## References

* Murat Gubes, Durmus Bozkurt, *Positive integer powers of symmetric (0,1)-Heptadiagonal
  matrix*, arXiv:1312.5238 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Matrix

open scoped BigOperators Matrix

/-! ### 1. Definition and Basic Algebraic Properties -/

section Basic

section ZeroOne

variable (R : Type*) [Zero R] [One R]

/-- The `n × n` symmetric `(0,1)`-tridiagonal Toeplitz matrix with `1` on the first subdiagonal
and superdiagonal and `0` elsewhere. -/
def tridiagUnit (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- Definitional expansion of `Matrix.tridiagUnit`. -/
theorem tridiagUnit_def (n : ℕ) :
    tridiagUnit R n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.tridiagUnit`. -/
@[simp, grind =]
theorem tridiagUnit_apply (n : ℕ) (i j : Fin n) :
    tridiagUnit R n i j = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 :=
  rfl

/-- `Matrix.tridiagUnit` equals its own transpose. -/
@[simp]
theorem tridiagUnit_transpose (n : ℕ) : (tridiagUnit R n)ᵀ = tridiagUnit R n := by
  ext i j
  simp only [transpose_apply, tridiagUnit_apply, or_comm]

/-- `Matrix.tridiagUnit` is symmetric. -/
theorem isSymm_tridiagUnit (n : ℕ) : (tridiagUnit R n).IsSymm :=
  tridiagUnit_transpose R n

end ZeroOne

/-- Mapping `Matrix.tridiagUnit` along a `0`- and `1`-preserving ring homomorphism preserves it. -/
theorem map_tridiagUnit {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (tridiagUnit R n).map f = tridiagUnit S n := by
  ext i j
  by_cases h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i <;> simp [h]

end Basic

/-! ### 2. Determinants, Three-Term Recurrence, and Characteristic Polynomial -/

section Charpoly

variable {R : Type*} [CommRing R]

/-- Base case `n = 0`: `det (α I₀ + T₀) = 1`. -/
theorem det_smul_one_add_tridiagUnit_zero (α : R) :
    (α • (1 : Matrix (Fin 0) (Fin 0) R) + tridiagUnit R 0).det = 1 :=
  Matrix.det_isEmpty

/-- Base case `n = 1`: `det (α I₁ + T₁) = α`. -/
theorem det_smul_one_add_tridiagUnit_one (α : R) :
    (α • (1 : Matrix (Fin 1) (Fin 1) R) + tridiagUnit R 1).det = α := by
  rw [det_unique, Fin.default_eq_zero]
  simp [tridiagUnit_apply]

/-- Base case `n = 2`: `det (α I₂ + T₂) = α ^ 2 - 1`. -/
theorem det_smul_one_add_tridiagUnit_two (α : R) :
    (α • (1 : Matrix (Fin 2) (Fin 2) R) + tridiagUnit R 2).det = α ^ 2 - 1 := by
  rw [det_fin_two]
  simp [tridiagUnit_apply, pow_two]

private lemma submatrix_succ_succAbove_zero_smul_one_add_tridiagUnit (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + tridiagUnit R (n + 1)).submatrix
        Fin.succ Fin.succ =
      α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have hsucc : i.succ ≠ j.succ := fun hs ↦ h (Fin.succ_inj.mp hs)
    simp [one_apply_ne h, one_apply_ne hsucc]

private lemma submatrix_succ_succAbove_one_smul_one_add_tridiagUnit (n : ℕ) (α : R) :
    ((α • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) + tridiagUnit R (n + 2)).submatrix
        Fin.succ (Fin.succAbove (1 : Fin (n + 2)))).det =
      (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det := by
  set M :=
    (α • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) + tridiagUnit R (n + 2)).submatrix
      Fin.succ (Fin.succAbove (1 : Fin (n + 2)))
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have hM00 : M 0 0 = 1 := by
    simp [M, Fin.succAbove, tridiagUnit_apply]
  have hMcol : ∀ i : Fin n, M i.succ 0 = 0 := by
    intro i
    have h0 : (1 : Fin (n + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
    have hne : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    simp [M, h0, tridiagUnit_apply, one_apply_ne hne]
  have hMsub : M.submatrix Fin.succ Fin.succ =
      α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n := by
    ext a b
    have hb : (1 : Fin (n + 2)).succAbove b.succ = b.succ.succ := by
      simp [Fin.succAbove, Fin.lt_def]
    by_cases h : a = b
    · subst h; simp [M, hb]
    · have hsucc : a.succ.succ ≠ b.succ.succ := fun hs ↦
        h (Fin.succ_inj.mp (Fin.succ_inj.mp hs))
      simp [M, hb, one_apply_ne h, one_apply_ne hsucc]
  simp only [Fin.succAbove_zero]
  simp [hM00, hMsub, hMcol]

/-- Three-term recurrence for the shifted tridiagonal Toeplitz determinant:
`det (α I_{n+2} + T_{n+2}) = α * det (α I_{n+1} + T_{n+1}) - det (α I_n + T_n)`. -/
theorem det_smul_one_add_tridiagUnit_succ_succ (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) + tridiagUnit R (n + 2)).det =
      α * (α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + tridiagUnit R (n + 1)).det -
        (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det := by
  set A := α • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) + tridiagUnit R (n + 2)
  rw [det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h00 : A 0 0 = α := by simp [A, tridiagUnit_apply]
  have h01 : A 0 (1 : Fin (n + 2)) = 1 := by simp [A, tridiagUnit_apply]
  have h0rest : ∀ j : Fin n, A 0 j.succ.succ = 0 := by
    intro j
    have hne : (0 : Fin (n + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
    simp [A, tridiagUnit_apply, one_apply_ne hne]
  have hsub0 : A.submatrix Fin.succ Fin.succ =
      α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + tridiagUnit R (n + 1) :=
    submatrix_succ_succAbove_zero_smul_one_add_tridiagUnit (n + 1) α
  have hsub1 : (A.submatrix Fin.succ (Fin.succAbove (1 : Fin (n + 2)))).det =
      (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det :=
    submatrix_succ_succAbove_one_smul_one_add_tridiagUnit n α
  simp only [Fin.succAbove_zero]
  simp [h00, hsub0, h01, hsub1, h0rest, sub_eq_add_neg]

/-- Evaluation of `det (α I_n + T_n)` as the rescaled second-kind Chebyshev polynomial `S_n(α)`
over any commutative ring `R`. -/
theorem det_smul_one_add_tridiagUnit (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det =
      (Polynomial.Chebyshev.S R n).eval α := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [det_smul_one_add_tridiagUnit_zero, Nat.cast_zero, Polynomial.Chebyshev.S_zero,
      Polynomial.eval_one]
  | one =>
    rw [det_smul_one_add_tridiagUnit_one, Nat.cast_one, Polynomial.Chebyshev.S_one,
      Polynomial.eval_X]
  | more n ih0 ih1 =>
    rw [det_smul_one_add_tridiagUnit_succ_succ, ih0, ih1,
      show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    rfl

/-- Sign-similarity invariance: `det (α I_n - T_n) = det (α I_n + T_n)` over any commutative
ring `R`. -/
theorem det_smul_one_sub_tridiagUnit_eq_add (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n).det =
      (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det := by
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  have hDD : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [← mul_pow]
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have hconj : D * (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n) * D =
      α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, tridiagUnit_apply]
    by_cases hij : i = j
    · subst hij
      have hsq : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
        rw [← mul_pow]; simp
      have hne : ¬ ((i : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i) := by omega
      simp only [one_apply_eq, mul_one, hne, ↓reduceIte, sub_zero, add_zero]
      calc
        (-1 : R) ^ (i : ℕ) * α * (-1 : R) ^ (i : ℕ)
            = α * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) := by ring
        _ = α := by rw [hsq, mul_one]
    · simp only [one_apply_ne hij, mul_zero, zero_sub, zero_add]
      by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · simp only [hadj, ↓reduceIte]
        rcases hadj with h1 | h2
        · have hj : (j : ℕ) = (i : ℕ) + 1 := h1.symm
          rw [hj, pow_succ]
          have hsq : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
            rw [← mul_pow]; simp
          calc
            (-1 : R) ^ (i : ℕ) * (-1 : R) * ((-1 : R) ^ (i : ℕ) * (-1 : R))
                = (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) := by ring
            _ = 1 := hsq
        · have hi : (i : ℕ) = (j : ℕ) + 1 := h2.symm
          rw [hi, pow_succ]
          have hsq : (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ) = 1 := by
            rw [← mul_pow]; simp
          calc
            (-1 : R) ^ (j : ℕ) * (-1 : R) * (-1 : R) * (-1 : R) ^ (j : ℕ)
                = (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ) := by ring
            _ = 1 := hsq
      · simp [hadj]
  have hdet_sq : D.det * D.det = 1 := by
    rw [← det_mul, hDD, det_one]
  calc
    (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n).det
        = (D.det * D.det) * (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n).det := by
            rw [hdet_sq, one_mul]
    _ = (D * (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n) * D).det := by
            rw [det_mul, det_mul]; ring
    _ = (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det := by rw [hconj]

/-- Evaluation of `det (α I_n - T_n)` as `S_n(α)` over any commutative ring `R`. -/
theorem det_smul_one_sub_tridiagUnit (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin n) (Fin n) R) - tridiagUnit R n).det =
      (Polynomial.Chebyshev.S R n).eval α :=
  (det_smul_one_sub_tridiagUnit_eq_add n α).trans (det_smul_one_add_tridiagUnit n α)

/-- The characteristic polynomial of `Matrix.tridiagUnit R n` is the rescaled second-kind
Chebyshev polynomial `Polynomial.Chebyshev.S R n`. -/
theorem charpoly_tridiagUnit (n : ℕ) :
    (tridiagUnit R n).charpoly = Polynomial.Chebyshev.S R n := by
  have hchar : (tridiagUnit R n).charmatrix =
      (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        tridiagUnit (Polynomial R) n := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, tridiagUnit_apply]
    · simp [charmatrix_apply_ne _ _ _ hij, tridiagUnit_apply, one_apply_ne hij]
  rw [Matrix.charpoly, hchar, det_smul_one_sub_tridiagUnit,
    ← Polynomial.Chebyshev.aeval_S (R := R) (R' := Polynomial R),
    Polynomial.aeval_def, Polynomial.algebraMap_eq]
  exact Polynomial.eval₂_C_X

/-- Over any commutative ring in which `2` is invertible, `det (α I_n + T_n) = U_n(⅟2 * α)`. -/
theorem det_smul_one_add_tridiagUnit_eq_chebyshevU [Invertible (2 : R)] (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det =
      (Polynomial.Chebyshev.U R n).eval (⅟2 * α) := by
  rw [det_smul_one_add_tridiagUnit, Polynomial.Chebyshev.S_eq_U_comp_half_mul_X,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Over any field `K` with `2 ≠ 0`, `det (α I_n + T_n) = U_n(α / 2)`. -/
theorem det_smul_one_add_tridiagUnit_eq_chebyshevU_div {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (α : K) :
    (α • (1 : Matrix (Fin n) (Fin n) K) + tridiagUnit K n).det =
      (Polynomial.Chebyshev.U K n).eval (α / 2) := by
  let _ := invertibleOfNonzero (two_ne_zero (α := K))
  rw [det_smul_one_add_tridiagUnit_eq_chebyshevU, invOf_eq_inv, inv_mul_eq_div]

/-- Algebraic Chebyshev-II eigenvector identity: if `S_m(μ) = 0` in a commutative ring `R`,
then `r ↦ S_r(μ)` (`r : Fin m`) is a `μ`-eigenvector of `T_m`. -/
theorem tridiagUnit_mulVec_chebyshevS {m : ℕ} (μ : R)
    (hμ : (Polynomial.Chebyshev.S R m).eval μ = 0) :
    tridiagUnit R m *ᵥ (fun r : Fin m ↦ (Polynomial.Chebyshev.S R r).eval μ) =
      μ • (fun r : Fin m ↦ (Polynomial.Chebyshev.S R r).eval μ) := by
  ext r
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin m, tridiagUnit R m r j * (Polynomial.Chebyshev.S R j).eval μ =
      (if h0 : 0 < (r : ℕ) then (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval μ else 0) +
      (if hm : (r : ℕ) + 1 < m then
        (Polynomial.Chebyshev.S R ((r : ℤ) + 1)).eval μ else 0) := by
    by_cases h0 : 0 < (r : ℕ) <;> by_cases hm : (r : ℕ) + 1 < m
    · let rPrev : Fin m := ⟨(r : ℕ) - 1, by omega⟩
      let rNext : Fin m := ⟨(r : ℕ) + 1, hm⟩
      have hne : rPrev ≠ rNext := by simp [Fin.ext_iff, rPrev, rNext]
      rw [Finset.sum_eq_add rPrev rNext hne (by
        rintro j _ ⟨hj1, hj2⟩
        have hj' : ¬ ((r : ℕ) + 1 = j ∨ (j : ℕ) + 1 = r) := by
          intro h; rcases h with h | h
          · exact hj2 (Fin.ext (by simp [rNext, h]))
          · exact hj1 (Fin.ext (by simp [rPrev]; omega))
        simp [tridiagUnit_apply, hj']) (by simp) (by simp)]
      have hp : tridiagUnit R m r rPrev = 1 := by simp [tridiagUnit_apply, rPrev]; omega
      have hn : tridiagUnit R m r rNext = 1 := by simp [tridiagUnit_apply, rNext]
      rw [hp, hn, one_mul, one_mul]
      simp [h0, hm, rPrev, rNext, Int.natCast_sub (Nat.succ_le_of_lt h0)]
    · let rPrev : Fin m := ⟨(r : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single rPrev (fun j _ hj ↦ by
        have hj' : ¬ ((r : ℕ) + 1 = j ∨ (j : ℕ) + 1 = r) := by
          intro h; rcases h with h | h
          · omega
          · exact hj (Fin.ext (by simp [rPrev]; omega))
        simp [tridiagUnit_apply, hj']) (by simp)]
      have hp : tridiagUnit R m r rPrev = 1 := by simp [tridiagUnit_apply, rPrev]; omega
      rw [hp, one_mul]
      simp [h0, hm, rPrev, Int.natCast_sub (Nat.succ_le_of_lt h0)]
    · let rNext : Fin m := ⟨(r : ℕ) + 1, hm⟩
      rw [Finset.sum_eq_single rNext (fun j _ hj ↦ by
        have hj' : ¬ ((r : ℕ) + 1 = j ∨ (j : ℕ) + 1 = r) := by
          intro h; rcases h with h | h
          · exact hj (Fin.ext (by simp [rNext, h]))
          · omega
        simp [tridiagUnit_apply, hj']) (by simp)]
      have hn : tridiagUnit R m r rNext = 1 := by simp [tridiagUnit_apply, rNext]
      rw [hn, one_mul]
      simp [h0, hm, rNext]
    · rw [Finset.sum_eq_zero]
      · simp [h0, hm]
      · intro j _
        have hj' : ¬ ((r : ℕ) + 1 = j ∨ (j : ℕ) + 1 = r) := by omega
        simp [tridiagUnit_apply, hj']
  rw [hsum]
  have hprev : (if _ : 0 < (r : ℕ) then (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval μ else 0) =
      (Polynomial.Chebyshev.S R ((r : ℤ) - 1)).eval μ := by
    split_ifs with h0
    · rfl
    · have hr0 : (r : ℕ) = 0 := by omega
      simp [hr0]
  have hnext :
      (if _ : (r : ℕ) + 1 < m then (Polynomial.Chebyshev.S R ((r : ℤ) + 1)).eval μ else 0) =
      (Polynomial.Chebyshev.S R ((r : ℤ) + 1)).eval μ := by
    split_ifs with hm
    · rfl
    · have hrm : (r : ℕ) + 1 = m := by omega
      rw [← hμ]
      congr 2
      exact_mod_cast hrm.symm
  rw [hprev, hnext]
  have hrec := congr_arg (Polynomial.eval μ) (Polynomial.Chebyshev.S_add_one R r)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hrec
  rw [hrec]
  ring

end Charpoly

/-! ### 3. Discrete Sine Orthogonality and Real Chebyshev-II Diagonalization -/

section RealSpectral

private lemma tridiagAngle_pos_and_lt_pi {m k : ℕ} (hk : k < m) :
    0 < ((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) ∧
      ((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) < Real.pi := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_lt : (k : ℝ) + 1 < (m : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right hk 1
  refine ⟨div_pos (mul_pos hk_pos Real.pi_pos) hm_pos, ?_⟩
  rw [div_lt_iff₀ hm_pos]
  nlinarith [Real.pi_pos]

private lemma sum_cos_nat_mul_eq_neg_one_or_zero {m : ℕ} (t : ℤ)
    (ht0 : ¬ (2 * ((m : ℤ) + 1)) ∣ t) :
    ∑ r ∈ Finset.range m,
        Real.cos (((r : ℝ) + 1) * ((t : ℝ) * Real.pi / ((m : ℝ) + 1))) =
      if Even t then -1 else 0 := by
  set α : ℝ := (t : ℝ) * Real.pi / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsin_ne : Real.sin (α / 2) ≠ 0 := by
    intro hzero
    rw [Real.sin_eq_zero_iff] at hzero
    rcases hzero with ⟨q, hq⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hα : α / 2 = (t : ℝ) / (2 * ((m : ℝ) + 1)) * Real.pi := by
      simp only [α]; field_simp [hm_pos.ne']
    rw [hα] at hq
    have hdiv : (t : ℝ) / (2 * ((m : ℝ) + 1)) = q := mul_right_cancel₀ hpi hq.symm
    have h_eq : (t : ℝ) = q * (2 * ((m : ℝ) + 1)) := by
      rw [div_eq_iff (by positivity)] at hdiv
      linarith
    have h_int : t = q * (2 * ((m : ℤ) + 1)) := by exact_mod_cast h_eq
    exact ht0 ⟨q, by linarith⟩
  have htele : 2 * Real.sin (α / 2) * ∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * α) =
      Real.sin (((m : ℝ) + 1 / 2) * α) - Real.sin (α / 2) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ, 2 * Real.sin (α / 2) * Real.cos (((r : ℝ) + 1) * α) =
        Real.sin (((r : ℝ) + 1 + 1 / 2) * α) - Real.sin (((r : ℝ) + 1 / 2) * α) := by
      intro r
      have h1 := Real.sin_add (((r : ℝ) + 1) * α) (α / 2)
      have h2 := Real.sin_sub (((r : ℝ) + 1) * α) (α / 2)
      have ha1 : ((r : ℝ) + 1) * α + α / 2 = ((r : ℝ) + 1 + 1 / 2) * α := by ring
      have ha2 : ((r : ℝ) + 1) * α - α / 2 = ((r : ℝ) + 1 / 2) * α := by ring
      rw [ha1] at h1
      rw [ha2] at h2
      linarith
    simp_rw [hterm]
    have hsum := Finset.sum_range_sub (fun r : ℕ ↦ Real.sin (((r : ℝ) + 1 / 2) * α)) m
    have h0 : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
    have hstart : ((0 : ℝ) + 1 / 2) * α = α / 2 := by ring
    convert hsum using 2 with r
    · push_cast; ring_nf
    · simp only [Nat.cast_zero, zero_add]
      ring_nf
  have hsin_end : Real.sin (((m : ℝ) + 1 / 2) * α) = -((-1 : ℝ) ^ t * Real.sin (α / 2)) := by
    have h_ang : ((m : ℝ) + 1 / 2) * α = (t : ℝ) * Real.pi - α / 2 := by
      simp only [α]
      field_simp [hm_pos.ne']
      ring
    rw [h_ang, Real.sin_int_mul_pi_sub]
  rw [hsin_end] at htele
  have hmul : (2 * Real.sin (α / 2)) *
      ∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * α) =
      (2 * Real.sin (α / 2)) * ((-((-1 : ℝ) ^ t) - 1) / 2) := by
    linarith
  have h2sin : 2 * Real.sin (α / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
  rw [mul_left_cancel₀ h2sin hmul]
  by_cases he : Even t
  · simp only [he, ↓reduceIte]
    obtain ⟨k, rfl⟩ := he
    rw [show k + k = 2 * k by ring, zpow_mul, zpow_two]
    norm_num
  · simp only [he, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp he
    rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two]
    norm_num

/-- **Discrete sine orthogonality** on `Fin m`: for `θ_k = (k + 1) π / (m + 1)`, the inner product
`∑ r, sin ((r + 1) θ_c) * sin ((r + 1) θ_d)` equals `(m + 1) / 2` if `c = d` and `0` otherwise. -/
theorem sum_sin_tridiagAngle_mul_sin (m : ℕ) (c d : Fin m) :
    ∑ r : Fin m,
        Real.sin (((r : ℕ) + 1) * (((c : ℕ) + 1) * Real.pi / ((m : ℕ) + 1))) *
          Real.sin (((r : ℕ) + 1) * (((d : ℕ) + 1) * Real.pi / ((m : ℕ) + 1))) =
      if c = d then ((m : ℝ) + 1) / 2 else 0 := by
  set θc := ((c : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  set θd := ((d : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  have hprod : ∀ r : Fin m,
      Real.sin (((r : ℝ) + 1) * θc) * Real.sin (((r : ℝ) + 1) * θd) =
        (Real.cos (((r : ℝ) + 1) * (θc - θd)) - Real.cos (((r : ℝ) + 1) * (θc + θd))) / 2 := by
    intro r
    have hc := Real.cos_sub (((r : ℝ) + 1) * θc) (((r : ℝ) + 1) * θd)
    have ha := Real.cos_add (((r : ℝ) + 1) * θc) (((r : ℝ) + 1) * θd)
    have hs1 : ((r : ℝ) + 1) * θc - ((r : ℝ) + 1) * θd = ((r : ℝ) + 1) * (θc - θd) := by ring
    have hs2 : ((r : ℝ) + 1) * θc + ((r : ℝ) + 1) * θd = ((r : ℝ) + 1) * (θc + θd) := by ring
    rw [hs1] at hc
    rw [hs2] at ha
    linarith
  have hsum_fin : (∑ r : Fin m, Real.sin (((r : ℝ) + 1) * θc) * Real.sin (((r : ℝ) + 1) * θd)) =
      ((∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * (θc - θd))) -
        (∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * (θc + θd)))) / 2 := by
    simp_rw [hprod, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Real.cos (((r : ℝ) + 1) * (θc - θd))),
      Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Real.cos (((r : ℝ) + 1) * (θc + θd)))]
  change ∑ r : Fin m, Real.sin (((r : ℝ) + 1) * θc) * Real.sin (((r : ℝ) + 1) * θd) =
      if c = d then ((m : ℝ) + 1) / 2 else 0
  rw [hsum_fin]
  let t2 : ℤ := (c : ℤ) + (d : ℤ) + 2
  have ht2_ndvd : ¬ (2 * ((m : ℤ) + 1)) ∣ t2 := by
    rintro ⟨q, hq⟩
    have hc_lt : (c : ℤ) < m := Int.ofNat_lt.mpr c.isLt
    have hd_lt : (d : ℤ) < m := Int.ofNat_lt.mpr d.isLt
    have hpos : 0 < t2 := by omega
    have hupp : t2 < 2 * ((m : ℤ) + 1) := by omega
    have hq1 : 1 ≤ q := by nlinarith
    nlinarith
  have h_add_ang : θc + θd = (t2 : ℝ) * Real.pi / ((m : ℝ) + 1) := by
    simp only [θc, θd, t2]; push_cast; ring
  have hS2 : ∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * (θc + θd)) =
      if Even t2 then -1 else 0 := by
    rw [h_add_ang]
    exact sum_cos_nat_mul_eq_neg_one_or_zero t2 ht2_ndvd
  by_cases hcd : c = d
  · subst hcd
    have hθ : θc = θd := rfl
    have ht2_even : Even t2 := ⟨(c : ℤ) + 1, by simp [t2]; ring⟩
    rw [hθ, sub_self, hS2]
    simp only [↓reduceIte, mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ht2_even]
    ring
  · simp only [hcd, ↓reduceIte]
    let t1 : ℤ := (c : ℤ) - (d : ℤ)
    have ht1_ne : t1 ≠ 0 := by
      intro h
      exact hcd (Fin.ext (by omega))
    have ht1_ndvd : ¬ (2 * ((m : ℤ) + 1)) ∣ t1 := by
      rintro ⟨q, hq⟩
      have hc_lt : (c : ℤ) < m := Int.ofNat_lt.mpr c.isLt
      have hd_lt : (d : ℤ) < m := Int.ofNat_lt.mpr d.isLt
      have hbd1 : -(2 * ((m : ℤ) + 1)) < t1 := by omega
      have hbd2 : t1 < 2 * ((m : ℤ) + 1) := by omega
      have hq0 : q = 0 := by nlinarith
      subst hq0
      rw [mul_zero] at hq
      exact ht1_ne hq
    have h_sub_ang : θc - θd = (t1 : ℝ) * Real.pi / ((m : ℝ) + 1) := by
      simp only [θc, θd, t1]; push_cast; ring
    have hS1 : ∑ r ∈ Finset.range m, Real.cos (((r : ℝ) + 1) * (θc - θd)) =
        if Even t1 then -1 else 0 := by
      rw [h_sub_ang]
      exact sum_cos_nat_mul_eq_neg_one_or_zero t1 ht1_ndvd
    have heven_iff : Even t1 ↔ Even t2 := by
      have hdiff : t2 = t1 + 2 * ((d : ℤ) + 1) := by simp only [t1, t2]; ring
      rw [hdiff, Int.even_add]
      simp [even_two]
    rw [hS1, hS2]
    by_cases he : Even t1
    · have he2 : Even t2 := heven_iff.mp he
      simp [he, he2]
    · have he2 : ¬ Even t2 := fun h ↦ he (heven_iff.mpr h)
      simp [he, he2]

/-- The `k`-th eigenvalue (0-indexed `k : ℕ`, corresponding to 1-indexed `k + 1`) of the
`m × m` symmetric `(0,1)`-tridiagonal Toeplitz matrix: `2 cos ((k + 1) π / (m + 1))`. -/
noncomputable def tridiagEigenvalue (m k : ℕ) : ℝ :=
  2 * Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1))

/-- Definitional expansion of `Matrix.tridiagEigenvalue`. -/
theorem tridiagEigenvalue_def (m k : ℕ) :
    tridiagEigenvalue m k = 2 * Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- Every `tridiagEigenvalue m k` (`k < m`) lies strictly in `(-2, 2)`. -/
theorem tridiagEigenvalue_mem_Ioo {m k : ℕ} (hk : k < m) :
    tridiagEigenvalue m k ∈ Set.Ioo (-2 : ℝ) 2 := by
  have ⟨h0, hpi⟩ := tridiagAngle_pos_and_lt_pi hk
  have hcos_gt : -1 < Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) := by
    have hneg : Real.cos Real.pi < Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) :=
      Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
    simpa [Real.cos_pi] using hneg
  have hcos_lt : Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) < 1 := by
    have hpos : Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
    simpa [Real.cos_zero] using hpos
  rw [tridiagEigenvalue_def]
  exact ⟨by linarith, by linarith⟩

/-- `Matrix.tridiagEigenvalue m` is strictly decreasing on `Fin m`. -/
theorem tridiagEigenvalue_strictAnti (m : ℕ) :
    StrictAnti (fun k : Fin m ↦ tridiagEigenvalue m k) := by
  intro a b hab
  have ha := tridiagAngle_pos_and_lt_pi a.isLt
  have hb := tridiagAngle_pos_and_lt_pi b.isLt
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt : ((a : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) <
      ((b : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) := by
    apply div_lt_div_of_pos_right _ hm_pos
    have hab' : (a : ℝ) < b := Nat.cast_lt.mpr hab
    nlinarith [Real.pi_pos]
  dsimp only
  rw [tridiagEigenvalue_def, tridiagEigenvalue_def]
  have hcos := Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hlt
  linarith

/-- The eigenvalues `tridiagEigenvalue m k` (`k : Fin m`) are pairwise distinct. -/
theorem tridiagEigenvalue_injective (m : ℕ) :
    Function.Injective (fun k : Fin m ↦ tridiagEigenvalue m k) :=
  (tridiagEigenvalue_strictAnti m).injective

/-- For `k < m`, `tridiagEigenvalue m k / 2` is a root of `Polynomial.Chebyshev.U ℝ m`. -/
theorem chebyshevU_eval_tridiagEigenvalue_div_two {m k : ℕ} (hk : k < m) :
    (Polynomial.Chebyshev.U ℝ m).eval (tridiagEigenvalue m k / 2) = 0 := by
  have ⟨h0, hpi⟩ := tridiagAngle_pos_and_lt_pi hk
  have hsin_pos : 0 < Real.sin (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hU := Polynomial.Chebyshev.U_real_cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) m
  have harg : ((m : ℤ) + 1 : ℝ) * (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) =
      ((k + 1 : ℕ) : ℝ) * Real.pi := by
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm_ne]
  rw [harg, Real.sin_nat_mul_pi] at hU
  have hdiv : tridiagEigenvalue m k / 2 =
      Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) := by
    rw [tridiagEigenvalue_def]; ring
  rw [hdiv]
  exact (mul_eq_zero.mp hU).resolve_right hsin_pos.ne'

/-- For `k < m`, `tridiagEigenvalue m k` is a root of `Polynomial.Chebyshev.S ℝ m`. -/
theorem chebyshevS_eval_tridiagEigenvalue {m k : ℕ} (hk : k < m) :
    (Polynomial.Chebyshev.S ℝ m).eval (tridiagEigenvalue m k) = 0 := by
  rw [Polynomial.Chebyshev.S_eq_U_comp_half_mul_X, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, invOf_eq_inv, inv_mul_eq_div]
  exact chebyshevU_eval_tridiagEigenvalue_div_two hk

/-- For `k < m`, `det (tridiagEigenvalue m k • 1 - tridiagUnit ℝ m) = 0`. -/
theorem det_tridiagEigenvalue_sub_tridiagUnit {m k : ℕ} (hk : k < m) :
    (tridiagEigenvalue m k • (1 : Matrix (Fin m) (Fin m) ℝ) - tridiagUnit ℝ m).det = 0 := by
  rw [det_smul_one_sub_tridiagUnit]
  exact chebyshevS_eval_tridiagEigenvalue hk

/-- Spectral characterization of `Matrix.tridiagUnit ℝ m`: `det (α I_m - T_m) = 0` iff `α` equals
one of the `m` eigenvalues `tridiagEigenvalue m k` (`k : Fin m`). -/
theorem det_smul_one_sub_tridiagUnit_eq_zero_iff (m : ℕ) (α : ℝ) :
    (α • (1 : Matrix (Fin m) (Fin m) ℝ) - tridiagUnit ℝ m).det = 0 ↔
      ∃ k : Fin m, α = tridiagEigenvalue m k := by
  constructor
  · intro hdet
    rw [det_smul_one_sub_tridiagUnit, Polynomial.Chebyshev.S_eq_U_comp_half_mul_X,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      invOf_eq_inv, inv_mul_eq_div] at hdet
    let U := Polynomial.Chebyshev.U ℝ m
    have hU_ne : U ≠ 0 := Polynomial.Chebyshev.U_ne_zero ℝ m (by omega)
    let S_roots : Finset ℝ :=
      Finset.univ.image (fun k : Fin m ↦ tridiagEigenvalue m k / 2)
    have hcard : S_roots.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact tridiagEigenvalue_injective m (by linarith)
    have hsub : ∀ x ∈ S_roots, x ∈ U.roots := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hU_ne]
      exact chebyshevU_eval_tridiagEigenvalue_div_two k.isLt
    have hle : U.roots.card ≤ m := by
      calc
        U.roots.card ≤ U.natDegree := Polynomial.card_roots' U
        _ = m := by simp [U]
    have hmem_S : α / 2 ∈ S_roots := by
      have hsub_fin : S_roots ⊆ U.roots.toFinset :=
        Finset.subset_iff.mpr fun x hx ↦ Multiset.mem_toFinset.mpr (hsub x hx)
      have hcard_le : U.roots.toFinset.card ≤ S_roots.card := by
        have h1 := Multiset.toFinset_card_le U.roots
        omega
      have heq_set : S_roots = U.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hsub_fin hcard_le
      rw [heq_set, Multiset.mem_toFinset, Polynomial.mem_roots hU_ne]
      exact hdet
    rw [Finset.mem_image] at hmem_S
    rcases hmem_S with ⟨k, _, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact det_tridiagEigenvalue_sub_tridiagUnit k.isLt

/-- Eigenvector identity for `tridiagUnit ℝ m` in terms of `Polynomial.Chebyshev.U`. -/
theorem tridiagUnit_mulVec_chebyshevU (m : ℕ) (k : Fin m) :
    tridiagUnit ℝ m *ᵥ
        (fun r : Fin m ↦ (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m k / 2)) =
      tridiagEigenvalue m k •
        (fun r : Fin m ↦ (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m k / 2)) := by
  have hS := tridiagUnit_mulVec_chebyshevS (R := ℝ) (tridiagEigenvalue m k)
    (chebyshevS_eval_tridiagEigenvalue k.isLt)
  have hconv : (fun r : Fin m ↦ (Polynomial.Chebyshev.S ℝ (r : ℕ)).eval (tridiagEigenvalue m k)) =
      fun r : Fin m ↦ (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m k / 2) := by
    ext r
    rw [Polynomial.Chebyshev.S_eq_U_comp_half_mul_X, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, invOf_eq_inv, inv_mul_eq_div]
  rwa [hconv] at hS

/-- Reversed Chebyshev-II parity symmetry at eigenvalues:
`U_{m - 1 - r}(μ_k / 2) = (-1)^k * U_r(μ_k / 2)`. -/
theorem chebyshevU_rev_eval_tridiagEigenvalue (m : ℕ) (r k : Fin m) :
    (Polynomial.Chebyshev.U ℝ ((m - 1 - (r : ℕ) : ℕ))).eval (tridiagEigenvalue m k / 2) =
      (-1 : ℝ) ^ (k : ℕ) *
        (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m k / 2) := by
  have ⟨h0, hpi⟩ := tridiagAngle_pos_and_lt_pi k.isLt
  set θ := ((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have hdiv : tridiagEigenvalue m (k : ℕ) / 2 = Real.cos θ := by
    rw [tridiagEigenvalue_def]; ring
  rw [hdiv]
  apply mul_right_cancel₀ hsin_ne
  rw [Polynomial.Chebyshev.U_real_cos, mul_assoc, Polynomial.Chebyshev.U_real_cos]
  have hr : (r : ℕ) + 1 ≤ m := r.isLt
  have hang : (((m - 1 - (r : ℕ) : ℕ) : ℤ) + 1 : ℝ) * θ =
      ((k + 1 : ℕ) : ℝ) * Real.pi - (((r : ℤ) + 1 : ℝ) * θ) := by
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hsub : ((m - 1 - (r : ℕ) : ℕ) : ℝ) = (m : ℝ) - 1 - (r : ℝ) := by
      have : (r : ℕ) ≤ m - 1 := Nat.le_pred_of_lt hr
      rw [Nat.cast_sub this, Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rw [hsub]
    simp only [θ]
    field_simp [hm_ne]
    ring
  rw [hang, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

/-- Normalization weight `(4 - μ_k^2) / (2 * (m + 1))` appearing in `P_T⁻¹`. -/
noncomputable def tridiagEigenWeight (m k : ℕ) : ℝ :=
  (4 - tridiagEigenvalue m k ^ 2) / (2 * ((m : ℝ) + 1))

/-- Definitional expansion of `Matrix.tridiagEigenWeight`. -/
theorem tridiagEigenWeight_def (m k : ℕ) :
    tridiagEigenWeight m k = (4 - tridiagEigenvalue m k ^ 2) / (2 * ((m : ℝ) + 1)) :=
  rfl

/-- Trigonometric expression `tridiagEigenWeight m k = 2 sin^2 θ_k / (m + 1)`. -/
theorem tridiagEigenWeight_eq_sin_sq (m k : ℕ) :
    tridiagEigenWeight m k =
      2 * Real.sin (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) ^ 2 / ((m : ℝ) + 1) := by
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [tridiagEigenWeight_def, tridiagEigenvalue_def, Real.sin_sq]
  field_simp [hm_ne]
  ring

/-- The canonical `m × m` Chebyshev-II eigenvector matrix `P_T` with `(r, c)` entry
`U_r(μ_c / 2)`. -/
noncomputable def tridiagEigenMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (r c : Fin m) ↦
    (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2)

/-- Definitional expansion of `Matrix.tridiagEigenMatrix`. -/
theorem tridiagEigenMatrix_def (m : ℕ) :
    tridiagEigenMatrix m =
      Matrix.of fun (r c : Fin m) ↦
        (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2) :=
  rfl

/-- Entrywise evaluation of `Matrix.tridiagEigenMatrix`. -/
@[simp, grind =]
theorem tridiagEigenMatrix_apply (m : ℕ) (r c : Fin m) :
    tridiagEigenMatrix m r c =
      (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2) :=
  rfl

/-- The explicit inverse `Q_T` of `tridiagEigenMatrix m` with `(c, s)` entry
`w_c * U_s(μ_c / 2)`. -/
noncomputable def tridiagEigenMatrixInv (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (c s : Fin m) ↦
    tridiagEigenWeight m (c : ℕ) *
      (Polynomial.Chebyshev.U ℝ (s : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2)

/-- Definitional expansion of `Matrix.tridiagEigenMatrixInv`. -/
theorem tridiagEigenMatrixInv_def (m : ℕ) :
    tridiagEigenMatrixInv m = Matrix.of fun (c s : Fin m) ↦
      tridiagEigenWeight m (c : ℕ) *
        (Polynomial.Chebyshev.U ℝ (s : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2) :=
  rfl

/-- Entrywise evaluation of `Matrix.tridiagEigenMatrixInv`. -/
@[simp, grind =]
theorem tridiagEigenMatrixInv_apply (m : ℕ) (c s : Fin m) :
    tridiagEigenMatrixInv m c s =
      tridiagEigenWeight m (c : ℕ) *
        (Polynomial.Chebyshev.U ℝ (s : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2) :=
  rfl

/-- Intertwining identity `T_m * P_T = P_T * diag(μ_0, ..., μ_{m-1})`. -/
theorem tridiagUnit_mul_tridiagEigenMatrix (m : ℕ) :
    tridiagUnit ℝ m * tridiagEigenMatrix m =
      tridiagEigenMatrix m * Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k) := by
  ext r c
  rw [Matrix.mul_diagonal]
  have hcol := congrFun (tridiagUnit_mulVec_chebyshevU m c) r
  simpa [Matrix.mul_apply, mulVec, dotProduct, tridiagEigenMatrix_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using hcol

/-- Left inverse identity `Q_T * P_T = 1`. -/
theorem tridiagEigenMatrixInv_mul_tridiagEigenMatrix (m : ℕ) :
    tridiagEigenMatrixInv m * tridiagEigenMatrix m = 1 := by
  ext c d
  rw [Matrix.mul_apply, Matrix.one_apply]
  set θc := ((c : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  set θd := ((d : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  have hca := tridiagAngle_pos_and_lt_pi c.isLt
  have hda := tridiagAngle_pos_and_lt_pi d.isLt
  have hsc_ne : Real.sin θc ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hca.1 hca.2).ne'
  have hsd_ne : Real.sin θd ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hda.1 hda.2).ne'
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ r : Fin m,
      tridiagEigenMatrixInv m c r * tridiagEigenMatrix m r d =
        (2 * Real.sin θc / (((m : ℝ) + 1) * Real.sin θd)) *
          (Real.sin (((r : ℕ) + 1) * θc) * Real.sin (((r : ℕ) + 1) * θd)) := by
    intro r
    simp only [tridiagEigenMatrixInv_apply, tridiagEigenMatrix_apply, tridiagEigenWeight_eq_sin_sq]
    have hUc : (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m (c : ℕ) / 2) *
        Real.sin θc = Real.sin (((r : ℕ) + 1) * θc) := by
      have hd : tridiagEigenvalue m (c : ℕ) / 2 = Real.cos θc := by
        rw [tridiagEigenvalue_def]; ring
      rw [hd]
      simp [θc]
    have hUd : (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m (d : ℕ) / 2) *
        Real.sin θd = Real.sin (((r : ℕ) + 1) * θd) := by
      have hd : tridiagEigenvalue m (d : ℕ) / 2 = Real.cos θd := by
        rw [tridiagEigenvalue_def]; ring
      rw [hd]
      simp [θd]
    rw [← hUc, ← hUd]
    have hθc : ((c : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) = θc := rfl
    rw [hθc]
    field_simp [hm_ne, hsd_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  have horth := sum_sin_tridiagAngle_mul_sin m c d
  change ∑ r : Fin m, Real.sin (((r : ℕ) + 1) * θc) * Real.sin (((r : ℕ) + 1) * θd) =
      if c = d then ((m : ℝ) + 1) / 2 else 0 at horth
  rw [horth]
  by_cases hcd : c = d
  · subst hcd
    have hθ : θc = θd := rfl
    simp only [↓reduceIte, hθ]
    field_simp [hm_ne, hsd_ne]
  · simp [hcd]

/-- Right inverse identity `P_T * Q_T = 1`. -/
theorem tridiagEigenMatrix_mul_tridiagEigenMatrixInv (m : ℕ) :
    tridiagEigenMatrix m * tridiagEigenMatrixInv m = 1 :=
  mul_eq_one_comm.mp (tridiagEigenMatrixInv_mul_tridiagEigenMatrix m)

/-- Spectral power formula `T_m ^ p = P_T * diag(μ_0^p, ..., μ_{m-1}^p) * Q_T` for all `p : ℕ`. -/
theorem tridiagUnit_pow_eq (m p : ℕ) :
    (tridiagUnit ℝ m) ^ p =
      tridiagEigenMatrix m *
        Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k ^ p) *
        tridiagEigenMatrixInv m := by
  induction p with
  | zero =>
    simp [Matrix.diagonal_one, tridiagEigenMatrix_mul_tridiagEigenMatrixInv]
  | succ p ih =>
    have hdiag : (fun k : Fin m ↦ tridiagEigenvalue m k * tridiagEigenvalue m k ^ p) =
        fun k : Fin m ↦ tridiagEigenvalue m k ^ (p + 1) :=
      funext fun k ↦ (pow_succ' _ p).symm
    calc
      (tridiagUnit ℝ m) ^ (p + 1)
          = tridiagUnit ℝ m * (tridiagUnit ℝ m) ^ p := pow_succ' _ p
      _ = tridiagUnit ℝ m * (tridiagEigenMatrix m *
            Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k ^ p) *
            tridiagEigenMatrixInv m) := by rw [ih]
      _ = (tridiagUnit ℝ m * tridiagEigenMatrix m) *
            Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k ^ p) *
            tridiagEigenMatrixInv m := by simp only [Matrix.mul_assoc]
      _ = tridiagEigenMatrix m *
            (Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k) *
              Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k ^ p)) *
            tridiagEigenMatrixInv m := by
            rw [tridiagUnit_mul_tridiagEigenMatrix]
            simp only [Matrix.mul_assoc]
      _ = tridiagEigenMatrix m *
            Matrix.diagonal (fun k : Fin m ↦ tridiagEigenvalue m k ^ (p + 1)) *
            tridiagEigenMatrixInv m := by
            rw [Matrix.diagonal_mul_diagonal, hdiag]

/-- Entrywise closed form for `(T_m ^ p)_{r, s}` in terms of Chebyshev-II evaluations for all
`p : ℕ`. -/
theorem tridiagUnit_pow_apply (m p : ℕ) (r s : Fin m) :
    ((tridiagUnit ℝ m) ^ p) r s =
      ∑ c : Fin m, tridiagEigenvalue m c ^ p * tridiagEigenWeight m c *
        (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval (tridiagEigenvalue m c / 2) *
        (Polynomial.Chebyshev.U ℝ (s : ℕ)).eval (tridiagEigenvalue m c / 2) := by
  rw [tridiagUnit_pow_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [tridiagEigenMatrix_apply, tridiagEigenMatrixInv_apply]
  ring

end RealSpectral

/-! ### 4. Concrete Low-Dimensional Witnesses and Spectral Sharpness -/

section Witnesses

/-- Concrete `Fin 2` witness: `T₂` has characteristic polynomial `X^2 - 1`, eigenvalues `1` and
`-1`, and satisfies `T₂ ^ 2 = 1`. -/
theorem tridiagUnit_finTwo_witness :
    (tridiagUnit ℤ 2).charpoly = Polynomial.X ^ 2 - 1 ∧
      tridiagEigenvalue 2 0 = 1 ∧
      tridiagEigenvalue 2 1 = -1 ∧
      (tridiagUnit ℝ 2) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charpoly_tridiagUnit, Nat.cast_ofNat, Polynomial.Chebyshev.S_two]
  · rw [tridiagEigenvalue_def]
    have h : ((0 : ℕ) + 1 : ℝ) * Real.pi / ((2 : ℕ) + 1 : ℝ) = Real.pi / 3 := by
      push_cast; ring
    rw [h, Real.cos_pi_div_three]
    norm_num
  · rw [tridiagEigenvalue_def]
    have h : ((1 : ℕ) + 1 : ℝ) * Real.pi / ((2 : ℕ) + 1 : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, tridiagUnit_apply]

/-- Concrete `Fin 3` witness: `μ₁ = 0` is a root of `S₃` and an eigenvalue of `T₃` with nonzero
Chebyshev eigenvector `(1, 0, -1)`. -/
theorem tridiagUnit_finThree_eigen_witness :
    tridiagEigenvalue 3 1 = 0 ∧
      (Polynomial.Chebyshev.S ℝ 3).eval 0 = 0 ∧
      tridiagUnit ℝ 3 *ᵥ (fun r : Fin 3 ↦ (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval 0) =
        (0 : ℝ) • (fun r : Fin 3 ↦ (Polynomial.Chebyshev.U ℝ (r : ℕ)).eval 0) ∧
      (Polynomial.Chebyshev.U ℝ 0).eval (0 : ℝ) = 1 := by
  have heig : tridiagEigenvalue 3 1 = 0 := by
    rw [tridiagEigenvalue_def]
    have ha : ((1 : ℕ) + 1 : ℝ) * Real.pi / ((3 : ℕ) + 1 : ℝ) = Real.pi / 2 := by
      push_cast; ring
    rw [ha, Real.cos_pi_div_two]
    norm_num
  refine ⟨heig, ?_, ?_, by simp⟩
  · have h := chebyshevS_eval_tridiagEigenvalue (m := 3) (k := 1) (by omega)
    rwa [heig] at h
  · have h := tridiagUnit_mulVec_chebyshevU 3 ⟨1, by omega⟩
    simpa [heig] using h

/-- Spectral sharpness witness on `Fin 2`: `0` is not a root of `S₂` (`S₂(0) = -1 ≠ 0`), and the
Chebyshev vector `r ↦ S_r(0)` fails the eigenvector equation `T₂ v = 0 • v`. -/
theorem tridiagUnit_finTwo_nonEigen_sharpness :
    (Polynomial.Chebyshev.S ℝ 2).eval 0 ≠ 0 ∧
      tridiagUnit ℝ 2 *ᵥ (fun r : Fin 2 ↦ (Polynomial.Chebyshev.S ℝ (r : ℕ)).eval 0) ≠
        (0 : ℝ) • (fun r : Fin 2 ↦ (Polynomial.Chebyshev.S ℝ (r : ℕ)).eval 0) := by
  constructor
  · rw [show (2 : ℤ) = 2 by rfl, Polynomial.Chebyshev.S_two]
    simp
  · intro h
    have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, tridiagUnit_apply] at h1

end Witnesses

end Matrix
