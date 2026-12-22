/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Similarity Diagonalizability of Circulant and Row-Circulant Matrices

This module combines `PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic` and
`PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant` to establish similarity diagonalizability
(`PaperLib.Matrix.IsDiagonalizable`) for matrices on subsingleton index types (including `0 × 0`
circulant matrices), for column- and row-circulant matrices over fields possessing a primitive
`k`-th root of unity, over algebraically closed fields in non-divisible characteristic, and
unconditionally over `ℂ`, together with concrete `Fin 3` cyclic shift diagonalizability over `ℂ`
and non-diagonalizability over `ℚ` and `ℝ`.

## Main declarations

- `PaperLib.Matrix.isDiagonalizable_of_subsingleton` and
  `PaperLib.Matrix.isDiagonalizable_circulant_zero`: diagonalizability of every matrix on a
  subsingleton index type and every `0 × 0` circulant matrix over a commutative ring.
- `PaperLib.Matrix.isDiagonalizable_circulant` and
  `PaperLib.Matrix.isDiagonalizable_rowCirculant`: over any field `K` containing a primitive `k`-th
  root of unity `ω`, every `k × k` column- or row-circulant matrix is similarity diagonalizable.
- `PaperLib.Matrix.isDiagonalizable_circulant_of_isAlgClosed`,
  `PaperLib.Matrix.isDiagonalizable_rowCirculant_of_isAlgClosed`,
  `PaperLib.Matrix.isDiagonalizable_circulant_of_eq_zero_or_natCast_ne_zero`, and
  `PaperLib.Matrix.isDiagonalizable_rowCirculant_of_eq_zero_or_natCast_ne_zero`: diagonalizability
  of column- and row-circulant matrices over algebraically closed fields when `(k : K) ≠ 0` (or
  `k = 0`).
- `PaperLib.Matrix.isDiagonalizable_circulant_complex` and
  `PaperLib.Matrix.isDiagonalizable_rowCirculant_complex`: unconditional diagonalizability of every
  complex circulant and row-circulant matrix.
- `PaperLib.Matrix.isDiagonalizable_circulant_fin3_shift_complex`,
  `PaperLib.Matrix.not_isDiagonalizable_circulant_fin3_shift_real`, and
  `PaperLib.Matrix.not_isDiagonalizable_circulant_fin3_shift_rat`: the `3 × 3` cyclic shift
  `Matrix.circulant ![0, 1, 0]` is diagonalizable over `ℂ` but not over `ℝ` or `ℚ`.

## References

* Jacqueline Doan, Jan Minac, Lyle Muller, Tung T. Nguyen, Federico W. Pasini, *Joins of
  circulant matrices*, arXiv:2111.10059 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section Subsingleton

/-- Over any commutative ring `R`, every square matrix indexed by a subsingleton type `n` is
similarity diagonalizable. -/
theorem isDiagonalizable_of_subsingleton {n R : Type*} [Fintype n] [DecidableEq n]
    [Subsingleton n] [CommRing R] (A : Matrix n n R) :
    IsDiagonalizable A :=
  IsDiag.isDiagonalizable (Matrix.isDiag_of_subsingleton A)

/-- Over any commutative ring `R`, every `0 × 0` circulant matrix is similarity diagonalizable. -/
theorem isDiagonalizable_circulant_zero {R : Type*} [CommRing R] (c : Fin 0 → R) :
    IsDiagonalizable (Matrix.circulant c) :=
  isDiagonalizable_of_subsingleton (Matrix.circulant c)

end Subsingleton

section Field

variable {K : Type*} [Field K] {k : ℕ}

/-- Every `k × k` circulant matrix over a field `K` possessing a primitive `k`-th root of unity is
similarity diagonalizable. -/
theorem isDiagonalizable_circulant {ω : K} (hω : IsPrimitiveRoot ω k) (c : Fin k → K) :
    IsDiagonalizable (Matrix.circulant c) :=
  (isDiagonalizable_iff_exists_isUnit_det (Matrix.circulant c)).mpr
    ⟨fourierVandermonde ω, circulantEigenvalue c ω,
      isUnit_det_fourierVandermonde hω, circulant_mul_fourierVandermonde c hω.pow_eq_one⟩

/-- Every `k × k` row-circulant matrix over a field `K` possessing a primitive `k`-th root of unity
is similarity diagonalizable. -/
theorem isDiagonalizable_rowCirculant {ω : K} (hω : IsPrimitiveRoot ω k) (a : Fin k → K) :
    IsDiagonalizable (rowCirculant a) := by
  rw [rowCirculant_eq_circulant_neg]
  exact isDiagonalizable_circulant hω (fun r ↦ a (-r))

end Field

section IsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K] {k : ℕ}

/-- Over an algebraically closed field `K` in which `(k : K) ≠ 0`, every `k × k` circulant matrix
is similarity diagonalizable. -/
theorem isDiagonalizable_circulant_of_isAlgClosed [NeZero (k : K)] (c : Fin k → K) :
    IsDiagonalizable (Matrix.circulant c) := by
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K k
  exact isDiagonalizable_circulant hω c

/-- Over an algebraically closed field `K` in which `(k : K) ≠ 0`, every `k × k` row-circulant
matrix is similarity diagonalizable. -/
theorem isDiagonalizable_rowCirculant_of_isAlgClosed [NeZero (k : K)] (a : Fin k → K) :
    IsDiagonalizable (rowCirculant a) := by
  rw [rowCirculant_eq_circulant_neg]
  exact isDiagonalizable_circulant_of_isAlgClosed (fun r ↦ a (-r))

/-- Over an algebraically closed field `K`, if `k = 0` or `(k : K) ≠ 0`, then every `k × k`
circulant matrix is similarity diagonalizable. -/
theorem isDiagonalizable_circulant_of_eq_zero_or_natCast_ne_zero
    (hk : k = 0 ∨ (k : K) ≠ 0) (c : Fin k → K) :
    IsDiagonalizable (Matrix.circulant c) := by
  rcases hk with rfl | hk_ne
  · exact isDiagonalizable_circulant_zero c
  · have : NeZero (k : K) := ⟨hk_ne⟩
    exact isDiagonalizable_circulant_of_isAlgClosed c

/-- Over an algebraically closed field `K`, if `k = 0` or `(k : K) ≠ 0`, then every `k × k`
row-circulant matrix is similarity diagonalizable. -/
theorem isDiagonalizable_rowCirculant_of_eq_zero_or_natCast_ne_zero
    (hk : k = 0 ∨ (k : K) ≠ 0) (a : Fin k → K) :
    IsDiagonalizable (rowCirculant a) := by
  rw [rowCirculant_eq_circulant_neg]
  exact isDiagonalizable_circulant_of_eq_zero_or_natCast_ne_zero hk (fun r ↦ a (-r))

end IsAlgClosed

section Complex

/-- Every complex `k × k` circulant matrix is similarity diagonalizable (including `k = 0`). -/
theorem isDiagonalizable_circulant_complex {k : ℕ} (c : Fin k → ℂ) :
    IsDiagonalizable (Matrix.circulant c) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact isDiagonalizable_circulant_zero c
  · exact isDiagonalizable_circulant (Complex.isPrimitiveRoot_exp k hk) c

/-- Every complex `k × k` row-circulant matrix is similarity diagonalizable (including `k = 0`). -/
theorem isDiagonalizable_rowCirculant_complex {k : ℕ} (a : Fin k → ℂ) :
    IsDiagonalizable (rowCirculant a) := by
  rw [rowCirculant_eq_circulant_neg]
  exact isDiagonalizable_circulant_complex (fun r ↦ a (-r))

end Complex

section Witnesses

private lemma not_isDiagonalizable_circulant_fin3_shift_of_strictOrderedCommRing
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬IsDiagonalizable (Matrix.circulant (![0, 1, 0] : Fin 3 → R)) := by
  set S : Matrix (Fin 3) (Fin 3) R := Matrix.circulant ![0, 1, 0]
  intro hS
  rw [isDiagonalizable_iff] at hS
  obtain ⟨P, d, hP⟩ := hS
  have hS3 : S ^ 3 = 1 := by
    ext i j
    rw [pow_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [S]
  have hconj3 :
      ((↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) * S * (P : Matrix (Fin 3) (Fin 3) R)) ^ 3 = 1 := by
    calc ((↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) * S * (P : Matrix (Fin 3) (Fin 3) R)) ^ 3
        = (↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) * S *
            ((P : Matrix (Fin 3) (Fin 3) R) * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) R)) * S *
            ((P : Matrix (Fin 3) (Fin 3) R) * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) R)) * S *
            (P : Matrix (Fin 3) (Fin 3) R) := by
            rw [pow_succ, pow_two]
            simp only [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) * (S ^ 3) * (P : Matrix (Fin 3) (Fin 3) R) := by
            rw [pow_succ, pow_two]
            simp only [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hS3, Matrix.mul_one, Units.inv_mul]
  rw [hP, Matrix.diagonal_pow] at hconj3
  have hd : d = fun _ ↦ 1 := by
    ext i
    have hdi3 : d i ^ 3 = 1 := by simpa using congrFun (congrFun hconj3 i) i
    have hfac : (d i - 1) * ((d i + 1) ^ 2 + d i ^ 2 + 1) = 0 := by
      calc (d i - 1) * ((d i + 1) ^ 2 + d i ^ 2 + 1)
          = 2 * (d i ^ 3 - 1) := by ring
        _ = 0 := by rw [hdi3, sub_self, mul_zero]
    have hpos : 0 < (d i + 1) ^ 2 + d i ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg (d i + 1)) (sq_nonneg (d i))) zero_lt_one
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
  rw [hd, Matrix.diagonal_one] at hP
  have hS1 : S = 1 := by
    calc S = (P : Matrix (Fin 3) (Fin 3) R) *
            ((↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) * S * (P : Matrix (Fin 3) (Fin 3) R)) *
            (↑P⁻¹ : Matrix (Fin 3) (Fin 3) R) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, Units.mul_inv]
  have h10 : S 1 0 = (1 : Matrix (Fin 3) (Fin 3) R) 1 0 := congrFun (congrFun hS1 1) 0
  have h10_lhs : S 1 0 = 1 := rfl
  have h10_rhs : (1 : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  rw [h10_lhs, h10_rhs] at h10
  exact one_ne_zero h10

/-- The `3 × 3` cyclic shift circulant matrix `Matrix.circulant ![0, 1, 0]` is similarity
diagonalizable over `ℂ`. -/
theorem isDiagonalizable_circulant_fin3_shift_complex :
    IsDiagonalizable (Matrix.circulant (![0, 1, 0] : Fin 3 → ℂ)) :=
  isDiagonalizable_circulant_complex ![0, 1, 0]

/-- The `3 × 3` cyclic shift circulant matrix `Matrix.circulant ![0, 1, 0]` is not similarity
diagonalizable over `ℝ`. -/
theorem not_isDiagonalizable_circulant_fin3_shift_real :
    ¬IsDiagonalizable (Matrix.circulant (![0, 1, 0] : Fin 3 → ℝ)) :=
  not_isDiagonalizable_circulant_fin3_shift_of_strictOrderedCommRing

/-- The `3 × 3` cyclic shift circulant matrix `Matrix.circulant ![0, 1, 0]` is not similarity
diagonalizable over `ℚ`. -/
theorem not_isDiagonalizable_circulant_fin3_shift_rat :
    ¬IsDiagonalizable (Matrix.circulant (![0, 1, 0] : Fin 3 → ℚ)) :=
  not_isDiagonalizable_circulant_fin3_shift_of_strictOrderedCommRing

end Witnesses

end PaperLib.Matrix
