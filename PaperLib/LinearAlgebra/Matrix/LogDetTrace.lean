/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Formal Log-Determinant Trace Identity for Matrices

This module develops the formal power-series log-determinant trace identity for finite square
matrices over `ℚ`-algebras, connecting the reverse characteristic polynomial
`A.charpolyRev = det (1 - X • A.map C)` to the generating series of traces of matrix powers,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reverse characteristic polynomial and logarithmic derivative**: records the polynomial
   determinant identity `Matrix.det_one_sub_X_smul_map_C` and proves the formal derivative formula
   `-(d⁄dX (A.charpolyRev : PowerSeries R))`
   `= (A.charpolyRev : PowerSeries R) * ∑_{k ≥ 0} tr(A^(k+1)) X^k`
   (`Matrix.neg_derivative_charpolyRev`) over any commutative ring via Newton's identities
   (`Matrix.mul_coeff_charpolyRev_eq_neg_sum`).
2. **Trace generating series and formal log-determinant identity**: defines
   `Matrix.traceGeneratingSeries` in `R⟦X⟧` over any `ℚ`-algebra `R`, proves algebraic invariance
   under transposition, reindexing, cyclic products (`Matrix.traceGeneratingSeries_mul_comm`),
   diagonal specialization, and `ℚ`-algebra ring homomorphisms, and establishes
   `-PowerSeries.logOf (A.charpolyRev : PowerSeries R) = A.traceGeneratingSeries`
   (`Matrix.neg_logOf_charpolyRev`) with positive-degree coefficient extractions
   `Matrix.coeff_neg_logOf_charpolyRev` and `Matrix.nat_mul_coeff_neg_logOf_charpolyRev`.
3. **Principal-submatrix specializations and concrete evaluations**: specializes the identity to
   principal submatrices `A.submatrix Subtype.val Subtype.val` over arbitrary `DecidableEq` index
   types (including the empty-submatrix boundary `S = ∅`), and verifies explicit rational matrix
   evaluations on the `K₄` adjacency matrix, `diag(2, 3)` across all positive degrees, principal
   submatrices, and a nonzero nilpotent Jordan block.

## Main definitions

* `Matrix.traceGeneratingSeries`: the formal power series
  `∑_{k ≥ 1} (1 / k) * tr(A ^ k) * X ^ k` in `R⟦X⟧`.

## Main results

* `Matrix.det_one_sub_X_smul_map_C`, `Matrix.neg_derivative_charpolyRev`: polynomial determinant
  bridge and formal logarithmic-derivative identity over any commutative ring.
* `Matrix.coeff_traceGeneratingSeries`, `Matrix.coeff_traceGeneratingSeries_of_one_le`,
  `Matrix.constantCoeff_traceGeneratingSeries`, `Matrix.derivative_traceGeneratingSeries`:
  coefficient and formal-derivative API for `Matrix.traceGeneratingSeries`.
* `Matrix.neg_logOf_charpolyRev`, `Matrix.neg_logOf_det_one_sub_X_smul_map_C`,
  `Matrix.coeff_neg_logOf_charpolyRev_zero`, `Matrix.coeff_neg_logOf_charpolyRev`,
  `Matrix.nat_mul_coeff_neg_logOf_charpolyRev`, `Matrix.neg_logOf_charpolyRev_isEmpty`:
  the formal log-determinant trace identity and coefficient extractions over `ℚ`-algebras.
* `Matrix.traceGeneratingSeries_zero`, `Matrix.traceGeneratingSeries_isEmpty`,
  `Matrix.traceGeneratingSeries_transpose`, `Matrix.traceGeneratingSeries_reindex`,
  `Matrix.traceGeneratingSeries_map`, `Matrix.traceGeneratingSeries_mul_comm`,
  `Matrix.coeff_traceGeneratingSeries_diagonal`: algebraic invariance and diagonal specialization.
* `Matrix.neg_logOf_charpolyRev_submatrix`, `Matrix.coeff_neg_logOf_charpolyRev_submatrix`,
  `Matrix.nat_mul_coeff_neg_logOf_charpolyRev_submatrix`,
  `Matrix.neg_logOf_charpolyRev_submatrix_empty`,
  `Matrix.coeff_neg_logOf_charpolyRev_submatrix_empty`: principal-submatrix specializations.
* `Matrix.logDetTrace_completeFour_witness`, `Matrix.logDetTrace_diagonalTwoThree_witness`,
  `Matrix.logDetTrace_submatrix_and_nilpotent_witness`: explicit rational evaluations.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  Oxford, 1995, Chapter I, Section 2, doi:10.1093/oso/9780198534891.001.0001,
  ISBN 978-0-19-853489-1, MR1354144.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, Cambridge, 1999,
  doi:10.1017/CBO9780511609589, ISBN 978-0-521-56069-6.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, Cambridge,
  2009, Chapter V, ISBN 978-0-521-89806-5.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).

## Tags

matrix, trace, determinant, characteristic polynomial, formal power series, log-determinant,
Newton identities
-/

public section

open scoped Matrix PowerSeries

namespace Matrix

/-! ### 1. Reverse characteristic polynomial and formal derivative -/

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over any commutative ring `R`, the polynomial determinant `det (1 - X • A.map C)` equals the
reverse characteristic polynomial `A.charpolyRev`. -/
theorem det_one_sub_X_smul_map_C (A : Matrix ι ι R) :
    (1 - (Polynomial.X : Polynomial R) • A.map Polynomial.C).det = A.charpolyRev :=
  rfl

/-- The formal derivative of `-det (1 - X A)` equals `det (1 - X A) * ∑_{k ≥ 0} tr (A^(k+1)) X^k`
in `R⟦X⟧` over any commutative ring `R`. -/
theorem neg_derivative_charpolyRev (A : Matrix ι ι R) :
    -(d⁄dX (A.charpolyRev : PowerSeries R)) =
      (A.charpolyRev : PowerSeries R) * PowerSeries.mk fun k ↦ (A ^ (k + 1)).trace := by
  ext m
  rw [map_neg, PowerSeries.coeff_derivative, Polynomial.coeff_coe, PowerSeries.coeff_mul]
  have hnewton := A.mul_coeff_charpolyRev_eq_neg_sum (m + 1)
  push_cast at hnewton
  rw [mul_comm, hnewton, neg_neg, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

end CommRing

/-! ### 2. Trace generating series and formal log-determinant identity -/

section LogDetTrace

variable {ι R : Type*} [CommRing R] [Algebra ℚ R]

private theorem logOf_one_eq_zero : PowerSeries.logOf (1 : PowerSeries R) = 0 := by
  rw [PowerSeries.logOf_eq, sub_self,
    PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log]

private theorem derivative_logOf_mul_self {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    d⁄dX (PowerSeries.logOf f) * f = d⁄dX f := by
  have hf1 : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hderiv : d⁄dX (PowerSeries.logOf f) =
      (d⁄dX (PowerSeries.log R)).subst (f - 1) * d⁄dX f := by
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hf1, map_sub,
      PowerSeries.derivative_one, sub_zero]
  have hsub : (d⁄dX (PowerSeries.log R)).subst (f - 1) * f = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hf1)
      (PowerSeries.derivative_log_mul_one_add_X (A := R))
    simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom, add_sub_cancel] at h
    exact h
  rw [hderiv, mul_right_comm, hsub, one_mul]

section FullMatrix

variable [Fintype ι] [DecidableEq ι]

/-- The trace generating series `∑_{k ≥ 1} (1 / k) * tr (A ^ k) * X ^ k` in `R⟦X⟧`. -/
def traceGeneratingSeries (A : Matrix ι ι R) : PowerSeries R :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (1 / k) * (A ^ k).trace

/-- Definitional formula for `Matrix.traceGeneratingSeries`. -/
theorem traceGeneratingSeries_def (A : Matrix ι ι R) :
    A.traceGeneratingSeries =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (1 / k) * (A ^ k).trace := by
  rfl

@[simp, grind =]
theorem coeff_traceGeneratingSeries (A : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k A.traceGeneratingSeries =
      if k = 0 then 0 else algebraMap ℚ R (1 / k) * (A ^ k).trace := by
  rw [traceGeneratingSeries_def, PowerSeries.coeff_mk]

/-- Coefficient of `Matrix.traceGeneratingSeries` at positive degree `1 ≤ k`. -/
theorem coeff_traceGeneratingSeries_of_one_le (A : Matrix ι ι R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k A.traceGeneratingSeries = algebraMap ℚ R (1 / k) * (A ^ k).trace := by
  simp [Nat.ne_of_gt hk]

@[simp]
theorem constantCoeff_traceGeneratingSeries (A : Matrix ι ι R) :
    PowerSeries.constantCoeff A.traceGeneratingSeries = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The formal derivative of `Matrix.traceGeneratingSeries` is
`∑_{k ≥ 0} tr (A ^ (k + 1)) X ^ k`. -/
theorem derivative_traceGeneratingSeries (A : Matrix ι ι R) :
    d⁄dX A.traceGeneratingSeries = PowerSeries.mk fun k ↦ (A ^ (k + 1)).trace := by
  ext k
  rw [PowerSeries.coeff_derivative,
    coeff_traceGeneratingSeries_of_one_le A (Nat.succ_le_succ k.zero_le), PowerSeries.coeff_mk]
  have hk : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by simp
  rw [mul_right_comm, ← Nat.cast_succ, hk, ← map_mul]
  have hq : (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  rw [hq, map_one, one_mul]

/-- **Formal log-determinant trace identity**: over any `ℚ`-algebra `R`,
`-PowerSeries.logOf (A.charpolyRev : PowerSeries R) = A.traceGeneratingSeries`. -/
theorem neg_logOf_charpolyRev (A : Matrix ι ι R) :
    -PowerSeries.logOf (A.charpolyRev : PowerSeries R) = A.traceGeneratingSeries := by
  have : HasUniqueDiv R := .of_module_rat R
  have hf : PowerSeries.constantCoeff (A.charpolyRev : PowerSeries R) = 1 := by
    simp [A.coeff_charpolyRev_zero]
  have hu : IsUnit (A.charpolyRev : PowerSeries R) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  refine PowerSeries.derivative.ext ?_ ?_
  · have hmul : d⁄dX (-PowerSeries.logOf (A.charpolyRev : PowerSeries R)) *
        (A.charpolyRev : PowerSeries R) =
        d⁄dX A.traceGeneratingSeries * (A.charpolyRev : PowerSeries R) := by
      rw [map_neg, neg_mul, derivative_logOf_mul_self hf, neg_derivative_charpolyRev,
        derivative_traceGeneratingSeries, mul_comm]
    exact hu.mul_left_inj.mp hmul
  · simp [PowerSeries.constantCoeff_logOf hf]

/-- Polynomial-determinant form of the formal log-determinant trace identity:
`-PowerSeries.logOf ((1 - X • A.map C).det : PowerSeries R) = A.traceGeneratingSeries`. -/
theorem neg_logOf_det_one_sub_X_smul_map_C (A : Matrix ι ι R) :
    -PowerSeries.logOf
        (((1 - (Polynomial.X : Polynomial R) • A.map Polynomial.C).det : Polynomial R) :
          PowerSeries R) = A.traceGeneratingSeries := by
  rw [det_one_sub_X_smul_map_C, neg_logOf_charpolyRev]

/-- The constant (`0`-th) coefficient of `-log det (1 - X A)` vanishes. -/
theorem coeff_neg_logOf_charpolyRev_zero (A : Matrix ι ι R) :
    PowerSeries.coeff 0 (-PowerSeries.logOf (A.charpolyRev : PowerSeries R)) = 0 := by
  simp [neg_logOf_charpolyRev]

/-- For `1 ≤ k`, the `k`-th coefficient of `-log det (1 - X A)` is `(1 / k) * tr (A ^ k)`. -/
theorem coeff_neg_logOf_charpolyRev (A : Matrix ι ι R) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (-PowerSeries.logOf (A.charpolyRev : PowerSeries R)) =
      algebraMap ℚ R (1 / k) * (A ^ k).trace := by
  rw [neg_logOf_charpolyRev, coeff_traceGeneratingSeries_of_one_le A hk]

/-- For `1 ≤ k`, `k * coeff k (-log det (1 - X A)) = tr (A ^ k)`. -/
theorem nat_mul_coeff_neg_logOf_charpolyRev (A : Matrix ι ι R) {k : ℕ} (hk : 1 ≤ k) :
    (k : R) * PowerSeries.coeff k (-PowerSeries.logOf (A.charpolyRev : PowerSeries R)) =
      (A ^ k).trace := by
  rw [coeff_neg_logOf_charpolyRev A hk, ← mul_assoc]
  have hkR : (k : R) = algebraMap ℚ R (k : ℚ) := by simp
  rw [hkR, ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)),
    map_one, one_mul]

/-- Over an empty index type, `-log det (1 - X A) = 0`. -/
theorem neg_logOf_charpolyRev_isEmpty [IsEmpty ι] (A : Matrix ι ι R) :
    -PowerSeries.logOf (A.charpolyRev : PowerSeries R) = 0 := by
  rw [Matrix.charpolyRev_isEmpty, Polynomial.coe_one, logOf_one_eq_zero, neg_zero]

@[simp]
theorem traceGeneratingSeries_zero : (0 : Matrix ι ι R).traceGeneratingSeries = 0 := by
  rw [← neg_logOf_charpolyRev, Matrix.charpolyRev_zero, Polynomial.coe_one, logOf_one_eq_zero,
    neg_zero]

@[simp]
theorem traceGeneratingSeries_isEmpty [IsEmpty ι] (A : Matrix ι ι R) :
    A.traceGeneratingSeries = 0 := by
  ext k
  simp

@[simp]
theorem traceGeneratingSeries_transpose (A : Matrix ι ι R) :
    Aᵀ.traceGeneratingSeries = A.traceGeneratingSeries := by
  ext k
  simp [← transpose_pow]

/-- `Matrix.traceGeneratingSeries` is invariant under simultaneous row/column reindexing. -/
theorem traceGeneratingSeries_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι R) :
    (reindex e e A).traceGeneratingSeries = A.traceGeneratingSeries := by
  rw [← neg_logOf_charpolyRev, Matrix.charpolyRev_reindex, neg_logOf_charpolyRev]

/-- `Matrix.traceGeneratingSeries` commutes with `ℚ`-algebra ring homomorphisms. -/
theorem traceGeneratingSeries_map {S : Type*} [CommRing S] [Algebra ℚ S]
    (A : Matrix ι ι R) (f : R →+* S) :
    (A.map f).traceGeneratingSeries = A.traceGeneratingSeries.map f := by
  ext k
  simp only [coeff_traceGeneratingSeries, PowerSeries.coeff_map]
  split_ifs with hk
  · simp
  · simp [map_mul, ← Matrix.map_pow, ← AddMonoidHom.map_trace]

/-- Cyclic invariance of `Matrix.traceGeneratingSeries` on rectangular matrix products:
`(A * B).traceGeneratingSeries = (B * A).traceGeneratingSeries`. -/
theorem traceGeneratingSeries_mul_comm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).traceGeneratingSeries = (B * A).traceGeneratingSeries := by
  rw [← neg_logOf_charpolyRev, Matrix.charpolyRev_mul_comm, neg_logOf_charpolyRev]

/-- Explicit coefficient formula for `(diagonal d).traceGeneratingSeries`. -/
theorem coeff_traceGeneratingSeries_diagonal (d : ι → R) (k : ℕ) :
    PowerSeries.coeff k (diagonal d).traceGeneratingSeries =
      if k = 0 then 0 else algebraMap ℚ R (1 / k) * ∑ i : ι, d i ^ k := by
  rw [coeff_traceGeneratingSeries]
  split_ifs with hk
  · rfl
  · simp [diagonal_pow, trace_diagonal]

end FullMatrix

/-! ### 3. Principal-submatrix specializations -/

section Submatrix

variable [DecidableEq ι]

/-- Principal-submatrix log-determinant trace series identity on any `S : Finset ι`
(including `S = ∅`). -/
theorem neg_logOf_charpolyRev_submatrix (A : Matrix ι ι R) (S : Finset ι) :
    -PowerSeries.logOf
        ((A.submatrix (Subtype.val : S → ι) Subtype.val).charpolyRev : PowerSeries R) =
      (A.submatrix (Subtype.val : S → ι) Subtype.val).traceGeneratingSeries :=
  neg_logOf_charpolyRev (A.submatrix (Subtype.val : S → ι) Subtype.val)

/-- Principal-submatrix coefficient extraction for `-log det (1 - X A_S)` at `1 ≤ k`,
valid for all `S : Finset ι` including `S = ∅`. -/
theorem coeff_neg_logOf_charpolyRev_submatrix (A : Matrix ι ι R) (S : Finset ι) {k : ℕ}
    (hk : 1 ≤ k) :
    PowerSeries.coeff k
        (-PowerSeries.logOf
          ((A.submatrix (Subtype.val : S → ι) Subtype.val).charpolyRev : PowerSeries R)) =
      algebraMap ℚ R (1 / k) * ((A.submatrix (Subtype.val : S → ι) Subtype.val) ^ k).trace :=
  coeff_neg_logOf_charpolyRev (A.submatrix (Subtype.val : S → ι) Subtype.val) hk

/-- Principal-submatrix integer-cleared coefficient identity for `-log det (1 - X A_S)` at
`1 ≤ k`. -/
theorem nat_mul_coeff_neg_logOf_charpolyRev_submatrix (A : Matrix ι ι R) (S : Finset ι) {k : ℕ}
    (hk : 1 ≤ k) :
    (k : R) * PowerSeries.coeff k
        (-PowerSeries.logOf
          ((A.submatrix (Subtype.val : S → ι) Subtype.val).charpolyRev : PowerSeries R)) =
      ((A.submatrix (Subtype.val : S → ι) Subtype.val) ^ k).trace :=
  nat_mul_coeff_neg_logOf_charpolyRev (A.submatrix (Subtype.val : S → ι) Subtype.val) hk

/-- Empty-submatrix boundary case (`S = ∅`): `1_∅.det = 1`, `logOf 1 = 0`, and `trace = 0`. -/
theorem neg_logOf_charpolyRev_submatrix_empty (A : Matrix ι ι R) :
    -PowerSeries.logOf
        ((A.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val).charpolyRev :
          PowerSeries R) = 0 := by
  have : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
  exact neg_logOf_charpolyRev_isEmpty _

/-- Empty-submatrix coefficient vanishing (`S = ∅`) for every degree `k : ℕ`. -/
theorem coeff_neg_logOf_charpolyRev_submatrix_empty (A : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k
        (-PowerSeries.logOf
          ((A.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val).charpolyRev :
            PowerSeries R)) = 0 := by
  rw [neg_logOf_charpolyRev_submatrix_empty, map_zero]

end Submatrix

end LogDetTrace

/-! ### 4. Concrete matrix witnesses -/

section Witnesses

/-- Complete graph `K₄` adjacency matrix witness over `ℚ`: verifies the reverse characteristic
polynomial `1 - 6 X^2 - 8 X^3 - 3 X^4` and evaluates the log-determinant power-series
coefficients `[X^k] (-log det (1 - X K₄)) = tr(K₄^k) / k` at degrees `k = 1, 2, 3, 4`
(`0, 6, 8, 21`). -/
theorem logDetTrace_completeFour_witness :
    let K4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
    K4.charpolyRev =
        1 - 6 * Polynomial.X ^ 2 - 8 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4 ∧
      PowerSeries.coeff 1 (-PowerSeries.logOf (K4.charpolyRev : PowerSeries ℚ)) = 0 ∧
      PowerSeries.coeff 2 (-PowerSeries.logOf (K4.charpolyRev : PowerSeries ℚ)) = 6 ∧
      PowerSeries.coeff 3 (-PowerSeries.logOf (K4.charpolyRev : PowerSeries ℚ)) = 8 ∧
      PowerSeries.coeff 4 (-PowerSeries.logOf (K4.charpolyRev : PowerSeries ℚ)) = 21 := by
  intro K4
  -- Step 1: Compute powers `K4 ^ 2`, `K4 ^ 3` and traces `tr(K4 ^ k)` for `k = 1, 2, 3, 4`.
  have hM2 : K4 ^ 2 = Matrix.of ![![3, 2, 2, 2], ![2, 3, 2, 2], ![2, 2, 3, 2], ![2, 2, 2, 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K4, sq, Matrix.mul_apply, Fin.sum_univ_four]
  have hM3 : K4 ^ 3 = Matrix.of ![![6, 7, 7, 7], ![7, 6, 7, 7], ![7, 7, 6, 7], ![7, 7, 7, 6]] := by
    rw [pow_succ, hM2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K4, Matrix.mul_apply, Fin.sum_univ_four]
  have htr1 : K4.trace = 0 := by
    simp [K4, Matrix.trace]
  have htr2 : (K4 ^ 2).trace = 12 := by
    norm_num [hM2, Matrix.trace, Fin.sum_univ_four]
  have htr3 : (K4 ^ 3).trace = 24 := by
    norm_num [hM3, Matrix.trace, Fin.sum_univ_four]
  have htr4 : (K4 ^ 4).trace = 84 := by
    rw [show K4 ^ 4 = K4 ^ 2 * K4 ^ 2 from pow_add K4 2 2, hM2]
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  -- Step 2: Recover the coefficients of `K4.charpolyRev` via Newton's recurrence.
  have hc0 : K4.charpolyRev.coeff 0 = 1 := K4.coeff_charpolyRev_zero
  have hc1 : K4.charpolyRev.coeff 1 = 0 := by
    have h := K4.mul_coeff_charpolyRev_eq_neg_sum 1
    rw [Finset.sum_range_one, Nat.sub_self, pow_one, hc0, htr1] at h
    simpa using h
  have hc2 : K4.charpolyRev.coeff 2 = -6 := by
    have h := K4.mul_coeff_charpolyRev_eq_neg_sum 2
    norm_num [Finset.sum_range_succ, hc0, hc1, htr1, htr2] at h
    linarith
  have hc3 : K4.charpolyRev.coeff 3 = -8 := by
    have h := K4.mul_coeff_charpolyRev_eq_neg_sum 3
    norm_num [Finset.sum_range_succ, hc0, hc1, hc2, htr1, htr2, htr3] at h
    linarith
  have hc4 : K4.charpolyRev.coeff 4 = -3 := by
    have h := K4.mul_coeff_charpolyRev_eq_neg_sum 4
    norm_num [Finset.sum_range_succ, hc0, hc1, hc2, hc3, htr1, htr2, htr3, htr4] at h
    linarith
  have hcp : K4.charpolyRev =
      1 - 6 * Polynomial.X ^ 2 - 8 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4 := by
    ext n
    rcases n with _ | _ | _ | _ | _ | n
    · simp [hc0]
    · simp [hc1, Polynomial.coeff_one]
    · simp [hc2, Polynomial.coeff_one]
    · simp [hc3, Polynomial.coeff_one]
    · simp [hc4, Polynomial.coeff_one]
    · rw [K4.coeff_charpolyRev_eq_zero (by simp)]
      simp [Polynomial.coeff_one]
  -- Step 3: Evaluate `[X^k] (-log det(I - X K4))` for `k = 1, 2, 3, 4`.
  refine ⟨hcp, ?_, ?_, ?_, ?_⟩
  · rw [coeff_neg_logOf_charpolyRev K4 (by decide), pow_one, htr1]; norm_num
  · rw [coeff_neg_logOf_charpolyRev K4 (by decide), htr2]; norm_num
  · rw [coeff_neg_logOf_charpolyRev K4 (by decide), htr3]; norm_num
  · rw [coeff_neg_logOf_charpolyRev K4 (by decide), htr4]; norm_num

/-- Diagonal `2 × 2` matrix witness `diag(2, 3)` over `ℚ`: verifies
`det(I - X D) = (1 - 2 X)(1 - 3 X)` and `[X^k] (-log det(I - X D)) = (2^k + 3^k) / k` for every
`k ≥ 1`, taking values `5`, `13 / 2`, and `35 / 3` at `k = 1, 2, 3`. -/
theorem logDetTrace_diagonalTwoThree_witness :
    let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![2, 3]
    D.charpolyRev = (1 - 2 * Polynomial.X) * (1 - 3 * Polynomial.X) ∧
      (∀ k : ℕ, 1 ≤ k →
        PowerSeries.coeff k (-PowerSeries.logOf (D.charpolyRev : PowerSeries ℚ)) =
          ((2 : ℚ) ^ k + 3 ^ k) / k) ∧
      PowerSeries.coeff 1 (-PowerSeries.logOf (D.charpolyRev : PowerSeries ℚ)) = 5 ∧
      PowerSeries.coeff 2 (-PowerSeries.logOf (D.charpolyRev : PowerSeries ℚ)) = 13 / 2 ∧
      PowerSeries.coeff 3 (-PowerSeries.logOf (D.charpolyRev : PowerSeries ℚ)) = 35 / 3 := by
  intro D
  have hcp : D.charpolyRev = (1 - 2 * Polynomial.X) * (1 - 3 * Polynomial.X) := by
    dsimp only [D]
    rw [Matrix.charpolyRev_diagonal, Fin.prod_univ_two]
    simp [map_ofNat]
  have hcoeff : ∀ k : ℕ, 1 ≤ k →
      PowerSeries.coeff k (-PowerSeries.logOf (D.charpolyRev : PowerSeries ℚ)) =
        ((2 : ℚ) ^ k + 3 ^ k) / k := by
    intro k hk
    rw [neg_logOf_charpolyRev]
    dsimp only [D]
    rw [coeff_traceGeneratingSeries_diagonal,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk)), Fin.sum_univ_two]
    simp [div_eq_inv_mul]
  exact ⟨hcp, hcoeff, by rw [hcoeff 1 (by decide)]; norm_num,
    by rw [hcoeff 2 (by decide)]; norm_num, by rw [hcoeff 3 (by decide)]; norm_num⟩

/-- Principal-submatrix and nilpotent Jordan-block witness over `ℚ`: verifies the `3 × 3`
triangle submatrix `S = {0, 1, 2}` and empty submatrix `S = ∅` of `K₄`, together with vanishing
of `-log det(I - X J)` on the nonzero nilpotent Jordan block `J = ![![0, 1], ![0, 0]]`. -/
theorem logDetTrace_submatrix_and_nilpotent_witness :
    let K4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let S : Finset (Fin 4) := {0, 1, 2}
    let J : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    PowerSeries.coeff 3
        (-PowerSeries.logOf
          ((K4.submatrix (Subtype.val : S → Fin 4) Subtype.val).charpolyRev : PowerSeries ℚ)) =
      2 ∧
      -PowerSeries.logOf
          ((K4.submatrix (Subtype.val : (∅ : Finset (Fin 4)) → Fin 4) Subtype.val).charpolyRev :
            PowerSeries ℚ) = 0 ∧
      J ≠ 0 ∧
      J ^ 2 = 0 ∧
      J.charpolyRev = 1 ∧
      -PowerSeries.logOf (J.charpolyRev : PowerSeries ℚ) = 0 := by
  intro K4 S J
  -- Step 1: Identify the `{0, 1, 2}` principal submatrix of `K4` with `K3` and evaluate degree `3`.
  have hS3 : PowerSeries.coeff 3
      (-PowerSeries.logOf
        ((K4.submatrix (Subtype.val : S → Fin 4) Subtype.val).charpolyRev : PowerSeries ℚ)) =
      2 := by
    let e : Fin 3 ≃ S :=
      { toFun := fun i ↦ ⟨i.castSucc, by fin_cases i <;> decide⟩
        invFun := fun x ↦ match x with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => 2
          | ⟨3, hx⟩ => absurd hx (by decide)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide) }
    let K3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
    have hre : K4.submatrix (Subtype.val : S → Fin 4) Subtype.val = Matrix.reindex e e K3 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hx (by decide) | exact absurd hy (by decide) | simp [K3, K4, e]
    have hK32 : K3 ^ 2 = Matrix.of ![![2, 1, 1], ![1, 2, 1], ![1, 1, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [K3, sq, Matrix.mul_apply, Fin.sum_univ_three]
    have hK33 : K3 ^ 3 = Matrix.of ![![2, 3, 3], ![3, 2, 3], ![3, 3, 2]] := by
      rw [pow_succ, hK32]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [K3, Matrix.mul_apply, Fin.sum_univ_three]
    have htr : (K3 ^ 3).trace = 6 := by
      norm_num [hK33, Matrix.trace, Fin.sum_univ_three]
    rw [hre, Matrix.charpolyRev_reindex, coeff_neg_logOf_charpolyRev K3 (by decide), htr]
    norm_num
  -- Step 2: Verify nilpotency and vanishing log-determinant for the Jordan block `J`.
  have hJne : J ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 1
    simp [J] at this
  have hJ2 : J ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hJcp : J.charpolyRev = 1 := by
    rw [← det_one_sub_X_smul_map_C, Matrix.det_fin_two]
    simp [J]
  have hJlog : -PowerSeries.logOf (J.charpolyRev : PowerSeries ℚ) = 0 := by
    rw [hJcp, Polynomial.coe_one, logOf_one_eq_zero, neg_zero]
  exact ⟨hS3, neg_logOf_charpolyRev_submatrix_empty K4, hJne, hJ2, hJcp, hJlog⟩

end Witnesses

end Matrix
