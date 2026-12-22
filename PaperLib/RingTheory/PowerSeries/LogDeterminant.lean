/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Hessenberg Determinant Formula for the Formal Power Series Logarithm

Over any commutative `ℚ`-algebra `A`, the formal logarithm `PowerSeries.logOf f` of a formal power
series `f = 1 + ∑_{k ≥ 1} a_k X^k ∈ A⟦X⟧` with unit constant term `constantCoeff f = 1` satisfies
the logarithmic derivative identity `(logOf f)' * f = f'`. Comparing degree-`n` coefficients yields
the linear recurrence

`((n + 1 : ℕ) : A) * coeff (n + 1) (logOf f) +`
`  ∑ j ∈ Finset.range n, coeff (j + 1) f * (((n - j : ℕ) : A) * coeff (n - j) (logOf f)) =`
`  ((n + 1 : ℕ) : A) * coeff (n + 1) f`.

Equivalently, the `n`-th coefficient of `logOf f` is given by the Littlewood--Cadogan
lower-Hessenberg determinant formula (`PowerSeries.det_logHessenbergMatrix` and
`PowerSeries.coeff_logOf_eq_det`): for every `n ≥ 1`,

`(logHessenbergMatrix f n).det = (-1 : A) ^ (n - 1) * (n : A) * coeff n (logOf f)`,

where `PowerSeries.logHessenbergMatrix f n` is the `n × n` lower-Hessenberg matrix whose first
column is `((i + 1) * a_{i + 1})`, superdiagonal is `1`, and remaining lower entries `(i, j)`
(`1 ≤ j ≤ i`) are `a_{i + 1 - j}`. Transposing `logHessenbergMatrix f n` yields a canonical
upper-Hessenberg matrix (`Matrix.hessenbergColMatrix` with constant subdiagonal `1`), from which
both the determinant recurrence over any commutative ring and the logarithm determinant identity
follow unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PowerSeries.logHessenbergMatrix`: the `n × n` lower-Hessenberg matrix associated to a formal
  power series `f : A⟦X⟧`.

## Main results

* `PowerSeries.logHessenbergMatrix_def`, `PowerSeries.logHessenbergMatrix_apply`,
  `PowerSeries.logHessenbergMatrix_apply_zero`, `PowerSeries.logHessenbergMatrix_apply_superdiag`,
  `PowerSeries.logHessenbergMatrix_apply_le`, `PowerSeries.logHessenbergMatrix_apply_of_gt`,
  `PowerSeries.submatrix_castLE_logHessenbergMatrix`, `PowerSeries.map_logHessenbergMatrix`:
  defining equations, entrywise API, principal submatrix stability, and functoriality.
* `PowerSeries.transpose_logHessenbergMatrix_eq_hessenbergColMatrix`,
  `PowerSeries.isUpperHessenberg_transpose_logHessenbergMatrix`: identification of the transpose
  with `Matrix.hessenbergColMatrix`.
* `PowerSeries.det_logHessenbergMatrix_succ`, `PowerSeries.det_logHessenbergMatrix_zero`,
  `PowerSeries.det_logHessenbergMatrix_one`, `PowerSeries.det_logHessenbergMatrix_two`,
  `PowerSeries.det_logHessenbergMatrix_three`: recursive expansion and low-order determinants over
  any commutative ring.
* `PowerSeries.coeff_logOf_recurrence`: linear recurrence for the coefficients of `logOf f`.
* `PowerSeries.det_logHessenbergMatrix`, `PowerSeries.coeff_logOf_eq_det`: the Littlewood--Cadogan
  determinant identity for `coeff n (logOf f)` (`1 ≤ n`).
* `PowerSeries.coeff_one_logOf`, `PowerSeries.coeff_two_logOf`, `PowerSeries.coeff_three_logOf`:
  explicit low-degree logarithmic coefficients.
* `PowerSeries.det_logHessenbergMatrix_one_add_X`, `PowerSeries.coeff_log_eq_det_one_add_X`,
  `PowerSeries.det_logHessenbergMatrix_exp`,
  `PowerSeries.det_logHessenbergMatrix_one_sub_C_mul_X`,
  `PowerSeries.det_logHessenbergMatrix_zero_ne`, `PowerSeries.logHessenbergMatrix_one_add_X_rat`:
  explicit evaluations, boundary sharpness, and rational witnesses.

## References

* D. E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*,
  2nd ed., Oxford University Press, 1950.
* P. Henrici, *Applied and Computational Complex Analysis*, Vol. 1, Wiley, 1974.
* L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Co., Dordrecht, 1974,
  doi:10.1007/978-94-010-2196-8.
* C. Krattenthaler, *Advanced Determinant Calculus*, in *The Andrews Festschrift*,
  Springer-Verlag, Berlin, 2001, doi:10.1007/978-3-642-56513-7_17.
* Fabrizio Del Monte, Pietro Longhi, *Monodromies of Second Order $q$-difference Equations from
  the WKB Approximation*, arXiv:2406.00175 (2024) (source licensed under CC BY 4.0).

## Tags

formal power series, formal logarithm, Hessenberg matrix, determinant
-/

public section

namespace PowerSeries

open Finset
open scoped Matrix

/-! ### 1. The logarithmic Hessenberg matrix -/

section MatrixDef

variable {A : Type*} [Semiring A]

/-- The `n × n` lower-Hessenberg matrix associated to a formal power series `f : A⟦X⟧`, whose
`(i, j)` entry is `(i + 1) * coeff (i + 1) f` for `j = 0`, `1` for `j = i + 1`,
`coeff (i + 1 - j) f` for `1 ≤ j ≤ i`, and `0` for `j > i + 1`. -/
noncomputable def logHessenbergMatrix (f : A⟦X⟧) (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j : Fin n ↦
    if j.val = 0 then ((i.val + 1 : ℕ) : A) * coeff (i.val + 1) f
    else if j.val = i.val + 1 then 1
    else if j.val ≤ i.val then coeff (i.val + 1 - j.val) f
    else 0

/-- Definitional equation for `PowerSeries.logHessenbergMatrix`. -/
theorem logHessenbergMatrix_def (f : A⟦X⟧) (n : ℕ) :
    logHessenbergMatrix f n =
      Matrix.of fun i j : Fin n ↦
        if j.val = 0 then ((i.val + 1 : ℕ) : A) * coeff (i.val + 1) f
        else if j.val = i.val + 1 then 1
        else if j.val ≤ i.val then coeff (i.val + 1 - j.val) f
        else 0 := by
  rw [logHessenbergMatrix]

/-- Entrywise evaluation of `PowerSeries.logHessenbergMatrix`. -/
@[simp, grind =]
theorem logHessenbergMatrix_apply (f : A⟦X⟧) {n : ℕ} (i j : Fin n) :
    logHessenbergMatrix f n i j =
      if j.val = 0 then ((i.val + 1 : ℕ) : A) * coeff (i.val + 1) f
      else if j.val = i.val + 1 then 1
      else if j.val ≤ i.val then coeff (i.val + 1 - j.val) f
      else 0 := by
  rw [logHessenbergMatrix_def, Matrix.of_apply]

/-- First-column entry of `PowerSeries.logHessenbergMatrix`. -/
theorem logHessenbergMatrix_apply_zero (f : A⟦X⟧) {n : ℕ} (i : Fin n) {j : Fin n}
    (hj : j.val = 0) :
    logHessenbergMatrix f n i j = ((i.val + 1 : ℕ) : A) * coeff (i.val + 1) f := by
  simp [hj]

/-- Superdiagonal entry of `PowerSeries.logHessenbergMatrix`. -/
theorem logHessenbergMatrix_apply_superdiag (f : A⟦X⟧) {n : ℕ} {i j : Fin n}
    (hij : j.val = i.val + 1) :
    logHessenbergMatrix f n i j = 1 := by
  rw [logHessenbergMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Lower-triangular entry (excluding the first column) of `PowerSeries.logHessenbergMatrix`. -/
theorem logHessenbergMatrix_apply_le (f : A⟦X⟧) {n : ℕ} {i j : Fin n}
    (hj : j.val ≠ 0) (hij : j.val ≤ i.val) :
    logHessenbergMatrix f n i j = coeff (i.val + 1 - j.val) f := by
  rw [logHessenbergMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Entries strictly above the superdiagonal of `PowerSeries.logHessenbergMatrix` vanish. -/
theorem logHessenbergMatrix_apply_of_gt (f : A⟦X⟧) {n : ℕ} {i j : Fin n}
    (hij : i.val + 1 < j.val) :
    logHessenbergMatrix f n i j = 0 := by
  rw [logHessenbergMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- The transpose of `PowerSeries.logHessenbergMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_transpose_logHessenbergMatrix (f : A⟦X⟧) (n : ℕ) :
    (logHessenbergMatrix f n)ᵀ.IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by
    rw [Matrix.transpose_apply]
    exact logHessenbergMatrix_apply_of_gt f hij

/-- Leading `k × k` principal submatrix stability for `PowerSeries.logHessenbergMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_logHessenbergMatrix (f : A⟦X⟧) {k n : ℕ} (h : k ≤ n) :
    (logHessenbergMatrix f n).submatrix (Fin.castLE h) (Fin.castLE h) =
      logHessenbergMatrix f k := by
  ext i j
  simp

/-- Ring homomorphisms commute with `PowerSeries.logHessenbergMatrix`. -/
@[simp]
theorem map_logHessenbergMatrix {B : Type*} [Semiring B] (φ : A →+* B) (f : A⟦X⟧) (n : ℕ) :
    (logHessenbergMatrix f n).map φ = logHessenbergMatrix (map φ f) n := by
  ext i j
  simp only [Matrix.map_apply, logHessenbergMatrix_apply, coeff_map]
  split_ifs <;> simp

end MatrixDef

/-! ### 2. Transpose identification with `Matrix.hessenbergColMatrix` and low-order determinants -/

section HessenbergBridge

variable {A : Type*} [Ring A]

/-- The transpose of `PowerSeries.logHessenbergMatrix f n` is the upper-Hessenberg column matrix
`Matrix.hessenbergColMatrix` with constant subdiagonal `1` (`d = -1`) and upper column entries
`(j + 1) * coeff (j + 1) f` on row `0` and `coeff (j + 1 - i) f` for `1 ≤ i ≤ j`. -/
theorem transpose_logHessenbergMatrix_eq_hessenbergColMatrix (f : A⟦X⟧) (n : ℕ) :
    (logHessenbergMatrix f n)ᵀ =
      Matrix.hessenbergColMatrix
        (fun j i ↦
          if i = 0 then ((j + 1 : ℕ) : A) * coeff (j + 1) f else coeff (j + 1 - i) f)
        (fun _ ↦ (-1 : A)) n := by
  ext i j
  simp only [Matrix.transpose_apply, logHessenbergMatrix_apply, Matrix.hessenbergColMatrix_apply]
  split_ifs <;> first | rfl | exact (neg_neg (1 : A)).symm | omega

end HessenbergBridge

section SmallDet

variable {A : Type*} [CommRing A]

private lemma det_logHessenbergMatrix_eq_hessenbergColMatrix (f : A⟦X⟧) (m : ℕ) :
    (logHessenbergMatrix f m).det =
      (Matrix.hessenbergColMatrix
        (fun j i ↦
          if i = 0 then ((j + 1 : ℕ) : A) * coeff (j + 1) f else coeff (j + 1 - i) f)
        (fun _ ↦ (-1 : A)) m).det := by
  rw [← Matrix.det_transpose, transpose_logHessenbergMatrix_eq_hessenbergColMatrix]

private lemma logHessenberg_zero_term (f : A⟦X⟧) (k : ℕ) (d : A) :
    (∏ _r ∈ Finset.Ico 0 k, (-1 : A)) *
        (if (0 : ℕ) = 0 then ((k + 1 : ℕ) : A) * coeff (k + 1) f
          else coeff (k + 1 - 0) f) * d =
      (-1 : A) ^ k * (((k + 1 : ℕ) : A) * coeff (k + 1) f) * d := by
  simp

/-- Recursive expansion of `(logHessenbergMatrix f (k + 1)).det` along the last column of its
upper-Hessenberg transpose. -/
theorem det_logHessenbergMatrix_succ (f : A⟦X⟧) (k : ℕ) :
    (logHessenbergMatrix f (k + 1)).det =
      (-1 : A) ^ k * (((k + 1 : ℕ) : A) * coeff (k + 1) f) +
        ∑ j ∈ Finset.range k,
          (-1 : A) ^ (k - (j + 1)) * coeff (k - j) f * (logHessenbergMatrix f (j + 1)).det := by
  rw [det_logHessenbergMatrix_eq_hessenbergColMatrix f (k + 1), Matrix.det_hessenbergColMatrix_succ,
    Finset.sum_range_succ', logHessenberg_zero_term, Matrix.det_hessenbergColMatrix_zero,
    mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← det_logHessenbergMatrix_eq_hessenbergColMatrix f (j + 1)]
  simp [Nat.succ_sub_succ_eq_sub]

/-- The `0 × 0` logarithmic Hessenberg matrix has determinant `1`. -/
theorem det_logHessenbergMatrix_zero (f : A⟦X⟧) :
    (logHessenbergMatrix f 0).det = 1 :=
  Matrix.det_isEmpty

/-- The `1 × 1` logarithmic Hessenberg matrix has determinant `coeff 1 f`. -/
theorem det_logHessenbergMatrix_one (f : A⟦X⟧) :
    (logHessenbergMatrix f 1).det = coeff 1 f := by
  simp

/-- The `2 × 2` logarithmic Hessenberg matrix has determinant `(coeff 1 f) ^ 2 - 2 * coeff 2 f`. -/
theorem det_logHessenbergMatrix_two (f : A⟦X⟧) :
    (logHessenbergMatrix f 2).det = (coeff 1 f) ^ 2 - 2 * coeff 2 f := by
  rw [det_logHessenbergMatrix_succ f 1, Finset.sum_range_one, det_logHessenbergMatrix_one]
  push_cast
  ring

/-- The `3 × 3` logarithmic Hessenberg matrix has determinant
`(coeff 1 f) ^ 3 - 3 * coeff 1 f * coeff 2 f + 3 * coeff 3 f`. -/
theorem det_logHessenbergMatrix_three (f : A⟦X⟧) :
    (logHessenbergMatrix f 3).det =
      (coeff 1 f) ^ 3 - 3 * coeff 1 f * coeff 2 f + 3 * coeff 3 f := by
  rw [det_logHessenbergMatrix_succ f 2, Finset.sum_range_succ, Finset.sum_range_one,
    det_logHessenbergMatrix_one, det_logHessenbergMatrix_two]
  push_cast
  ring

/-- For `1 + X ∈ A⟦X⟧`, `logHessenbergMatrix (1 + X) n` is unit upper-triangular, hence has
determinant `1` for every `n : ℕ`. -/
theorem det_logHessenbergMatrix_one_add_X (n : ℕ) :
    (logHessenbergMatrix (1 + X : A⟦X⟧) n).det = 1 := by
  have htri : (logHessenbergMatrix (1 + X : A⟦X⟧) n).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    rw [logHessenbergMatrix_apply]
    split_ifs with hj0 hjs hle
    · simp [map_add, coeff_one, coeff_X, show i.val ≠ 0 by omega]
    · omega
    · simp [map_add, coeff_one, coeff_X, show i.val + 1 - j.val ≠ 0 by omega,
        show i.val + 1 - j.val ≠ 1 by omega]
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [logHessenbergMatrix_apply]
  split_ifs with hi0 his hle
  · simp [hi0, map_add, coeff_one, coeff_X]
  · omega
  · simp [map_add, coeff_one, coeff_X]
  · omega

end SmallDet

/-! ### 3. Coefficient recurrence and Littlewood--Cadogan determinant theorem -/

section LogDeterminant

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Linear recurrence for the coefficients of `PowerSeries.logOf f` when `constantCoeff f = 1`,
obtained by comparing degree-`n` coefficients in `(logOf f)' * f = f'`. -/
theorem coeff_logOf_recurrence (f : A⟦X⟧) (hf : constantCoeff f = 1) (n : ℕ) :
    ((n + 1 : ℕ) : A) * coeff (n + 1) (logOf f) +
      ∑ j ∈ Finset.range n,
        coeff (j + 1) f * (((n - j : ℕ) : A) * coeff (n - j) (logOf f)) =
      ((n + 1 : ℕ) : A) * coeff (n + 1) f := by
  have hmul : f * logDeriv f = d⁄dX f := by
    rw [mul_comm, logDeriv_mul f hf]
  have hcoeff := congrArg (coeff n) hmul
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a f * coeff b (logDeriv f)) n,
    Finset.sum_range_succ', coeff_derivative] at hcoeff
  have h0 : coeff 0 f = 1 := by
    rwa [coeff_zero_eq_constantCoeff_apply]
  rw [h0, one_mul, coeff_logDeriv, add_comm] at hcoeff
  have hrhs : ((n + 1 : ℕ) : A) * coeff (n + 1) f = coeff (n + 1) f * ((n : A) + 1) := by
    push_cast
    ring
  rw [hrhs, ← hcoeff]
  congr 1
  · simp only [Nat.sub_zero]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [coeff_logDeriv, show n - (j + 1) + 1 = n - j by omega]
    have hcast : (((n - (j + 1) : ℕ) : A) + 1) = ((n - j : ℕ) : A) := by
      rw [← Nat.cast_add_one]
      exact congrArg (Nat.cast : ℕ → A) (by omega)
    rw [hcast]
    ring

private lemma det_logHessenbergMatrix_tail_sum (f : A⟦X⟧) (j : ℕ) :
    ∑ k ∈ Finset.range j,
        (∏ _r ∈ Finset.Ico (k + 1) j, (-1 : A)) *
          (if k + 1 = 0 then ((j + 1 : ℕ) : A) * coeff (j + 1) f else coeff (j + 1 - (k + 1)) f) *
          ((-1 : A) ^ k * ((k + 1 : ℕ) : A) * coeff (k + 1) (logOf f)) =
      -((-1 : A) ^ j *
        ∑ k ∈ Finset.range j,
          coeff (k + 1) f * (((j - k : ℕ) : A) * coeff (j - k) (logOf f))) := by
  rw [← Finset.sum_range_reflect
    (fun k ↦ coeff (k + 1) f * (((j - k : ℕ) : A) * coeff (j - k) (logOf f))) j]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < j := Finset.mem_range.mp hk
  have hsub : j - (j - 1 - k) = k + 1 := by omega
  have hsub' : j - 1 - k + 1 = j - k := by omega
  have hpow : (-1 : A) ^ (j - (k + 1)) * (-1 : A) ^ k = -((-1 : A) ^ j) := by
    rw [← pow_add, show j - (k + 1) + k = j - 1 by omega]
    cases j with
    | zero => omega
    | succ j' => simp [pow_succ]
  simp only [Finset.prod_const, Nat.card_Ico, Nat.succ_ne_zero, ↓reduceIte,
    Nat.succ_sub_succ_eq_sub, hsub, hsub']
  calc
    (-1 : A) ^ (j - (k + 1)) * coeff (j - k) f *
        ((-1 : A) ^ k * ((k + 1 : ℕ) : A) * coeff (k + 1) (logOf f)) =
      ((-1 : A) ^ (j - (k + 1)) * (-1 : A) ^ k) *
        (coeff (j - k) f * (((k + 1 : ℕ) : A) * coeff (k + 1) (logOf f))) := by ring
    _ = -((-1 : A) ^ j *
        (coeff (j - k) f * (((k + 1 : ℕ) : A) * coeff (k + 1) (logOf f)))) := by
      rw [hpow]; ring

/-- The Littlewood--Cadogan Hessenberg determinant identity: for any formal power series `f : A⟦X⟧`
with `constantCoeff f = 1` and any `n ≥ 1`,
`(logHessenbergMatrix f n).det = (-1 : A) ^ (n - 1) * (n : A) * coeff n (logOf f)`. -/
theorem det_logHessenbergMatrix (f : A⟦X⟧) (hf : constantCoeff f = 1) {n : ℕ} (hn : 1 ≤ n) :
    (logHessenbergMatrix f n).det = (-1 : A) ^ (n - 1) * (n : A) * coeff n (logOf f) := by
  let u : ℕ → A := fun k ↦
    match k with
    | 0 => 1
    | m + 1 => (-1 : A) ^ m * ((m + 1 : ℕ) : A) * coeff (m + 1) (logOf f)
  -- Step 1: verify that `u` satisfies the upper-Hessenberg column recurrence for all `m`.
  have hu : ∀ m, (logHessenbergMatrix f m).det = u m := by
    intro m
    rw [det_logHessenbergMatrix_eq_hessenbergColMatrix]
    refine Matrix.det_hessenbergColMatrix_eq_of_rec_one rfl fun j _ ↦ ?_
    rw [Finset.sum_range_succ', logHessenberg_zero_term]
    simp only [u, mul_one]
    rw [det_logHessenbergMatrix_tail_sum f j]
    have hdiff :
        ((j + 1 : ℕ) : A) * coeff (j + 1) f -
          ∑ k ∈ Finset.range j,
            coeff (k + 1) f * (((j - k : ℕ) : A) * coeff (j - k) (logOf f)) =
          ((j + 1 : ℕ) : A) * coeff (j + 1) (logOf f) :=
      sub_eq_of_eq_add (coeff_logOf_recurrence f hf j).symm
    change (-1 : A) ^ j * ((j + 1 : ℕ) : A) * coeff (j + 1) (logOf f) = _
    rw [mul_assoc, ← hdiff]
    ring
  -- Step 2: specialize to `n = m + 1 ≥ 1`.
  cases n with
  | zero => omega
  | succ m => simpa [u] using hu (m + 1)

private lemma algebraMap_inv_nat_mul_natCast {n : ℕ} (hn : n ≠ 0) :
    algebraMap ℚ A (n : ℚ)⁻¹ * (n : A) = 1 := by
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show (n : A) = algebraMap ℚ A (n : ℚ) by simp, ← map_mul, inv_mul_cancel₀ hne, map_one]

/-- Explicit Hessenberg determinant formula for the `n`-th coefficient (`n ≥ 1`) of
`PowerSeries.logOf f` when `constantCoeff f = 1`. -/
theorem coeff_logOf_eq_det (f : A⟦X⟧) (hf : constantCoeff f = 1) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (logOf f) =
      algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) / n) * (logHessenbergMatrix f n).det := by
  rw [det_logHessenbergMatrix f hf hn]
  have hcast :
      (-1 : A) ^ (n - 1) * (n : A) = algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) * (n : ℚ)) := by
    simp
  rw [← mul_assoc, hcast, ← map_mul]
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hone : ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * ((-1 : ℚ) ^ (n - 1) * (n : ℚ)) = 1 := by
    have hsq : ((-1 : ℚ) ^ (n - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    field_simp [hne]
    exact hsq
  rw [hone, map_one, one_mul]

/-! ### 4. Explicit low-degree formulas and concrete evaluations -/

/-- The degree-`1` coefficient of `PowerSeries.logOf f` equals `coeff 1 f`. -/
theorem coeff_one_logOf (f : A⟦X⟧) (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  rw [coeff_logOf_eq_det f hf (by decide), det_logHessenbergMatrix_one]
  norm_num

/-- The degree-`2` coefficient of `PowerSeries.logOf f` is `a_2 - (1/2) a_1^2`. -/
theorem coeff_two_logOf (f : A⟦X⟧) (hf : constantCoeff f = 1) :
    coeff 2 (logOf f) = coeff 2 f - (2 : ℚ)⁻¹ • (coeff 1 f) ^ 2 := by
  rw [coeff_logOf_eq_det f hf (by decide), det_logHessenbergMatrix_two, Algebra.smul_def]
  have hhalf :
      algebraMap ℚ A ((-1 : ℚ) ^ (2 - 1) / ((2 : ℕ) : ℚ)) = -algebraMap ℚ A (2 : ℚ)⁻¹ := by
    rw [← map_neg]
    congr 1
    norm_num
  have htwo : algebraMap ℚ A (2 : ℚ)⁻¹ * (2 : A) = 1 := by
    simpa using algebraMap_inv_nat_mul_natCast (A := A) (n := 2) (by decide)
  rw [hhalf]
  calc
    -algebraMap ℚ A (2 : ℚ)⁻¹ * ((coeff 1 f) ^ 2 - 2 * coeff 2 f) =
        (algebraMap ℚ A (2 : ℚ)⁻¹ * 2) * coeff 2 f -
          algebraMap ℚ A (2 : ℚ)⁻¹ * (coeff 1 f) ^ 2 := by ring
    _ = coeff 2 f - algebraMap ℚ A (2 : ℚ)⁻¹ * (coeff 1 f) ^ 2 := by rw [htwo, one_mul]

/-- The degree-`3` coefficient of `PowerSeries.logOf f` is `a_3 - a_1 a_2 + (1/3) a_1^3`. -/
theorem coeff_three_logOf (f : A⟦X⟧) (hf : constantCoeff f = 1) :
    coeff 3 (logOf f) =
      coeff 3 f - coeff 1 f * coeff 2 f + (3 : ℚ)⁻¹ • (coeff 1 f) ^ 3 := by
  rw [coeff_logOf_eq_det f hf (by decide), det_logHessenbergMatrix_three, Algebra.smul_def]
  have hthird :
      algebraMap ℚ A ((-1 : ℚ) ^ (3 - 1) / ((3 : ℕ) : ℚ)) = algebraMap ℚ A (3 : ℚ)⁻¹ := by
    congr 1
    norm_num
  have hthree : algebraMap ℚ A (3 : ℚ)⁻¹ * (3 : A) = 1 := by
    simpa using algebraMap_inv_nat_mul_natCast (A := A) (n := 3) (by decide)
  rw [hthird]
  calc
    algebraMap ℚ A (3 : ℚ)⁻¹ *
        ((coeff 1 f) ^ 3 - 3 * coeff 1 f * coeff 2 f + 3 * coeff 3 f) =
      (algebraMap ℚ A (3 : ℚ)⁻¹ * 3) * coeff 3 f -
        (algebraMap ℚ A (3 : ℚ)⁻¹ * 3) * (coeff 1 f * coeff 2 f) +
        algebraMap ℚ A (3 : ℚ)⁻¹ * (coeff 1 f) ^ 3 := by ring
    _ = coeff 3 f - coeff 1 f * coeff 2 f + algebraMap ℚ A (3 : ℚ)⁻¹ * (coeff 1 f) ^ 3 := by
      rw [hthree, one_mul, one_mul]

/-- The determinant formula on `1 + X` matches `PowerSeries.coeff_log` for every `n ≥ 1`. -/
theorem coeff_log_eq_det_one_add_X {n : ℕ} (hn : 1 ≤ n) :
    coeff n (log A) =
      algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) / n) * (logHessenbergMatrix (1 + X : A⟦X⟧) n).det := by
  have hconst : constantCoeff (1 + X : A⟦X⟧) = 1 := by simp
  rw [← logOf_one_add_X A, coeff_logOf_eq_det (1 + X : A⟦X⟧) hconst hn]

/-- For the formal exponential `exp A`, every logarithmic Hessenberg determinant of order `n ≥ 2`
vanishes. -/
theorem det_logHessenbergMatrix_exp {n : ℕ} (hn : 2 ≤ n) :
    (logHessenbergMatrix (exp A) n).det = 0 := by
  rw [det_logHessenbergMatrix (exp A) constantCoeff_exp (by omega), logOf_exp,
    coeff_X, ite_eq_right_iff.mpr (by omega), mul_zero]

/-- For `1 - C c * X`, the `n`-th logarithmic Hessenberg determinant (`n ≥ 1`) equals
`(-1) ^ n * c ^ n`. -/
theorem det_logHessenbergMatrix_one_sub_C_mul_X (c : A) {n : ℕ} (hn : 1 ≤ n) :
    (logHessenbergMatrix (1 - C c * X) n).det = (-1 : A) ^ n * c ^ n := by
  have hconst : constantCoeff (1 - C c * X) = 1 := by simp
  rw [det_logHessenbergMatrix (1 - C c * X) hconst hn, logOf_one_sub_C_mul_X, coeff_mk,
    Algebra.smul_def]
  have hcancel : algebraMap ℚ A (n : ℚ)⁻¹ * (n : A) = 1 :=
    algebraMap_inv_nat_mul_natCast (A := A) (by omega)
  cases n with
  | zero => omega
  | succ m =>
    calc
      (-1 : A) ^ m * ((m + 1 : ℕ) : A) *
          (algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ * -(c ^ (m + 1))) =
        (-((-1 : A) ^ m)) * (algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : A)) *
          c ^ (m + 1) := by ring
      _ = (-1 : A) ^ (m + 1) * c ^ (m + 1) := by
        rw [hcancel, mul_one, pow_succ]
        ring

/-- Boundary sharpness at `n = 0`: over any nontrivial commutative `ℚ`-algebra `A`, the `0 × 0`
determinant equals `1` whereas the `n ≥ 1` right-hand side evaluates to `0`. -/
theorem det_logHessenbergMatrix_zero_ne [Nontrivial A] (f : A⟦X⟧) :
    (logHessenbergMatrix f 0).det ≠ (-1 : A) ^ (0 - 1) * (0 : A) * coeff 0 (logOf f) := by
  simp

/-- Concrete verification over `ℚ⟦X⟧` on `1 + X`: the Hessenberg determinant equals `1` and the
determinant formula recovers `PowerSeries.coeff_log`. -/
theorem logHessenbergMatrix_one_add_X_rat {n : ℕ} (hn : 1 ≤ n) :
    (logHessenbergMatrix (1 + X : ℚ⟦X⟧) n).det = 1 ∧
      coeff n (logOf (1 + X : ℚ⟦X⟧)) = ((-1 : ℚ) ^ (n - 1) / n) *
        (logHessenbergMatrix (1 + X : ℚ⟦X⟧) n).det ∧
      coeff n (logOf (1 + X : ℚ⟦X⟧)) = coeff n (log ℚ) := by
  refine ⟨det_logHessenbergMatrix_one_add_X n, ?_, ?_⟩
  · have h := coeff_logOf_eq_det (1 + X : ℚ⟦X⟧) (by simp) hn
    rwa [Algebra.algebraMap_self, RingHom.id_apply] at h
  · rw [logOf_one_add_X]

end LogDeterminant

end PowerSeries
