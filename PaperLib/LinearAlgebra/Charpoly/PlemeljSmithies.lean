/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Plemelj–Smithies Trace Matrices, Integral Determinant Identity, and Characteristic Polynomials

For a square matrix `A : Matrix n n R` over a commutative ring (or semiring) `R` on a finite index
type `n`, this module develops the `m × m` lower-Hessenberg Toeplitz Plemelj–Smithies trace matrix
`Matrix.plemeljMatrix A m`, proves the unconditional integral determinant formula
`(A.plemeljMatrix m).det = (m.factorial : R) * ((-1) ^ m * A.charpolyRev.coeff m)` over arbitrary
commutative rings, and derives the divided Plemelj–Smithies characteristic-polynomial and pencil
determinant expansions over commutative `ℚ`-algebras:

1. **Plemelj–Smithies trace matrix (`Matrix.plemeljMatrix`)**:
   entrywise piecewise definition with `(A ^ (i - j + 1)).trace` on and below the main diagonal
   (`j ≤ i`), `m - 1 - i` on the superdiagonal (`j = i + 1`), and `0` strictly above the
   superdiagonal (`i + 1 < j`); low-order specializations (`m = 0, 1, 2`); naturality along ring
   homomorphisms; and invariance under simultaneous row–column reindexing, transposition, and unit
   conjugation.
2. **Order-reversal Hessenberg bridge and integral determinant identity**:
   conjugating rows and columns of `A.plemeljMatrix m` by `Fin.revPerm` produces
   `Matrix.hessenbergColMatrix (fun j i ↦ (A ^ (j - i + 1)).trace) (fun j ↦ -((j + 1 : ℕ) : R)) m`
   (`Matrix.submatrix_revPerm_plemeljMatrix`). Combining `det_hessenbergColMatrix_eq_of_rec_one`
   with Newton's integral trace recurrence (`Matrix.mul_coeff_charpolyRev_eq_neg_sum`) proves
   `Matrix.det_plemeljMatrix` in every characteristic, yielding vanishing for `Fintype.card n < m`,
   degree-`(Fintype.card n - m)` coefficient formulas for `A.charpoly` and `(-A).charpoly`, and
   `(A.plemeljMatrix (Fintype.card n)).det = ((Fintype.card n).factorial : R) * A.det`.
3. **Divided Plemelj–Smithies coefficients (`Matrix.plemeljCoeff`) over `ℚ`-algebras**:
   dividing `(A.plemeljMatrix m).det` by `m!` recovers `(-1) ^ m * A.charpolyRev.coeff m`, with
   explicit values at `m = 0, 1, 2, Fintype.card n`, vanishing above `Fintype.card n`, `ℚ`-algebra
   functoriality, and the Plemelj–Smithies expansions for `(-A).charpoly`, `A.charpoly`,
   `(z • 1 + A).det`, and `(z • 1 - A).det`.

## Main definitions

* `Matrix.plemeljMatrix`: `m × m` lower-Hessenberg Toeplitz Plemelj–Smithies trace matrix of `A`.
* `Matrix.plemeljCoeff`: `m`-th divided Plemelj–Smithies coefficient
  `(m!)⁻¹ • (A.plemeljMatrix m).det` over a commutative `ℚ`-algebra.

## Main results

* `Matrix.plemeljMatrix_def`, `Matrix.plemeljMatrix_apply`, `Matrix.plemeljMatrix_apply_of_le`,
  `Matrix.plemeljMatrix_apply_diag`, `Matrix.plemeljMatrix_apply_succ`,
  `Matrix.plemeljMatrix_castSucc_succ`, `Matrix.plemeljMatrix_apply_of_lt`,
  `Matrix.plemeljMatrix_zero`, `Matrix.plemeljMatrix_one`: entrywise evaluations and low-order
  specializations.
* `Matrix.plemeljMatrix_map`, `Matrix.plemeljMatrix_reindex`,
  `Matrix.plemeljMatrix_submatrix_equiv`, `Matrix.plemeljMatrix_transpose`,
  `Matrix.plemeljMatrix_conj_units`: functoriality and similarity invariances.
* `Matrix.det_plemeljMatrix_zero`, `Matrix.det_plemeljMatrix_one`, `Matrix.det_plemeljMatrix_two`,
  `Matrix.submatrix_revPerm_plemeljMatrix`, `Matrix.det_plemeljMatrix`,
  `Matrix.det_plemeljMatrix_eq_zero_of_card_lt`, `Matrix.det_plemeljMatrix_of_le_card`,
  `Matrix.det_plemeljMatrix_eq_mul_coeff_charpoly_neg`, `Matrix.det_plemeljMatrix_card`:
  order-reversal Hessenberg reduction and unconditional integral determinant identities.
* `Matrix.plemeljCoeff_def`, `Matrix.plemeljCoeff_eq_sign_coeff_charpolyRev`,
  `Matrix.plemeljCoeff_zero`, `Matrix.plemeljCoeff_one`, `Matrix.plemeljCoeff_two`,
  `Matrix.plemeljCoeff_eq_zero_of_card_lt`, `Matrix.plemeljCoeff_card`,
  `Matrix.plemeljCoeff_of_le_card`, `Matrix.plemeljCoeff_eq_sign_coeff_charpoly`,
  `Matrix.plemeljCoeff_map`, `Matrix.plemeljCoeff_reindex`, `Matrix.plemeljCoeff_submatrix_equiv`,
  `Matrix.plemeljCoeff_transpose`, `Matrix.plemeljCoeff_conj_units`,
  `Matrix.charpoly_neg_eq_sum_plemeljCoeff`, `Matrix.charpoly_eq_sum_plemeljCoeff`,
  `Matrix.det_smul_one_add_eq_sum_plemeljCoeff`, `Matrix.det_smul_one_sub_eq_sum_plemeljCoeff`:
  divided Plemelj–Smithies coefficients and characteristic-polynomial / determinant expansions.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials* (1995), Oxford University Press, Ch.
  I, §2, ISBN 978-0-19-853489-1, MR1354144.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. XIII & Ch.
  XIV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Ch. 1 & Ch. 2,
  ISBN 978-0-521-54823-6.
* Kate Howell, Rongwei Yang, *The Characteristic Polynomial of Projections*, arXiv:2306.12613
  (2023) (source licensed under CC BY 4.0).

## Tags

Plemelj-Smithies, characteristic polynomial, trace matrix, Hessenberg determinant, Newton identities
-/

public section

namespace Matrix

open Finset Polynomial

/-! ### 1. Plemelj–Smithies trace matrix and functoriality -/

section PlemeljMatrixSemiring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- The `m × m` lower-Hessenberg Toeplitz **Plemelj–Smithies trace matrix** of a square matrix
`A : Matrix n n R`, with entry `(A ^ (i - j + 1)).trace` for `j ≤ i`, superdiagonal entry
`m - 1 - i` for `j = i + 1`, and `0` for `i + 1 < j`. -/
@[expose] def plemeljMatrix (A : Matrix n n R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  of fun i j : Fin m ↦
    if (j : ℕ) ≤ i then (A ^ ((i : ℕ) - (j : ℕ) + 1)).trace
    else if (j : ℕ) = (i : ℕ) + 1 then ((m - 1 - (i : ℕ) : ℕ) : R)
    else 0

/-- Definitional equation for `Matrix.plemeljMatrix`. -/
theorem plemeljMatrix_def (A : Matrix n n R) (m : ℕ) :
    A.plemeljMatrix m =
      of fun i j : Fin m ↦
        if (j : ℕ) ≤ i then (A ^ ((i : ℕ) - (j : ℕ) + 1)).trace
        else if (j : ℕ) = (i : ℕ) + 1 then ((m - 1 - (i : ℕ) : ℕ) : R)
        else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.plemeljMatrix`. -/
@[simp, grind =]
theorem plemeljMatrix_apply (A : Matrix n n R) {m : ℕ} (i j : Fin m) :
    A.plemeljMatrix m i j =
      if (j : ℕ) ≤ i then (A ^ ((i : ℕ) - (j : ℕ) + 1)).trace
      else if (j : ℕ) = (i : ℕ) + 1 then ((m - 1 - (i : ℕ) : ℕ) : R)
      else 0 :=
  rfl

/-- On and below the main diagonal (`(j : ℕ) ≤ i`), `A.plemeljMatrix m i j` equals
`(A ^ (i - j + 1)).trace`. -/
theorem plemeljMatrix_apply_of_le (A : Matrix n n R) {m : ℕ} {i j : Fin m} (h : (j : ℕ) ≤ i) :
    A.plemeljMatrix m i j = (A ^ ((i : ℕ) - (j : ℕ) + 1)).trace := by
  rw [plemeljMatrix_apply, ite_eq_left h]

/-- Each diagonal entry of `A.plemeljMatrix m` equals `A.trace`. -/
theorem plemeljMatrix_apply_diag (A : Matrix n n R) {m : ℕ} (i : Fin m) :
    A.plemeljMatrix m i i = A.trace := by
  rw [plemeljMatrix_apply_of_le A le_rfl, Nat.sub_self, zero_add, pow_one]

/-- On the superdiagonal (`(j : ℕ) = i + 1`), `A.plemeljMatrix m i j` equals
`((m - 1 - i : ℕ) : R)`. -/
theorem plemeljMatrix_apply_succ (A : Matrix n n R) {m : ℕ} {i j : Fin m}
    (h : (j : ℕ) = (i : ℕ) + 1) :
    A.plemeljMatrix m i j = ((m - 1 - (i : ℕ) : ℕ) : R) := by
  rw [plemeljMatrix_apply, ite_eq_right (by omega), ite_eq_left h]

/-- Superdiagonal evaluation of `A.plemeljMatrix (m + 1)` at `(i.castSucc, i.succ)`. -/
theorem plemeljMatrix_castSucc_succ (A : Matrix n n R) {m : ℕ} (i : Fin m) :
    A.plemeljMatrix (m + 1) i.castSucc i.succ = ((m - (i : ℕ) : ℕ) : R) := by
  rw [plemeljMatrix_apply_succ A (by simp), Nat.add_sub_cancel, Fin.val_castSucc]

/-- Strictly above the superdiagonal (`(i : ℕ) + 1 < j`), `A.plemeljMatrix m i j = 0`. -/
theorem plemeljMatrix_apply_of_lt (A : Matrix n n R) {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 1 < j) :
    A.plemeljMatrix m i j = 0 := by
  rw [plemeljMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- At order `m = 0`, `A.plemeljMatrix 0` is the unique `0 × 0` matrix `0`. -/
@[simp, grind =]
theorem plemeljMatrix_zero (A : Matrix n n R) : A.plemeljMatrix 0 = 0 :=
  Subsingleton.elim _ _

/-- At order `m = 1`, `A.plemeljMatrix 1` is the `1 × 1` matrix with unique entry `A.trace`. -/
theorem plemeljMatrix_one (A : Matrix n n R) :
    A.plemeljMatrix 1 = of fun _ _ ↦ A.trace := by
  ext i j
  fin_cases i
  fin_cases j
  exact plemeljMatrix_apply_diag A 0

/-- Semiring-homomorphism naturality of `Matrix.plemeljMatrix` under entrywise `Matrix.map`. -/
theorem plemeljMatrix_map {S : Type*} [Semiring S] (A : Matrix n n R) (f : R →+* S) (m : ℕ) :
    (A.map f).plemeljMatrix m = (A.plemeljMatrix m).map f := by
  ext i j
  rw [plemeljMatrix_apply, map_apply, plemeljMatrix_apply]
  split_ifs
  · rw [← Matrix.map_pow]
    simp only [trace, diag_apply, map_apply, map_sum]
  · simp only [map_natCast]
  · simp only [map_zero]

/-- `Matrix.plemeljMatrix` is invariant under simultaneous row and column reindexing of `A`. -/
@[grind =]
theorem plemeljMatrix_reindex {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    (A : Matrix n n R) (m : ℕ) :
    (reindex e e A).plemeljMatrix m = A.plemeljMatrix m := by
  ext i j
  rw [plemeljMatrix_apply, plemeljMatrix_apply]
  split_ifs
  · rw [← coe_reindexRingEquiv R e, ← map_pow, coe_reindexRingEquiv, trace_reindex_self]
  · rfl
  · rfl

/-- `Matrix.plemeljMatrix` is invariant under simultaneous row and column `submatrix` along an
equivalence `e : n' ≃ n`. -/
@[simp]
theorem plemeljMatrix_submatrix_equiv {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n' ≃ n)
    (A : Matrix n n R) (m : ℕ) :
    (A.submatrix e e).plemeljMatrix m = A.plemeljMatrix m :=
  plemeljMatrix_reindex e.symm A m

end PlemeljMatrixSemiring

section PlemeljMatrixCommSemiring

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- Over a commutative semiring, `Matrix.plemeljMatrix` is invariant under matrix transposition. -/
@[simp, grind =]
theorem plemeljMatrix_transpose (A : Matrix n n R) (m : ℕ) :
    Aᵀ.plemeljMatrix m = A.plemeljMatrix m := by
  ext i j
  rw [plemeljMatrix_apply, plemeljMatrix_apply]
  split_ifs
  · rw [← transpose_pow, trace_transpose]
  · rfl
  · rfl

/-- Over a commutative semiring, `Matrix.plemeljMatrix` is invariant under conjugation by invertible
matrices `P : (Matrix n n R)ˣ`. -/
@[simp, grind =]
theorem plemeljMatrix_conj_units (P : (Matrix n n R)ˣ) (A : Matrix n n R) (m : ℕ) :
    ((P : Matrix n n R) * A * (P⁻¹ : (Matrix n n R)ˣ)).plemeljMatrix m = A.plemeljMatrix m := by
  ext i j
  rw [plemeljMatrix_apply, plemeljMatrix_apply]
  split_ifs
  · rw [Units.conj_pow, trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  · rfl
  · rfl

end PlemeljMatrixCommSemiring

/-! ### 2. Order-reversal Hessenberg reduction and integral determinant identity -/

private lemma prod_Ico_neg_succ_mul_factorial {R : Type*} [CommRing R] {i j : ℕ} (hij : i ≤ j) :
    (∏ r ∈ Finset.Ico i j, -((r + 1 : ℕ) : R)) * (i.factorial : R) =
      (-1 : R) ^ (j - i) * (j.factorial : R) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hsub : k + 1 - i = k - i + 1 := Nat.succ_sub hik
    rw [Finset.prod_Ico_succ_top hik, mul_right_comm, ih, hsub, pow_succ, Nat.factorial_succ,
      Nat.cast_mul]
    ring

section PlemeljDeterminant

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Determinant of the `0 × 0` Plemelj–Smithies trace matrix. -/
@[grind =]
theorem det_plemeljMatrix_zero (A : Matrix n n R) : (A.plemeljMatrix 0).det = 1 :=
  det_isEmpty

/-- Determinant of the `1 × 1` Plemelj–Smithies trace matrix:
`(A.plemeljMatrix 1).det = A.trace`. -/
@[grind =]
theorem det_plemeljMatrix_one (A : Matrix n n R) : (A.plemeljMatrix 1).det = A.trace := by
  rw [det_fin_one, plemeljMatrix_apply_diag]

/-- Determinant of the `2 × 2` Plemelj–Smithies trace matrix:
`(A.plemeljMatrix 2).det = A.trace ^ 2 - (A ^ 2).trace`. -/
theorem det_plemeljMatrix_two (A : Matrix n n R) :
    (A.plemeljMatrix 2).det = A.trace ^ 2 - (A ^ 2).trace := by
  rw [det_fin_two, plemeljMatrix_apply_diag, plemeljMatrix_apply_diag]
  have h01 : A.plemeljMatrix 2 0 1 = 1 := by
    rw [plemeljMatrix_apply_succ A rfl]
    norm_num
  have h10 : A.plemeljMatrix 2 1 0 = (A ^ 2).trace := by
    rw [plemeljMatrix_apply_of_le A (Nat.zero_le _)]
    rfl
  rw [h01, h10]
  ring

/-- Simultaneous row and column conjugation of `A.plemeljMatrix m` by the order-reversal permutation
`Fin.revPerm` produces the upper-Hessenberg column matrix with upper-triangular entries
`(A ^ (j - i + 1)).trace` and subdiagonal entries `(j + 1 : R)`. -/
theorem submatrix_revPerm_plemeljMatrix (A : Matrix n n R) (m : ℕ) :
    (A.plemeljMatrix m).submatrix Fin.revPerm Fin.revPerm =
      hessenbergColMatrix (fun j i ↦ (A ^ (j - i + 1)).trace) (fun j ↦ -((j + 1 : ℕ) : R)) m := by
  ext i j
  rw [submatrix_apply, plemeljMatrix_apply, hessenbergColMatrix_apply]
  have hi : (Fin.revPerm i : ℕ) = m - 1 - (i : ℕ) := by
    change (i.rev : ℕ) = m - 1 - (i : ℕ)
    rw [Fin.val_rev]
    omega
  have hj : (Fin.revPerm j : ℕ) = m - 1 - (j : ℕ) := by
    change (j.rev : ℕ) = m - 1 - (j : ℕ)
    rw [Fin.val_rev]
    omega
  have hiLt : (i : ℕ) < m := i.isLt
  have hjLt : (j : ℕ) < m := j.isLt
  rw [hi, hj]
  split_ifs <;> first
    | omega
    | (rw [show m - 1 - (i : ℕ) - (m - 1 - (j : ℕ)) + 1 = (j : ℕ) - (i : ℕ) + 1 by omega])
    | (rw [show m - 1 - (m - 1 - (i : ℕ)) = (j : ℕ) + 1 by omega, neg_neg])
    | rfl

/-- **Integral Plemelj–Smithies determinant identity.** Over any commutative ring `R` and for every
`m : ℕ`, `(A.plemeljMatrix m).det = (m.factorial : R) * ((-1) ^ m * A.charpolyRev.coeff m)`. -/
theorem det_plemeljMatrix (A : Matrix n n R) (m : ℕ) :
    (A.plemeljMatrix m).det = (m.factorial : R) * ((-1) ^ m * A.charpolyRev.coeff m) := by
  -- Step 1: Reverse rows and columns to reduce to an upper-Hessenberg column recurrence.
  rw [← det_submatrix_equiv_self Fin.revPerm (A.plemeljMatrix m), submatrix_revPerm_plemeljMatrix]
  let u : ℕ → R := fun k ↦ (k.factorial : R) * ((-1 : R) ^ k * A.charpolyRev.coeff k)
  refine det_hessenbergColMatrix_eq_of_rec_one (u := u) ?_ fun j _ ↦ ?_
  · simp [u]
  -- Step 2: Factor out `j! * (-1)^j` using the falling product `∏ r ∈ Ico i j, -(r + 1)`.
  · have hsum :
        (∑ i ∈ Finset.range (j + 1),
          (∏ r ∈ Finset.Ico i j, -((r + 1 : ℕ) : R)) * (A ^ (j - i + 1)).trace * u i) =
          (j.factorial : R) * (-1 : R) ^ j *
            ∑ i ∈ Finset.range (j + 1), A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hfact := prod_Ico_neg_succ_mul_factorial (R := R) hij
      have hsign : (-1 : R) ^ (j - i) * (-1 : R) ^ i = (-1 : R) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hij]
      calc
        (∏ r ∈ Finset.Ico i j, -((r + 1 : ℕ) : R)) * (A ^ (j - i + 1)).trace *
            ((i.factorial : R) * ((-1 : R) ^ i * A.charpolyRev.coeff i))
          = ((∏ r ∈ Finset.Ico i j, -((r + 1 : ℕ) : R)) * (i.factorial : R)) *
              ((-1 : R) ^ i * (A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace)) := by ring
        _ = ((-1 : R) ^ (j - i) * (j.factorial : R)) *
              ((-1 : R) ^ i * (A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace)) := by rw [hfact]
        _ = (j.factorial : R) * ((-1 : R) ^ (j - i) * (-1 : R) ^ i) *
              (A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace) := by ring
        _ = (j.factorial : R) * (-1 : R) ^ j *
              (A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace) := by rw [hsign]
    -- Step 3: Reindex the convolution and apply Newton's integral trace identity.
    have hrefl :
        (∑ i ∈ Finset.range (j + 1), A.charpolyRev.coeff i * (A ^ (j - i + 1)).trace) =
          ∑ k ∈ Finset.range (j + 1),
            A.charpolyRev.coeff (j + 1 - (k + 1)) * (A ^ (k + 1)).trace := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hkj, Nat.succ_sub_succ_eq_sub]
    have hnewt :
        ∑ k ∈ Finset.range (j + 1),
          A.charpolyRev.coeff (j + 1 - (k + 1)) * (A ^ (k + 1)).trace =
          -(((j + 1 : ℕ) : R) * A.charpolyRev.coeff (j + 1)) :=
      neg_eq_iff_eq_neg.mp (A.mul_coeff_charpolyRev_eq_neg_sum (j + 1)).symm
    rw [hsum, hrefl, hnewt]
    simp only [u, Nat.factorial_succ, pow_succ, Nat.cast_mul]
    ring

/-- Boundary vanishing: for `Fintype.card n < m`, `(A.plemeljMatrix m).det = 0` over any
commutative ring `R`. -/
theorem det_plemeljMatrix_eq_zero_of_card_lt (A : Matrix n n R) {m : ℕ}
    (hm : Fintype.card n < m) :
    (A.plemeljMatrix m).det = 0 := by
  rw [det_plemeljMatrix, coeff_charpolyRev_eq_zero A hm, mul_zero, mul_zero]

private lemma coeff_charpolyRev_eq_coeff_charpoly_sub (A : Matrix n n R) {m : ℕ}
    (hm : m ≤ Fintype.card n) :
    A.charpolyRev.coeff m = A.charpoly.coeff (Fintype.card n - m) := by
  nontriviality R
  rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le hm]

private lemma coeff_charpoly_neg_sub_eq_sign_coeff_charpolyRev (A : Matrix n n R) {m : ℕ}
    (hm : m ≤ Fintype.card n) :
    (-A).charpoly.coeff (Fintype.card n - m) = (-1) ^ m * A.charpolyRev.coeff m := by
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard m,
        ((-A).submatrix (Subtype.val : s → n) Subtype.val).det) =
      (-1 : R) ^ m * ∑ s ∈ Finset.univ.powersetCard m,
        (A.submatrix (Subtype.val : s → n) Subtype.val).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [submatrix_neg, Pi.neg_apply, det_neg, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hs).2]
  rw [← coeff_charpolyRev_eq_coeff_charpoly_sub (-A) hm, coeff_charpolyRev, hsum,
    ← coeff_charpolyRev]

/-- For `m ≤ Fintype.card n`, `(A.plemeljMatrix m).det` equals `m!` times `(-1) ^ m` times the
degree-`(Fintype.card n - m)` coefficient of `A.charpoly`. -/
theorem det_plemeljMatrix_of_le_card (A : Matrix n n R) {m : ℕ} (hm : m ≤ Fintype.card n) :
    (A.plemeljMatrix m).det =
      (m.factorial : R) * ((-1) ^ m * A.charpoly.coeff (Fintype.card n - m)) := by
  rw [det_plemeljMatrix, coeff_charpolyRev_eq_coeff_charpoly_sub A hm]

/-- For `m ≤ Fintype.card n`, `(A.plemeljMatrix m).det` equals `m!` times the
degree-`(Fintype.card n - m)` coefficient of `(-A).charpoly`. -/
theorem det_plemeljMatrix_eq_mul_coeff_charpoly_neg (A : Matrix n n R) {m : ℕ}
    (hm : m ≤ Fintype.card n) :
    (A.plemeljMatrix m).det = (m.factorial : R) * (-A).charpoly.coeff (Fintype.card n - m) := by
  rw [det_plemeljMatrix, coeff_charpoly_neg_sub_eq_sign_coeff_charpolyRev A hm]

/-- At the matrix size `m = Fintype.card n`, `(A.plemeljMatrix (Fintype.card n)).det` equals
`(Fintype.card n)! * A.det` over any commutative ring `R`. -/
theorem det_plemeljMatrix_card (A : Matrix n n R) :
    (A.plemeljMatrix (Fintype.card n)).det = ((Fintype.card n).factorial : R) * A.det := by
  have hsign : (-1 : R) ^ Fintype.card n * (-1 : R) ^ Fintype.card n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [det_plemeljMatrix, coeff_charpolyRev_card,
    ← mul_assoc ((-1 : R) ^ Fintype.card n) ((-1 : R) ^ Fintype.card n) A.det, hsign, one_mul]

end PlemeljDeterminant

/-! ### 3. Divided Plemelj–Smithies coefficients and characteristic polynomial expansions -/

private lemma eval_charpoly_eq_det_smul_one_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (z : R) :
    A.charpoly.eval z = (z • (1 : Matrix n n R) - A).det := by
  rw [eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

section PlemeljCoeff

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Algebra ℚ R]

/-- The `m`-th **divided Plemelj–Smithies trace coefficient**
`c_m(A) = (m!)⁻¹ • (A.plemeljMatrix m).det` of a square matrix `A : Matrix n n R` over a
commutative `ℚ`-algebra `R`. -/
@[expose] def plemeljCoeff (A : Matrix n n R) (m : ℕ) : R :=
  (m.factorial : ℚ)⁻¹ • (A.plemeljMatrix m).det

/-- Definitional equation for `Matrix.plemeljCoeff`. -/
theorem plemeljCoeff_def (A : Matrix n n R) (m : ℕ) :
    A.plemeljCoeff m = (m.factorial : ℚ)⁻¹ • (A.plemeljMatrix m).det :=
  rfl

/-- Over any commutative `ℚ`-algebra `R`, `A.plemeljCoeff m` equals
`(-1) ^ m * A.charpolyRev.coeff m`. -/
theorem plemeljCoeff_eq_sign_coeff_charpolyRev (A : Matrix n n R) (m : ℕ) :
    A.plemeljCoeff m = (-1) ^ m * A.charpolyRev.coeff m := by
  rw [plemeljCoeff_def, det_plemeljMatrix, Algebra.smul_def]
  have hcast : (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) := by simp
  have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hcast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- At `m = 0`, `A.plemeljCoeff 0 = 1`. -/
@[simp, grind =]
theorem plemeljCoeff_zero (A : Matrix n n R) : A.plemeljCoeff 0 = 1 := by
  rw [plemeljCoeff_eq_sign_coeff_charpolyRev, pow_zero, coeff_charpolyRev_zero, one_mul]

/-- At `m = 1`, `A.plemeljCoeff 1 = A.trace`. -/
theorem plemeljCoeff_one (A : Matrix n n R) : A.plemeljCoeff 1 = A.trace := by
  rw [plemeljCoeff_def, det_plemeljMatrix_one]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

/-- At `m = 2`, `A.plemeljCoeff 2 = (2 : ℚ)⁻¹ • (A.trace ^ 2 - (A ^ 2).trace)`. -/
theorem plemeljCoeff_two (A : Matrix n n R) :
    A.plemeljCoeff 2 = (2 : ℚ)⁻¹ • (A.trace ^ 2 - (A ^ 2).trace) := by
  rw [plemeljCoeff_def, det_plemeljMatrix_two]
  rfl

/-- For `Fintype.card n < m`, `A.plemeljCoeff m = 0`. -/
theorem plemeljCoeff_eq_zero_of_card_lt (A : Matrix n n R) {m : ℕ} (hm : Fintype.card n < m) :
    A.plemeljCoeff m = 0 := by
  rw [plemeljCoeff_def, det_plemeljMatrix_eq_zero_of_card_lt A hm, smul_zero]

/-- At `m = Fintype.card n`, `A.plemeljCoeff (Fintype.card n) = A.det`. -/
theorem plemeljCoeff_card (A : Matrix n n R) : A.plemeljCoeff (Fintype.card n) = A.det := by
  rw [plemeljCoeff_eq_sign_coeff_charpolyRev, coeff_charpolyRev_card, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

/-- For `m ≤ Fintype.card n`, `A.plemeljCoeff m` is the degree-`(Fintype.card n - m)` coefficient
of `(-A).charpoly`. -/
theorem plemeljCoeff_of_le_card (A : Matrix n n R) {m : ℕ} (hm : m ≤ Fintype.card n) :
    A.plemeljCoeff m = (-A).charpoly.coeff (Fintype.card n - m) := by
  rw [plemeljCoeff_eq_sign_coeff_charpolyRev,
    coeff_charpoly_neg_sub_eq_sign_coeff_charpolyRev A hm]

/-- For `m ≤ Fintype.card n`, `A.plemeljCoeff m` equals `(-1) ^ m` times the
degree-`(Fintype.card n - m)` coefficient of `A.charpoly`. -/
theorem plemeljCoeff_eq_sign_coeff_charpoly (A : Matrix n n R) {m : ℕ}
    (hm : m ≤ Fintype.card n) :
    A.plemeljCoeff m = (-1) ^ m * A.charpoly.coeff (Fintype.card n - m) := by
  rw [plemeljCoeff_eq_sign_coeff_charpolyRev, coeff_charpolyRev_eq_coeff_charpoly_sub A hm]

/-- `ℚ`-algebra homomorphism naturality of `Matrix.plemeljCoeff`. -/
theorem plemeljCoeff_map {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S)
    (A : Matrix n n R) (m : ℕ) :
    (A.map f).plemeljCoeff m = f (A.plemeljCoeff m) := by
  rw [plemeljCoeff_def, plemeljCoeff_def, map_smul]
  congr 1
  change ((A.map (f : R →+* S)).plemeljMatrix m).det = (f : R →+* S) (A.plemeljMatrix m).det
  rw [plemeljMatrix_map]
  exact (RingHom.map_det (f : R →+* S) (A.plemeljMatrix m)).symm

/-- `Matrix.plemeljCoeff` is invariant under simultaneous row and column reindexing. -/
@[grind =]
theorem plemeljCoeff_reindex {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    (A : Matrix n n R) (m : ℕ) :
    (reindex e e A).plemeljCoeff m = A.plemeljCoeff m := by
  rw [plemeljCoeff_def, plemeljMatrix_reindex, ← plemeljCoeff_def]

/-- `Matrix.plemeljCoeff` is invariant under simultaneous row and column `submatrix` along an
equivalence `e : n' ≃ n`. -/
@[simp]
theorem plemeljCoeff_submatrix_equiv {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n' ≃ n)
    (A : Matrix n n R) (m : ℕ) :
    (A.submatrix e e).plemeljCoeff m = A.plemeljCoeff m :=
  plemeljCoeff_reindex e.symm A m

/-- `Matrix.plemeljCoeff` is invariant under matrix transposition. -/
@[simp, grind =]
theorem plemeljCoeff_transpose (A : Matrix n n R) (m : ℕ) :
    Aᵀ.plemeljCoeff m = A.plemeljCoeff m := by
  rw [plemeljCoeff_def, plemeljMatrix_transpose, ← plemeljCoeff_def]

/-- `Matrix.plemeljCoeff` is invariant under conjugation by invertible matrices. -/
@[grind =]
theorem plemeljCoeff_conj_units (P : (Matrix n n R)ˣ) (A : Matrix n n R) (m : ℕ) :
    ((P : Matrix n n R) * A * (P⁻¹ : (Matrix n n R)ˣ)).plemeljCoeff m = A.plemeljCoeff m := by
  rw [plemeljCoeff_def, plemeljMatrix_conj_units, ← plemeljCoeff_def]

/-- **Plemelj–Smithies expansion for `(-A).charpoly`.** Over any commutative `ℚ`-algebra `R`,
`(-A).charpoly = ∑ m ∈ range (card n + 1), C (A.plemeljCoeff m) * X ^ (card n - m)`. -/
theorem charpoly_neg_eq_sum_plemeljCoeff (A : Matrix n n R) :
    (-A).charpoly =
      ∑ m ∈ Finset.range (Fintype.card n + 1),
        Polynomial.C (A.plemeljCoeff m) * Polynomial.X ^ (Fintype.card n - m) := by
  nontriviality R
  have hdeg : (-A).charpoly.natDegree < Fintype.card n + 1 := by
    rw [charpoly_natDegree_eq_dim]
    exact Nat.lt_succ_self _
  rw [Polynomial.as_sum_range' (-A).charpoly (Fintype.card n + 1) hdeg,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ Fintype.card n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_sub_cancel, ← C_mul_X_pow_eq_monomial, ← plemeljCoeff_of_le_card A hm_le]

/-- **Plemelj–Smithies expansion for `A.charpoly`.** Over any commutative `ℚ`-algebra `R`,
`A.charpoly = ∑ m ∈ range (card n + 1), (-1) ^ m * C (A.plemeljCoeff m) * X ^ (card n - m)`. -/
theorem charpoly_eq_sum_plemeljCoeff (A : Matrix n n R) :
    A.charpoly =
      ∑ m ∈ Finset.range (Fintype.card n + 1),
        (-1) ^ m * Polynomial.C (A.plemeljCoeff m) * Polynomial.X ^ (Fintype.card n - m) := by
  nontriviality R
  have hdeg : A.charpoly.natDegree < Fintype.card n + 1 := by
    rw [charpoly_natDegree_eq_dim]
    exact Nat.lt_succ_self _
  rw [Polynomial.as_sum_range' A.charpoly (Fintype.card n + 1) hdeg,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ Fintype.card n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcoeff : A.charpoly.coeff (Fintype.card n - m) = (-1) ^ m * A.plemeljCoeff m := by
    rw [plemeljCoeff_eq_sign_coeff_charpoly A hm_le, ← mul_assoc, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_mul]
  rw [Nat.add_sub_cancel, ← C_mul_X_pow_eq_monomial, hcoeff, map_mul, map_pow, map_neg, map_one]

/-- **Plemelj–Smithies determinant expansion for `z • 1 + A`.** Over any commutative `ℚ`-algebra
`R` and for every `z : R`,
`(z • 1 + A).det = ∑ m ∈ range (card n + 1), z ^ (card n - m) * A.plemeljCoeff m`. -/
theorem det_smul_one_add_eq_sum_plemeljCoeff (A : Matrix n n R) (z : R) :
    (z • (1 : Matrix n n R) + A).det =
      ∑ m ∈ Finset.range (Fintype.card n + 1), z ^ (Fintype.card n - m) * A.plemeljCoeff m := by
  have heval : (-A).charpoly.eval z = (z • (1 : Matrix n n R) + A).det := by
    rw [eval_charpoly_eq_det_smul_one_sub, sub_neg_eq_add]
  rw [← heval, charpoly_neg_eq_sum_plemeljCoeff, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, mul_comm]

/-- **Plemelj–Smithies determinant expansion for `z • 1 - A`.** Over any commutative `ℚ`-algebra
`R` and for every `z : R`,
`(z • 1 - A).det = ∑ m ∈ range (card n + 1), (-1) ^ m * z ^ (card n - m) * A.plemeljCoeff m`. -/
theorem det_smul_one_sub_eq_sum_plemeljCoeff (A : Matrix n n R) (z : R) :
    (z • (1 : Matrix n n R) - A).det =
      ∑ m ∈ Finset.range (Fintype.card n + 1),
        (-1) ^ m * z ^ (Fintype.card n - m) * A.plemeljCoeff m := by
  rw [← eval_charpoly_eq_det_smul_one_sub, charpoly_eq_sum_plemeljCoeff, ← coe_evalRingHom,
    map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X]
  ring

end PlemeljCoeff

end Matrix
