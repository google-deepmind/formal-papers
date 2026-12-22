/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Defs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Decomposition of Matrices over Fields as Sums of Two Invertible Matrices

This module proves that over any field `F`, every square matrix `M` of order `d ≥ 2` decomposes as
a sum `A + B = M` of two invertible matrices (`IsUnit A ∧ IsUnit B`), both on `Fin d`
(`Matrix.exists_isUnit_add_eq`) and on arbitrary finite index types `n` with `2 ≤ Fintype.card n`
(`Matrix.exists_isUnit_add_eq_of_two_le_card`).

The proof reduces `M` to a diagonal matrix `D` via transvections
(`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`), splits `D` into two
cyclic-shift modifications `U + V = diagonal D` for `d = m + 2`, and evaluates
`det U = (-1) ^ (m + 1)` and `det V = -1` via cofactor expansion and lower-triangular determinants.
Concrete witnesses in `M₂(𝔽₂)` and a sharpness counterexample at `d = 1` (`1 ∈ M₁(𝔽₂)`) are also
recorded.

## Main results

* `Matrix.exists_isUnit_add_eq`: for `2 ≤ d` and `M : Matrix (Fin d) (Fin d) F`, there exist
  `A B : Matrix (Fin d) (Fin d) F` with `IsUnit A`, `IsUnit B`, and `A + B = M`.
* `Matrix.exists_isUnit_add_eq_of_two_le_card`: reindexed version for any
  `[Fintype n] [DecidableEq n]` with `2 ≤ Fintype.card n`.
* `Matrix.exists_isUnit_add_eq_zero_fin_two_zmod_two`,
  `Matrix.exists_isUnit_add_eq_single_fin_two_zmod_two`,
  `Matrix.not_exists_isUnit_add_eq_one_fin_one_zmod_two`: concrete `M₂(𝔽₂)` witnesses and `d = 1`
  sharpness.

## References

* D. Zelinsky, *Every linear transformation is a sum of nonsingular ones* (1954), Proceedings of the
  American Mathematical Society 5(4), 627--630, doi:10.1090/s0002-9939-1954-0062728-1.
* N. J. Lord, *Matrices as sums of invertible matrices* (1987), Mathematics Magazine 60(1), 33--35,
  doi:10.1080/0025570x.1987.11977276.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. II,
  §10 and Ch. III, §8, ISBN 3-540-64243-9, Zbl 0904.00001.
* Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân, *A complete classification of perfect unitary
  Cayley graphs*, arXiv:2409.01922 (2024) (source licensed under CC BY 4.0).

## Tags

matrix, invertible matrix, sum of units, Zelinsky theorem, transvection
-/

namespace Matrix

section DiagonalSplit

/-- Cyclic upper-shift permutation matrix of size `(m + 2) × (m + 2)` with `1` at `(i, j)` iff
`j.val = (i.val + 1) % (m + 2)`. -/
private def cyclicUpperShift (m : ℕ) (F : Type*) [Semiring F] :
    Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
  Matrix.of fun i j ↦ if (i.val + 1) % (m + 2) = j.val then 1 else 0

variable {F : Type*} [Field F]

private lemma cyclicUpperShift_last_zero (m : ℕ) :
    cyclicUpperShift m F (Fin.last (m + 1)) 0 = 1 := by
  simp [cyclicUpperShift]

private lemma cyclicUpperShift_last_succ (m : ℕ) (j : Fin (m + 1)) :
    cyclicUpperShift m F (Fin.last (m + 1)) j.succ = 0 := by
  simp [cyclicUpperShift]

private lemma cyclicUpperShift_castSucc_zero (m : ℕ) (i : Fin (m + 1)) :
    cyclicUpperShift m F i.castSucc 0 = 0 := by
  simp [cyclicUpperShift, Nat.mod_eq_of_lt (show i.val + 1 < m + 2 by omega)]

private lemma cyclicUpperShift_castSucc_succ (m : ℕ) (i j : Fin (m + 1)) :
    cyclicUpperShift m F i.castSucc j.succ = if i = j then 1 else 0 := by
  simp [cyclicUpperShift, Nat.mod_eq_of_lt (show i.val + 1 < m + 2 by omega), Fin.ext_iff]

/-- First summand `diag(δ₀, ..., δₘ, 0) + P` in the sum-of-two-units diagonal splitting. -/
private def diagSplitLeft {m : ℕ} (D : Fin (m + 2) → F) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
  diagonal (fun i ↦ if i = Fin.last (m + 1) then 0 else D i) + cyclicUpperShift m F

/-- Second summand `diag(0, ..., 0, δ_{m+1}) - P` in the sum-of-two-units diagonal splitting. -/
private def diagSplitRight {m : ℕ} (D : Fin (m + 2) → F) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
  diagonal (fun i ↦ if i = Fin.last (m + 1) then D i else 0) - cyclicUpperShift m F

private lemma diagSplitLeft_add_diagSplitRight {m : ℕ} (D : Fin (m + 2) → F) :
    diagSplitLeft D + diagSplitRight D = diagonal D := by
  ext i j
  simp only [diagSplitLeft, diagSplitRight, Matrix.add_apply, Matrix.sub_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hlast : i = Fin.last (m + 1) <;> simp [hlast]
  · simp [hij]

private lemma det_diagSplitLeft {m : ℕ} (D : Fin (m + 2) → F) :
    (diagSplitLeft D).det = (-1 : F) ^ (m + 1) := by
  -- Step 1: Expand along the last row, whose only nonzero entry is `1` in column `0`.
  rw [det_succ_row (diagSplitLeft D) (Fin.last (m + 1)), Fin.sum_univ_succ]
  have hrow0 : diagSplitLeft D (Fin.last (m + 1)) 0 = 1 := by
    simp [diagSplitLeft, Fin.ext_iff, cyclicUpperShift_last_zero]
  have hrow_succ : ∀ j : Fin (m + 1), diagSplitLeft D (Fin.last (m + 1)) j.succ = 0 := fun j ↦ by
    simp [diagSplitLeft, cyclicUpperShift_last_succ, diagonal_apply]
  have hrest : ∑ j : Fin (m + 1),
      (-1) ^ ((Fin.last (m + 1) : ℕ) + (j.succ : ℕ)) *
        diagSplitLeft D (Fin.last (m + 1)) j.succ *
        ((diagSplitLeft D).submatrix (Fin.last (m + 1)).succAbove j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hrow_succ j, mul_zero, zero_mul]
  rw [hrest, add_zero, hrow0, Fin.val_last, Fin.val_zero, add_zero, mul_one]
  -- Step 2: The remaining minor is lower triangular with all diagonal entries equal to `1`.
  have hsub_eq :
      (diagSplitLeft D).submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
        (diagSplitLeft D).submatrix Fin.castSucc Fin.succ := by
    ext i j
    simp [Fin.succAbove_last, Fin.succAbove_zero]
  have hlow : ((diagSplitLeft D).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hne : i.castSucc ≠ j.succ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hij_ne : i ≠ j := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    simp [diagSplitLeft, submatrix_apply, hne, cyclicUpperShift_castSucc_succ, hij_ne]
  have hdiag : ∀ i : Fin (m + 1),
      ((diagSplitLeft D).submatrix Fin.castSucc Fin.succ) i i = 1 := fun i ↦ by
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    simp [diagSplitLeft, submatrix_apply, hne, cyclicUpperShift_castSucc_succ]
  rw [hsub_eq, det_of_isLowerTriangular _ hlow]
  simp_rw [hdiag]
  simp

private lemma det_diagSplitRight {m : ℕ} (D : Fin (m + 2) → F) :
    (diagSplitRight D).det = -1 := by
  -- Step 1: Expand along column `0`, whose only nonzero entry is `-1` in the last row.
  rw [det_succ_column_zero (diagSplitRight D), Fin.sum_univ_castSucc]
  have hcol_cast : ∀ i : Fin (m + 1), diagSplitRight D i.castSucc 0 = 0 := fun i ↦ by
    have hne_last : i.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last i).ne
    simp [diagSplitRight, diagonal_apply, hne_last, cyclicUpperShift_castSucc_zero]
  have hfirst : ∑ i : Fin (m + 1),
      (-1) ^ (i.castSucc : ℕ) * diagSplitRight D i.castSucc 0 *
        ((diagSplitRight D).submatrix i.castSucc.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hcol_cast i, mul_zero, zero_mul]
  have hlast_entry : diagSplitRight D (Fin.last (m + 1)) 0 = -1 := by
    have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := Fin.pos_iff_ne_zero.mp Fin.last_pos
    simp [diagSplitRight, hne, cyclicUpperShift_last_zero]
  -- Step 2: The minor deleting the last row and column `0` is `-I_{m + 1}`.
  have hsub_eq :
      (diagSplitRight D).submatrix (Fin.last (m + 1)).succAbove Fin.succ =
        diagonal (fun _ : Fin (m + 1) ↦ (-1 : F)) := by
    ext i j
    have hne_last : i.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last i).ne
    simp only [submatrix_apply, Fin.succAbove_last, diagSplitRight, Matrix.sub_apply,
      diagonal_apply, hne_last, ↓reduceIte, cyclicUpperShift_castSucc_succ]
    by_cases hij : i = j <;> simp [hij]
  rw [hfirst, zero_add, hlast_entry, hsub_eq, det_diagonal, Fin.val_last]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    (-1 : F) ^ (m + 1) * -1 * (-1 : F) ^ (m + 1)
        = -(((-1 : F) ^ (m + 1)) * ((-1 : F) ^ (m + 1))) := by ring
    _ = -((-1 : F) ^ (2 * (m + 1))) := by rw [← pow_add, two_mul]
    _ = -1 := by simp [pow_mul]

end DiagonalSplit

section MainTheorems

variable {F : Type*} [Field F]

/-- **Sum-of-Two-Units Matrix Decomposition**: over any field `F` and for any `d ≥ 2`, every
`d × d` matrix `M : Matrix (Fin d) (Fin d) F` can be written as a sum `A + B = M` of two
invertible matrices (`IsUnit A ∧ IsUnit B`). -/
public theorem exists_isUnit_add_eq {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) F) :
    ∃ A B : Matrix (Fin d) (Fin d) F, IsUnit A ∧ IsUnit B ∧ A + B = M := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨L, L', D, hM⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  let P := (L.map TransvectionStruct.toMatrix).prod
  let Q := (L'.map TransvectionStruct.toMatrix).prod
  have hP_det : P.det = 1 := TransvectionStruct.det_toMatrix_prod L
  have hQ_det : Q.det = 1 := TransvectionStruct.det_toMatrix_prod L'
  have hU_det : (diagSplitLeft D).det ≠ 0 := by
    rw [det_diagSplitLeft]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hV_det : (diagSplitRight D).det ≠ 0 := by
    rw [det_diagSplitRight]
    exact neg_ne_zero.mpr one_ne_zero
  refine ⟨P * diagSplitLeft D * Q, P * diagSplitRight D * Q, ?_, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_mul, det_mul, hP_det, hQ_det, one_mul, mul_one]
    exact hU_det.isUnit
  · rw [isUnit_iff_isUnit_det, det_mul, det_mul, hP_det, hQ_det, one_mul, mul_one]
    exact hV_det.isUnit
  · calc
      P * diagSplitLeft D * Q + P * diagSplitRight D * Q
          = P * (diagSplitLeft D + diagSplitRight D) * Q := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = P * diagonal D * Q := by rw [diagSplitLeft_add_diagSplitRight]
      _ = M := hM.symm

/-- **Sum-of-Two-Units Matrix Decomposition on Arbitrary Finite Index Types**: over any field `F`,
if `2 ≤ Fintype.card n`, then every matrix `M : Matrix n n F` decomposes as `A + B = M` with
`IsUnit A` and `IsUnit B`. -/
public theorem exists_isUnit_add_eq_of_two_le_card {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (M : Matrix n n F) :
    ∃ A B : Matrix n n F, IsUnit A ∧ IsUnit B ∧ A + B = M := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let φ : Matrix n n F ≃+* Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) F :=
    reindexAlgEquiv F F e
  obtain ⟨A₀, B₀, hA₀, hB₀, hsum₀⟩ := exists_isUnit_add_eq hn (φ M)
  refine ⟨φ.symm A₀, φ.symm B₀, hA₀.map φ.symm.toMonoidHom, hB₀.map φ.symm.toMonoidHom, ?_⟩
  rw [← map_add, hsum₀, RingEquiv.symm_apply_apply]

end MainTheorems

section WitnessesAndSharpness

/-- Positive witness in `M₂(𝔽₂)`: the zero matrix decomposes as `1 + 1`. -/
public theorem exists_isUnit_add_eq_zero_fin_two_zmod_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      IsUnit A ∧ IsUnit B ∧ A + B = 0 := by
  refine ⟨1, 1, isUnit_one, isUnit_one, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Positive witness in `M₂(𝔽₂)`: the elementary matrix `e₀₀` decomposes as a sum of two
invertible matrices. -/
public theorem exists_isUnit_add_eq_single_fin_two_zmod_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      IsUnit A ∧ IsUnit B ∧ A + B = Matrix.single 0 0 1 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val + j.val ≤ 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hA : IsUnit A := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    decide
  have hB : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    decide
  refine ⟨A, B, hA, hB, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Sharpness of `2 ≤ d` in `Matrix.exists_isUnit_add_eq`: in `M₁(𝔽₂)`, the identity matrix `1`
cannot be written as a sum of two invertible matrices. -/
public theorem not_exists_isUnit_add_eq_one_fin_one_zmod_two :
    ¬ ∃ A B : Matrix (Fin 1) (Fin 1) (ZMod 2),
      IsUnit A ∧ IsUnit B ∧ A + B = 1 := by
  rintro ⟨A, B, hA, hB, hsum⟩
  rw [isUnit_iff_isUnit_det, det_fin_one] at hA hB
  have hne_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hA1 : A 0 0 = 1 := hne_eq_one (A 0 0) hA.ne_zero
  have hB1 : B 0 0 = 1 := hne_eq_one (B 0 0) hB.ne_zero
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) ↦ M 0 0) hsum
  simp [hA1, hB1] at h00

end WitnessesAndSharpness

end Matrix
