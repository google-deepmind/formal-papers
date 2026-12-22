/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.Positivity

/-!
# Hazel Perfect's Positive Realization Matrix and Spectral Positivity

Formalization (under standard Lean axioms) of Hazel Perfect's (1953) real similarity matrix
`PaperLib.Matrix.perfectMatrix m` of order `m : ℕ`, its explicit inductive and closed-form inverse
`PaperLib.Matrix.perfectMatrixInv m`, and the spectral realization theorem showing that for any
antitone nonnegative real spectrum `d : Fin m → ℝ` satisfying `d 1 < d 0` (when `2 ≤ m`, or
`0 < d 0` when `m = 1`), the conjugate `perfectMatrix m * diagonal d * perfectMatrixInv m` is
strictly entrywise positive with constant row sums equal to `d 0` and characteristic polynomial
`∏ i, (Polynomial.X - Polynomial.C (d i))`.

## Main definitions

* `PaperLib.Matrix.perfectMatrix`: Hazel Perfect's symmetric realization matrix `P_m` with
  `(i, j)`-entry `1` for `i + j < m`, `-1` for `i + j = m`, and `0` for `i + j > m`.
* `PaperLib.Matrix.perfectMatrixInv`: the explicit inverse matrix `P_m⁻¹` defined inductively by
  columns.
* `PaperLib.Matrix.perfectDiagWeight`: the convex-combination weight `w_m(j, k)` of eigenvalue
  `d k` in the `(j, j)` diagonal entry of `perfectMatrix m * diagonal d * perfectMatrixInv m`.

## Main results

* `PaperLib.Matrix.isSymm_perfectMatrix`, `PaperLib.Matrix.perfectMatrixInv_apply`,
  `PaperLib.Matrix.isSymm_perfectMatrixInv`, `PaperLib.Matrix.perfectMatrix_mul_perfectMatrixInv`,
  `PaperLib.Matrix.perfectMatrixInv_mul_perfectMatrix`, `PaperLib.Matrix.isUnit_det_perfectMatrix`,
  `PaperLib.Matrix.isUnit_perfectMatrix`, `PaperLib.Matrix.inv_perfectMatrix`:
  symmetry, closed-form entries, two-sided inverse identities, and invertibility of `P_m`.
* `PaperLib.Matrix.charpoly_perfectMatrix_mul_diagonal_mul_perfectMatrixInv`,
  `PaperLib.Matrix.rowSum_perfectMatrix_mul_diagonal_mul_perfectMatrixInv`:
  characteristic polynomial and constant row-sum identities for
  `perfectMatrix m * diagonal d * perfectMatrixInv m`.
* `PaperLib.Matrix.perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum`,
  `PaperLib.Matrix.sum_perfectDiagWeight`,
  `PaperLib.Matrix.le_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag`,
  `PaperLib.Matrix.lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag`,
  `PaperLib.Matrix.last_lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag`:
  exact diagonal convex-combination formula and strict lower bounds.
* `PaperLib.Matrix.perfectMatrix_mul_diagonal_mul_perfectMatrixInv_nonneg`,
  `PaperLib.Matrix.perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos`,
  `PaperLib.Matrix.perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_of_antitone`:
  entrywise nonnegativity and strict entrywise positivity theorems.

## References

* H. Perfect, *Methods of constructing certain stochastic matrices*, Duke Mathematical Journal 20
  (1953), 395–404, doi:10.1215/s0012-7094-53-02040-7.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, Society for Industrial and Applied Mathematics, Philadelphia, PA (1994),
  doi:10.1137/1.9781611971262.
* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).

## Tags

nonnegative inverse eigenvalue problem, Hazel Perfect, positive matrix, constant row sum,
stochastic matrix
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### 1. Hazel Perfect's Realization Matrix -/

section PerfectMatrix

/-- Hazel Perfect's (1953) real `m × m` similarity matrix `P_m`, whose `(i, j)`-entry is `1` if
`i.val + j.val < m`, `-1` if `i.val + j.val = m`, and `0` if `i.val + j.val > m`. -/
@[expose]
def perfectMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.val + j.val < m then (1 : ℝ) else if i.val + j.val = m then (-1 : ℝ) else 0

/-- Entrywise evaluation of `PaperLib.Matrix.perfectMatrix`. -/
@[grind =]
theorem perfectMatrix_apply (m : ℕ) (i j : Fin m) :
    perfectMatrix m i j =
      if i.val + j.val < m then (1 : ℝ) else if i.val + j.val = m then (-1 : ℝ) else 0 :=
  rfl

/-- When `i.val + j.val < m`, the `(i, j)`-entry of `perfectMatrix m` is `1`. -/
theorem perfectMatrix_apply_of_add_lt {m : ℕ} {i j : Fin m} (h : i.val + j.val < m) :
    perfectMatrix m i j = 1 := by
  simp [perfectMatrix_apply, h]

/-- When `i.val + j.val = m`, the `(i, j)`-entry of `perfectMatrix m` is `-1`. -/
theorem perfectMatrix_apply_of_add_eq {m : ℕ} {i j : Fin m} (h : i.val + j.val = m) :
    perfectMatrix m i j = -1 := by
  simp [perfectMatrix_apply, h]

/-- When `m < i.val + j.val`, the `(i, j)`-entry of `perfectMatrix m` is `0`. -/
theorem perfectMatrix_apply_of_lt_add {m : ℕ} {i j : Fin m} (h : m < i.val + j.val) :
    perfectMatrix m i j = 0 := by
  simp [perfectMatrix_apply, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

/-- Row `0` of `perfectMatrix m` is constantly `1`. -/
@[simp]
theorem perfectMatrix_apply_zero_left (m : ℕ) [NeZero m] (j : Fin m) :
    perfectMatrix m 0 j = 1 := by
  simp [perfectMatrix_apply, j.isLt]

/-- Column `0` of `perfectMatrix m` is constantly `1`. -/
@[simp]
theorem perfectMatrix_apply_zero_right (m : ℕ) [NeZero m] (i : Fin m) :
    perfectMatrix m i 0 = 1 := by
  simp [perfectMatrix_apply, i.isLt]

/-- `PaperLib.Matrix.perfectMatrix m` is symmetric. -/
theorem isSymm_perfectMatrix (m : ℕ) : (perfectMatrix m).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [perfectMatrix_apply, add_comm]

/-- Transposition preserves `PaperLib.Matrix.perfectMatrix`. -/
@[simp]
theorem transpose_perfectMatrix (m : ℕ) : (perfectMatrix m)ᵀ = perfectMatrix m :=
  isSymm_perfectMatrix m

/-- Column `0` of `perfectMatrix m` equals the all-ones vector when `1 ≤ m`. -/
theorem perfectMatrix_mulVec_single_zero (m : ℕ) [NeZero m] :
    perfectMatrix m *ᵥ Pi.single (0 : Fin m) 1 = fun _ ↦ (1 : ℝ) := by
  ext i
  simp [mulVec_single]

private lemma perfectMatrix_succ_succ_zero_castSucc (m : ℕ) (k : Fin (m + 1)) :
    perfectMatrix (m + 2) 0 k.castSucc = perfectMatrix (m + 1) 0 k := by
  simp

private lemma perfectMatrix_succ_succ_zero_last (m : ℕ) :
    perfectMatrix (m + 2) 0 (Fin.last (m + 1)) = 1 := by
  simp

private lemma perfectMatrix_succ_succ_one_castSucc (m : ℕ) (k : Fin (m + 1)) :
    perfectMatrix (m + 2) 1 k.castSucc = perfectMatrix (m + 1) 0 k := by
  rw [perfectMatrix_apply_zero_left, perfectMatrix_apply_of_add_lt]
  have hk : k.val < m + 1 := k.isLt
  simp only [Fin.val_one, Fin.val_castSucc]
  omega

private lemma perfectMatrix_succ_succ_one_last (m : ℕ) :
    perfectMatrix (m + 2) 1 (Fin.last (m + 1)) = -1 := by
  apply perfectMatrix_apply_of_add_eq
  simp only [Fin.val_one, Fin.val_last]
  omega

private lemma perfectMatrix_succ_succ_succ_succ_castSucc (m : ℕ) (s : Fin m) (k : Fin (m + 1)) :
    perfectMatrix (m + 2) s.succ.succ k.castSucc = perfectMatrix (m + 1) s.succ k := by
  simp only [perfectMatrix_apply, Fin.val_succ, Fin.val_castSucc]
  have hlt : (s.val + 1 + 1) + k.val < m + 2 ↔ (s.val + 1) + k.val < m + 1 := by omega
  have heq : (s.val + 1 + 1) + k.val = m + 2 ↔ (s.val + 1) + k.val = m + 1 := by omega
  simp [hlt, heq]

private lemma perfectMatrix_succ_succ_succ_succ_last (m : ℕ) (s : Fin m) :
    perfectMatrix (m + 2) s.succ.succ (Fin.last (m + 1)) = 0 := by
  apply perfectMatrix_apply_of_lt_add
  simp only [Fin.val_succ, Fin.val_last]
  omega

end PerfectMatrix

/-! ### 2. Explicit Inverse and Invertibility -/

section PerfectMatrixInv

/-- Explicit inverse `P_m⁻¹` of Hazel Perfect's matrix `perfectMatrix m`, defined inductively on
`m : ℕ`: `0 × 0` for `m = 0`, `[[1]]` for `m = 1`, and for `m + 2`, column `0` is
`[1/2 * col₀(P_{m+1}⁻¹); 1/2]`, column `1` is `[1/2 * col₀(P_{m+1}⁻¹); -1/2]`, and column `t + 2`
is `[col_{t+1}(P_{m+1}⁻¹); 0]`. -/
@[expose]
noncomputable def perfectMatrixInv : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ
  | 0 => Matrix.of fun i _ ↦ Fin.elim0 i
  | 1 => Matrix.of fun _ _ ↦ 1
  | m + 2 =>
    let Q := perfectMatrixInv (m + 1)
    let col0 : Fin (m + 2) → ℝ := Fin.snoc (fun i ↦ (1 / 2 : ℝ) * Q i 0) (1 / 2)
    let col1 : Fin (m + 2) → ℝ := Fin.snoc (fun i ↦ (1 / 2 : ℝ) * Q i 0) (-1 / 2)
    let colRest : Fin m → Fin (m + 2) → ℝ := fun t ↦ Fin.snoc (fun i ↦ Q i t.succ) 0
    Matrix.of fun i j ↦
      Fin.cons (α := fun _ ↦ Fin (m + 2) → ℝ) col0
        (Fin.cons (α := fun _ ↦ Fin (m + 2) → ℝ) col1 colRest) j i

/-- Base equation `m = 0` for `PaperLib.Matrix.perfectMatrixInv`. -/
theorem perfectMatrixInv_zero :
    perfectMatrixInv 0 = Matrix.of fun i _ ↦ Fin.elim0 i :=
  rfl

/-- Base equation `m = 1` for `PaperLib.Matrix.perfectMatrixInv`. -/
theorem perfectMatrixInv_one :
    perfectMatrixInv 1 = Matrix.of fun _ _ ↦ 1 :=
  rfl

/-- Inductive step equation `m + 2` for `PaperLib.Matrix.perfectMatrixInv`. -/
theorem perfectMatrixInv_succ_succ (m : ℕ) :
    perfectMatrixInv (m + 2) =
      Matrix.of fun i j ↦
        Fin.cons (α := fun _ ↦ Fin (m + 2) → ℝ)
          (Fin.snoc (fun r ↦ (1 / 2 : ℝ) * perfectMatrixInv (m + 1) r 0) (1 / 2))
          (Fin.cons (α := fun _ ↦ Fin (m + 2) → ℝ)
            (Fin.snoc (fun r ↦ (1 / 2 : ℝ) * perfectMatrixInv (m + 1) r 0) (-1 / 2))
            (fun t : Fin m ↦ Fin.snoc (fun r ↦ perfectMatrixInv (m + 1) r t.succ) 0)) j i :=
  rfl

/-- Top `m + 1` entries of column `0` of `perfectMatrixInv (m + 2)`. -/
theorem perfectMatrixInv_succ_succ_castSucc_zero (m : ℕ) (i : Fin (m + 1)) :
    perfectMatrixInv (m + 2) i.castSucc 0 = (1 / 2 : ℝ) * perfectMatrixInv (m + 1) i 0 := by
  simp [perfectMatrixInv_succ_succ]

/-- Bottom entry of column `0` of `perfectMatrixInv (m + 2)`. -/
@[simp]
theorem perfectMatrixInv_succ_succ_last_zero (m : ℕ) :
    perfectMatrixInv (m + 2) (Fin.last (m + 1)) 0 = (1 / 2 : ℝ) := by
  simp [perfectMatrixInv_succ_succ]

/-- Top `m + 1` entries of column `1` of `perfectMatrixInv (m + 2)`. -/
theorem perfectMatrixInv_succ_succ_castSucc_one (m : ℕ) (i : Fin (m + 1)) :
    perfectMatrixInv (m + 2) i.castSucc 1 = (1 / 2 : ℝ) * perfectMatrixInv (m + 1) i 0 := by
  simp [perfectMatrixInv_succ_succ]

/-- Bottom entry of column `1` of `perfectMatrixInv (m + 2)`. -/
@[simp]
theorem perfectMatrixInv_succ_succ_last_one (m : ℕ) :
    perfectMatrixInv (m + 2) (Fin.last (m + 1)) 1 = (-1 / 2 : ℝ) := by
  simp [perfectMatrixInv_succ_succ]

/-- Top `m + 1` entries of column `t + 2` of `perfectMatrixInv (m + 2)`. -/
theorem perfectMatrixInv_succ_succ_castSucc_succ_succ (m : ℕ) (i : Fin (m + 1)) (t : Fin m) :
    perfectMatrixInv (m + 2) i.castSucc t.succ.succ = perfectMatrixInv (m + 1) i t.succ := by
  simp [perfectMatrixInv_succ_succ]

/-- Bottom entry of column `t + 2` of `perfectMatrixInv (m + 2)`. -/
@[simp]
theorem perfectMatrixInv_succ_succ_last_succ_succ (m : ℕ) (t : Fin m) :
    perfectMatrixInv (m + 2) (Fin.last (m + 1)) t.succ.succ = 0 := by
  simp [perfectMatrixInv_succ_succ]

/-- Closed-form entry formula for `PaperLib.Matrix.perfectMatrixInv m`. -/
@[grind =]
theorem perfectMatrixInv_apply (m : ℕ) (i j : Fin m) :
    perfectMatrixInv m i j =
      if i.val + j.val < m then (2 : ℝ)⁻¹ ^ (m + 1 - max i.val 1 - max j.val 1)
      else if i.val + j.val = m then (-1 / 2 : ℝ)
      else 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      fin_cases i; fin_cases j
      simp [perfectMatrixInv_one]
    | succ m =>
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      -- Step 1: Bottom row `i = m + 1`.
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [perfectMatrixInv_succ_succ_last_zero]
          have hlt : m + 1 + 0 < m + 2 := by omega
          simp [hlt]
        · refine Fin.cases ?_ (fun t ↦ ?_) j'
          · rw [Fin.succ_zero_eq_one, perfectMatrixInv_succ_succ_last_one]
            simp
          · rw [perfectMatrixInv_succ_succ_last_succ_succ]
            simp
      -- Step 2: Top `m + 1` rows `i = i'.castSucc`.
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [perfectMatrixInv_succ_succ_castSucc_zero, ih i' 0]
          have hi : i'.val < m + 1 := i'.isLt
          have hlt1 : i'.val + (0 : Fin (m + 1)).val < m + 1 := by simpa using hi
          have hlt2 : i'.castSucc.val + (0 : Fin (m + 2)).val < m + 2 := by
            simp only [Fin.val_castSucc, Fin.val_zero]; omega
          have hexp :
              (m + 1 + 1 - max i'.val 1 - max (0 : Fin (m + 1)).val 1) + 1 =
                m + 2 + 1 - max i'.castSucc.val 1 - max (0 : Fin (m + 2)).val 1 := by
            simp only [Fin.val_zero, Fin.val_castSucc]; omega
          simp only [hlt1, hlt2, ↓reduceIte, one_div, ← pow_succ', hexp]
        · refine Fin.cases ?_ (fun t ↦ ?_) j'
          · rw [Fin.succ_zero_eq_one, perfectMatrixInv_succ_succ_castSucc_one, ih i' 0]
            have hi : i'.val < m + 1 := i'.isLt
            have hlt1 : i'.val + (0 : Fin (m + 1)).val < m + 1 := by simpa using hi
            have h1v : (1 : Fin (m + 2)).val = 1 := by simp
            have hlt2 : i'.castSucc.val + (1 : Fin (m + 2)).val < m + 2 := by
              simp only [Fin.val_castSucc, h1v]; omega
            have hexp :
                (m + 1 + 1 - max i'.val 1 - max (0 : Fin (m + 1)).val 1) + 1 =
                  m + 2 + 1 - max i'.castSucc.val 1 - max (1 : Fin (m + 2)).val 1 := by
              simp only [Fin.val_zero, Fin.val_castSucc, h1v]; omega
            simp only [hlt1, hlt2, ↓reduceIte, one_div, ← pow_succ', hexp]
          · rw [perfectMatrixInv_succ_succ_castSucc_succ_succ, ih i' t.succ]
            simp only [Fin.val_castSucc, Fin.val_succ]
            have hlt : i'.val + (t.val + 1 + 1) < m + 2 ↔ i'.val + (t.val + 1) < m + 1 := by omega
            have heq : i'.val + (t.val + 1 + 1) = m + 2 ↔ i'.val + (t.val + 1) = m + 1 := by omega
            have hexp :
                m + 2 + 1 - max i'.val 1 - max (t.val + 1 + 1) 1 =
                  m + 1 + 1 - max i'.val 1 - max (t.val + 1) 1 := by
              omega
            simp only [hlt, heq, hexp]

/-- `PaperLib.Matrix.perfectMatrixInv m` is symmetric. -/
theorem isSymm_perfectMatrixInv (m : ℕ) : (perfectMatrixInv m).IsSymm :=
  IsSymm.ext fun i j ↦ by
    simp only [perfectMatrixInv_apply, add_comm j.val i.val]
    split_ifs
    · congr 1; omega
    · rfl
    · rfl

/-- Transposition preserves `PaperLib.Matrix.perfectMatrixInv`. -/
@[simp]
theorem transpose_perfectMatrixInv (m : ℕ) : (perfectMatrixInv m)ᵀ = perfectMatrixInv m :=
  isSymm_perfectMatrixInv m

private lemma sum_perfectMatrix_mul_half_perfectMatrixInv (m : ℕ) (a : Fin (m + 1)) :
    (∑ k : Fin (m + 1),
      perfectMatrix (m + 1) a k * ((1 / 2 : ℝ) * perfectMatrixInv (m + 1) k 0)) =
      (1 / 2 : ℝ) * (perfectMatrix (m + 1) * perfectMatrixInv (m + 1)) a 0 := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Left-inverse verification `perfectMatrix m * perfectMatrixInv m = 1` for all `m : ℕ`. -/
@[simp]
theorem perfectMatrix_mul_perfectMatrixInv (m : ℕ) :
    perfectMatrix m * perfectMatrixInv m = 1 := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, perfectMatrixInv_one]
    | succ m =>
      have hrow_col (a b : Fin (m + 1)) :
          (∑ k : Fin (m + 1), perfectMatrix (m + 1) a k * perfectMatrixInv (m + 1) k b) =
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) a b :=
        congr_fun₂ ih a b
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      -- Step 1: Row `0` against columns `0`, `1`, and `t + 2`.
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp_rw [perfectMatrix_succ_succ_zero_castSucc, perfectMatrixInv_succ_succ_castSucc_zero,
            perfectMatrix_succ_succ_zero_last, perfectMatrixInv_succ_succ_last_zero]
          rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih, Matrix.one_apply_eq,
            Matrix.one_apply_eq]
          norm_num
        · refine Fin.cases ?_ (fun t ↦ ?_) j'
          · rw [Fin.succ_zero_eq_one]
            simp_rw [perfectMatrix_succ_succ_zero_castSucc,
              perfectMatrixInv_succ_succ_castSucc_one, perfectMatrix_succ_succ_zero_last,
              perfectMatrixInv_succ_succ_last_one]
            rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by simp : (0 : Fin (m + 2)) ≠ 1)]
            norm_num
          · simp_rw [perfectMatrix_succ_succ_zero_castSucc,
              perfectMatrixInv_succ_succ_castSucc_succ_succ, perfectMatrix_succ_succ_zero_last,
              perfectMatrixInv_succ_succ_last_succ_succ]
            rw [hrow_col 0 t.succ, Matrix.one_apply_ne (Fin.succ_ne_zero t).symm,
              Matrix.one_apply_ne (Fin.succ_ne_zero t.succ).symm]
            ring
      · refine Fin.cases ?_ (fun s ↦ ?_) i'
        -- Step 2: Row `1` against columns `0`, `1`, and `t + 2`.
        · rw [Fin.succ_zero_eq_one]
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp_rw [perfectMatrix_succ_succ_one_castSucc,
              perfectMatrixInv_succ_succ_castSucc_zero, perfectMatrix_succ_succ_one_last,
              perfectMatrixInv_succ_succ_last_zero]
            rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by simp : (1 : Fin (m + 2)) ≠ 0)]
            norm_num
          · refine Fin.cases ?_ (fun t ↦ ?_) j'
            · rw [Fin.succ_zero_eq_one]
              simp_rw [perfectMatrix_succ_succ_one_castSucc,
                perfectMatrixInv_succ_succ_castSucc_one, perfectMatrix_succ_succ_one_last,
                perfectMatrixInv_succ_succ_last_one]
              rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih, Matrix.one_apply_eq,
                Matrix.one_apply_eq]
              norm_num
            · simp_rw [perfectMatrix_succ_succ_one_castSucc,
                perfectMatrixInv_succ_succ_castSucc_succ_succ, perfectMatrix_succ_succ_one_last,
                perfectMatrixInv_succ_succ_last_succ_succ]
              rw [hrow_col 0 t.succ, Matrix.one_apply_ne (Fin.succ_ne_zero t).symm,
                Matrix.one_apply_ne (fun h ↦ by simp [Fin.ext_iff] at h)]
              ring
        -- Step 3: Row `s + 2` against columns `0`, `1`, and `t + 2`.
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc,
              perfectMatrixInv_succ_succ_castSucc_zero,
              perfectMatrix_succ_succ_succ_succ_last, perfectMatrixInv_succ_succ_last_zero]
            rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih,
              Matrix.one_apply_ne (Fin.succ_ne_zero s),
              Matrix.one_apply_ne (Fin.succ_ne_zero s.succ)]
            ring
          · refine Fin.cases ?_ (fun t ↦ ?_) j'
            · rw [Fin.succ_zero_eq_one]
              simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc,
                perfectMatrixInv_succ_succ_castSucc_one,
                perfectMatrix_succ_succ_succ_succ_last, perfectMatrixInv_succ_succ_last_one]
              rw [sum_perfectMatrix_mul_half_perfectMatrixInv, ih,
                Matrix.one_apply_ne (Fin.succ_ne_zero s),
                Matrix.one_apply_ne (fun h ↦ by simp [Fin.ext_iff] at h)]
              ring
            · simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc,
                perfectMatrixInv_succ_succ_castSucc_succ_succ,
                perfectMatrix_succ_succ_succ_succ_last,
                perfectMatrixInv_succ_succ_last_succ_succ]
              rw [hrow_col s.succ t.succ]
              by_cases hst : s = t
              · subst hst; simp
              · have hne1 : s.succ ≠ t.succ := (Fin.succ_injective _).ne hst
                have hne2 : s.succ.succ ≠ t.succ.succ := (Fin.succ_injective _).ne hne1
                simp [Matrix.one_apply_ne hne1, Matrix.one_apply_ne hne2]

/-- Right-inverse verification `perfectMatrixInv m * perfectMatrix m = 1` for all `m : ℕ`. -/
@[simp]
theorem perfectMatrixInv_mul_perfectMatrix (m : ℕ) :
    perfectMatrixInv m * perfectMatrix m = 1 := by
  have ht := congrArg Matrix.transpose (perfectMatrix_mul_perfectMatrixInv m)
  simpa only [Matrix.transpose_mul, transpose_perfectMatrix, transpose_perfectMatrixInv,
    Matrix.transpose_one] using ht

/-- `PaperLib.Matrix.perfectMatrix m` has unit determinant for all `m : ℕ`. -/
theorem isUnit_det_perfectMatrix (m : ℕ) : IsUnit (perfectMatrix m).det :=
  Matrix.isUnit_det_of_right_inverse (perfectMatrix_mul_perfectMatrixInv m)

/-- `PaperLib.Matrix.perfectMatrix m` is a unit in `Matrix (Fin m) (Fin m) ℝ` for all `m : ℕ`. -/
theorem isUnit_perfectMatrix (m : ℕ) : IsUnit (perfectMatrix m) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_perfectMatrix m)

/-- The matrix inverse `(perfectMatrix m)⁻¹` coincides with `perfectMatrixInv m`. -/
@[simp]
theorem inv_perfectMatrix (m : ℕ) : (perfectMatrix m)⁻¹ = perfectMatrixInv m :=
  Matrix.inv_eq_right_inv (perfectMatrix_mul_perfectMatrixInv m)

/-- Multiplying the all-ones vector by `perfectMatrixInv m` yields the zeroth basis vector when
`1 ≤ m`. -/
theorem perfectMatrixInv_mulVec_const_one (m : ℕ) [NeZero m] :
    perfectMatrixInv m *ᵥ (fun _ ↦ (1 : ℝ)) = Pi.single (0 : Fin m) 1 := by
  calc
    perfectMatrixInv m *ᵥ (fun _ ↦ (1 : ℝ))
        = perfectMatrixInv m *ᵥ (perfectMatrix m *ᵥ Pi.single (0 : Fin m) 1) := by
          rw [perfectMatrix_mulVec_single_zero]
    _ = (perfectMatrixInv m * perfectMatrix m) *ᵥ Pi.single (0 : Fin m) 1 := by
          rw [Matrix.mulVec_mulVec]
    _ = Pi.single (0 : Fin m) 1 := by
          rw [perfectMatrixInv_mul_perfectMatrix, Matrix.one_mulVec]

end PerfectMatrixInv

/-! ### 3. Spectral Realization, Row Sums, Diagonal Bounds, and Positivity -/

section Realization

private lemma mul_diagonal_mul_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin m → ℝ) (i j : Fin m) :
    (A * diagonal d * B) i j = ∑ k : Fin m, A i k * d k * B k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]

/-- Characteristic polynomial of `perfectMatrix m * diagonal d * perfectMatrixInv m` equals
`∏ i, (X - C (d i))`. -/
theorem charpoly_perfectMatrix_mul_diagonal_mul_perfectMatrixInv
    (m : ℕ) (d : Fin m → ℝ) :
    (perfectMatrix m * diagonal d * perfectMatrixInv m).charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (d i)) := by
  have hmul :
      (perfectMatrix m * diagonal d * perfectMatrixInv m) * perfectMatrix m =
        perfectMatrix m * diagonal d := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, perfectMatrixInv_mul_perfectMatrix, Matrix.mul_one]
  have hdet : (perfectMatrix m).det ≠ 0 := (isUnit_det_perfectMatrix m).ne_zero
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet hmul]
  simp [Matrix.charpoly, Matrix.det_diagonal]

/-- Every row sum of `perfectMatrix m * diagonal d * perfectMatrixInv m` equals `d 0` when
`1 ≤ m`. -/
theorem rowSum_perfectMatrix_mul_diagonal_mul_perfectMatrixInv
    {m : ℕ} [NeZero m] (d : Fin m → ℝ) (i : Fin m) :
    ∑ j : Fin m, (perfectMatrix m * diagonal d * perfectMatrixInv m) i j = d 0 := by
  have hmulVec :
      (perfectMatrix m * diagonal d * perfectMatrixInv m) *ᵥ (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ d 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      perfectMatrixInv_mulVec_const_one, diagonal_mulVec_single, mulVec_single]
    ext k
    simp
  have hi := congr_fun hmulVec i
  simpa [Matrix.mulVec, dotProduct] using hi

/-! #### Recursive `(m + 2)`-block identities for the realization matrix -/

section Recurrence

variable (m : ℕ) (d : Fin (m + 2) → ℝ)

private lemma mul_sum_half_init {a b : Fin (m + 1)} :
    (∑ k : Fin (m + 1),
      perfectMatrix (m + 1) a k * d k.castSucc * ((1 / 2 : ℝ) * perfectMatrixInv (m + 1) k b)) =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) a b := by
  rw [mul_diagonal_mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.init]; ring

/-- `(0, 0)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_zero :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 0 0 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 0 +
        (1 / 2 : ℝ) * d (Fin.last (m + 1)) := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_zero_castSucc, perfectMatrixInv_succ_succ_castSucc_zero,
    perfectMatrix_succ_succ_zero_last, perfectMatrixInv_succ_succ_last_zero]
  rw [mul_sum_half_init]
  ring

/-- `(1, 1)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_one :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 1 1 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 0 +
        (1 / 2 : ℝ) * d (Fin.last (m + 1)) := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_one_castSucc, perfectMatrixInv_succ_succ_castSucc_one,
    perfectMatrix_succ_succ_one_last, perfectMatrixInv_succ_succ_last_one]
  rw [mul_sum_half_init]
  ring

/-- `(0, 1)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_one :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 0 1 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 0 -
        (1 / 2 : ℝ) * d (Fin.last (m + 1)) := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_zero_castSucc, perfectMatrixInv_succ_succ_castSucc_one,
    perfectMatrix_succ_succ_zero_last, perfectMatrixInv_succ_succ_last_one]
  rw [mul_sum_half_init]
  ring

/-- `(1, 0)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_zero :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 1 0 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 0 -
        (1 / 2 : ℝ) * d (Fin.last (m + 1)) := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_one_castSucc, perfectMatrixInv_succ_succ_castSucc_zero,
    perfectMatrix_succ_succ_one_last, perfectMatrixInv_succ_succ_last_zero]
  rw [mul_sum_half_init]
  ring

/-- `(0, t + 2)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_succ_succ (t : Fin m) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 0 t.succ.succ =
      (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 t.succ := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc, mul_diagonal_mul_apply]
  simp_rw [perfectMatrix_succ_succ_zero_castSucc, perfectMatrixInv_succ_succ_castSucc_succ_succ,
    perfectMatrix_succ_succ_zero_last, perfectMatrixInv_succ_succ_last_succ_succ, Fin.init]
  ring

/-- `(1, t + 2)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_succ_succ (t : Fin m) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) 1 t.succ.succ =
      (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) 0 t.succ := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc, mul_diagonal_mul_apply]
  simp_rw [perfectMatrix_succ_succ_one_castSucc, perfectMatrixInv_succ_succ_castSucc_succ_succ,
    perfectMatrix_succ_succ_one_last, perfectMatrixInv_succ_succ_last_succ_succ, Fin.init]
  ring

/-- `(s + 2, 0)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_zero (s : Fin m) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) s.succ.succ 0 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) s.succ 0 := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc, perfectMatrixInv_succ_succ_castSucc_zero,
    perfectMatrix_succ_succ_succ_succ_last, perfectMatrixInv_succ_succ_last_zero]
  rw [mul_sum_half_init]
  ring

/-- `(s + 2, 1)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_one (s : Fin m) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) s.succ.succ 1 =
      (1 / 2 : ℝ) *
        (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1)) s.succ 0 := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc]
  simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc, perfectMatrixInv_succ_succ_castSucc_one,
    perfectMatrix_succ_succ_succ_succ_last, perfectMatrixInv_succ_succ_last_one]
  rw [mul_sum_half_init]
  ring

/-- `(s + 2, t + 2)`-entry recurrence for the `(m + 2)`-dimensional realization matrix. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_succ_succ
    (s t : Fin m) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) s.succ.succ t.succ.succ =
      (perfectMatrix (m + 1) * diagonal (Fin.init d) * perfectMatrixInv (m + 1))
        s.succ t.succ := by
  rw [mul_diagonal_mul_apply, Fin.sum_univ_castSucc, mul_diagonal_mul_apply]
  simp_rw [perfectMatrix_succ_succ_succ_succ_castSucc,
    perfectMatrixInv_succ_succ_castSucc_succ_succ,
    perfectMatrix_succ_succ_succ_succ_last,
    perfectMatrixInv_succ_succ_last_succ_succ, Fin.init]
  ring

end Recurrence

/-- For `2 ≤ m`, the zeroth and first diagonal entries of
`perfectMatrix m * diagonal d * perfectMatrixInv m` coincide. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_zero_eq_one
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) (d : Fin m → ℝ) :
    (perfectMatrix m * diagonal d * perfectMatrixInv m) 0 0 =
      (perfectMatrix m * diagonal d * perfectMatrixInv m) 1 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_zero,
    perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_one]

/-- Convex-combination weight of eigenvalue `d k` in the `(j, j)` diagonal entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m`: it equals
`(2 : ℝ)⁻¹ ^ (m + 1 - max j.val 1 - max k.val 1)` when `j.val + k.val ≤ m` and `0` otherwise. -/
@[expose]
noncomputable def perfectDiagWeight (m : ℕ) (j k : Fin m) : ℝ :=
  if j.val + k.val ≤ m then (2 : ℝ)⁻¹ ^ (m + 1 - max j.val 1 - max k.val 1) else 0

/-- Entrywise formula for `PaperLib.Matrix.perfectDiagWeight`. -/
@[grind =]
theorem perfectDiagWeight_apply (m : ℕ) (j k : Fin m) :
    perfectDiagWeight m j k =
      if j.val + k.val ≤ m then (2 : ℝ)⁻¹ ^ (m + 1 - max j.val 1 - max k.val 1) else 0 :=
  rfl

/-- Every diagonal weight `perfectDiagWeight m j k` is nonnegative. -/
theorem perfectDiagWeight_nonneg (m : ℕ) (j k : Fin m) : 0 ≤ perfectDiagWeight m j k := by
  simp only [perfectDiagWeight_apply]
  split_ifs <;> positivity

/-- The weight on the leading eigenvalue `d 0` in every diagonal entry `M j j` is strictly
positive (`1 ≤ m`). -/
theorem perfectDiagWeight_zero_pos (m : ℕ) [NeZero m] (j : Fin m) :
    0 < perfectDiagWeight m j 0 := by
  simp [perfectDiagWeight_apply, le_of_lt j.isLt]

/-- Diagonal weights vanish when `m < j.val + k.val`. -/
theorem perfectDiagWeight_eq_zero_of_lt_add {m : ℕ} {j k : Fin m} (h : m < j.val + k.val) :
    perfectDiagWeight m j k = 0 := by
  simp [perfectDiagWeight_apply, Nat.not_le_of_gt h]

/-- `perfectDiagWeight m j k` is strictly positive if and only if `j.val + k.val ≤ m`. -/
theorem perfectDiagWeight_pos_iff (m : ℕ) (j k : Fin m) :
    0 < perfectDiagWeight m j k ↔ j.val + k.val ≤ m := by
  rw [perfectDiagWeight_apply]
  split_ifs with h
  · exact iff_of_true (by positivity) h
  · exact iff_of_false (lt_irrefl 0) h

/-- `perfectDiagWeight m j k` vanishes if and only if `m < j.val + k.val`. -/
theorem perfectDiagWeight_eq_zero_iff (m : ℕ) (j k : Fin m) :
    perfectDiagWeight m j k = 0 ↔ m < j.val + k.val := by
  rw [perfectDiagWeight_apply]
  split_ifs with h
  · exact iff_of_false (ne_of_gt (by positivity)) (Nat.not_lt.mpr h)
  · exact iff_of_true rfl (Nat.lt_of_not_ge h)

/-- Each diagonal entry `M j j` is a weighted sum of `d k` with weights
`perfectDiagWeight m j k`. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum
    (m : ℕ) (d : Fin m → ℝ) (j : Fin m) :
    (perfectMatrix m * diagonal d * perfectMatrixInv m) j j =
      ∑ k : Fin m, perfectDiagWeight m j k * d k := by
  rw [mul_diagonal_mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw : perfectMatrix m j k * perfectMatrixInv m k j = perfectDiagWeight m j k := by
    rw [perfectMatrix_apply, perfectMatrixInv_apply, perfectDiagWeight_apply]
    rcases lt_trichotomy (j.val + k.val) m with hlt | heq | hgt
    · have hkj : k.val + j.val < m := by omega
      have hle : j.val + k.val ≤ m := Nat.le_of_lt hlt
      simp only [hlt, ↓reduceIte, hkj, hle]
      rw [one_mul, Nat.sub_right_comm]
    · have : j.val < m := j.isLt
      have : k.val < m := k.isLt
      have hkj_eq : k.val + j.val = m := by omega
      have hexp : m + 1 - max j.val 1 - max k.val 1 = 1 := by omega
      simp only [heq, hkj_eq, ↓reduceIte, hexp, pow_one]
      norm_num
    · have hkj_lt : ¬ (k.val + j.val < m) := by omega
      have hkj_eq : k.val + j.val ≠ m := by omega
      have hj_lt : ¬ (j.val + k.val < m) := by omega
      have hj_eq : j.val + k.val ≠ m := by omega
      have hle : ¬ (j.val + k.val ≤ m) := by omega
      simp [hj_lt, hj_eq, hkj_lt, hkj_eq, hle]
  calc
    perfectMatrix m j k * d k * perfectMatrixInv m k j
        = (perfectMatrix m j k * perfectMatrixInv m k j) * d k := by ring
    _ = perfectDiagWeight m j k * d k := by rw [hw]

/-- The diagonal weights `perfectDiagWeight m j k` sum to `1`. -/
@[simp]
theorem sum_perfectDiagWeight (m : ℕ) (j : Fin m) :
    ∑ k : Fin m, perfectDiagWeight m j k = 1 := by
  have hdiag : (perfectMatrix m * diagonal (fun _ : Fin m ↦ (1 : ℝ)) * perfectMatrixInv m) j j =
      1 := by
    simp [diagonal_one]
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum] at hdiag
  simpa using hdiag

/-- Explicit formula for the `(0, 0)`-diagonal entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m`. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_zero_eq
    (m : ℕ) [NeZero m] (d : Fin m → ℝ) :
    (perfectMatrix m * diagonal d * perfectMatrixInv m) 0 0 =
      ∑ k : Fin m,
        (if k.val = 0 then (2 : ℝ)⁻¹ ^ (m - 1) else (2 : ℝ)⁻¹ ^ (m - k.val)) * d k := by
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw : perfectDiagWeight m 0 k =
      if k.val = 0 then (2 : ℝ)⁻¹ ^ (m - 1) else (2 : ℝ)⁻¹ ^ (m - k.val) := by
    rw [perfectDiagWeight_apply]
    simp only [Fin.val_zero, zero_add, k.isLt.le, ↓reduceIte, max_eq_right (Nat.zero_le 1)]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · have hexp : m - max k.val 1 = m - k.val := by omega
      simp [hk0, hexp]
  rw [hw]

/-- Explicit formula for the last diagonal entry of the `(m + 2)`-dimensional realization matrix:
it is the arithmetic mean `(d 0 + d 1) / 2`. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_last_eq
    (m : ℕ) (d : Fin (m + 2) → ℝ) :
    (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2))
        (Fin.last (m + 1)) (Fin.last (m + 1)) =
      (1 / 2 : ℝ) * d 0 + (1 / 2 : ℝ) * d 1 := by
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  have h0 : perfectDiagWeight (m + 2) (Fin.last (m + 1)) 0 = 1 / 2 := by
    have hle : (Fin.last (m + 1) : Fin (m + 2)).val + (0 : Fin (m + 2)).val ≤ m + 2 := by
      simp
    simp only [perfectDiagWeight_apply, hle, ↓reduceIte]
    have hexp : m + 2 + 1 - max (Fin.last (m + 1) : Fin (m + 2)).val 1 -
        max (0 : Fin (m + 2)).val 1 = 1 := by
      simp only [Fin.val_last, Fin.val_zero]; omega
    rw [hexp, pow_one, one_div]
  have h1 : perfectDiagWeight (m + 2) (Fin.last (m + 1)) (Fin.succ 0) = 1 / 2 := by
    have hle : (Fin.last (m + 1) : Fin (m + 2)).val + (Fin.succ 0 : Fin (m + 2)).val ≤ m + 2 := by
      simp
    simp only [perfectDiagWeight_apply, hle, ↓reduceIte]
    have hexp : m + 2 + 1 - max (Fin.last (m + 1) : Fin (m + 2)).val 1 -
        max (Fin.succ 0 : Fin (m + 2)).val 1 = 1 := by
      simp only [Fin.val_last, Fin.val_succ, Fin.val_zero]; omega
    rw [hexp, pow_one, one_div]
  have hrest : ∑ t : Fin m, perfectDiagWeight (m + 2) (Fin.last (m + 1)) t.succ.succ *
      d t.succ.succ = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [perfectDiagWeight_eq_zero_of_lt_add, zero_mul]
    simp only [Fin.val_last, Fin.val_succ]; omega
  rw [h0, h1, hrest, add_zero, Fin.succ_zero_eq_one]

/-- Nonstrict diagonal lower bound: if `∀ i, c ≤ d i`, then every diagonal entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m` is at least `c`. -/
theorem le_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag
    {m : ℕ} {d : Fin m → ℝ} {c : ℝ} (hc : ∀ i, c ≤ d i) (j : Fin m) :
    c ≤ (perfectMatrix m * diagonal d * perfectMatrixInv m) j j := by
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum]
  have hsum : c = ∑ k : Fin m, perfectDiagWeight m j k * c := by
    rw [← Finset.sum_mul, sum_perfectDiagWeight, one_mul]
  rw [hsum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hc k) (perfectDiagWeight_nonneg m j k)

/-- Strict diagonal lower bound: if `c < d 0` and `∀ i, c ≤ d i`, then every diagonal entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m` is strictly greater than `c` (`1 ≤ m`). -/
theorem lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag
    {m : ℕ} [NeZero m] {d : Fin m → ℝ} {c : ℝ}
    (hc0 : c < d 0) (hc : ∀ i, c ≤ d i) (j : Fin m) :
    c < (perfectMatrix m * diagonal d * perfectMatrixInv m) j j := by
  rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag_eq_sum]
  have hsum : c = ∑ k : Fin m, perfectDiagWeight m j k * c := by
    rw [← Finset.sum_mul, sum_perfectDiagWeight, one_mul]
  rw [hsum]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hc k) (perfectDiagWeight_nonneg m j k)
  · exact mul_lt_mul_of_pos_left hc0 (perfectDiagWeight_zero_pos m j)

/-- For `2 ≤ m`, if `d` is antitone with `d 1 < d 0`, then every diagonal entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m` strictly exceeds the smallest eigenvalue
`d ⟨m - 1, _⟩`. -/
theorem last_lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : Fin m → ℝ}
    (hd : Antitone d) (hd01 : d 1 < d 0) (j : Fin m) :
    d ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ <
      (perfectMatrix m * diagonal d * perfectMatrixInv m) j j := by
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  have h1le : (1 : Fin m) ≤ lastIdx := by
    change (1 : Fin m).val ≤ m - 1
    have h1v : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt hm
    omega
  have hc0 : d lastIdx < d 0 := lt_of_le_of_lt (hd h1le) hd01
  have hc : ∀ i, d lastIdx ≤ d i := fun i ↦ hd (by change i.val ≤ m - 1; omega)
  exact lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag hc0 hc j

private lemma perfectMatrix_realization_nonneg_aux :
    ∀ (m : ℕ) (d : Fin m → ℝ), Antitone d → (∀ i, 0 ≤ d i) →
      ∀ i j, 0 ≤ (perfectMatrix m * diagonal d * perfectMatrixInv m) i j
  | 0, _, _, _, i, _ => Fin.elim0 i
  | 1, d, _, hd0, i, j => by
    fin_cases i; fin_cases j
    simpa [mul_diagonal_mul_apply, perfectMatrixInv_one] using hd0 0
  | m + 2, d, hd, hd0, i, j => by
    -- Step 1: Apply the inductive hypothesis to `Fin.init d` and bound `d (last)` by `M'(0, 0)`.
    let d0 := Fin.init d
    have hd_init : Antitone d0 := fun a b hab ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hd0_init : ∀ k, 0 ≤ d0 k := fun k ↦ hd0 k.castSucc
    have ih := perfectMatrix_realization_nonneg_aux (m + 1) d0 hd_init hd0_init
    have hdiag_ge : d (Fin.last (m + 1)) ≤
        (perfectMatrix (m + 1) * diagonal d0 * perfectMatrixInv (m + 1)) 0 0 :=
      le_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag
        (fun k ↦ hd (Fin.le_last k.castSucc)) 0
    have hlast_nonneg : 0 ≤ d (Fin.last (m + 1)) := hd0 (Fin.last (m + 1))
    -- Step 2: Check all nine blocks of the `(m + 2)`-recurrence.
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_zero]
      linarith [ih 0 0]
    · refine Fin.cases ?_ (fun t ↦ ?_) j'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_one]
        linarith
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_succ_succ]
        exact ih 0 t.succ
    · refine Fin.cases ?_ (fun s ↦ ?_) i'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_zero]
        linarith
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_zero]
        exact mul_nonneg (by norm_num) (ih s.succ 0)
    · refine Fin.cases ?_ (fun s ↦ ?_) i' <;> refine Fin.cases ?_ (fun t ↦ ?_) j'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_one]
        linarith [ih 0 0]
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_succ_succ]
        exact ih 0 t.succ
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_one]
        exact mul_nonneg (by norm_num) (ih s.succ 0)
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_succ_succ]
        exact ih s.succ t.succ

/-- Entrywise nonnegativity: if `d : Fin m → ℝ` is antitone and nonnegative, then every entry of
`perfectMatrix m * diagonal d * perfectMatrixInv m` is nonnegative. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_nonneg
    {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) (i j : Fin m) :
    0 ≤ (perfectMatrix m * diagonal d * perfectMatrixInv m) i j :=
  perfectMatrix_realization_nonneg_aux m d hd hd0 i j

private lemma perfectMatrix_realization_pos_succ_succ_aux :
    ∀ (m : ℕ) (d : Fin (m + 2) → ℝ), Antitone d → d 1 < d 0 → (∀ i, 0 ≤ d i) →
      ∀ i j, 0 < (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) i j
  | 0, d, _, hd01, hd0, i, j => by
    -- Base case `m + 2 = 2`: all four entries are `(d 0 ± d 1) / 2 > 0`.
    have h0 : 0 ≤ d 1 := hd0 1
    have hd_init : (perfectMatrix 1 * diagonal (Fin.init d) * perfectMatrixInv 1) 0 0 = d 0 := by
      simp [mul_diagonal_mul_apply, perfectMatrixInv_one, Fin.init]
    have h00 : 0 < (perfectMatrix 2 * diagonal d * perfectMatrixInv 2) 0 0 := by
      rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_zero, hd_init,
        show Fin.last 1 = (1 : Fin 2) from rfl]
      linarith
    have h01 : 0 < (perfectMatrix 2 * diagonal d * perfectMatrixInv 2) 0 1 := by
      rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_one, hd_init,
        show Fin.last 1 = (1 : Fin 2) from rfl]
      linarith
    have h10 : 0 < (perfectMatrix 2 * diagonal d * perfectMatrixInv 2) 1 0 := by
      rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_zero, hd_init,
        show Fin.last 1 = (1 : Fin 2) from rfl]
      linarith
    have h11 : 0 < (perfectMatrix 2 * diagonal d * perfectMatrixInv 2) 1 1 := by
      rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_one, hd_init,
        show Fin.last 1 = (1 : Fin 2) from rfl]
      linarith
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  | m + 1, d, hd, hd01, hd0, i, j => by
    -- Step 1: Apply the inductive hypothesis to `Fin.init d` and strictly bound `d (last)`.
    let d0 := Fin.init d
    have hd_init : Antitone d0 := fun a b hab ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hd01_init : d0 1 < d0 0 := by
      have h1_cast : (1 : Fin (m + 2)).castSucc = (1 : Fin (m + 3)) := Fin.ext (by simp)
      have h0_cast : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
      simpa [d0, Fin.init, h1_cast, h0_cast] using hd01
    have hd0_init : ∀ k, 0 ≤ d0 k := fun k ↦ hd0 k.castSucc
    have ih := perfectMatrix_realization_pos_succ_succ_aux m d0 hd_init hd01_init hd0_init
    have hc0 : d (Fin.last (m + 2)) < d0 0 :=
      lt_of_le_of_lt (hd (by change (1 : Fin (m + 3)).val ≤ (Fin.last (m + 2)).val; simp)) hd01
    have hc : ∀ k, d (Fin.last (m + 2)) ≤ d0 k := fun k ↦ hd (Fin.le_last k.castSucc)
    have hdiag_gt : d (Fin.last (m + 2)) <
        (perfectMatrix (m + 2) * diagonal d0 * perfectMatrixInv (m + 2)) 0 0 :=
      lt_perfectMatrix_mul_diagonal_mul_perfectMatrixInv_diag hc0 hc 0
    have hlast_nonneg : 0 ≤ d (Fin.last (m + 2)) := hd0 (Fin.last (m + 2))
    -- Step 2: Check strict positivity across all nine blocks of the `(m + 3)`-recurrence.
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_zero]
      linarith [ih 0 0]
    · refine Fin.cases ?_ (fun t ↦ ?_) j'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_one]
        linarith
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_zero_succ_succ]
        exact ih 0 t.succ
    · refine Fin.cases ?_ (fun s ↦ ?_) i'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_zero]
        linarith
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_zero]
        exact mul_pos (by norm_num) (ih s.succ 0)
    · refine Fin.cases ?_ (fun s ↦ ?_) i' <;> refine Fin.cases ?_ (fun t ↦ ?_) j'
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_one]
        linarith [ih 0 0]
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_one_succ_succ]
        exact ih 0 t.succ
      · rw [Fin.succ_zero_eq_one,
          perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_one]
        exact mul_pos (by norm_num) (ih s.succ 0)
      · rw [perfectMatrix_mul_diagonal_mul_perfectMatrixInv_succ_succ_succ_succ_succ_succ]
        exact ih s.succ t.succ

/-- Hazel Perfect's strict entrywise positivity theorem for `Fin (m + 2)`: if `d : Fin (m + 2) → ℝ`
is antitone, nonnegative, and satisfies `d 1 < d 0`, then
`perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)` is strictly entrywise positive. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_succ_succ
    {m : ℕ} {d : Fin (m + 2) → ℝ} (hd : Antitone d) (hd01 : d 1 < d 0)
    (hd0 : ∀ i, 0 ≤ d i) (i j : Fin (m + 2)) :
    0 < (perfectMatrix (m + 2) * diagonal d * perfectMatrixInv (m + 2)) i j :=
  perfectMatrix_realization_pos_succ_succ_aux m d hd hd01 hd0 i j

/-- Base case `m = 1` of strict entrywise positivity: when `0 < d 0`,
`perfectMatrix 1 * diagonal d * perfectMatrixInv 1` is strictly entrywise positive. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_of_one
    {d : Fin 1 → ℝ} (hd0 : 0 < d 0) (i j : Fin 1) :
    0 < (perfectMatrix 1 * diagonal d * perfectMatrixInv 1) i j := by
  fin_cases i; fin_cases j
  simpa [mul_diagonal_mul_apply, perfectMatrixInv_one] using hd0

/-- Hazel Perfect's strict entrywise positivity theorem (`2 ≤ m`): if `d : Fin m → ℝ` is antitone,
nonnegative, and satisfies `d 1 < d 0`, then `perfectMatrix m * diagonal d * perfectMatrixInv m` is
strictly entrywise positive. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : Fin m → ℝ} (hd : Antitone d)
    (hd01 : d 1 < d 0) (hd0 : ∀ i, 0 ≤ d i) (i j : Fin m) :
    0 < (perfectMatrix m * diagonal d * perfectMatrixInv m) i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_succ_succ hd hd01 hd0 i j

/-- Unified strict entrywise positivity theorem (`1 ≤ m`): if `d : Fin m → ℝ` is antitone and
nonnegative with `0 < d 0` and (when `2 ≤ m`) `d 1 < d 0`, then
`perfectMatrix m * diagonal d * perfectMatrixInv m` is strictly entrywise positive. -/
theorem perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_of_antitone
    {m : ℕ} [NeZero m] {d : Fin m → ℝ} (hpos : 0 < d 0) (hd : Antitone d)
    (hd0 : ∀ i, 0 ≤ d i) (hgap : 2 ≤ m → d 1 < d 0) (i j : Fin m) :
    0 < (perfectMatrix m * diagonal d * perfectMatrixInv m) i j := by
  have hm : 1 ≤ m := NeZero.pos m
  rcases hm.eq_or_lt with h1 | hgt
  · subst h1
    exact perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos_of_one hpos i j
  · exact perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos hgt hd (hgap hgt) hd0 i j

end Realization

/-! ### 4. Concrete `3 × 3` Non-Vacuity and Sharpness Examples -/

section Examples

-- Non-vacuity example on `Fin 3`: for `d = ![3, 2, 1]`,
-- `M := perfectMatrix 3 * diagonal d * perfectMatrixInv 3` equals
-- `[[7/4, 3/4, 1/2], [3/4, 7/4, 1/2], [1/4, 1/4, 5/2]]`, is strictly entrywise positive, has
-- characteristic polynomial `(X - C 3) * (X - C 2) * (X - C 1)`, has constant row sums `3`, and is
-- not symmetric.
example :
    let d : Fin 3 → ℝ := ![3, 2, 1]
    let M : Matrix (Fin 3) (Fin 3) ℝ := perfectMatrix 3 * diagonal d * perfectMatrixInv 3
    M = Matrix.of ![![(7 / 4 : ℝ), 3 / 4, 1 / 2], ![3 / 4, 7 / 4, 1 / 2], ![1 / 4, 1 / 4, 5 / 2]] ∧
      (∀ i j, 0 < M i j) ∧
      M.charpoly = (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) ∧
      (∀ i, ∑ j, M i j = 3) ∧
      ¬ M.IsSymm := by
  intro d M
  have hM_eq :
      M = Matrix.of
        ![![(7 / 4 : ℝ), 3 / 4, 1 / 2], ![3 / 4, 7 / 4, 1 / 2], ![1 / 4, 1 / 4, 5 / 2]] := by
    ext i j
    rw [show M i j = (perfectMatrix 3 * diagonal d * perfectMatrixInv 3) i j from rfl,
      mul_diagonal_mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [d, perfectMatrix_apply, perfectMatrixInv_apply] <;>
      norm_num
  have hd : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; norm_num
  have hpos : ∀ i j, 0 < M i j :=
    perfectMatrix_mul_diagonal_mul_perfectMatrixInv_pos (by decide) hd (by norm_num [d])
      (fun i ↦ by fin_cases i <;> norm_num [d])
  have hchar :
      M.charpoly = (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) := by
    rw [show M = perfectMatrix 3 * diagonal d * perfectMatrixInv 3 from rfl,
      charpoly_perfectMatrix_mul_diagonal_mul_perfectMatrixInv, Fin.prod_univ_three]
    rfl
  have hrow : ∀ i, ∑ j, M i j = 3 := fun i ↦ by
    simpa [d] using rowSum_perfectMatrix_mul_diagonal_mul_perfectMatrixInv d i
  have hnsymm : ¬ M.IsSymm := by
    intro hsymm
    have h02 := hsymm.apply 0 2
    rw [hM_eq] at h02
    norm_num at h02
  exact ⟨hM_eq, hpos, hchar, hrow, hnsymm⟩

-- Sharpness example for `d 1 < d 0`: for `d = ![3, 3, 1]`, `d` is antitone and strictly
-- positive with `d 0 = d 1`, yet `M 0 2 = 0`, so strict entrywise positivity fails.
example :
    let d : Fin 3 → ℝ := ![3, 3, 1]
    let M : Matrix (Fin 3) (Fin 3) ℝ := perfectMatrix 3 * diagonal d * perfectMatrixInv 3
    Antitone d ∧ (∀ i, 0 ≤ d i) ∧ d 0 = d 1 ∧ M 0 2 = 0 ∧ ¬ (∀ i j, 0 < M i j) := by
  intro d M
  have hd : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have h02 : M 0 2 = 0 := by
    rw [show M 0 2 = (perfectMatrix 3 * diagonal d * perfectMatrixInv 3) 0 2 from rfl,
      mul_diagonal_mul_apply, Fin.sum_univ_three]
    simp [d, perfectMatrix_apply, perfectMatrixInv_apply]
    norm_num
  refine ⟨hd, fun i ↦ by fin_cases i <;> norm_num [d], by norm_num [d], h02, ?_⟩
  intro hpos
  linarith [hpos 0 2]

-- Sharpness example for `Antitone d`: for `d = ![3, 0, 2]`, `d 0 > d i` for `i ≠ 0` and
-- `∀ i, 0 ≤ d i`, yet `d` is not antitone and `M 0 1 = -1/4 < 0`, so even nonnegativity fails.
example :
    let d : Fin 3 → ℝ := ![3, 0, 2]
    let M : Matrix (Fin 3) (Fin 3) ℝ := perfectMatrix 3 * diagonal d * perfectMatrixInv 3
    d 1 < d 0 ∧ d 2 < d 0 ∧ (∀ i, 0 ≤ d i) ∧ ¬ Antitone d ∧
      M 0 1 < 0 ∧ ¬ (∀ i j, 0 ≤ M i j) := by
  intro d M
  have hnot_anti : ¬ Antitone d := by
    intro h
    have h12 : d 2 ≤ d 1 := h (by decide : (1 : Fin 3) ≤ 2)
    norm_num [d] at h12
  have h01 : M 0 1 < 0 := by
    rw [show M 0 1 = (perfectMatrix 3 * diagonal d * perfectMatrixInv 3) 0 1 from rfl,
      mul_diagonal_mul_apply, Fin.sum_univ_three]
    simp [d, perfectMatrix_apply, perfectMatrixInv_apply]
    norm_num
  refine ⟨by norm_num [d], by norm_num [d], fun i ↦ by fin_cases i <;> norm_num [d],
    hnot_anti, h01, ?_⟩
  intro hnn
  linarith [hnn 0 1]

-- Sharpness example for `∀ i, 0 ≤ d i`: for `d = ![3, 2, -3]`, `d` is antitone with
-- `d 1 < d 0`, yet `M 0 0 = -1/4 < 0`, so nonnegativity fails.
example :
    let d : Fin 3 → ℝ := ![3, 2, -3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := perfectMatrix 3 * diagonal d * perfectMatrixInv 3
    Antitone d ∧ d 1 < d 0 ∧ M 0 0 < 0 ∧ ¬ (∀ i j, 0 ≤ M i j) := by
  intro d M
  have hd : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ <;> norm_num
  have h00 : M 0 0 < 0 := by
    rw [show M 0 0 = (perfectMatrix 3 * diagonal d * perfectMatrixInv 3) 0 0 from rfl,
      mul_diagonal_mul_apply, Fin.sum_univ_three]
    simp [d, perfectMatrix_apply, perfectMatrixInv_apply]
    norm_num
  refine ⟨hd, by norm_num [d], h00, ?_⟩
  intro hnn
  linarith [hnn 0 0]

end Examples

end PaperLib.Matrix
