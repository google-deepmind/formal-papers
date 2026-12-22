/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Real Skew-Symmetric Orthogonal Canonical Form and Bilinear Rayleigh Characterization

This module develops the real orthogonal canonical block form for finite real skew-symmetric
matrices (`Tᵀ = -T`), the characterization of their nonzero complex eigenvalues, and the
variational bilinear orthonormal Rayleigh characterization of their Euclidean operator norm.

## Main declarations

* **Canonical blocks (`Matrix`)**: `Matrix.skewBlock2`, `Matrix.skewBlock2_def`,
  `Matrix.skewBlock2_apply`, `Matrix.skewBlock2_zero_zero`, `Matrix.skewBlock2_zero_one`,
  `Matrix.skewBlock2_one_zero`, `Matrix.skewBlock2_one_one`, `Matrix.skewBlock2_transpose`,
  `Matrix.charpoly_skewBlock2`, `Matrix.l2_opNorm_skewBlock2`, `Matrix.skewCanonicalMatrix`,
  `Matrix.skewCanonicalMatrix_def`, `Matrix.skewCanonicalMatrix_apply`,
  `Matrix.skewCanonicalMatrix_apply_diag`, `Matrix.skewCanonicalMatrix_apply_lt_left`,
  `Matrix.skewCanonicalMatrix_apply_lt_right`, `Matrix.skewCanonicalMatrix_apply_pair_zero_one`,
  `Matrix.skewCanonicalMatrix_apply_pair_one_zero`, `Matrix.transpose_skewCanonicalMatrix`,
  `Matrix.charpoly_skewCanonicalMatrix`, `Matrix.l2_opNorm_skewCanonicalMatrix`.
* **Orthogonal canonical form and complex spectrum**:
  `Matrix.exists_orthogonal_skewCanonicalMatrix`, `Matrix.isRoot_charpoly_map_ofReal_iff_of_skew`.
* **Bilinear orthonormal Rayleigh characterization**:
  `Matrix.l2_opNorm_orthogonal_conj`, `Matrix.dotProduct_mulVec_le_l2_opNorm_of_unit`,
  `Matrix.exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew`,
  `Matrix.l2_opNorm_eq_sSup_dotProduct_orthonormal_of_skew`,
  `Matrix.head_eq_l2_opNorm_of_skewCanonical`.
* **Witnesses**: `Matrix.exists_skewCanonical_witness_fin_three`,
  `Matrix.exists_skewCanonical_witness_fin_four`,
  `Matrix.not_exists_orthonormal_pair_fin_one`.

## References

* Pierre Clare, Chi-Kwong Li, Edward Poon, Eric Swartz, *Noncommutative distances on graphs: An
  explicit approach via Birkhoff-James orthogonality*, arXiv:2409.04146 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Elementary $2 \times 2$ Skew-Symmetric Blocks -/

section SkewBlock2

/-- The elementary $2 \times 2$ real skew-symmetric canonical block with off-diagonal entries `s`
and `-s`. -/
def skewBlock2 (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then s else if i = 1 ∧ j = 0 then -s else 0

/-- Definitional expansion of `Matrix.skewBlock2`. -/
theorem skewBlock2_def (s : ℝ) :
    skewBlock2 s =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then s else if i = 1 ∧ j = 0 then -s else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.skewBlock2`. -/
theorem skewBlock2_apply (s : ℝ) (i j : Fin 2) :
    skewBlock2 s i j = if i = 0 ∧ j = 1 then s else if i = 1 ∧ j = 0 then -s else 0 :=
  rfl

@[simp, grind =]
theorem skewBlock2_zero_zero (s : ℝ) : skewBlock2 s 0 0 = 0 := by
  simp [skewBlock2_apply]

@[simp, grind =]
theorem skewBlock2_zero_one (s : ℝ) : skewBlock2 s 0 1 = s := by
  simp [skewBlock2_apply]

@[simp, grind =]
theorem skewBlock2_one_zero (s : ℝ) : skewBlock2 s 1 0 = -s := by
  simp [skewBlock2_apply]

@[simp, grind =]
theorem skewBlock2_one_one (s : ℝ) : skewBlock2 s 1 1 = 0 := by
  simp [skewBlock2_apply]

/-- `Matrix.skewBlock2 s` is skew-symmetric. -/
@[simp, grind =]
theorem skewBlock2_transpose (s : ℝ) : (skewBlock2 s)ᵀ = -skewBlock2 s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The characteristic polynomial of `Matrix.skewBlock2 s` is `X ^ 2 + C (s ^ 2)`. -/
theorem charpoly_skewBlock2 (s : ℝ) : (skewBlock2 s).charpoly = X ^ 2 + C (s ^ 2) := by
  rw [charpoly, det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq,
    charmatrix_apply_ne _ _ _ (by decide), charmatrix_apply_ne _ _ _ (by decide)]
  simp only [skewBlock2_zero_zero, skewBlock2_zero_one, skewBlock2_one_zero, skewBlock2_one_one,
    map_zero, sub_zero, map_neg, neg_neg, neg_mul, sub_neg_eq_add, map_pow]
  ring

/-- The Euclidean operator norm of `Matrix.skewBlock2 s` equals `|s|`. -/
theorem l2_opNorm_skewBlock2 (s : ℝ) : ‖skewBlock2 s‖ = |s| := by
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg s) (norm_nonneg x))).mp ?_
    change ‖toLpLin 2 2 (skewBlock2 s) x‖ ^ 2 ≤ (|s| * ‖x‖) ^ 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, sq_abs]
    simp only [toLpLin_apply, Fin.sum_univ_two, mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
      skewBlock2_zero_zero, skewBlock2_zero_one, skewBlock2_one_zero, skewBlock2_one_one,
      zero_mul, zero_add, add_zero]
    ring_nf
    exact le_rfl
  · let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    have he1 : ‖e1‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp (by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e1])
    have hnorm : ‖(toEuclideanLin (skewBlock2 s)) e1‖ = |s| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg s)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, sq_abs]
      simp [e1, toLpLin_apply, Fin.sum_univ_two]
    have hle := (skewBlock2 s).l2_opNorm_mulVec e1
    change ‖(toEuclideanLin (skewBlock2 s)) e1‖ ≤ ‖skewBlock2 s‖ * ‖e1‖ at hle
    rwa [hnorm, he1, mul_one] at hle

end SkewBlock2

/-! ### 2. Canonical Block-Direct-Sum Skew-Symmetric Matrices -/

section SkewCanonicalMatrix

/-- The `n × n` real skew-symmetric canonical matrix formed as the block direct sum of the
`(n - 2 * r) × (n - 2 * r)` zero block followed by `r` blocks `skewBlock2 (s j)`. -/
def skewCanonicalMatrix (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1 then
      s ⟨(i.val - (n - 2 * r)) / 2, by omega⟩
    else if hj : n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧ i.val = j.val + 1 then
      -s ⟨(j.val - (n - 2 * r)) / 2, by omega⟩
    else 0

/-- Definitional expansion of `Matrix.skewCanonicalMatrix`. -/
theorem skewCanonicalMatrix_def (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) :
    skewCanonicalMatrix n r h2r s =
      Matrix.of fun i j ↦
        if hi : n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1 then
          s ⟨(i.val - (n - 2 * r)) / 2, by omega⟩
        else if hj : n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧ i.val = j.val + 1 then
          -s ⟨(j.val - (n - 2 * r)) / 2, by omega⟩
        else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.skewCanonicalMatrix`. -/
theorem skewCanonicalMatrix_apply (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) (i j : Fin n) :
    skewCanonicalMatrix n r h2r s i j =
      if hi : n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1 then
        s ⟨(i.val - (n - 2 * r)) / 2, by omega⟩
      else if hj : n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧ i.val = j.val + 1 then
        -s ⟨(j.val - (n - 2 * r)) / 2, by omega⟩
      else 0 :=
  rfl

@[simp, grind =]
theorem skewCanonicalMatrix_apply_diag (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    (i : Fin n) : skewCanonicalMatrix n r h2r s i i = 0 := by
  rw [skewCanonicalMatrix_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

@[simp, grind =]
theorem skewCanonicalMatrix_apply_lt_left {n r : ℕ} (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    {i j : Fin n} (hi : i.val < n - 2 * r) : skewCanonicalMatrix n r h2r s i j = 0 := by
  rw [skewCanonicalMatrix_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

@[simp, grind =]
theorem skewCanonicalMatrix_apply_lt_right {n r : ℕ} (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    {i j : Fin n} (hj : j.val < n - 2 * r) : skewCanonicalMatrix n r h2r s i j = 0 := by
  rw [skewCanonicalMatrix_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

@[simp, grind =]
theorem skewCanonicalMatrix_apply_pair_zero_one {n r : ℕ} (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    (j : Fin r) :
    skewCanonicalMatrix n r h2r s
        ⟨n - 2 * r + 2 * j.val, by omega⟩ ⟨n - 2 * r + 2 * j.val + 1, by omega⟩ = s j := by
  rw [skewCanonicalMatrix_apply]
  have hi : n - 2 * r ≤ (⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val ∧
      ((⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val - (n - 2 * r)) % 2 = 0 ∧
      (⟨n - 2 * r + 2 * j.val + 1, by omega⟩ : Fin n).val =
        (⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val + 1 := by
    dsimp only
    omega
  rw [dite_eq_left hi]
  congr 1
  ext
  dsimp only
  omega

@[simp, grind =]
theorem skewCanonicalMatrix_apply_pair_one_zero {n r : ℕ} (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    (j : Fin r) :
    skewCanonicalMatrix n r h2r s
        ⟨n - 2 * r + 2 * j.val + 1, by omega⟩ ⟨n - 2 * r + 2 * j.val, by omega⟩ = -s j := by
  rw [skewCanonicalMatrix_apply]
  have hi : ¬ (n - 2 * r ≤ (⟨n - 2 * r + 2 * j.val + 1, by omega⟩ : Fin n).val ∧
      ((⟨n - 2 * r + 2 * j.val + 1, by omega⟩ : Fin n).val - (n - 2 * r)) % 2 = 0 ∧
      (⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val =
        (⟨n - 2 * r + 2 * j.val + 1, by omega⟩ : Fin n).val + 1) := by
    dsimp only
    omega
  have hj : n - 2 * r ≤ (⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val ∧
      ((⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val - (n - 2 * r)) % 2 = 0 ∧
      (⟨n - 2 * r + 2 * j.val + 1, by omega⟩ : Fin n).val =
        (⟨n - 2 * r + 2 * j.val, by omega⟩ : Fin n).val + 1 := by
    dsimp only
    omega
  rw [dite_eq_right hi, dite_eq_left hj]
  congr 2
  ext
  dsimp only
  omega

/-- Off-block entries of `Matrix.skewCanonicalMatrix` vanish whenever `|i - j| ≠ 1`. -/
theorem skewCanonicalMatrix_apply_of_ne {n r : ℕ} (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    {i j : Fin n} (hij : j.val ≠ i.val + 1) (hji : i.val ≠ j.val + 1) :
    skewCanonicalMatrix n r h2r s i j = 0 := by
  rw [skewCanonicalMatrix_apply, dite_eq_right (fun h ↦ hij h.2.2),
    dite_eq_right (fun h ↦ hji h.2.2)]

/-- When `r = 0`, `Matrix.skewCanonicalMatrix` is the zero matrix. -/
@[simp, grind =]
theorem skewCanonicalMatrix_zero_rank (n : ℕ) (h2r : 2 * 0 ≤ n) (s : Fin 0 → ℝ) :
    skewCanonicalMatrix n 0 h2r s = 0 := by
  ext i j
  exact skewCanonicalMatrix_apply_lt_left h2r s (by simp)

/-- `Matrix.skewCanonicalMatrix` is skew-symmetric. -/
@[simp, grind =]
theorem transpose_skewCanonicalMatrix (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) :
    (skewCanonicalMatrix n r h2r s)ᵀ = -skewCanonicalMatrix n r h2r s := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, skewCanonicalMatrix_apply, skewCanonicalMatrix_apply]
  by_cases h1 : n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧ i.val = j.val + 1
  · have h2 : ¬ (n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1) := by omega
    rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, neg_neg]
  · by_cases h2 : n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
    · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2,
        dite_eq_right h1, neg_zero]

private lemma skewCanonicalMatrix_succ_eq_reindex {n r : ℕ} (h2r : 2 * (r + 1) ≤ n)
    (s : Fin (r + 1) → ℝ) :
    let e : Fin (n - 2) ⊕ Fin 2 ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    reindex e.symm e.symm (skewCanonicalMatrix n (r + 1) h2r s) =
      fromBlocks (skewCanonicalMatrix (n - 2) r (by omega) (Fin.init s)) 0 0
        (skewBlock2 (s (Fin.last r))) := by
  intro e
  have he_inl (i : Fin (n - 2)) : (e (Sum.inl i)).val = i.val := by
    simp [e, finSumFinEquiv_apply_left]
  have he_inr (p : Fin 2) : (e (Sum.inr p)).val = n - 2 + p.val := by
    simp [e, finSumFinEquiv_apply_right]
  ext (i | i) (j | j)
  · simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₁₁]
    rw [skewCanonicalMatrix_apply, skewCanonicalMatrix_apply]
    have hdiff : n - 2 * (r + 1) = (n - 2) - 2 * r := by omega
    simp only [he_inl, hdiff]
    by_cases h1 : (n - 2) - 2 * r ≤ i.val ∧ (i.val - ((n - 2) - 2 * r)) % 2 = 0 ∧ j.val = i.val + 1
    · rw [dite_eq_left h1, dite_eq_left h1]; rfl
    · by_cases h2 : (n - 2) - 2 * r ≤ j.val ∧ (j.val - ((n - 2) - 2 * r)) % 2 = 0 ∧
      i.val = j.val + 1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]; rfl
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  · simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₁₂]
    rw [skewCanonicalMatrix_apply]
    have h1 : ¬ (n - 2 * (r + 1) ≤ (e (Sum.inl i)).val ∧
        ((e (Sum.inl i)).val - (n - 2 * (r + 1))) % 2 = 0 ∧
        (e (Sum.inr j)).val = (e (Sum.inl i)).val + 1) := by
      rw [he_inl, he_inr]
      have : i.val < n - 2 := i.isLt
      omega
    have h2 : ¬ (n - 2 * (r + 1) ≤ (e (Sum.inr j)).val ∧
        ((e (Sum.inr j)).val - (n - 2 * (r + 1))) % 2 = 0 ∧
        (e (Sum.inl i)).val = (e (Sum.inr j)).val + 1) := by
      rw [he_inl, he_inr]
      have : i.val < n - 2 := i.isLt
      omega
    rw [dite_eq_right h1, dite_eq_right h2]
    rfl
  · simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₂₁]
    rw [skewCanonicalMatrix_apply]
    have h1 : ¬ (n - 2 * (r + 1) ≤ (e (Sum.inr i)).val ∧
        ((e (Sum.inr i)).val - (n - 2 * (r + 1))) % 2 = 0 ∧
        (e (Sum.inl j)).val = (e (Sum.inr i)).val + 1) := by
      rw [he_inl, he_inr]
      have : j.val < n - 2 := j.isLt
      omega
    have h2 : ¬ (n - 2 * (r + 1) ≤ (e (Sum.inl j)).val ∧
        ((e (Sum.inl j)).val - (n - 2 * (r + 1))) % 2 = 0 ∧
        (e (Sum.inr i)).val = (e (Sum.inl j)).val + 1) := by
      rw [he_inl, he_inr]
      have : j.val < n - 2 := j.isLt
      omega
    rw [dite_eq_right h1, dite_eq_right h2]
    rfl
  · simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₂₂]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      skewBlock2_zero_zero, skewBlock2_zero_one, skewBlock2_one_zero, skewBlock2_one_one]
    · rw [skewCanonicalMatrix_apply, dite_eq_right (by omega), dite_eq_right (by omega)]
    · have h0 : e (Sum.inr 0) = ⟨n - 2 * (r + 1) + 2 * (Fin.last r).val, by omega⟩ := by
        ext; rw [he_inr]; simp; omega
      have h1 : e (Sum.inr 1) = ⟨n - 2 * (r + 1) + 2 * (Fin.last r).val + 1, by omega⟩ := by
        ext; rw [he_inr]; simp; omega
      rw [h0, h1, skewCanonicalMatrix_apply_pair_zero_one]
    · have h0 : e (Sum.inr 0) = ⟨n - 2 * (r + 1) + 2 * (Fin.last r).val, by omega⟩ := by
        ext; rw [he_inr]; simp; omega
      have h1 : e (Sum.inr 1) = ⟨n - 2 * (r + 1) + 2 * (Fin.last r).val + 1, by omega⟩ := by
        ext; rw [he_inr]; simp; omega
      rw [h0, h1, skewCanonicalMatrix_apply_pair_one_zero]
    · rw [skewCanonicalMatrix_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- The characteristic polynomial of `Matrix.skewCanonicalMatrix n r h2r s` equals
`X ^ (n - 2 * r) * ∏ j : Fin r, (X ^ 2 + C (s j ^ 2))`. -/
theorem charpoly_skewCanonicalMatrix (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) :
    (skewCanonicalMatrix n r h2r s).charpoly =
      X ^ (n - 2 * r) * ∏ j : Fin r, (X ^ 2 + C (s j ^ 2)) := by
  induction r generalizing n with
  | zero =>
    simp [skewCanonicalMatrix_zero_rank]
  | succ r ih =>
    let e : Fin (n - 2) ⊕ Fin 2 ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    have hre := (charpoly_reindex e.symm (skewCanonicalMatrix n (r + 1) h2r s)).symm
    rw [hre, skewCanonicalMatrix_succ_eq_reindex h2r s, charpoly_fromBlocks_zero₂₁,
      ih (n - 2) (by omega) (Fin.init s), charpoly_skewBlock2,
      show (n - 2) - 2 * r = n - 2 * (r + 1) by omega, mul_assoc, Fin.prod_univ_castSucc]
    rfl

private noncomputable def skewPartner (n r : ℕ) (h2r : 2 * r ≤ n) (i : Fin n) : Fin n :=
  if hi : n - 2 * r ≤ i.val then
    if hpar : (i.val - (n - 2 * r)) % 2 = 0 then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  else i

private lemma skewPartner_val (n r : ℕ) (h2r : 2 * r ≤ n) (i : Fin n) :
    (skewPartner n r h2r i).val =
      if n - 2 * r ≤ i.val then
        if (i.val - (n - 2 * r)) % 2 = 0 then i.val + 1 else i.val - 1
      else i.val := by
  simp only [skewPartner]
  split_ifs <;> rfl

private lemma skewPartner_involutive (n r : ℕ) (h2r : 2 * r ≤ n) :
    Function.Involutive (skewPartner n r h2r) := by
  intro i
  ext
  rw [skewPartner_val, skewPartner_val]
  split_ifs <;> omega

private lemma skewCanonicalMatrix_mulVec_apply (n r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (skewCanonicalMatrix n r h2r s *ᵥ x) i =
      if hi : n - 2 * r ≤ i.val then
        if hpar : (i.val - (n - 2 * r)) % 2 = 0 then
          s ⟨(i.val - (n - 2 * r)) / 2, by omega⟩ * x (skewPartner n r h2r i)
        else
          -(s ⟨(i.val - 1 - (n - 2 * r)) / 2, by omega⟩ * x (skewPartner n r h2r i))
      else 0 := by
  rw [mulVec, dotProduct]
  by_cases hi : n - 2 * r ≤ i.val
  · by_cases hpar : (i.val - (n - 2 * r)) % 2 = 0
    · rw [dite_eq_left hi, dite_eq_left hpar]
      let j : Fin r := ⟨(i.val - (n - 2 * r)) / 2, by omega⟩
      have hi_eq : i = ⟨n - 2 * r + 2 * j.val, by dsimp [j]; omega⟩ := by
        ext; dsimp [j]; omega
      have hpi : (skewPartner n r h2r i).val = i.val + 1 := by
        rw [skewPartner_val, ite_eq_left hi, ite_eq_left hpar]
      have hp_eq : skewPartner n r h2r i =
          ⟨n - 2 * r + 2 * j.val + 1, by dsimp [j]; omega⟩ := by
        ext; rw [hpi]; dsimp [j]; omega
      have hentry : skewCanonicalMatrix n r h2r s i (skewPartner n r h2r i) = s j := by
        calc skewCanonicalMatrix n r h2r s i (skewPartner n r h2r i)
            = skewCanonicalMatrix n r h2r s ⟨n - 2 * r + 2 * j.val, by dsimp [j]; omega⟩
                ⟨n - 2 * r + 2 * j.val + 1, by dsimp [j]; omega⟩ := by rw [← hi_eq, ← hp_eq]
          _ = s j := skewCanonicalMatrix_apply_pair_zero_one h2r s j
      rw [Finset.sum_eq_single (skewPartner n r h2r i)]
      · rw [hentry]
      · intro k _ hkne
        have hnot1 : ¬ (n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ k.val = i.val + 1) := by
          intro h1
          apply hkne
          ext
          exact h1.2.2.trans hpi.symm
        have hnot2 : ¬ (n - 2 * r ≤ k.val ∧ (k.val - (n - 2 * r)) % 2 = 0 ∧ i.val = k.val + 1) := by
          intro h2
          omega
        rw [skewCanonicalMatrix_apply, dite_eq_right hnot1, dite_eq_right hnot2, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_left hi, dite_eq_right hpar]
      let j : Fin r := ⟨(i.val - 1 - (n - 2 * r)) / 2, by omega⟩
      have hi_eq : i = ⟨n - 2 * r + 2 * j.val + 1, by dsimp [j]; omega⟩ := by
        ext; dsimp [j]; omega
      have hpi : (skewPartner n r h2r i).val = i.val - 1 := by
        rw [skewPartner_val, ite_eq_left hi, ite_eq_right hpar]
      have hp_eq : skewPartner n r h2r i =
          ⟨n - 2 * r + 2 * j.val, by dsimp [j]; omega⟩ := by
        ext; rw [hpi]; dsimp [j]; omega
      have hentry : skewCanonicalMatrix n r h2r s i (skewPartner n r h2r i) = -s j := by
        calc skewCanonicalMatrix n r h2r s i (skewPartner n r h2r i)
            = skewCanonicalMatrix n r h2r s ⟨n - 2 * r + 2 * j.val + 1, by dsimp [j]; omega⟩
                ⟨n - 2 * r + 2 * j.val, by dsimp [j]; omega⟩ := by rw [← hi_eq, ← hp_eq]
          _ = -s j := skewCanonicalMatrix_apply_pair_one_zero h2r s j
      rw [Finset.sum_eq_single (skewPartner n r h2r i)]
      · rw [hentry, neg_mul]
      · intro k _ hkne
        have hnot1 : ¬ (n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧ k.val = i.val + 1) := by
          intro h1
          exact hpar h1.2.1
        have hnot2 : ¬ (n - 2 * r ≤ k.val ∧ (k.val - (n - 2 * r)) % 2 = 0 ∧ i.val = k.val + 1) := by
          intro h2
          apply hkne
          ext
          rw [hpi]
          omega
        rw [skewCanonicalMatrix_apply, dite_eq_right hnot1, dite_eq_right hnot2, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [skewCanonicalMatrix_apply_lt_left h2r s (not_le.mp hi), zero_mul]

/-- When `0 < r`, `Antitone s`, and `∀ j, 0 < s j`, the Euclidean operator norm of
`Matrix.skewCanonicalMatrix n r h2r s` equals `s ⟨0, hr⟩`. -/
theorem l2_opNorm_skewCanonicalMatrix {n r : ℕ} (h2r : 2 * r ≤ n) (hr : 0 < r) {s : Fin r → ℝ}
    (hs_anti : Antitone s) (hs_pos : ∀ j, 0 < s j) :
    ‖skewCanonicalMatrix n r h2r s‖ = s ⟨0, hr⟩ := by
  have hs0_pos : 0 < s ⟨0, hr⟩ := hs_pos ⟨0, hr⟩
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hs0_pos.le fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs0_pos.le (norm_nonneg x))).mp ?_
    change ‖toLpLin 2 2 (skewCanonicalMatrix n r h2r s) x‖ ^ 2 ≤ (s ⟨0, hr⟩ * ‖x‖) ^ 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [toLpLin_apply, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ i : Fin n,
        ((skewCanonicalMatrix n r h2r s *ᵥ x.ofLp) i) ^ 2 ≤
          s ⟨0, hr⟩ ^ 2 * x.ofLp (skewPartner n r h2r i) ^ 2 := fun i ↦ by
      rw [skewCanonicalMatrix_mulVec_apply]
      split_ifs with hi hpar
      · rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hle : s ⟨(i.val - (n - 2 * r)) / 2, by omega⟩ ≤ s ⟨0, hr⟩ :=
          hs_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
        exact pow_le_pow_left₀ (hs_pos _).le hle 2
      · rw [neg_sq, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hle : s ⟨(i.val - 1 - (n - 2 * r)) / 2, by omega⟩ ≤ s ⟨0, hr⟩ :=
          hs_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
        exact pow_le_pow_left₀ (hs_pos _).le hle 2
      · rw [zero_pow two_ne_zero]
        positivity
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      (skewPartner_involutive n r h2r).bijective.sum_comp (fun i ↦ x.ofLp i ^ 2)]
  · let idx1 : Fin n := ⟨n - 2 * r + 1, by omega⟩
    let idx0 : Fin n := ⟨n - 2 * r, by omega⟩
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx1 1
    have he : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp (by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e])
    have hAe : ‖(toEuclideanLin (skewCanonicalMatrix n r h2r s)) e‖ = s ⟨0, hr⟩ := by
      refine (sq_eq_sq₀ (norm_nonneg _) hs0_pos.le).mp ?_
      change ‖toLpLin 2 2 (skewCanonicalMatrix n r h2r s) e‖ ^ 2 = s ⟨0, hr⟩ ^ 2
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idx0]
      · have h0 : idx0 = ⟨n - 2 * r + 2 * (⟨0, hr⟩ : Fin r).val, by omega⟩ := by ext; simp [idx0]
        have h1 : idx1 = ⟨n - 2 * r + 2 * (⟨0, hr⟩ : Fin r).val + 1, by omega⟩ := by
          ext; simp [idx1]
        simp only [toLpLin_apply, e, PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, one_smul,
          col_apply, Real.norm_eq_abs, sq_abs]
        rw [h0, h1, skewCanonicalMatrix_apply_pair_zero_one]
      · intro k _ hk0
        simp only [toLpLin_apply, e, PiLp.ofLp_single, mulVec_single, MulOpposite.op_one, one_smul,
          col_apply, Real.norm_eq_abs, sq_abs]
        have h1 : ¬ (n - 2 * r ≤ k.val ∧ (k.val - (n - 2 * r)) % 2 = 0 ∧ idx1.val = k.val + 1) := by
          intro hnot
          apply hk0
          ext
          have hidx0 : idx0.val = n - 2 * r := rfl
          have hidx1 : idx1.val = n - 2 * r + 1 := rfl
          rw [hidx0]
          rw [hidx1] at hnot
          omega
        have h2 : ¬ (n - 2 * r ≤ idx1.val ∧ (idx1.val - (n - 2 * r)) % 2 = 0 ∧
            k.val = idx1.val + 1) := by
          have hidx1 : idx1.val = n - 2 * r + 1 := rfl
          rw [hidx1]
          omega
        have hzero : skewCanonicalMatrix n r h2r s k idx1 = 0 := by
          rw [skewCanonicalMatrix_apply, dite_eq_right h1, dite_eq_right h2]
        rw [hzero, sq, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
    have hle := (skewCanonicalMatrix n r h2r s).l2_opNorm_mulVec e
    change ‖(toEuclideanLin (skewCanonicalMatrix n r h2r s)) e‖ ≤
      ‖skewCanonicalMatrix n r h2r s‖ * ‖e‖ at hle
    rwa [hAe, he, mul_one] at hle

end SkewCanonicalMatrix

/-! ### 3. Real Skew-Symmetric Orthogonal Canonical Form and Complex Spectrum -/

section CanonicalTheorem

private lemma skewAdj_prepend_pair {d r' : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = d)
    (hd2 : 2 ≤ d) (h2r' : 2 * r' ≤ d - 2) {f : E →ₗ[ℝ] E} {w v : E}
    (hw_norm : ‖w‖ = 1) (hv_norm : ‖v‖ = 1) (hvw_inner : ⟪v, w⟫_ℝ = 0)
    {s₀ : ℝ} (hs0_pos : 0 < s₀) (hfw : f w = -s₀ • v) (hfv : f v = s₀ • w)
    {s' : Fin r' → ℝ} (hs'_anti : Antitone s') (hs'_pos : ∀ j, 0 < s' j)
    (hs'_le : ∀ j, s' j ≤ s₀)
    (hf_inv : ∀ x ∈ (Submodule.span ℝ {w, v})ᗮ, f x ∈ (Submodule.span ℝ {w, v})ᗮ)
    (b' : OrthonormalBasis (Fin (d - 2)) ℝ ↥((Submodule.span ℝ {w, v})ᗮ))
    (hb'_ker : ∀ i : Fin (d - 2), i.val < (d - 2) - 2 * r' → f.restrict hf_inv (b' i) = 0)
    (hb'_pair : ∀ (j : Fin r') (h0 : (d - 2) - 2 * r' + 2 * j.val < d - 2)
        (h1 : (d - 2) - 2 * r' + 2 * j.val + 1 < d - 2),
      f.restrict hf_inv (b' ⟨(d - 2) - 2 * r' + 2 * j.val, h0⟩) =
        -s' j • b' ⟨(d - 2) - 2 * r' + 2 * j.val + 1, h1⟩ ∧
      f.restrict hf_inv (b' ⟨(d - 2) - 2 * r' + 2 * j.val + 1, h1⟩) =
        s' j • b' ⟨(d - 2) - 2 * r' + 2 * j.val, h0⟩) :
    ∃ (r : ℕ), 2 * r ≤ d ∧
      ∃ (s : Fin r → ℝ) (b : OrthonormalBasis (Fin d) ℝ E),
        Antitone s ∧ (∀ j, 0 < s j) ∧
        (∀ i : Fin d, i.val < d - 2 * r → f (b i) = 0) ∧
        (∀ (j : Fin r) (h0 : d - 2 * r + 2 * j.val < d) (h1 : d - 2 * r + 2 * j.val + 1 < d),
          f (b ⟨d - 2 * r + 2 * j.val, h0⟩) = -s j • b ⟨d - 2 * r + 2 * j.val + 1, h1⟩ ∧
          f (b ⟨d - 2 * r + 2 * j.val + 1, h1⟩) = s j • b ⟨d - 2 * r + 2 * j.val, h0⟩) := by
  have hwv_inner : ⟪w, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  let P : Submodule ℝ E := Submodule.span ℝ {w, v}
  let E' : Submodule ℝ E := Pᗮ
  let r : ℕ := r' + 1
  have h2r : 2 * r ≤ d := by omega
  let s : Fin r → ℝ := Fin.cons s₀ s'
  have hs_anti : Antitone s := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ b' => exact hs'_le b'
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b' => exact hs'_anti (Fin.succ_le_succ_iff.mp hab)
  have hs_pos : ∀ j : Fin r, 0 < s j := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact hs0_pos
    | succ j' => exact hs'_pos j'
  let k : ℕ := d - 2 * r
  have hk_eq : k = (d - 2) - 2 * r' := by omega
  let vVec : Fin d → E := fun i ↦
    if hi : i.val < k then (b' ⟨i.val, by omega⟩ : E)
    else if hi0 : i.val = k then w
    else if hi1 : i.val = k + 1 then v
    else (b' ⟨i.val - 2, by omega⟩ : E)
  have hvVec_norm : ∀ i : Fin d, ‖vVec i‖ = 1 := fun i ↦ by
    dsimp only [vVec]
    split_ifs
    · exact b'.norm_eq_one _
    · exact hw_norm
    · exact hv_norm
    · exact b'.norm_eq_one _
  have hvVec_orth_diff : ∀ i j : Fin d, i ≠ j → ⟪vVec i, vVec j⟫_ℝ = 0 := by
    intro i j hij
    have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hP_ortho : ∀ (u : E') (p : E), p ∈ P → ⟪(u : E), p⟫_ℝ = 0 := fun u p hp ↦ by
      rw [real_inner_comm]
      exact u.property p hp
    have hP_ortho' : ∀ (p : E) (u : E'), p ∈ P → ⟪p, (u : E)⟫_ℝ = 0 := fun p u hp ↦
      u.property p hp
    have hwP : w ∈ P := Submodule.subset_span (by simp)
    have hvP : v ∈ P := Submodule.subset_span (by simp)
    dsimp only [vVec]
    split_ifs with hi1 hj1 hj2 hj3 hi0 hj4 hj5 hi1_2 hj6 hj7
    · exact b'.orthonormal.2 (by intro heq; apply hij_val; simpa using congrArg Fin.val heq)
    · exact hP_ortho _ _ hwP
    · exact hP_ortho _ _ hvP
    · exact b'.orthonormal.2 (by
        intro heq; apply hij_val; have := congrArg Fin.val heq; simp at this; omega)
    · exact hP_ortho' _ _ hwP
    · exfalso; exact hij_val (by omega)
    · exact hwv_inner
    · exact hP_ortho' _ _ hwP
    · exact hP_ortho' _ _ hvP
    · exact hvw_inner
    · exfalso; exact hij_val (by omega)
    · exact hP_ortho' _ _ hvP
    · exact b'.orthonormal.2 (by
        intro heq; apply hij_val; have := congrArg Fin.val heq; simp at this; omega)
    · exact hP_ortho _ _ hwP
    · exact hP_ortho _ _ hvP
    · exact b'.orthonormal.2 (by
        intro heq; apply hij_val; have := congrArg Fin.val heq; simp at this; omega)
  have hvVec_orth : Orthonormal ℝ vVec := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · subst h; rw [real_inner_self_eq_norm_sq, hvVec_norm, one_pow]
    · exact hvVec_orth_diff i j h
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vVec) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hvVec_orth.linearIndependent, Fintype.card_fin, hd]
  let b : OrthonormalBasis (Fin d) ℝ E := OrthonormalBasis.mk hvVec_orth hsp
  have hb_apply (i : Fin d) : b i = vVec i :=
    congrFun (OrthonormalBasis.coe_mk hvVec_orth hsp) i
  refine ⟨r, h2r, s, b, hs_anti, hs_pos, ?_, ?_⟩
  · intro i hi
    rw [hb_apply i]
    change f (if hi : i.val < k then (b' ⟨i.val, by omega⟩ : E)
      else if hi0 : i.val = k then w
      else if hi1 : i.val = k + 1 then v
      else (b' ⟨i.val - 2, by omega⟩ : E)) = 0
    have hi_lt : i.val < k := hi
    rw [dite_eq_left hi_lt]
    have hi' : (⟨i.val, by omega⟩ : Fin (d - 2)).val < (d - 2) - 2 * r' := by
      dsimp; omega
    exact congrArg Subtype.val (hb'_ker ⟨i.val, by omega⟩ hi')
  · intro j h0 h1
    cases j using Fin.cases with
    | zero =>
      have hb0 : b ⟨k, h0⟩ = w := by rw [hb_apply]; simp [vVec, k]
      have hb1 : b ⟨k + 1, h1⟩ = v := by rw [hb_apply]; simp [vVec, k]
      have hs_eq0 : s 0 = s₀ := rfl
      simp only [Fin.val_zero, mul_zero, add_zero, k] at hb0 hb1 ⊢
      rw [hb0, hb1, hs_eq0, hfw, hfv]
      exact ⟨rfl, rfl⟩
    | succ j' =>
      have h0' : (d - 2) - 2 * r' + 2 * j'.val < d - 2 := by omega
      have h1' : (d - 2) - 2 * r' + 2 * j'.val + 1 < d - 2 := by omega
      have hb0 : b ⟨d - 2 * r + 2 * (j'.succ).val, h0⟩ =
          (b' ⟨(d - 2) - 2 * r' + 2 * j'.val, h0'⟩ : E) := by
        rw [hb_apply]
        have hn1 : ¬ d - 2 * r + 2 * (j'.succ).val < k := by dsimp [k]; omega
        have hn2 : ¬ d - 2 * r + 2 * (j'.succ).val = k := by dsimp [k]; omega
        have hn3 : ¬ d - 2 * r + 2 * (j'.succ).val = k + 1 := by dsimp [k]; omega
        simp only [vVec]
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
        congr 2; ext; dsimp [r]; omega
      have hb1 : b ⟨d - 2 * r + 2 * (j'.succ).val + 1, h1⟩ =
          (b' ⟨(d - 2) - 2 * r' + 2 * j'.val + 1, h1'⟩ : E) := by
        rw [hb_apply]
        have hn1 : ¬ d - 2 * r + 2 * (j'.succ).val + 1 < k := by dsimp [k]; omega
        have hn2 : ¬ d - 2 * r + 2 * (j'.succ).val + 1 = k := by dsimp [k]; omega
        have hn3 : ¬ d - 2 * r + 2 * (j'.succ).val + 1 = k + 1 := by dsimp [k]; omega
        simp only [vVec]
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
        congr 2; ext; dsimp [r]; omega
      have hs_eq : s j'.succ = s' j' := rfl
      rw [hb0, hb1, hs_eq]
      obtain ⟨hp1, hp2⟩ := hb'_pair j' h0' h1'
      exact ⟨congrArg Subtype.val hp1, congrArg Subtype.val hp2⟩

private lemma skewAdj_rayleigh_sq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = d)
    (hd_pos : 0 < d) {f : E →ₗ[ℝ] E} (hf : ∀ x y : E, ⟪f x, y⟫_ℝ = -⟪x, f y⟫_ℝ)
    (hA : (-(f ∘ₗ f)).IsSymmetric) (x : E) :
    ‖f x‖ ^ 2 ≤ hA.eigenvalues hd ⟨0, hd_pos⟩ * ‖x‖ ^ 2 := by
  let A : E →ₗ[ℝ] E := -(f ∘ₗ f)
  let e := hA.eigenvectorBasis hd
  let μ := hA.eigenvalues hd
  let c : Fin d → ℝ := fun i ↦ ⟪e i, x⟫_ℝ
  have hA_quad (y : E) : ⟪y, A y⟫_ℝ = ‖f y‖ ^ 2 := by
    simp only [A, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right]
    rw [← hf y (f y), real_inner_self_eq_norm_sq]
  have hx_repr : x = ∑ i : Fin d, c i • e i := (e.sum_repr' x).symm
  have hAx : A x = ∑ i : Fin d, (μ i * c i) • e i := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [μ, e]
    rw [map_smul, hA.apply_eigenvectorBasis hd i, smul_smul, mul_comm]
    rfl
  have hquad : ⟪x, A x⟫_ℝ = ∑ i : Fin d, μ i * c i ^ 2 := by
    calc ⟪x, A x⟫_ℝ
        = ⟪∑ i : Fin d, c i • e i, A x⟫_ℝ := by nth_rw 1 [hx_repr]
      _ = ⟪∑ i : Fin d, c i • e i, ∑ i : Fin d, (μ i * c i) • e i⟫_ℝ := by rw [hAx]
      _ = ∑ i : Fin d, μ i * c i ^ 2 := by
          rw [e.orthonormal.inner_sum c (fun i ↦ μ i * c i) Finset.univ]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.conj_to_real]
          ring
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin d, c i ^ 2 := by
    have h1 : ‖e.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [e.repr.norm_map x]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [c, e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using h1.symm
  rw [← hA_quad x, hquad, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right ((hA.eigenvalues_antitone hd) (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      (sq_nonneg _)

private lemma exists_orthonormalBasis_skewCanonical_of_skewAdj :
    ∀ (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ (f : E →ₗ[ℝ] E), (∀ x y : E, ⟪f x, y⟫_ℝ = -⟪x, f y⟫_ℝ) →
        ∃ (r : ℕ), 2 * r ≤ d ∧
          ∃ (s : Fin r → ℝ) (b : OrthonormalBasis (Fin d) ℝ E),
            Antitone s ∧ (∀ j, 0 < s j) ∧
            (∀ i : Fin d, i.val < d - 2 * r → f (b i) = 0) ∧
            (∀ (j : Fin r) (h0 : d - 2 * r + 2 * j.val < d) (h1 : d - 2 * r + 2 * j.val + 1 < d),
              f (b ⟨d - 2 * r + 2 * j.val, h0⟩) = -s j • b ⟨d - 2 * r + 2 * j.val + 1, h1⟩ ∧
              f (b ⟨d - 2 * r + 2 * j.val + 1, h1⟩) = s j • b ⟨d - 2 * r + 2 * j.val, h0⟩) := by
  intro d
  induction d using Nat.strong_induction_on with | ind d ih =>
  intro E _ _ _ hd f hf
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hon : Orthonormal ℝ (Fin.elim0 : Fin 0 → E) :=
      orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → E)) := by
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    exact ⟨0, Nat.zero_le 0, Fin.elim0, OrthonormalBasis.mk hon hsp,
      fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  · let A : E →ₗ[ℝ] E := -(f ∘ₗ f)
    have hA : A.IsSymmetric := fun x y ↦ by
      simp only [A, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right,
        neg_inj]
      rw [hf (f x) y, hf x (f y), neg_neg]
    have hA_quad (x : E) : ⟪x, A x⟫_ℝ = ‖f x‖ ^ 2 := by
      simp only [A, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right]
      rw [← hf x (f x), real_inner_self_eq_norm_sq]
    let e := hA.eigenvectorBasis hd
    let μ := hA.eigenvalues hd
    have hμ_anti : Antitone μ := hA.eigenvalues_antitone hd
    let lam := μ ⟨0, hd_pos⟩
    let v := e ⟨0, hd_pos⟩
    have hv_norm : ‖v‖ = 1 := e.norm_eq_one ⟨0, hd_pos⟩
    have hAv : A v = lam • v := hA.apply_eigenvectorBasis hd ⟨0, hd_pos⟩
    have hlam_nonneg : 0 ≤ lam := by
      have h1 : ⟪v, A v⟫_ℝ = lam := by
        rw [hAv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      rw [← h1, hA_quad v]
      exact sq_nonneg _
    rcases hlam_nonneg.eq_or_lt with hlam0 | hlam_pos
    · refine ⟨0, Nat.zero_le d, Fin.elim0, e, fun i ↦ Fin.elim0 i,
        fun j ↦ Fin.elim0 j, ?_, fun j ↦ Fin.elim0 j⟩
      intro i _
      have hle : ‖f (e i)‖ ^ 2 ≤ 0 := by
        calc ‖f (e i)‖ ^ 2 = ⟪e i, A (e i)⟫_ℝ := (hA_quad (e i)).symm
          _ = μ i := by
            dsimp only [μ]
            rw [hA.apply_eigenvectorBasis hd i, inner_smul_right, real_inner_self_eq_norm_sq,
              e.norm_eq_one i, one_pow, mul_one]
            rfl
          _ ≤ lam := hμ_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
          _ = 0 := hlam0.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    · let s₀ : ℝ := Real.sqrt lam
      have hs0_pos : 0 < s₀ := Real.sqrt_pos.mpr hlam_pos
      have hs0_sq : s₀ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      let w : E := s₀⁻¹ • f v
      have hfv : f v = s₀ • w := by
        simp only [w, smul_smul, mul_inv_cancel₀ hs0_pos.ne', one_smul]
      have hfw : f w = -s₀ • v := by
        have hffv : f (f v) = -A v := by simp [A]
        simp only [w, map_smul, hffv, hAv, smul_neg, smul_smul]
        rw [← neg_smul]
        congr 1
        rw [← hs0_sq, sq]
        field_simp [hs0_pos.ne']
      have hw_norm : ‖w‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg w) (zero_le_one : (0 : ℝ) ≤ 1)).mp ?_
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, ← hA_quad v,
          hAv, inner_smul_right, hv_norm, mul_one, ← hs0_sq, sq, starRingEnd_apply, star_trivial]
        field_simp [hs0_pos.ne']
      have hvw_inner : ⟪v, w⟫_ℝ = 0 := by
        have hvv : ⟪v, f v⟫_ℝ = 0 := by
          have hsym := hf v v
          rw [real_inner_comm] at hsym
          linarith
        simp [w, inner_smul_right, hvv]
      let p2 : Fin 2 → E := fun k ↦ if k = 0 then w else v
      have hp2_orth : Orthonormal ℝ p2 := by
        rw [orthonormal_iff_ite]
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [p2, hw_norm, hv_norm, hvw_inner, show ⟪w, v⟫_ℝ = 0 by rwa [real_inner_comm]]
      let P : Submodule ℝ E := Submodule.span ℝ {w, v}
      have hset : ({w, v} : Set E) = Set.range p2 := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          p2, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
        tauto
      have hP_dim : Module.finrank ℝ P = 2 := by
        rw [show P = Submodule.span ℝ (Set.range p2) by rw [← hset],
          finrank_span_eq_card hp2_orth.linearIndependent, Fintype.card_fin]
      let E' : Submodule ℝ E := Pᗮ
      have hdim_sum : Module.finrank ℝ P + Module.finrank ℝ E' = d := by
        rw [← hd]
        exact P.finrank_add_finrank_orthogonal
      have hd2 : 2 ≤ d := by omega
      have hE'_dim : Module.finrank ℝ E' = d - 2 := by omega
      have hf_inv : ∀ x ∈ E', f x ∈ E' := by
        intro x hx z hz
        rw [Submodule.mem_orthogonal] at hx
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, f x⟫_ℝ = 0) ?_ ?_ ?_ ?_
          (hz : z ∈ Submodule.span ℝ {w, v})
        · intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy1
          · have hsym := hf w x
            rw [hfw, neg_smul, inner_neg_left, inner_smul_left,
              hx v (Submodule.subset_span (by simp)), mul_zero, neg_zero] at hsym
            linarith
          · rw [Set.mem_singleton_iff.mp hy1]
            have hsym := hf v x
            rw [hfv, inner_smul_left,
              hx w (Submodule.subset_span (by simp)), mul_zero] at hsym
            linarith
        · simp
        · intro y1 y2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
        · intro a y _ h1; rw [inner_smul_left, h1, mul_zero]
      let f' : E' →ₗ[ℝ] E' := f.restrict hf_inv
      have hf' : ∀ x y : E', ⟪f' x, y⟫_ℝ = -⟪x, f' y⟫_ℝ := fun x y ↦ hf (x : E) (y : E)
      obtain ⟨r', h2r', s', b', hs'_anti, hs'_pos, hb'_ker, hb'_pair⟩ :=
        ih (d - 2) (by omega) E' hE'_dim f' hf'
      have hs'_le : ∀ j : Fin r', s' j ≤ s₀ := fun j ↦ by
        have h0' : (d - 2) - 2 * r' + 2 * j.val < d - 2 := by omega
        have h1' : (d - 2) - 2 * r' + 2 * j.val + 1 < d - 2 := by omega
        let u' : E' := b' ⟨(d - 2) - 2 * r' + 2 * j.val + 1, h1'⟩
        let w' : E' := b' ⟨(d - 2) - 2 * r' + 2 * j.val, h0'⟩
        have hu'_norm : ‖(u' : E)‖ = 1 := b'.norm_eq_one ⟨(d - 2) - 2 * r' + 2 * j.val + 1, h1'⟩
        have hw'_norm : ‖(w' : E)‖ = 1 := b'.norm_eq_one ⟨(d - 2) - 2 * r' + 2 * j.val, h0'⟩
        have hfu' : f (u' : E) = s' j • (w' : E) := congrArg Subtype.val (hb'_pair j h0' h1').2
        have hsq_le : s' j ^ 2 ≤ s₀ ^ 2 := by
          have hnorm_fu : ‖f (u' : E)‖ ^ 2 = s' j ^ 2 := by
            rw [hfu', norm_smul, hw'_norm, mul_one, Real.norm_eq_abs, sq_abs]
          rw [← hnorm_fu, hs0_sq]
          simpa [hu'_norm] using skewAdj_rayleigh_sq hd hd_pos hf hA (u' : E)
        exact le_of_pow_le_pow_left₀ two_ne_zero hs0_pos.le hsq_le
      exact skewAdj_prepend_pair hd hd2 h2r' hw_norm hv_norm hvw_inner hs0_pos hfw hfv
        hs'_anti hs'_pos hs'_le hf_inv b' hb'_ker hb'_pair

/-- **Real skew-symmetric orthogonal canonical form**: any real `n × n` skew-symmetric matrix
`T` (`Tᵀ = -T`) is orthogonally congruent (`Qᵀ * T * Q = skewCanonicalMatrix n r h2r s`) to a
canonical block matrix with `0_{n - 2 * r}` followed by `r` blocks `skewBlock2 (s j)` with
nonincreasing strictly positive parameters `s 0 ≥ ... ≥ s (r - 1) > 0`. -/
theorem exists_orthogonal_skewCanonicalMatrix {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : Tᵀ = -T) :
    ∃ (r : ℕ) (h2r : 2 * r ≤ n) (s : Fin r → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧ Antitone s ∧ (∀ j, 0 < s j) ∧
      Qᵀ * T * Q = skewCanonicalMatrix n r h2r s := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := T.toEuclideanLin
  have hf : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪f x, y⟫_ℝ = -⟪x, f y⟫_ℝ := fun x y ↦ by
    rw [real_inner_comm]
    change ⟪y, toEuclideanCLM (𝕜 := ℝ) T x⟫_ℝ = -⟪x, toEuclideanCLM (𝕜 := ℝ) T y⟫_ℝ
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM, dotProduct_mulVec,
      ← mulVec_transpose, hT, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  obtain ⟨r, h2r, s, b, hs_anti, hs_pos, hb_ker, hb_pair⟩ :=
    exists_orthonormalBasis_skewCanonical_of_skewAdj n (EuclideanSpace ℝ (Fin n))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) f hf
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hQ : Q ∈ orthogonalGroup (Fin n) ℝ := by
    have hU :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b
    rw [mem_orthogonalGroup_iff]
    simpa [Q, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU
  have hQ_apply (i j : Fin n) : Q i j = (b j).ofLp i := by
    simp [Q, Module.Basis.toMatrix_apply]
  have hQTQ_entry (i j : Fin n) : (Qᵀ * T * Q) i j = ⟪b i, f (b j)⟫_ℝ := by
    change (Qᵀ * T * Q) i j = ⟪b i, toEuclideanCLM (𝕜 := ℝ) T (b j)⟫_ℝ
    rw [Matrix.inner_toEuclideanCLM, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, mulVec, transpose_apply, hQ_apply, Matrix.mul_apply]
  refine ⟨r, h2r, s, Q, hQ, hs_anti, hs_pos, ?_⟩
  ext i j
  rw [hQTQ_entry]
  by_cases hi_lt : i.val < n - 2 * r
  · rw [skewCanonicalMatrix_apply_lt_left h2r s hi_lt]
    rw [real_inner_comm, hf (b j) (b i), real_inner_comm, hb_ker i hi_lt, inner_zero_left,
      neg_zero]
  · by_cases hj_lt : j.val < n - 2 * r
    · rw [skewCanonicalMatrix_apply_lt_right h2r s hj_lt, hb_ker j hj_lt, inner_zero_right]
    · have hi_ge : n - 2 * r ≤ i.val := not_lt.mp hi_lt
      have hj_ge : n - 2 * r ≤ j.val := not_lt.mp hj_lt
      let q : Fin r := ⟨(j.val - (n - 2 * r)) / 2, by omega⟩
      have h0 : n - 2 * r + 2 * q.val < n := by dsimp [q]; omega
      have h1 : n - 2 * r + 2 * q.val + 1 < n := by dsimp [q]; omega
      rcases Nat.mod_two_eq_zero_or_one (j.val - (n - 2 * r)) with hpar | hpar
      · have hj_eq : j = ⟨n - 2 * r + 2 * q.val, h0⟩ := by ext; dsimp [q]; omega
        have hj1 : j.val = n - 2 * r + 2 * q.val := by rw [hj_eq]
        have hfb : f (b j) = -s q • b ⟨n - 2 * r + 2 * q.val + 1, h1⟩ := by
          rw [hj_eq]; exact (hb_pair q h0 h1).1
        rw [hfb, inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal i ⟨n - 2 * r + 2 * q.val + 1, h1⟩]
        by_cases hij : i = ⟨n - 2 * r + 2 * q.val + 1, h1⟩
        · rw [hij, hj_eq]
          simp only [↓reduceIte, mul_one]
          rw [skewCanonicalMatrix_apply_pair_one_zero]
        · have hnot1 : ¬ (n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧
          j.val = i.val + 1) := by
            intro hnot
            rw [hj1] at hnot
            omega
          have hnot2 : ¬ (n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧
            i.val = j.val + 1) := by
            intro hnot
            apply hij
            ext
            exact hnot.2.2.trans (by rw [hj1])
          simp only [hij, ↓reduceIte, mul_zero]
          rw [skewCanonicalMatrix_apply, dite_eq_right hnot1, dite_eq_right hnot2]
      · have hj_eq : j = ⟨n - 2 * r + 2 * q.val + 1, h1⟩ := by ext; dsimp [q]; omega
        have hj1 : j.val = n - 2 * r + 2 * q.val + 1 := by rw [hj_eq]
        have hfb : f (b j) = s q • b ⟨n - 2 * r + 2 * q.val, h0⟩ := by
          rw [hj_eq]; exact (hb_pair q h0 h1).2
        rw [hfb, inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal i ⟨n - 2 * r + 2 * q.val, h0⟩]
        by_cases hij : i = ⟨n - 2 * r + 2 * q.val, h0⟩
        · rw [hij, hj_eq]
          simp only [↓reduceIte, mul_one]
          rw [skewCanonicalMatrix_apply_pair_zero_one]
        · have hnot1 : ¬ (n - 2 * r ≤ i.val ∧ (i.val - (n - 2 * r)) % 2 = 0 ∧
          j.val = i.val + 1) := by
            intro hnot
            apply hij
            ext
            exact Nat.add_right_cancel (hnot.2.2.symm.trans hj1)
          have hnot2 : ¬ (n - 2 * r ≤ j.val ∧ (j.val - (n - 2 * r)) % 2 = 0 ∧
            i.val = j.val + 1) := by
            intro hnot
            rw [hj1] at hnot
            omega
          simp only [hij, ↓reduceIte, mul_zero]
          rw [skewCanonicalMatrix_apply, dite_eq_right hnot1, dite_eq_right hnot2]

/-- **Complex spectrum characterization** for a real skew-symmetric canonical decomposition:
for any nonzero `z : ℂ`, `z` is a root of `(T.map Complex.ofRealHom).charpoly` if and only if
`z = Complex.I * (s j : ℂ)` or `z = -(Complex.I * (s j : ℂ))` for some `j : Fin r`. -/
theorem isRoot_charpoly_map_ofReal_iff_of_skew {n r : ℕ} {h2r : 2 * r ≤ n} {s : Fin r → ℝ}
    {T Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ)
    (hQTQ : Qᵀ * T * Q = skewCanonicalMatrix n r h2r s) {z : ℂ} (hz : z ≠ 0) :
    (T.map Complex.ofRealHom).charpoly.IsRoot z ↔
      ∃ j : Fin r, z = Complex.I * (s j : ℂ) ∨ z = -(Complex.I * (s j : ℂ)) := by
  have hchar : T.charpoly = (skewCanonicalMatrix n r h2r s).charpoly := by
    rw [← hQTQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]
  rw [Matrix.charpoly_map, hchar, charpoly_skewCanonicalMatrix, Polynomial.IsRoot.def,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    mul_eq_zero, pow_eq_zero_iff', Finset.prod_eq_zero_iff]
  simp only [hz, false_and, false_or, Finset.mem_univ, true_and, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofReal_pow]
  refine exists_congr fun j ↦ ?_
  have hfac : z ^ 2 + (s j : ℂ) ^ 2 =
      (z - Complex.I * (s j : ℂ)) * (z + Complex.I * (s j : ℂ)) := by
    calc z ^ 2 + (s j : ℂ) ^ 2
        = z ^ 2 - Complex.I ^ 2 * (s j : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = (z - Complex.I * (s j : ℂ)) * (z + Complex.I * (s j : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

end CanonicalTheorem

/-! ### 4. Bilinear Orthonormal Rayleigh Characterization -/

section BilinearRayleigh

/-- Orthogonal conjugation preserves the Euclidean operator norm of a square real matrix. -/
theorem l2_opNorm_orthogonal_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Qᵀ * A * Q‖ = ‖A‖ := by
  let U : unitaryGroup (Fin n) ℝ := ⟨Q, hQ⟩
  have hUt : Qᵀ = (↑(star U) : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hUcoe : Q = (U : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hUt, hUcoe, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Bilinear Rayleigh upper bound for any real square matrix on unit vectors:
if `x ⬝ᵥ x = 1` and `y ⬝ᵥ y = 1`, then `x ⬝ᵥ (T *ᵥ y) ≤ ‖T‖`. -/
theorem dotProduct_mulVec_le_l2_opNorm_of_unit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ (T *ᵥ y) ≤ ‖T‖ := by
  let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let ye : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hxe : ‖xe‖ = 1 := (sq_eq_sq₀ (norm_nonneg xe) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [xe, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hx)
  have hye : ‖ye‖ = 1 := (sq_eq_sq₀ (norm_nonneg ye) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [ye, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hy)
  have hinner : x ⬝ᵥ (T *ᵥ y) = ⟪xe, (toEuclideanCLM (𝕜 := ℝ) T) ye⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
  rw [hinner]
  calc ⟪xe, (toEuclideanCLM (𝕜 := ℝ) T) ye⟫_ℝ
      ≤ |⟪xe, (toEuclideanCLM (𝕜 := ℝ) T) ye⟫_ℝ| := le_abs_self _
    _ ≤ ‖xe‖ * ‖(toEuclideanCLM (𝕜 := ℝ) T) ye‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * 1) := by
      rw [hxe, one_mul, one_mul]
      simpa [l2_opNorm_toEuclideanCLM, hye] using (toEuclideanCLM (𝕜 := ℝ) T).le_opNorm ye
    _ = ‖T‖ := by rw [one_mul, mul_one]

/-- Leading singular parameter identity: in any canonical decomposition
`Qᵀ * T * Q = skewCanonicalMatrix n r h2r s` with `0 < r`, `Antitone s`, and `∀ j, 0 < s j`,
the leading parameter `s ⟨0, hr⟩` equals `‖T‖`. -/
theorem head_eq_l2_opNorm_of_skewCanonical {n r : ℕ} {h2r : 2 * r ≤ n} (hr : 0 < r)
    {s : Fin r → ℝ} (hs_anti : Antitone s) (hs_pos : ∀ j, 0 < s j)
    {T Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ)
    (hQTQ : Qᵀ * T * Q = skewCanonicalMatrix n r h2r s) :
    s ⟨0, hr⟩ = ‖T‖ := by
  rw [← l2_opNorm_skewCanonicalMatrix h2r hr hs_anti hs_pos, ← hQTQ,
    l2_opNorm_orthogonal_conj hQ]

/-- **Attainment of the Euclidean operator norm on an orthonormal pair**: when `2 ≤ n` and
`Tᵀ = -T`, there exists an orthonormal pair `x, y : Fin n → ℝ` such that `x ⬝ᵥ (T *ᵥ y) = ‖T‖`. -/
theorem exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew {n : ℕ} (hn : 2 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = -T) :
    ∃ x y : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧ x ⬝ᵥ (T *ᵥ y) = ‖T‖ := by
  obtain ⟨r, h2r, s, Q, hQ, hs_anti, hs_pos, hQTQ⟩ := exists_orthogonal_skewCanonicalMatrix hT
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hT0 : T = 0 := by
      have h0 : Qᵀ * T * Q = 0 := by rwa [skewCanonicalMatrix_zero_rank] at hQTQ
      have hQ1 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
      have hQ2 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
      calc T = 1 * T * 1 := by simp
        _ = Q * (Qᵀ * T * Q) * Qᵀ := by rw [← hQ1]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    let x : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
    let y : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · simp [x, dotProduct, Pi.single_apply]
    · simp [y, dotProduct, Pi.single_apply]
    · simp [x, y, dotProduct, Pi.single_apply]
    · simp [hT0]
  · let i0 : Fin n := ⟨n - 2 * r, by omega⟩
    let i1 : Fin n := ⟨n - 2 * r + 1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let x : Fin n → ℝ := fun k ↦ Q k i0
    let y : Fin n → ℝ := fun k ↦ Q k i1
    have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
    have hx : x ⬝ᵥ x = 1 := by
      simpa [x, dotProduct, Matrix.mul_apply, transpose_apply] using
        congrFun (congrFun hQtQ i0) i0
    have hy : y ⬝ᵥ y = 1 := by
      simpa [y, dotProduct, Matrix.mul_apply, transpose_apply] using
        congrFun (congrFun hQtQ i1) i1
    have hxy : x ⬝ᵥ y = 0 := by
      simpa [x, y, dotProduct, Matrix.mul_apply, transpose_apply, hi01] using
        congrFun (congrFun hQtQ i0) i1
    have hray : x ⬝ᵥ (T *ᵥ y) = ‖T‖ := by
      have hentry : (Qᵀ * T * Q) i0 i1 = x ⬝ᵥ (T *ᵥ y) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp [x, y, dotProduct, mulVec, transpose_apply, Matrix.mul_apply, Finset.mul_sum]
      rw [← hentry, hQTQ]
      have hi0' : i0 = ⟨n - 2 * r + 2 * (⟨0, hr⟩ : Fin r).val, by omega⟩ := by
        ext; simp [i0]
      have hi1' : i1 = ⟨n - 2 * r + 2 * (⟨0, hr⟩ : Fin r).val + 1, by omega⟩ := by
        ext; simp [i1]
      rw [hi0', hi1', skewCanonicalMatrix_apply_pair_zero_one,
        head_eq_l2_opNorm_of_skewCanonical hr hs_anti hs_pos hQ hQTQ]
    exact ⟨x, y, hx, hy, hxy, hray⟩

/-- **Bilinear orthonormal Rayleigh characterization**: when `2 ≤ n` and `Tᵀ = -T`, `‖T‖` equals
the supremum of `x ⬝ᵥ (T *ᵥ y)` over all orthonormal pairs `(x, y)` in `Fin n → ℝ`. -/
theorem l2_opNorm_eq_sSup_dotProduct_orthonormal_of_skew {n : ℕ} (hn : 2 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = -T) :
    ‖T‖ =
      sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 ⬝ᵥ (T *ᵥ p.2)) ''
        { p | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 }) := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { p | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ⬝ᵥ p.2 = 0 }
  let f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ p.1 ⬝ᵥ (T *ᵥ p.2)
  have hbdd : BddAbove (f '' S) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, -⟩, rfl⟩
    exact dotProduct_mulVec_le_l2_opNorm_of_unit T x y hx hy
  obtain ⟨x, y, hx, hy, hxy, hray⟩ := exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew hn hT
  refine le_antisymm ?_ ?_
  · rw [← hray]
    exact le_csSup hbdd ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
  · refine csSup_le ⟨f (x, y), ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb, -⟩, rfl⟩
    exact dotProduct_mulVec_le_l2_opNorm_of_unit T a b ha hb

end BilinearRayleigh

/-! ### 5. Concrete `Fin 3`, `Fin 4` Positive Witnesses and `Fin 1` Sharpness Witness -/

section Witnesses

/-- Concrete positive `Fin 3` witness: a non-canonical `3 × 3` skew-symmetric matrix orthogonally
congruent to `skewCanonicalMatrix 3 1 _ ![5]`, with norm `5`, nonzero complex roots `± 5i`, and
attaining orthonormal pair. -/
theorem exists_skewCanonical_witness_fin_three :
    ∃ (T Q : Matrix (Fin 3) (Fin 3) ℝ) (h2r : 2 * 1 ≤ 3) (s : Fin 1 → ℝ),
      Tᵀ = -T ∧ Q ∈ orthogonalGroup (Fin 3) ℝ ∧ Antitone s ∧ (∀ j, 0 < s j) ∧
      Qᵀ * T * Q = skewCanonicalMatrix 3 1 h2r s ∧ ‖T‖ = 5 ∧
      (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 5) ∧
      (T.map Complex.ofRealHom).charpoly.IsRoot (-(Complex.I * 5)) ∧
      ∃ x y : Fin 3 → ℝ,
        x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧ x ⬝ᵥ (T *ᵥ y) = ‖T‖ := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then -3
    else if i = 1 ∧ j = 2 then 4 else if i = 2 ∧ j = 1 then -4 else 0
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 4 / 5 else if i = 0 ∧ j = 1 then 3 / 5
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 0 then 3 / 5 else if i = 2 ∧ j = 1 then -4 / 5 else 0
  let s : Fin 1 → ℝ := fun _ ↦ 5
  have h2r : 2 * 1 ≤ 3 := by omega
  have hT : Tᵀ = -T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hQ : Q ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hs_anti : Antitone s := fun _ _ _ ↦ le_rfl
  have hs_pos : ∀ j, 0 < s j := fun _ ↦ by norm_num [s]
  have hQTQ : Qᵀ * T * Q = skewCanonicalMatrix 3 1 h2r s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Q, s, Matrix.mul_apply, Fin.sum_univ_three, skewCanonicalMatrix_apply] <;>
      norm_num
  have hnorm : ‖T‖ = 5 := by
    simpa [s] using (head_eq_l2_opNorm_of_skewCanonical (hr := Nat.one_pos)
      hs_anti hs_pos hQ hQTQ).symm
  have hroot_pos : (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 5) :=
    (isRoot_charpoly_map_ofReal_iff_of_skew hQ hQTQ (by simp [Complex.I_ne_zero])).mpr
      ⟨0, Or.inl (by simp [s])⟩
  have hroot_neg : (T.map Complex.ofRealHom).charpoly.IsRoot (-(Complex.I * 5)) :=
    (isRoot_charpoly_map_ofReal_iff_of_skew hQ hQTQ (by simp [Complex.I_ne_zero])).mpr
      ⟨0, Or.inr (by simp [s])⟩
  let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 / 5 else if i = 2 then -4 / 5 else 0
  let y : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨T, Q, h2r, s, hT, hQ, hs_anti, hs_pos, hQTQ, hnorm, hroot_pos, hroot_neg, x, y,
    ?_, ?_, ?_, ?_⟩
  · simp [x, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [y, dotProduct]
  · simp [x, y, dotProduct]
  · rw [hnorm]
    simp [T, x, y, dotProduct, mulVec, Fin.sum_univ_three]
    norm_num

/-- Concrete positive `Fin 4` witness: a non-canonical `4 × 4` skew-symmetric matrix orthogonally
congruent to `skewCanonicalMatrix 4 2 _ ![3, 2]`, with norm `3`, nonzero complex roots `± 3i` and
`± 2i`, and attaining orthonormal pair. -/
theorem exists_skewCanonical_witness_fin_four :
    ∃ (T Q : Matrix (Fin 4) (Fin 4) ℝ) (h2r : 2 * 2 ≤ 4) (s : Fin 2 → ℝ),
      Tᵀ = -T ∧ Q ∈ orthogonalGroup (Fin 4) ℝ ∧ Antitone s ∧ (∀ j, 0 < s j) ∧
      Qᵀ * T * Q = skewCanonicalMatrix 4 2 h2r s ∧ ‖T‖ = 3 ∧
      (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 3) ∧
      (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 2) ∧
      ∃ x y : Fin 4 → ℝ,
        x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧ x ⬝ᵥ (T *ᵥ y) = ‖T‖ := by
  let T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 3 else if i = 2 ∧ j = 0 then -3
    else if i = 1 ∧ j = 3 then 2 else if i = 3 ∧ j = 1 then -2 else 0
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 2
  have h2r : 2 * 2 ≤ 4 := by omega
  have hT : Tᵀ = -T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hQ : Q ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply]
  have hs_anti : Antitone s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [s] at hab ⊢
    norm_num
  have hs_pos : ∀ j, 0 < s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hQTQ : Qᵀ * T * Q = skewCanonicalMatrix 4 2 h2r s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Q, s, Matrix.mul_apply, Fin.sum_univ_four, skewCanonicalMatrix_apply]
  have hnorm : ‖T‖ = 3 := by
    simpa [s] using (head_eq_l2_opNorm_of_skewCanonical (hr := Nat.zero_lt_succ 1)
      hs_anti hs_pos hQ hQTQ).symm
  have hroot3 : (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 3) :=
    (isRoot_charpoly_map_ofReal_iff_of_skew hQ hQTQ (by simp [Complex.I_ne_zero])).mpr
      ⟨0, Or.inl (by simp [s])⟩
  have hroot2 : (T.map Complex.ofRealHom).charpoly.IsRoot (Complex.I * 2) :=
    (isRoot_charpoly_map_ofReal_iff_of_skew hQ hQTQ (by simp [Complex.I_ne_zero])).mpr
      ⟨1, Or.inl (by simp [s])⟩
  let x : Fin 4 → ℝ := Pi.single 0 1
  let y : Fin 4 → ℝ := Pi.single 2 1
  refine ⟨T, Q, h2r, s, hT, hQ, hs_anti, hs_pos, hQTQ, hnorm, hroot3, hroot2, x, y,
    ?_, ?_, ?_, ?_⟩
  · simp [x, dotProduct, Fin.sum_univ_four]
  · simp [y, dotProduct, Fin.sum_univ_four]
  · simp [x, y, dotProduct, Fin.sum_univ_four]
  · rw [hnorm]
    simp [T, x, y, dotProduct, mulVec, Fin.sum_univ_four]

/-- Dimension-$1$ sharpness witness: no orthonormal pair `(x, y)` exists in `Fin 1 → ℝ`, showing
the hypothesis `2 ≤ n` in `Matrix.exists_orthonormal_dotProduct_eq_l2_opNorm_of_skew` and
`Matrix.l2_opNorm_eq_sSup_dotProduct_orthonormal_of_skew` is sharp. -/
theorem not_exists_orthonormal_pair_fin_one :
    ¬ ∃ x y : Fin 1 → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 := by
  rintro ⟨x, y, hx, hy, hxy⟩
  simp only [dotProduct, Fin.sum_univ_one] at hx hy hxy
  have hsq : (x 0 * y 0) ^ 2 = (x 0 * x 0) * (y 0 * y 0) := by ring
  rw [hx, hy, hxy, mul_one, zero_pow two_ne_zero] at hsq
  norm_num at hsq

end Witnesses

end Matrix
